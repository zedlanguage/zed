//! The checks of a group of definitions (module `rec`), and the tables of its groups and
//! instances.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::hash::BuildHasherDefault;
use std::sync::atomic::AtomicU64;
use std::sync::{Arc, LazyLock, Mutex, OnceLock, PoisonError, Weak};

use super::unfold::{ENVS, Show, eval, thread};
use super::{Checked, Def, Env, Expr, Freed, Group, Node, Rejection, Shape, free, holds, same};
use crate::digest::{Digest, KeyHash, TiedMap};
use crate::types::{Type, Verdict, defs, mix};
use zed_graph::{IdSource, on_cycle};
use zed_hash::fnv1a_64;

/// The accepted groups, one per distinct definition list, by the digest of the definitions
/// ([`digest`]). The definition lists of one digest are kept in their order (`Def`'s `Ord`), so
/// a digest only narrows the search: equal definitions get one group, and so one number, however
/// often they were written while it lives. Each group is held weakly and leaves the table when it
/// is dropped (step TABLE-life).
// Complexity tradeoff: a program can make the digests of `n` distinct groups tie (their rows
// solved through the hash), and a list per digest, scanned, compared each new group with every
// group of its digest, `n^2` comparisons. Used: an ordered map per digest, O(log b) comparisons
// for `b` groups of one digest (PERF-row-hash-tied-digest). Given up: the key shares the group's
// definitions (`Checked::defs`), one reference count more per group.
static GROUPS: LazyLock<Mutex<HashMap<u64, Groups>>> = LazyLock::new(Mutex::default);

/// The groups of one digest in [`GROUPS`], by their definitions.
type Groups = BTreeMap<Arc<Vec<Def>>, Weak<Checked>>;

/// The live instances of each thread that has any, by the thread that made them, then by the
/// group's number and the arguments, each held weakly.
type Instances = HashMap<u64, ThreadInstances, BuildHasherDefault<Digest>>;

/// One thread's live instances, by the group's number and the arguments. Arguments of one
/// digest are kept in their order (`TiedMap`, PERF-row-hash-tied-digest): a hashed map compared
/// a key with every key of its digest, so `n` instances at tied types cost `n^2` comparisons.
type ThreadInstances = TiedMap<(u64, Vec<Type>), Weak<Env>>;

/// The live instances, by the thread that made them (`Unit::thread`), the group's number and
/// the arguments. Each thread's instances are a table of their own, removed when its last
/// instance leaves, so the table a thread adds to grows with that thread's instances only: one
/// table for all threads made the thread whose insert grew it copy every thread's entries, so the
/// bytes a run allocated depended on what tests ran beside it (`deep_types`
/// `instantiating_a_group_scales`: in 2 of 12 runs of the whole binary the run at 8,000 also
/// allocated 3,211,280 bytes, a table of 65,536 entries of 49 bytes and its 16 control bytes,
/// 14.0 times the bytes of the run at 1,000 where 7.9 is usual). One group at equal arguments gives
/// one set of types on a thread while they live, so that equal definitions meet as equal types, and
/// a later unit finds an instance an earlier one made while something holds it, with the group's
/// decided verdicts. Types of two threads are equal types too, by their keys (`Key::order`), but no
/// thread finds another's instance, so the end of one thread's unit never changes the types another
/// is reading. The arguments hash by their digests and compare exactly, so a call costs time in its
/// arguments only. An instance leaves the table when it is dropped (step TABLE-life). No type is
/// dropped while this table or [`GROUPS`] is locked, since a type dropped may drop an instance or a
/// group, which takes the lock.
static INSTANCES: LazyLock<Mutex<Instances>> = LazyLock::new(Mutex::default);

/// The numbering of a group's nodes while its trees are built ([`Node::of`]).
#[derive(Default)]
struct Numbering {
    /// The number the next node built gets.
    next: u32,
    /// The class of the first node built of each shape. A node whose head equals one's and whose
    /// children are of that one's children's classes is equal to it, and takes its class.
    first: TiedMap<ByShape, u32, ByShape>,
}

/// A node, ordered by what makes two nodes of one group equal: whether it is recursive and
/// open, its head (with a held type) and its children's classes. Hashed by its name digest,
/// which nodes equal in this order share.
struct ByShape(Arc<Node>);

impl ByShape {
    fn key(&self) -> (bool, bool, (u8, usize, &str), Option<&Type>) {
        let n = &*self.0;
        let held = match &n.e {
            Shape::Type(t) => Some(t),
            _ => None,
        };
        (n.recursive, n.open, n.e.head(), held)
    }
}

impl Ord for ByShape {
    fn cmp(&self, o: &Self) -> std::cmp::Ordering {
        self.key()
            .cmp(&o.key())
            .then_with(|| (self.0.e.kids().map(|c| c.class)).cmp(o.0.e.kids().map(|c| c.class)))
    }
}

impl PartialOrd for ByShape {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}

/// Equal exactly when [`Ord`] gives `Equal`, by a shorter test: `TiedMap` asks only this of the
/// one node of a hash, which is each lookup of `Numbering::first` but a tie. Proof of agreement:
/// `same_head` holds iff the heads are equal (kind, index of a parameter or definition, atom
/// name), the held types are equal, and the children are as many; the kind fixes how many
/// children a `Not`, `Diff` or `Morphism` has. Given as many children, the zip compares every
/// pair of classes, so the conjunction is the equality of `key()` and of the class sequences,
/// the order's two parts. Taking `self.cmp(o).is_eq()` built the key tuples and compared two
/// chained iterators in order for every node built: the bench "checking a body of unions" at 8n
/// took 14,197 M instructions with it and 13,854 M with this test
/// (PERF-check-body-of-unions-5.7pct-main).
impl PartialEq for ByShape {
    fn eq(&self, o: &Self) -> bool {
        let (a, b) = (&*self.0, &*o.0);
        a.recursive == b.recursive
            && a.open == b.open
            && a.e.same_head(&b.e)
            && a.e.kids().zip(b.e.kids()).all(|(x, y)| x.class == y.class)
    }
}

impl Eq for ByShape {}

impl KeyHash<ByShape> for ByShape {
    fn hash(k: &ByShape) -> u64 {
        k.0.name_digest
    }
}

impl Node {
    /// The tree of `e`, given which definitions are plain; an index outside `plain` is not.
    /// Each expression's node is built once its parts' are, from a stack. Its nodes are
    /// numbered from `numbering.next` on, in the order they are built, children first, and each
    /// is given its class among the nodes `numbering` has seen, in expected O(1) a node: its
    /// head is compared with the first nodes of equal digest, and its children by class.
    fn of(e: &Expr, plain: &[bool], numbering: &mut Numbering) -> Arc<Node> {
        enum Step<'a> {
            Visit(&'a Expr),
            Build(&'a Expr),
        }
        let mut todo = vec![Step::Visit(e)];
        let mut done: Vec<Arc<Node>> = Vec::new();
        while let Some(step) = todo.pop() {
            let shape = match step {
                Step::Visit(Expr::Param(i)) => Shape::Param(*i),
                Step::Visit(Expr::Type(t)) => Shape::Type(t.clone()),
                Step::Visit(e) => {
                    todo.push(Step::Build(e));
                    todo.extend(e.kids().rev().map(Step::Visit));
                    continue;
                }
                Step::Build(e) => {
                    let mut parts = done.split_off(done.len() - e.kids().count());
                    let mut last = || parts.pop().expect("each part is built");
                    match e {
                        Expr::Not(_) => Shape::Not(last()),
                        Expr::Diff(..) => {
                            let b = last();
                            Shape::Diff(last(), b)
                        }
                        Expr::Morphism(..) => {
                            let v = last();
                            let u = last();
                            Shape::Morphism(last(), u, v)
                        }
                        Expr::Ref(i, _) => Shape::Ref(*i, parts),
                        Expr::Union(_) => Shape::Union(parts),
                        Expr::And(_) => Shape::And(parts),
                        Expr::Tuple(_) => Shape::Tuple(parts),
                        Expr::Atom(name, _) => Shape::Atom(name.clone(), parts),
                        // `Step::Build` is pushed only by the `Visit` arm after the two that
                        // take a `Param` and a `Type`.
                        Expr::Param(_) | Expr::Type(_) => unreachable!("a leaf is not built"),
                    }
                }
            };
            let recursive = matches!(shape, Shape::Ref(..)) || shape.kids().any(|c| c.recursive);
            let open = match &shape {
                Shape::Ref(i, _) => !plain.get(*i).copied().unwrap_or(false),
                _ => shape.kids().any(|c| c.open),
            };
            let (digest, name_digest) = shape
                .kids()
                .fold((shape.tag(), shape.name_tag()), |(h, named), c| {
                    (mix(h, c.digest), mix(named, c.name_digest))
                });
            let at = numbering.next;
            numbering.next += 1;
            let mut node = Arc::new(Node {
                digest,
                name_digest,
                recursive,
                open,
                at,
                class: at,
                e: shape,
            });
            // Complexity tradeoff: equal-form external types can share a primary hash.
            // Their cached presentation hashes separate retained syntax without walking
            // those types at each lookup. The nodes of one hash and differing shapes are kept
            // in their order ([`ByShape`], `TiedMap`): a probe sequence over them compared a
            // node with every node of its hash, `n^2` comparisons for `n` tied types
            // (PERF-row-hash-tied-digest).
            // One probe of the map per node: `get` and then `insert` on a miss hashed and
            // looked up the slot twice for every new node, part of the +5.7% instructions of
            // checking a deep body of unions after 58e5bf7db
            // (PERF-check-body-of-unions-5.7pct-main; the rest is `ByShape`'s equality). The
            // map holds a second handle of `node` only when it is new: `at` is the number just
            // taken, held by no key yet, so the class is `at` exactly when this call put the
            // key there; otherwise the key passed in is dropped inside the call (`TiedMap::at`
            // drops a key equal to one it holds), `node` has one handle again and its class
            // can be set in place.
            let class = *numbering
                .first
                .get_or_insert_with(ByShape(node.clone()), || at);
            if class != at {
                Arc::get_mut(&mut node)
                    .expect("the map kept no handle of a node it held")
                    .class = class;
            }
            done.push(node);
        }
        done.pop().expect("the tree of the expression")
    }
}

impl Group {
    /// The group of `defs`, if it is contractive, regular and monotone in emptiness.
    /// Equal definitions give one group: the one accepted first.
    pub fn new(defs: Vec<Def>) -> Result<Group, Rejection> {
        static NEXT: IdSource = IdSource::starting_at(0);
        let (plain, order, cyclic) = plain(&defs);
        // The numbering, and its hold on the first node of each class, ends with the trees.
        let mut numbering = Numbering::default();
        let bodies: Vec<Arc<Node>> = defs
            .iter()
            .map(|d| Node::of(&d.body, &plain, &mut numbering))
            .collect();
        drop(numbering);
        let name_hashes: Vec<u64> = defs.iter().map(|d| fnv1a_64(d.name.as_bytes())).collect();
        let digest = digest(&defs, &bodies, &name_hashes);
        let g = Group(Arc::new(Checked {
            number: NEXT.next(),
            digest,
            defs: Arc::new(defs),
            name_hashes,
            bodies,
            plain,
            cyclic,
            order,
            canon: OnceLock::new(),
            by_name: OnceLock::new(),
        }));
        {
            // A part a rejection writes more than once is declared after its sentence, unless
            // a message around it lays it out (module `defs`).
            let local = defs::local();
            let checked = (g.regular())
                .and_then(|()| g.contractive())
                .and_then(|()| g.monotone());
            if let Err(mut r) = checked {
                if local.is_some() {
                    defs::finish(&mut r.message);
                }
                return Err(r);
            }
        }
        // Under the lock the map changes only by an empty bucket added and one entry taken out
        // and one put in, each after the comparisons of its search, so a panic under it (in
        // `Def`'s order) leaves the map whole, and a poisoned lock is taken as it is: before,
        // every later `Group::new` panicked after one panic here.
        let mut groups = GROUPS.lock().unwrap_or_else(PoisonError::into_inner);
        let bucket = groups.entry(digest).or_default();
        if let Some(h) = bucket.get(&g.0.defs).and_then(Weak::upgrade) {
            // `g` is dropped after the lock is released.
            drop(groups);
            return Ok(Group(h));
        }
        // An equal group whose handle no longer upgrades is being dropped; its entry, and with it
        // its definitions, is given up after the lock is released.
        let gone = bucket.remove_entry(&g.0.defs);
        bucket.insert(g.0.defs.clone(), Arc::downgrade(&g.0));
        drop(groups);
        drop(gone);
        Ok(g)
    }

    /// The definitions.
    pub fn defs(&self) -> &[Def] {
        &self.0.defs
    }

    /// The number of parameters of the first definition; 0 for a group with no definitions,
    /// which is accepted and has no types.
    fn arity(&self) -> usize {
        self.0.defs.first().map_or(0, |d| d.params.len())
    }

    fn reject(&self, def: usize, why: String) -> Rejection {
        Rejection {
            def,
            message: format!("the type `{}` {why}", self.0.defs[def].name),
        }
    }

    fn regular(&self) -> Result<(), Rejection> {
        let arity = self.arity();
        for (i, d) in self.0.defs.iter().enumerate() {
            if d.params.len() != arity {
                return Err(self.reject(
                    i,
                    "takes other parameters than the definitions it is recursive with. To repair it, \
                     give every type of the group the same parameters, in the same order"
                        .into(),
                ));
            }
            let mut bad = None;
            d.body.walk(&mut |e| {
                if let Expr::Ref(_, args) = e {
                    let same = args.len() == arity
                        && args.iter().enumerate().all(|(k, a)| *a == Expr::Param(k));
                    if !same && bad.is_none() {
                        bad = Some(e.clone());
                    }
                }
            });
            if let Some(e) = bad {
                // `bad` is set only inside the walk's `if let Expr::Ref(_, args) = e`, to `e`.
                let Expr::Ref(j, _) = e else {
                    unreachable!("only a recursive occurrence is kept as the bad one")
                };
                // The occurrence as it should read: the member it names, given the parameters of
                // this definition, which are in scope in its body, unchanged.
                let fixed = match d.params.is_empty() {
                    true => self.0.defs[j].name.to_string(),
                    false => format!("{}({})", self.0.defs[j].name, d.params.join(", ")),
                };
                return Err(self.reject(
                    i,
                    format!(
                        "is not regular: its recursive occurrence `{}` changes the parameters, \
                         so following it reaches a new type at each step and the type has no end \
                         of components. To repair it, pass the parameters unchanged at every \
                         recursive occurrence, as `{fixed}`",
                        self.show(i, &e)
                    ),
                ));
            }
        }
        Ok(())
    }

    fn contractive(&self) -> Result<(), Rejection> {
        // The definitions each one names outside every constructor.
        let bare: Vec<Vec<usize>> = self
            .0
            .defs
            .iter()
            .map(|d| {
                let mut out = BTreeSet::new();
                unguarded(&d.body, &mut out);
                out.into_iter().collect()
            })
            .collect();
        match first_on_cycle(&bare) {
            Some(start) => Err(self.reject(
                start,
                "is not contractive: it reaches itself with no tuple, atom payload or function \
                 type between, so it describes no values. To repair it, put each recursive \
                 occurrence inside a tuple, an atom's payload or a function type"
                    .into(),
            )),
            None => Ok(()),
        }
    }

    /// Whether the group has the form the admission check accepts (module comment). The check
    /// is sufficient for the group's emptiness to be monotone in its members' emptiness, not
    /// necessary, so a refusal says the type is outside that form, with the reason, its site
    /// and, for a definition narrowed where it is named, the definitions it is named through.
    // Complexity tradeoff (COMPLEXITY.md K27, GROUP-admit, GROUP-admit-msg): an exact test of
    // whether the group's emptiness is monotone in its members' emptiness is coNP-complete for a
    // formula with complement; the evaluator of the tests (`Flat::monotone` in
    // `l01_23_subtyping::admission_sweep`) costs O(2^k · k · m) for `k` definitions of total
    // size `m`. Used: a sufficient syntactic check, one walk of the bodies (`refs`), one
    // propagation of `via` over a stack, each definition entered once, and one search per body
    // (`flipped`), O(size of the bodies). Given up: a group whose emptiness is monotone but
    // which names a definition where a domain may be narrowed is rejected with "is outside the
    // form the checker accepts", naming the site and the path; the message is built only on
    // rejection, in time linear in its text.
    fn monotone(&self) -> Result<(), Rejection> {
        let bodies = &self.0.bodies;
        // A definition is constrained when it is named under `&`, `\`, a complement or the
        // domain bounds of a morphism type whose guarantee and permission differ, or is named
        // anywhere in a constrained definition: there a domain that is exact everywhere else
        // is narrowed, so the group's emptiness can flip. `via` keeps the first reason found
        // for each, so that a rejection names the path.
        let mut via: Vec<Option<Via<'_>>> = vec![None; bodies.len()];
        let mut names: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); bodies.len()];
        for (i, body) in bodies.iter().enumerate() {
            refs(i, body, &mut via, &mut names[i]);
        }
        let mut stack: Vec<usize> = (0..bodies.len()).filter(|&i| via[i].is_some()).collect();
        while let Some(i) = stack.pop() {
            for &j in &names[i] {
                if via[j].is_none() {
                    via[j] = Some(Via::Named(i));
                    stack.push(j);
                }
            }
        }
        for (i, body) in bodies.iter().enumerate() {
            if let Some(why) = self.flipped(i, body, &via) {
                return Err(self.reject(
                    i,
                    format!(
                        "is outside the form the checker accepts: {why}; the check is \
                         sufficient, not necessary, so a type it refuses may still be monotone \
                         in emptiness. To repair it, write the type so that no \
                         recursive occurrence stands there; one inside a tuple, an atom's \
                         payload, a union or a function's value type is always accepted"
                    ),
                ));
            }
        }
        Ok(())
    }

    /// Where in `e`, the body of definition `def`, a recursive occurrence stands at a place the
    /// admission check refuses, if one does, with the reason. `via` says for each definition
    /// whether, and why, it is named where a domain may be narrowed.
    /// The search is depth first from a stack, each node before its parts, so the place found
    /// is the first in the order the body is written.
    fn flipped<'a>(&self, def: usize, e: &'a Node, via: &[Option<Via<'a>>]) -> Option<String> {
        let start = match via[def] {
            Some(_) => Under::Def,
            None => Under::No,
        };
        let mut todo = vec![(e, start)];
        while let Some((e, under)) = todo.pop() {
            let text = |n: &Node| self.text(def, n);
            let narrowed = |k| match under {
                Under::Here(..) => under,
                Under::No | Under::Def => Under::Here(k, e),
            };
            match &e.e {
                // Proved: `!a` is not monotone in `a`.
                Shape::Not(a) if a.recursive => {
                    let (n, a) = (text(e), text(a));
                    return Some(format!(
                        "a recursive occurrence stands under a complement, in `{n}`, which is \
                         not monotone in `{a}`: a larger `{a}` gives a smaller `{n}`"
                    ));
                }
                // Proved: `a \ b` is not monotone in `b`.
                Shape::Diff(_, b) if b.recursive => {
                    let (n, b) = (text(e), text(b));
                    return Some(format!(
                        "a recursive occurrence stands to the right of `\\`, in `{n}`, which \
                         is not monotone in `{b}`: a larger `{b}` gives a smaller `{n}`"
                    ));
                }
                Shape::Morphism(l, u, v) => {
                    if l.recursive {
                        let m = text(e);
                        // A value type inhabited wherever the guarantee is (`holds`) leaves
                        // `l -> v` inhabited whatever `l` is, so it cannot flip.
                        let flaw = match holds(l, v, |x| self.value_flaw(x).is_none()) {
                            true => None,
                            false => self.value_flaw(v),
                        };
                        if let Some(flaw) = flaw {
                            return Some(format!(
                                "a recursive occurrence stands in the guarantee of `{m}`, whose \
                                 value type `{}` {flaw}",
                                text(v)
                            ));
                        }
                        if !same(l, u) {
                            return Some(format!(
                                "a recursive occurrence stands in the guarantee of `{m}`, whose \
                                 guarantee `{}` and permission `{}` differ",
                                text(l),
                                text(u)
                            ));
                        }
                        match under {
                            Under::Here(k, s) => {
                                return Some(format!(
                                    "a recursive occurrence stands in the guarantee of `{m}`, \
                                     which stands {}",
                                    self.narrowing(def, k, s)
                                ));
                            }
                            Under::Def => {
                                return Some(format!(
                                    "a recursive occurrence stands in the guarantee of `{m}`, \
                                     in `{}`, which is narrowed where it is named: {}",
                                    self.0.defs[def].name,
                                    self.path(def, via)
                                ));
                            }
                            Under::No => {}
                        }
                    }
                    let inner = match bounded(l, u) {
                        true => narrowed(Narrowing::Bounds),
                        false => under,
                    };
                    todo.extend([(&**v, under), (&**u, inner), (&**l, inner)]);
                }
                Shape::And(_) => {
                    let inner = narrowed(Narrowing::And);
                    todo.extend(e.e.kids().rev().map(|c| (&**c, inner)));
                }
                Shape::Not(_) => {
                    let inner = narrowed(Narrowing::Not);
                    todo.extend(e.e.kids().rev().map(|c| (&**c, inner)));
                }
                Shape::Diff(..) => {
                    let inner = narrowed(Narrowing::Diff);
                    todo.extend(e.e.kids().rev().map(|c| (&**c, inner)));
                }
                Shape::Param(_)
                | Shape::Ref(..)
                | Shape::Type(_)
                | Shape::Union(_)
                | Shape::Tuple(_)
                | Shape::Atom(..) => {
                    todo.extend(e.e.kids().rev().map(|c| (&**c, under)));
                }
            }
        }
        None
    }

    /// Why the value type `v` of a morphism type whose guarantee is recursive is refused, if it
    /// is: it mentions the group, or is empty at some arguments.
    fn value_flaw(&self, v: &Node) -> Option<&'static str> {
        if v.recursive {
            return Some("mentions the group");
        }
        if shrinks(v, false) {
            return Some(
                "has a parameter under a complement, to the right of `\\` or in a guarantee, \
                 where a larger argument gives a smaller type, so it may be empty",
            );
        }
        // Why a value at every parameter `empty` is enough: `L -> V` with `V` empty holds a value
        // only when `L` is empty, so its emptiness moves against a recursive `L`; with `V`
        // inhabited, `L -> V` holds a value for every `L` and cannot flip. `V` is monotone in its
        // parameters (`shrinks` is false above), so a value at all of them `empty` is a value at
        // every argument. That needs a proof of a value: `Type::is_empty` answers `false` for a
        // type whose search it refuses, so the verdict is asked, and a refusal is a flaw as an
        // empty type is (PROOF-kernel-proofdoc3a-gaps (i): until then a refused `V` admitted the
        // group). Test:
        // `l01_23_subtyping::group_refusal::a_guarantee_whose_value_type_is_refused_is_rejected`.
        let n = self.0.defs[0].params.len();
        match eval(v, &Arc::new(Env::ground(vec![Type::empty(); n]))).verdict() {
            Verdict::Inhabited => None,
            Verdict::Empty => Some(match n {
                0 => "is empty",
                _ => "is empty when every parameter is `empty`",
            }),
            Verdict::Refused(_) => Some(match n {
                0 => "may be empty: the checker can neither show it empty nor find a value in it",
                _ => {
                    "may be empty when every parameter is `empty`: the checker can neither show \
                     it empty nor find a value in it"
                }
            }),
        }
    }

    /// Where the expression `s` of definition `def` narrows a domain within it, as `k` says.
    fn narrowing(&self, def: usize, k: Narrowing, s: &Node) -> String {
        let s = self.text(def, s);
        match k {
            Narrowing::And => format!("under `&` in `{s}`"),
            Narrowing::Not => format!("under a complement in `{s}`"),
            Narrowing::Diff => format!("in an operand of `\\` in `{s}`"),
            Narrowing::Bounds => format!("in the domain bounds of `{s}`, which differ"),
        }
    }

    /// The definitions `def` is named through, from it to one named where a domain may be
    /// narrowed. Time linear in the path's text: `via` is a forest, each definition's reason
    /// set once and after its parent's.
    fn path(&self, def: usize, via: &[Option<Via<'_>>]) -> String {
        let name = |i: usize| &self.0.defs[i].name;
        let mut parts = Vec::new();
        let mut d = def;
        loop {
            match via[d].expect("a definition on the path is constrained") {
                Via::Named(j) => {
                    parts.push(format!("`{}` is named in `{}`", name(d), name(j)));
                    d = j;
                }
                Via::Place(j, k, s) => {
                    parts.push(format!(
                        "`{}` is named in `{}`, {}",
                        name(d),
                        name(j),
                        self.narrowing(j, k, s)
                    ));
                    return parts.join("; ");
                }
            }
        }
    }

    /// The group's types at `args`, one per definition. Each is a recursive node that unfolds
    /// to its body, except that a plain definition is its body, built as an ordinary type.
    ///
    /// # Panics
    ///
    /// When `args` is not one type per parameter.
    pub fn instance(&self, args: Vec<Type>) -> Vec<Type> {
        assert_eq!(args.len(), self.arity(), "one argument per parameter");
        let made_by = thread();
        let key = (self.0.number, args);
        let lock = || {
            INSTANCES
                .lock()
                .expect("no thread panics holding the table")
        };
        let live = lock()
            .get(&made_by)
            .and_then(|mine| mine.get(&key))
            .and_then(Weak::upgrade);
        if let Some(env) = live {
            return env.members();
        }
        let args = key.1.clone();
        let env = Arc::new(Env {
            id: ENVS.next(),
            thread: made_by,
            registered: AtomicU64::new(u64::MAX),
            group: Some(self.clone()),
            digest: args
                .iter()
                .fold(mix(12, self.canon().digest), |h, t| mix(h, t.digest())),
            name_digest: args
                .iter()
                .fold(mix(12, self.canon().digest), |h, t| mix(h, t.name_digest())),
            args,
            members: (0..self.0.defs.len()).map(|_| Mutex::new(None)).collect(),
            judged: OnceLock::new(),
            diagonal_empty: OnceLock::new(),
            part_names: Mutex::default(),
            nodes: Mutex::default(),
        });
        // A plain member names only plain members, each set before it. A recursive member is
        // made when first read ([`Env::member`]).
        for &i in &self.0.order {
            let t = eval(&self.0.bodies[i], &env);
            *env.cell(i) = Some(t);
        }
        // The entry is vacant or holds a dead handle, so `env` is kept in it (kernel14,
        // TEST-kernel-unreached-paths-4). Only this thread inserts into its own table
        // (`made_by`), and only here; another thread only removes from it, in `Drop for Env`,
        // and only the entry that points to the instance being dropped. Between the two locks
        // this thread runs only `eval` of plain bodies, which reads arguments, cells already
        // set (a plain member names only plain members, set before it) and types already
        // built, and calls the type constructors; none of these calls `instance`. So the
        // handle found at the first lock, dead or missing, is still dead or missing here. A
        // dead handle's instance is being dropped by another thread, whose `Drop for Env`
        // finds this entry no longer its own and leaves it. Should a later change make `eval`
        // reach `instance` for this key, the assertion fails in every test build.
        let old = lock()
            .entry(made_by)
            .or_default()
            .insert(key, Arc::downgrade(&env));
        debug_assert!(
            old.as_ref().is_none_or(|w| w.strong_count() == 0),
            "no live instance of this group at these arguments is made while one is made"
        );
        // A dead handle holds no type, so it is dropped after the lock at no cost.
        drop(old);
        env.members()
    }

    /// `e`, an expression of definition `def`, in the surface syntax.
    fn show(&self, def: usize, e: &Expr) -> String {
        self.text(def, &Node::of(e, &[], &mut Numbering::default()))
    }

    /// `e`, a node of definition `def`'s body, in the surface syntax. Time linear in its text.
    pub(in crate::types) fn text(&self, def: usize, e: &Node) -> String {
        Show {
            defs: &self.0.defs,
            params: &self.0.defs[def].params,
            args: None,
            e,
            surface: true,
        }
        .to_string()
    }
}

/// A hash of the definitions, from their names, parameters and bodies' digests: equal
/// definition lists hash alike. Time linear in the names and parameters.
fn digest(defs: &[Def], bodies: &[Arc<Node>], names: &[u64]) -> u64 {
    defs.iter()
        .zip(bodies)
        .zip(names)
        .fold(11, |h, ((d, body), &name)| {
            let h = d
                .params
                .iter()
                .fold(mix(h, name), |h, p| mix(h, fnv1a_64(p.as_bytes())));
            mix(mix(h, d.params.len() as u64), body.name_digest)
        })
}

/// Where a domain that is exact everywhere else may be narrowed (`Group::flipped`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Narrowing {
    /// Under `&`.
    And,
    /// Under a complement.
    Not,
    /// In an operand of `\`.
    Diff,
    /// In the domain bounds of a morphism type whose guarantee and permission differ.
    Bounds,
}

/// Why a definition is constrained (`Group::monotone`).
#[derive(Clone, Copy)]
enum Via<'a> {
    /// It is named in this definition, which is constrained.
    Named(usize),
    /// It is named in this definition at a place narrowed as this, within this expression.
    Place(usize, Narrowing, &'a Node),
}

/// Whether, and why, an expression stands where a domain may be narrowed (`Group::flipped`).
#[derive(Clone, Copy)]
enum Under<'a> {
    No,
    /// Its definition is constrained.
    Def,
    /// It stands at a place narrowed as this, within this expression of its body.
    Here(Narrowing, &'a Node),
}

/// Records in `names` each definition `e`, the body of definition `def`, names, and in `via`
/// the first place, in the order the bodies are written, where each is named under `&`, `\`,
/// a complement or the domain bounds of a morphism type whose guarantee and permission differ.
fn refs<'a>(def: usize, e: &'a Node, via: &mut [Option<Via<'a>>], names: &mut BTreeSet<usize>) {
    let mut todo: Vec<(&'a Node, Option<(Narrowing, &'a Node)>)> = vec![(e, None)];
    while let Some((e, under)) = todo.pop() {
        let inner = match &e.e {
            Shape::Ref(i, _) => {
                names.insert(*i);
                if let (Some((k, s)), None) = (under, via[*i]) {
                    via[*i] = Some(Via::Place(def, k, s));
                }
                under
            }
            Shape::And(_) => under.or(Some((Narrowing::And, e))),
            Shape::Not(_) => under.or(Some((Narrowing::Not, e))),
            Shape::Diff(..) => under.or(Some((Narrowing::Diff, e))),
            Shape::Morphism(l, u, v) => {
                let dom = match bounded(l, u) {
                    true => under.or(Some((Narrowing::Bounds, e))),
                    false => under,
                };
                todo.extend([(&**v, under), (&**u, dom), (&**l, dom)]);
                continue;
            }
            Shape::Param(_)
            | Shape::Type(_)
            | Shape::Union(_)
            | Shape::Tuple(_)
            | Shape::Atom(..) => under,
        };
        todo.extend(e.e.kids().rev().map(|c| (&**c, inner)));
    }
}

/// Whether the domain bounds `l .. u` narrow the domain: they differ, the guarantee is not
/// `empty` and the permission is not `top`.
fn bounded(l: &Arc<Node>, u: &Arc<Node>) -> bool {
    let empty = matches!(&l.e, Shape::Type(t) if t.is_empty());
    let top = matches!(&u.e, Shape::Type(t) if Type::top().subtype(t));
    !same(l, u) && !empty && !top
}

/// Whether a parameter in `e` stands under a complement, to the right of `\\` or in the
/// guarantee of a morphism type, where a larger argument shrinks `e`; `under` says whether `e`
/// itself does.
///
/// The guarantee is such a place: `l .. u -> v` holds the morphisms defined on at least `l`,
/// so a larger `l` holds fewer, and `(A) -> !_` holds the empty morphism at `A = empty` and
/// nothing at `A = int`. Before this arm the guarantee was walked as the permission and the
/// value type are, so `type T(P) = (T(P)) -> ((P) -> !_)` was admitted though `T(empty)` is
/// inhabited and `T(int)` is not (FIX-shrinks-guarantee-param, cross-review
/// XR-group-admit-precision-plan round 1, META1 D0). A larger permission or value type holds
/// more morphisms, so those stay at `under`. Tests:
/// `l01_23_subtyping::admission::a_parameter_in_a_guarantee_of_the_value_type_is_refused` and
/// `a_closed_value_type_with_a_parameter_in_a_guarantee_is_refused`.
fn shrinks(e: &Node, under: bool) -> bool {
    let mut todo = vec![(e, under)];
    while let Some((e, under)) = todo.pop() {
        match &e.e {
            Shape::Param(_) if under => return true,
            Shape::Not(a) => todo.push((a, true)),
            Shape::Diff(a, b) => todo.extend([(&**a, under), (&**b, true)]),
            Shape::Morphism(l, u, v) => todo.extend([(&**l, true), (&**u, under), (&**v, under)]),
            s => todo.extend(s.kids().map(|c| (&**c, under))),
        }
    }
    false
}

/// The lowest vertex of `edges` on a cycle, if one is.
fn first_on_cycle(edges: &[Vec<usize>]) -> Option<usize> {
    on_cycle(edges).iter().position(|&c| c)
}

/// Whether each of `defs` is plain: on no cycle and naming only plain definitions; the plain
/// definitions, each after those it names; and whether each is on a cycle. A depth-first search
/// with an explicit stack settles each definition after those it names, reading each edge once.
fn plain(defs: &[Def]) -> (Vec<bool>, Vec<usize>, Vec<bool>) {
    let edges: Vec<Vec<usize>> = defs
        .iter()
        .map(|d| {
            let mut out = BTreeSet::new();
            d.body.walk(&mut |e| {
                if let Expr::Ref(i, _) = e {
                    out.insert(*i);
                }
            });
            out.into_iter().collect()
        })
        .collect();
    let cyclic = on_cycle(&edges);
    let (mut plain, mut order) = (vec![None; defs.len()], Vec::new());
    for s in 0..defs.len() {
        let mut calls = vec![(s, 0)];
        while let Some((v, k)) = calls.last_mut() {
            let v = *v;
            if plain[v].is_some() {
                calls.pop();
                continue;
            }
            // A definition on no cycle is not on the stack of calls when its names are read.
            match edges[v].get(*k) {
                Some(&w) if !cyclic[v] => {
                    *k += 1;
                    if plain[w].is_none() {
                        calls.push((w, 0));
                    }
                }
                _ => {
                    let p = !cyclic[v] && edges[v].iter().all(|&w| plain[w] == Some(true));
                    plain[v] = Some(p);
                    if p {
                        order.push(v);
                    }
                    calls.pop();
                }
            }
        }
    }
    (
        plain.into_iter().map(|p| p == Some(true)).collect(),
        order,
        cyclic,
    )
}

/// The definitions `e` names outside every constructor.
fn unguarded(e: &Expr, out: &mut BTreeSet<usize>) {
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
        match e {
            Expr::Ref(i, _) => {
                out.insert(*i);
            }
            Expr::Tuple(_) | Expr::Atom(..) | Expr::Morphism(..) => {}
            _ => todo.extend(e.kids()),
        }
    }
}

/// An instance leaves [`INSTANCES`]. Its arguments and members, and the entry's arguments, are
/// queued (module `deep`) after the lock is released: an argument may hold another instance
/// nested as deep in its own arguments, as in `Tree(Tree(… int …))`, and dropping it here would
/// recurse once per level of nesting.
impl Drop for Env {
    fn drop(&mut self) {
        if !self.members.is_empty() {
            free(Freed::Members(std::mem::take(&mut self.members)));
        }
        let args = std::mem::take(&mut self.args);
        let Some(g) = &self.group else {
            return free_types(args);
        };
        let key = (g.0.number, args);
        let removed = INSTANCES.lock().ok().and_then(|mut t| {
            let thread = t.get_mut(&self.thread)?;
            let mine = thread
                .get(&key)
                .is_some_and(|w| std::ptr::eq(w.as_ptr(), self));
            let removed = mine.then(|| thread.remove_entry(&key)).flatten();
            // The thread's table, empty, holds no type, so it is dropped under the lock.
            if thread.is_empty() {
                t.remove(&self.thread);
            }
            removed
        });
        free_types(key.1);
        if let Some(((_, entry), _)) = removed {
            free_types(entry);
        }
    }
}

/// Queues an instance's types to be dropped (module `deep`); none, when there are none.
fn free_types(types: Vec<Type>) {
    if !types.is_empty() {
        free(Freed::Types(types));
    }
}

/// A group leaves [`GROUPS`]: its entry, unless an equal group made since holds it.
impl Drop for Checked {
    fn drop(&mut self) {
        // A panic under the lock leaves the map whole (see `Group::new`), so a poisoned lock is
        // taken as it is.
        let mut groups = GROUPS.lock().unwrap_or_else(PoisonError::into_inner);
        let mut removed = None;
        if let Some(bucket) = groups.get_mut(&self.digest) {
            let mine = (bucket.get(&self.defs)).is_some_and(|w| std::ptr::eq(w.as_ptr(), self));
            if mine {
                removed = bucket.remove_entry(&self.defs);
            }
            if bucket.is_empty() {
                groups.remove(&self.digest);
            }
        }
        // The entry's key shares this group's definitions, so dropping it drops no type; it is
        // still dropped after the lock is released.
        drop(groups);
        drop(removed);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One definition `name = (k, …)`, plain, or recursive as `name = () | (k, name)`.
    fn defs(name: &str, k: i64, recursive: bool) -> Vec<Def> {
        let k = Expr::Type(Type::lit(&crate::value::Value::Int(k)).expect("an int literal"));
        let body = if recursive {
            Expr::Union(vec![
                Expr::Tuple(vec![]),
                Expr::Tuple(vec![k, Expr::Ref(0, vec![])]),
            ])
        } else {
            Expr::Tuple(vec![k])
        };
        vec![Def {
            name: name.to_string(),
            params: vec![],
            body,
        }]
    }

    /// Whether [`GROUPS`] holds the live group `number` of `digest`. Other live groups may share
    /// the digest, as the tests run in parallel and a digest of the short-addresses build has 8
    /// bits (plan row TEST-kernel-units-short-addresses), so the group is told by its number.
    fn grouped(digest: u64, number: u64) -> bool {
        // A test poisons the lock on purpose (`a_poisoned_group_table_is_used_as_it_is`).
        GROUPS
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .get(&digest)
            .is_some_and(|b| {
                b.values()
                    .filter_map(Weak::upgrade)
                    .any(|h| h.number == number)
            })
    }

    /// The instance a recursive member belongs to, held weakly.
    fn env_of(t: &Type) -> Weak<Env> {
        match &*t.0 {
            crate::types::Node::Rec(r) => Arc::downgrade(&r.key.env),
            _ => panic!("a recursive member"),
        }
    }

    #[test]
    fn a_recursive_instance_no_one_holds_is_freed_at_the_end_of_its_unit() {
        // Item REC-cycle: the member's unfolding holds the member, and the instance holds its
        // members, so the instance outlives its holders until the unit ends.
        let g = Group::new(defs("RecCycleFreed", 9_003, true)).expect("a recursive group");
        let (number, digest) = (g.0.number, g.0.digest);
        let t = g.instance(vec![]);
        assert!(!t[0].is_empty());
        let env = env_of(&t[0]);
        assert!(grouped(digest, number));
        drop((g, t));
        assert!(
            env.upgrade().is_some(),
            "held by its cycle until the unit ends"
        );
        Type::forget_emptiness();
        assert!(env.upgrade().is_none(), "freed at the end of the unit");
        assert!(!instanced(number));
        assert!(!grouped(digest, number));
    }

    #[test]
    fn an_instance_whose_parts_were_unfolded_is_freed_at_the_end_of_its_unit() {
        // Item PERF-print-by-name-after-plain: with `a0`, `a1` the atoms `#RecPartCycle0` and
        // `#RecPartCycle1`, `RecPartCycle0 = (a0, a0 | RecPartCycle1)` and
        // `RecPartCycle1 = (a1, a1 | RecPartCycle0)` keep each `ai | …` as a part, whose unfolding
        // holds the row of the next part: the parts' unfoldings make a cycle of their own, which
        // does not pass through the members. The end of the unit forgot only the members'
        // unfoldings, so a type printed plain, which unfolds its parts, kept its instance and group
        // for the rest of the process.
        let k = 2;
        let defs = (0..k)
            .map(|i| {
                let a = || Expr::Type(Type::atom(&format!("RecPartCycle{i}")));
                Def {
                    name: format!("RecPartCycle{i}"),
                    params: vec![],
                    body: Expr::Tuple(vec![
                        a(),
                        Expr::Union(vec![a(), Expr::Ref((i + 1) % k, vec![])]),
                    ]),
                }
            })
            .collect();
        let g = Group::new(defs).expect("a recursive group");
        let (number, digest) = (g.0.number, g.0.digest);
        let t = g.instance(vec![]);
        assert!(!t[0].surface().root.is_empty());
        let env = env_of(&t[0]);
        assert!(grouped(digest, number));
        drop((g, t));
        Type::forget_emptiness();
        assert!(env.upgrade().is_none(), "freed at the end of the unit");
        assert!(!instanced(number));
        assert!(!grouped(digest, number));
    }

    #[test]
    fn a_member_held_past_its_unit_still_denotes_its_type() {
        // A member kept past the end of its unit unfolds again when read, to the same type.
        let g = Group::new(defs("RecCycleKept", 9_005, true)).expect("a recursive group");
        let t = g.instance(vec![]);
        let before = t[0].to_string();
        assert!(!t[0].is_empty());
        let env = env_of(&t[0]);
        Type::forget_emptiness();
        assert!(env.upgrade().is_some(), "held by `t`");
        assert!(!t[0].is_empty());
        assert_eq!(t[0].to_string(), before);
        let u = g.instance(vec![]);
        assert_eq!(t[0], u[0]);
        assert!(t[0].group().is_some());
    }

    #[test]
    fn a_group_number_is_not_taken_by_an_instance_made_after_one_is_freed() {
        // `Key::group` was the instance's address, which a later instance may be given once the
        // first is freed: then members of two instances would be taken for one group's.
        let make = || {
            let g = Group::new(defs("RecCycleKey", 9_004, true)).expect("a recursive group");
            g.instance(vec![])
        };
        let t = make();
        let first = t[0].group().expect("a member's group");
        let env = env_of(&t[0]);
        drop(t);
        Type::forget_emptiness();
        assert!(env.upgrade().is_none());
        let u = make();
        let second = u[0].group().expect("a member's group");
        assert_ne!(first, second);
        assert_eq!(
            u[0].group(),
            make()[0].group(),
            "one instance within a unit"
        );
    }

    /// Whether [`INSTANCES`] has a live instance of group `number` at no arguments.
    fn instanced(number: u64) -> bool {
        let t = INSTANCES.lock().expect("no panic under the lock");
        t.get(&thread())
            .and_then(|mine| mine.get(&(number, vec![])))
            .is_some_and(|w| w.strong_count() > 0)
    }

    #[test]
    fn a_group_is_found_again_while_it_lives_and_leaves_the_table_after() {
        // Step TABLE-life: equal definitions get one group while it lives, and a dropped group
        // leaves its entry. A plain group's instance holds nothing of the group, so it leaves
        // the instances when the call returns, and its types are built alike the next time.
        let g = Group::new(defs("TableLifePlain", 9_001, false)).expect("a plain group");
        let again = Group::new(defs("TableLifePlain", 9_001, false)).expect("a plain group");
        assert!(Arc::ptr_eq(&g.0, &again.0));
        let (number, digest) = (g.0.number, g.0.digest);
        let t = g.instance(vec![]);
        assert!(!instanced(number));
        assert_eq!(g.instance(vec![]), t);
        assert!(grouped(digest, number));
        drop((g, again));
        assert!(!grouped(digest, number));
        let made_again = Group::new(defs("TableLifePlain", 9_001, false)).expect("a plain group");
        assert_eq!(made_again.instance(vec![]), t);
    }

    #[test]
    fn a_recursive_instance_is_found_again_while_it_lives() {
        // A recursive member holds its instance, which holds the group: found again by pointer
        // while held, within a unit. The instance and its members form a cycle until the unit
        // ends (item REC-cycle; see the next test).
        let g = Group::new(defs("TableLifeRec", 9_002, true)).expect("a recursive group");
        let t = g.instance(vec![]);
        assert!(instanced(g.0.number));
        let u = g.instance(vec![]);
        assert!(Arc::ptr_eq(&t[0].0, &u[0].0));
        assert!(!t[0].is_empty());
    }

    /// Item TEST-kernel-unreached-paths-4 (`rec/unfold/show.rs`, the declarations of a `Show`
    /// in the surface syntax): an expression whose types share a part names the part and
    /// declares it, under a rejection's sentence when the rejection quotes it, and on a line
    /// before the expression when it is written outside a message.
    #[test]
    fn a_rejection_quoting_types_that_share_a_part_declares_the_part_first() {
        let one = Type::lit(&crate::value::Value::Int(1)).expect("an int literal");
        let d = &Type::int() - &one;
        let pair = Type::tuple(vec![d.clone(), d]);
        // `type L(a) = () | (a, L((int \ 1, int \ 1)))`: the recursive occurrence changes the
        // parameter, so `L` is not regular.
        let defs = vec![Def {
            name: "L".to_string(),
            params: vec!["a".to_string()],
            body: Expr::Union(vec![
                Expr::Tuple(vec![]),
                Expr::Tuple(vec![
                    Expr::Param(0),
                    Expr::Ref(0, vec![Expr::Type(pair.clone())]),
                ]),
            ]),
        }];
        let r = Group::new(defs.clone())
            .expect_err("a recursive occurrence that changes the parameter");
        assert!(
            r.message
                .contains("its recursive occurrence `L((Part1, Part1))` changes")
                && r.message.contains("\n    type Part1 = int \\ 1;"),
            "{}",
            r.message
        );
        let text = || {
            let g = Group::new(vec![Def {
                name: "M".to_string(),
                params: vec![],
                body: Expr::Union(vec![
                    Expr::Tuple(vec![]),
                    Expr::Tuple(vec![Expr::Type(pair.clone()), Expr::Ref(0, vec![])]),
                ]),
            }])
            .expect("a regular, contractive group");
            g.text(0, &g.0.bodies[0])
        };
        // Outside a message the text declares the part itself, on a line before the expression.
        assert_eq!(text(), "type Part1 = int \\ 1;\n() | ((Part1, Part1), M)");
        // Inside a message that collects definitions, the rejection leaves its parts to the
        // message's table: no declaration follows its sentence.
        let _on = defs::collect();
        let r = Group::new(defs.clone()).expect_err("rejected inside a message too");
        assert!(
            r.message.contains("changes the parameters") && !r.message.contains("type Part1"),
            "{}",
            r.message
        );
    }

    /// Item TEST-kernel-unreached-paths-4: a definition with no parameters whose recursive
    /// occurrence passes one is not regular, and the repair names the member alone.
    #[test]
    fn a_recursive_occurrence_given_arguments_where_there_are_no_parameters_is_rejected() {
        // `type N = () | (int, N(int))`.
        let defs = vec![Def {
            name: "N".to_string(),
            params: vec![],
            body: Expr::Union(vec![
                Expr::Tuple(vec![]),
                Expr::Tuple(vec![
                    Expr::Type(Type::int()),
                    Expr::Ref(0, vec![Expr::Type(Type::int())]),
                ]),
            ]),
        }];
        let r = Group::new(defs).expect_err("a recursive occurrence with an argument");
        assert!(
            r.message.contains("is not regular")
                && r.message.contains("as `N`")
                && !r.message.contains("as `N(")
                && r.message.contains("`N(int)`"),
            "{}",
            r.message
        );
    }

    /// Item TEST-kernel-unreached-paths-4 (kernel14, `Drop for Env`): an instance whose table
    /// entry points to another instance leaves the entry. This is the state where another
    /// thread dropped the last handle of the first instance, and this thread, finding the
    /// handle dead, made a second instance and kept it in the entry before the first one's
    /// `Drop for Env` took the lock. Here the entry is handed over by the test, under the lock.
    /// Control: the check `mine` replaced by `true` drops the second instance's entry, and the
    /// last assertion fails.
    #[test]
    fn an_instance_dropped_after_its_entry_was_handed_on_leaves_the_entry() {
        let g = Group::new(defs("HandedOn", 9_005, true)).expect("a recursive group");
        let first = g.instance(vec![]);
        let first_env = env_of(&first[0]);
        let key = (g.0.number, vec![]);
        // The entry given up, as when it held a dead handle and was replaced.
        let given_up = (INSTANCES.lock().expect("no panic under the lock"))
            .get_mut(&thread())
            .and_then(|mine| mine.remove(&key));
        assert!(given_up.is_some_and(|w| w.ptr_eq(&first_env)));
        let second = g.instance(vec![]);
        assert!(!Arc::ptr_eq(&first[0].0, &second[0].0));
        drop(first);
        // The first instance is freed at the end of its unit, when its cycle is broken.
        Type::forget_emptiness();
        assert!(
            first_env.upgrade().is_none(),
            "the first instance is dropped"
        );
        let second_env = env_of(&second[0]);
        let entry = (INSTANCES.lock().expect("no panic under the lock"))
            .get(&thread())
            .and_then(|mine| mine.get(&key))
            .cloned();
        assert!(
            entry.is_some_and(|w| w.ptr_eq(&second_env)),
            "the second instance's entry stays"
        );
    }

    /// Item TEST-kernel-unreached-paths-4 (kernel14): after a thread panics holding the group
    /// table, groups are still made, found again and leave the table. Before, `Group::new`
    /// panicked on the poisoned lock, so one panic there made every later group fail, and
    /// `Drop for Checked` left its bucket's dead handles. Control: either lock taken as before
    /// (`expect`, or `let Ok(..) else { return }`) fails this test.
    #[test]
    fn a_poisoned_group_table_is_used_as_it_is() {
        let poisoner = std::thread::spawn(|| {
            let _held = GROUPS.lock().unwrap_or_else(PoisonError::into_inner);
            panic!("a panic holding the group table (expected by the test)");
        });
        assert!(poisoner.join().is_err());
        assert!(GROUPS.is_poisoned());
        let g = Group::new(defs("Poisoned", 9_006, false)).expect("a plain group");
        let again = Group::new(defs("Poisoned", 9_006, false)).expect("a plain group");
        assert!(Arc::ptr_eq(&g.0, &again.0));
        let (number, digest) = (g.0.number, g.0.digest);
        assert!(grouped(digest, number));
        let handle = Arc::downgrade(&g.0);
        drop((g, again));
        let left = (GROUPS.lock().unwrap_or_else(PoisonError::into_inner))
            .get(&digest)
            .is_some_and(|b| b.values().any(|w| w.ptr_eq(&handle)));
        assert!(!left, "the dropped group's handle leaves its bucket");
    }

    /// The node of the body of the one-definition group `R(A) = body`, built as `Group::new`
    /// builds it but without its checks, so a body the check refuses is read too.
    fn body_node(body: Expr) -> Arc<Node> {
        let defs = vec![Def {
            name: "R".into(),
            params: vec!["A".into()],
            body,
        }];
        let (plain, _, _) = plain(&defs);
        let mut numbering = Numbering::default();
        Node::of(&defs[0].body, &plain, &mut numbering)
    }

    /// `holds` on the guarantee and value type of the morphism type `body`, with `closed`
    /// answering `answer`; also every part it asked `closed` about.
    fn holds_asking(body: Expr, answer: bool) -> (bool, Vec<Arc<Node>>) {
        let node = body_node(body);
        let Shape::Morphism(l, _, v) = &node.e else {
            panic!("a morphism type")
        };
        let mut asked = Vec::new();
        let got = holds(l, v, |x| {
            asked.push(x.clone());
            answer
        });
        (got, asked)
    }

    /// `l -> v`, exact.
    fn m(l: Expr, v: Expr) -> Expr {
        Expr::exact(l, v)
    }

    /// `rec::holds` reads a part of the value type that names no definition only through its
    /// `closed` callback, which the admission check makes `value_flaw` and so `shrinks`; the
    /// D0 fix (FIX-shrinks-guarantee-param) rests on this for Codex's closed-value case
    /// (cross-review XR-group-admit-precision-plan round 1, R1_CODEX Q2). Asked by the
    /// coordinator after that fix landed with the claim argued from the code only (row
    /// TEST-holds-direct).
    ///
    /// 1. Each value type below holds a part `(A) -> !_`, a parameter in a guarantee, at a
    ///    place each walk of `holds` reaches: the whole value type, a tuple's part, an atom's
    ///    payload, a union's arm, and the value type of a morphism read by step 4 of its proof.
    ///    `holds` answers what `closed` answers, and some part it asked about is one `shrinks`
    ///    refuses, so with `closed` = `value_flaw` it is refused.
    /// 2. The routes that accept without asking `closed`: a class the guarantee forces, the
    ///    guarantee written among the value type's arms (`covers`), a morphism with an empty
    ///    guarantee (step 3), a morphism with a parameter as guarantee whose value type is
    ///    forced, and step 4 with a forced value type. Each gives a value of `l -> v` at every
    ///    argument, whatever `(A) -> !_` is: the group is accepted, and the member is inhabited
    ///    at `A = empty` and at `A = int`.
    ///
    /// Controls (2026-11-28): `closed(x)` replaced by `true` for a part that is not recursive
    /// fails at "alone"; `!c.recursive && closed(c)` replaced by `!c.recursive` in step 4 fails
    /// at "step 4".
    #[test]
    fn holds_reads_a_part_naming_no_definition_only_through_closed() {
        let a = || Expr::Param(0);
        let me = || Expr::Ref(0, vec![a()]);
        let int = || Expr::Type(Type::int());
        let never = || Expr::Not(Box::new(Expr::Type(Type::top())));
        let shrunk = || m(a(), never());
        let pair = |x: Expr, y: Expr| Expr::Tuple(vec![x, y]);
        let asked_through_closed = [
            ("alone", shrunk()),
            ("tuple", pair(me(), shrunk())),
            ("atom", Expr::Atom("c".into(), vec![me(), shrunk()])),
            ("union", Expr::Union(vec![shrunk(), pair(me(), shrunk())])),
            ("step 4", m(me(), shrunk())),
            ("step 4, tuple guarantee", m(pair(me(), int()), shrunk())),
        ];
        for (what, v) in asked_through_closed {
            let (no, asked) = holds_asking(m(me(), v.clone()), false);
            assert!(!no, "{what}: holds without closed");
            assert!(
                asked.iter().any(|x| shrinks(x, false)),
                "{what}: no part asked that shrinks refuses"
            );
            let (yes, _) = holds_asking(m(me(), v), true);
            assert!(yes, "{what}: holds when closed says so");
        }
        // `(empty .. _ -> (R(A), (A) -> !_))`: it names the group, so `holds` walks it, and its
        // guarantee is empty, so step 3 reads it as inhabited without walking further.
        let empty_guarantee = Expr::Morphism(
            Box::new(Expr::Type(Type::empty())),
            Box::new(Expr::Type(Type::top())),
            Box::new(pair(me(), shrunk())),
        );
        let union = || Expr::Union(vec![me(), shrunk()]);
        let accepted_without_closed = [
            ("forced", m(pair(me(), shrunk()), shrunk())),
            ("covers", m(union(), union())),
            ("step 3", m(me(), pair(me(), empty_guarantee))),
            ("morphism walked", m(me(), m(a(), me()))),
            ("step 4, forced value type", m(me(), m(me(), me()))),
        ];
        for (what, body) in accepted_without_closed {
            let (got, asked) = holds_asking(body.clone(), false);
            assert!(got, "{what}: refused");
            assert!(
                asked.iter().all(|x| !shrinks(x, false)),
                "{what}: asked closed about a part that shrinks"
            );
            let g = Group::new(vec![Def {
                name: "R".into(),
                params: vec!["A".into()],
                body,
            }])
            .unwrap_or_else(|e| panic!("{what}: {}", e.message));
            for arg in [Type::empty(), Type::int()] {
                let t = g.instance(vec![arg.clone()]).remove(0);
                Type::forget_emptiness();
                assert_eq!(t.verdict(), Verdict::Inhabited, "{what} at {arg}");
            }
        }
    }
}
