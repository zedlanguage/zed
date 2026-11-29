//! The elaborator's state and the operations of elaboration that do not walk the unit: names,
//! errors, temporaries, types and `else` patterns. The walk over statements and expressions
//! ([`walk`](super::walk)) uses them.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use zed_kernel::types::Type as KType;
use zed_kernel::{Pattern as KPattern, Prim, Shared, Term, Value};

use zedc_base::rejection::Row;
use zedc_check::check::{CalledKind, Info, Misfit, Witness};
use zedc_resolve::resolve::tables::Tables;
use zedc_resolve::resolve::{Kind, Ref, prelude_layer};
use zedc_stage::defs::Test;
use zedc_syntax::ast::{Error, Expr, ExprKind, Note, Pattern, Stmt, Type};
use zedc_syntax::lex::Span;
use zedc_types::kernel_type::kernel_type;
use zedc_types::ty::Carrier;

use super::instances::Instancing;
use super::mark::{self, Mark};

/// A binding of a scope: source name, kernel name, value.
pub(super) type Bind = (String, Arc<str>, Term);

pub(super) struct Elab<'a> {
    pub(super) t: Tables<'a>,
    /// Each binder's kernel name.
    pub(super) names: Vec<Arc<str>>,
    /// The checker's findings, which elaboration only reads.
    pub(super) info: &'a Info,
    /// The temporary each argument of a call that passes atoms is bound to, while the call is
    /// elaborated.
    pub(super) passing: HashMap<Span, Arc<str>>,
    /// The calls being guarded.
    pub(super) guarding: HashSet<Span>,
    /// The calls being read at a carrier ([`zedc_check::check::Fit::Read`]), each while it is
    /// elaborated.
    pub(super) reading: HashSet<Span>,
    /// The values being rebuilt for a type that holds a partial function type
    /// ([`zedc_check::check::Fit::Coerce`]), each while it is elaborated.
    pub(super) coercing: HashSet<Span>,
    /// The term of each component read a generic literal takes its carrier from
    /// ([`zedc_check::check::Witness`]), by the read's span: built once and shared.
    pub(super) reads: HashMap<Span, Shared>,
    /// Each operation on generic literals alone built once per carrier, by its span, with the
    /// witness its `match` is on (`walk::per_carrier`, L1.26a), whether each arm `is c` gives a
    /// value of carrier `c` (`+`, `-`, `*`, not `/` or `==`), and the carrier of the value of
    /// its last arm where it is known, so the operation it is an operand of finds them in O(1).
    pub(super) split: HashMap<Span, (&'a Witness, bool, Option<Carrier>)>,
    fresh: usize,
    pub(super) tests: Vec<Test>,
    pub(super) errors: Vec<Error>,
    /// The term a call leaving a parameter out binds it to, by the function's binder and the
    /// parameter's index.
    pub(super) defaults: HashMap<(usize, usize), Term>,
    /// The marks of a marked elaboration ([`elaborate_marked`](super::elaborate_marked)), `None`
    /// for an ordinary one.
    pub(super) marks: Option<Vec<Mark>>,
    /// In a marked elaboration, each numeric literal written as a call's argument, by the
    /// literal's span under any `-`: the parameter it fills, which its mark takes
    /// ([`Self::constant`], [`mark::Slot`]).
    pub(super) slots: HashMap<Span, mark::Slot>,
    /// In a marked elaboration, how many arguments being elaborated are more than a literal
    /// and fill a narrow parameter ([`mark::Slot::narrow`]): a literal met while this is not
    /// zero keeps no neighbor ([`mark::Slot::inside`]). One count, raised when such an argument
    /// is begun and lowered when it ends (`Frame::Fill`), O(1) per argument and per literal,
    /// where marking each literal of the argument when it is begun costs a walk of the
    /// argument per enclosing call, O(size · depth).
    pub(super) narrow_args: usize,
    /// The spans of the checker's errors, by start, each with the greatest end among it and
    /// those before it ([`Self::in_checker_error`]); empty when the checker accepted the unit.
    pub(super) checker_spans: Vec<(usize, usize)>,
    /// The shared parts given their source sites so far ([`zed_kernel::sites::mark`]).
    pub(super) sited: HashSet<u64>,
    /// The output ports of the unit's `main`, `m.stdout` and `m.stderr` where it pushes to
    /// them, in the order of its header; empty when the unit has no `main`. Then the ports
    /// `row.out<j>` a test row gives a function with more output port parameters than these
    /// ([`Elab::new`]).
    pub(super) outputs: Vec<Arc<str>>,
    /// The first top-level statement, in the order elaboration takes them, that gave no term.
    pub(super) dropped: Option<&'a Stmt>,
    /// The bodies of generic functions made for the fold identities their calls decide
    /// (REDUCE-generic-identity).
    pub(super) inst: Instancing<'a>,
}

impl<'a> Elab<'a> {
    pub(super) fn new(t: Tables<'a>, info: &'a Info) -> Self {
        let res = t.res;
        let mut count: HashMap<&str, usize> = HashMap::new();
        for b in &res.binders {
            *count.entry(&b.name).or_default() += 1;
        }
        let mut seen: HashMap<&str, usize> = HashMap::new();
        let mut outputs: Vec<Arc<str>> = t
            .funcs
            .values()
            .find_map(|f| f.ports())
            .map(|ports| ports.iter().map(|p| p.name.as_str().into()).collect())
            .unwrap_or_default();
        // A row of a function's table gives its j-th output port parameter the port
        // `outputs[j]`, and reads what the row pushed there (`Frame::TestWant`), so each such
        // parameter of a row needs a port of its own: where a tested function has more of them
        // than `main` has output ports, the ports `row.out<j>` are added, which no run of `main`
        // gives a parameter. None is added when every tested function has at most as many as
        // `main` (the usual case), and the pushes are as before. Cost: one pass over each
        // tested function's parameters.
        let most = (t.funcs.values())
            .filter(|f| f.main.is_none() && !f.tests.is_empty())
            .map(|f| {
                (f.params.iter())
                    .filter(|p| {
                        (t.ids.get(&(p.span, p.name.as_str())))
                            .is_some_and(|b| info.port_params.contains(b))
                    })
                    .count()
            })
            .max()
            .unwrap_or(0);
        let given = outputs.len();
        outputs.extend((given..most).map(|j| Arc::from(format!("row.out{j}"))));
        let names = res
            .binders
            .iter()
            .map(|b| {
                let k = seen.entry(&b.name).or_default();
                *k += 1;
                // A term names a prelude word of L1 by its bare name, so a binder of that name is
                // renamed; a word of a later layer never reaches a term, since its use stops the
                // unit at resolution, so a binder `rate` or `order` keeps its name.
                if count[b.name.as_str()] == 1 && prelude_layer(&b.name) != Some(1) {
                    b.name.as_str().into()
                } else {
                    format!("{}@{k}", b.name).into()
                }
            })
            .collect();
        Elab {
            t,
            names,
            info,
            passing: HashMap::new(),
            guarding: HashSet::new(),
            reading: HashSet::new(),
            coercing: HashSet::new(),
            reads: HashMap::new(),
            split: HashMap::new(),
            fresh: 0,
            tests: Vec::new(),
            errors: Vec::new(),
            defaults: HashMap::new(),
            marks: None,
            slots: HashMap::new(),
            narrow_args: 0,
            checker_spans: Vec::new(),
            sited: HashSet::new(),
            outputs,
            dropped: None,
            inst: Instancing::new(res.binders.len() + 1, &info.fold_reads),
        }
    }

    /// Keeps, for [`Self::in_checker_error`], the span of each of the checker's errors
    /// `errors`, and the site of each literal that an error of rows `UnfixedDecimal`,
    /// `LiteralCarrier` and `NoCommonCarrier` reports at another literal
    /// ([`Info::reported_literals`]): such an error
    /// stands for every literal of the class or the part of a value it rejects, at the site of
    /// one of them, as `y = 1e400 + 1e400` is reported at its first `1e400`.
    // Complexity tradeoff: a test of each literal against each error costs O(k*e) for k
    // literals asked about and e errors and literal sites; used: the spans sorted by start with
    // the greatest end so far, O(e log e) once, and a binary search per literal, O(log e).
    // Until MSG-range-error-class-spans an error of those rows kept the span of its whole
    // top-level statement, found by binary search over the statements, which hid the range
    // error of a literal of another class in that statement; the checker now lists the
    // literals, at the cost of one span per literal of a rejected class.
    pub(super) fn keep_checker_spans(&mut self, errors: &[Error]) {
        let lits = &self.info.reported_literals;
        let mut spans = Vec::with_capacity(errors.len() + lits.len());
        spans.extend(errors.iter().map(|e| (e.span.start, e.span.end)));
        spans.extend(lits.iter().map(|s| (s.start, s.end)));
        spans.sort_unstable();
        let mut end = 0;
        for s in &mut spans {
            end = end.max(s.1);
            s.1 = end;
        }
        self.checker_spans = spans;
    }

    /// Whether `span` lies in one of the spans [`Self::keep_checker_spans`] kept: in an error
    /// that reports the literal written there or rejects an expression around it, or at a
    /// literal whose class the checker reported at another of its literals. There the
    /// literal's carrier may not be decided, or the checker has reported it.
    pub(super) fn in_checker_error(&self, span: Span) -> bool {
        let before = self
            .checker_spans
            .partition_point(|&(s, _)| s <= span.start);
        before > 0 && self.checker_spans[before - 1].1 >= span.end
    }

    /// The literal `v` of the constant `e`; marked when the elaboration is marked and `e` is
    /// a numeric literal, `int`, decimal or `rat` (MUTATION.md H4), whatever carrier it
    /// adopted.
    pub(super) fn constant(&mut self, e: &Expr, v: Value) -> Term {
        let numeric = matches!(
            e.kind,
            ExprKind::Int { .. } | ExprKind::Float { .. } | ExprKind::Rat(_)
        );
        match &mut self.marks {
            Some(marks) if numeric => {
                let m = Term::Lit(Value::Int(marks.len() as i64));
                let slot = match self.narrow_args {
                    0 => self.slots.get(&e.span).cloned(),
                    _ => Some(mark::Slot::inside()),
                };
                marks.push(Mark {
                    slot,
                    ..Mark::on(e.span, mark::Kind::Const)
                });
                Term::Prim(Prim::Neg, vec![Term::Lit(v), m])
            }
            _ => Term::Lit(v),
        }
    }

    /// `t` wrapped with the new mark `mark` in a marked elaboration ([`mark::wrap`]); `t`
    /// itself in an ordinary one.
    pub(super) fn wrap_mark(&mut self, t: Term, mark: Mark) -> Term {
        match &mut self.marks {
            Some(marks) => {
                marks.push(mark);
                mark::wrap(t, marks.len() - 1)
            }
            None => t,
        }
    }

    pub(super) fn error<T>(&mut self, span: Span, message: impl Into<String>) -> Option<T> {
        self.error_in(None, span, message)
    }

    /// The error of a call's argument that does not fill a parameter of `who`, as the checker
    /// reports it too, with the checker's menu ([`Misfit::menu`]) as its `repair:` notes, so
    /// that a misfit elaboration alone reports, as a call through a parameter in the body of
    /// the function whose argument fills it, carries its repairs (row MSG-value-call-code).
    /// Where the checker reports the same misfit, the merge in `finish` keeps the checker's
    /// copy, since the two agree on span, message, menu and row.
    pub(super) fn misfit<T>(
        &mut self,
        span: Span,
        misfit: Misfit,
        who: &str,
        called: CalledKind,
    ) -> Option<T> {
        let notes = (misfit.first_site().into_iter())
            .chain(misfit.menu(who, called).into_iter().map(|text| Note {
                span,
                text: text.into(),
            }))
            .collect();
        self.errors.push(Error {
            menu: String::new(),
            row: misfit.row(),
            span,
            message: misfit.message(who),
            notes,
        });
        None
    }

    pub(super) fn error_in<T>(
        &mut self,
        row: Option<Row>,
        span: Span,
        message: impl Into<String>,
    ) -> Option<T> {
        self.errors.push(Error {
            menu: String::new(),
            row,
            span,
            message: message.into(),
            notes: Vec::new(),
        });
        None
    }

    /// A fresh binder, `$k`: no written name starts with `$`, and the ZIR text form writes and
    /// reads it as it is (zir/text.rs).
    pub(super) fn temp(&mut self) -> Arc<str> {
        self.fresh += 1;
        format!("${}", self.fresh).into()
    }

    pub(super) fn id(&self, span: Span, name: &str) -> usize {
        self.t.id(span, name)
    }

    pub(super) fn name(&mut self, n: &str, span: Span) -> Option<Term> {
        match self.t.res.uses.get(&span) {
            Some(Ref::Bound(ids)) if ids.len() > 1 => self.error(
                span,
                format!(
                    "`{n}` names {} definitions, and this version of zedc does not yet choose among \
                     definitions that share a name. Give each of them a name of its own.",
                    ids.len()
                ),
            ),
            // The checker lets a port be named only where it is passed whole to a parameter
            // that is an output port ([`zedc_check::check`]); the parameter holds its name, and a
            // push to the parameter goes to the port of that name ([`Elab::push`]).
            Some(Ref::Bound(ids)) if self.t.res.binders[ids[0]].kind == Kind::Port => {
                Some(Term::Lit(Value::str(&self.t.res.binders[ids[0]].name)))
            }
            Some(Ref::Bound(ids)) => {
                // A name bound to a function stands for it (`Instancing::alias`); one called,
                // or passed to a call that decides its folds, was taken by `Elab::named`. A
                // block's function named as a value otherwise runs its written body
                // (REDUCE-generic-identity-rest, `instances::Local`).
                let id = self.target(ids[0]);
                self.inst.written_named(id);
                Some(Term::Var(self.names[id].clone()))
            }
            Some(Ref::Prelude(w)) => Some(Term::Var(w.as_str().into())),
            // `main::files` outside `main`: a read of the port `main` opens under that name.
            Some(Ref::Main(p)) => Some(Term::Read(p.as_str().into())),
            Some(Ref::Unit { .. }) => {
                unreachable!("resolve sends a use of another unit's definition to step L2.4")
            }
            None => unreachable!("a resolved unit records every name"),
        }
    }

    /// The push of the value `v` to the target `port` of the push statement at `span`. A target
    /// that is a parameter, an output port passed to the function (DESIGN.md L1.19), holds the
    /// name of a port of `main` ([`Elab::name`]), and the push goes to the port of that name:
    /// `if out == "m.stdout" { m.stdout <- v } else { m.stderr <- v }`.
    // Complexity tradeoff: a push names its port statically in every later pass (the kernel's
    // world, ZIR, staging, preimages), so the port a parameter holds is chosen here among the
    // P ports `main` declares, P <= 2, by a chain of P - 1 tests: O(P) per push. Specializing
    // each function per port it is given would leave every later pass as it is too, but copies
    // a function once per tuple of ports, P^k copies for k output-port parameters, and gives each
    // copy's binders a second kernel name; making a port a value of the kernel would change every
    // later pass. Neither pays for itself while P <= 2. The ports `row.out<j>` added for test
    // rows ([`Elab::new`]) raise P to the most output port parameters of a tested function, k,
    // where that exceeds `main`'s: O(k) per push, k written by hand in one signature.
    pub(super) fn push(&self, span: Span, port: &str, v: Term) -> Term {
        let v = Shared::new(v);
        let held = match self.t.res.uses.get(&span) {
            Some(Ref::Bound(ids)) if self.t.res.binders[ids[0]].kind == Kind::Param => ids[0],
            _ => return Term::Push(port.into(), v),
        };
        let Some((last, rest)) = self.outputs.split_last() else {
            // No `main` pushes to a port, so no call gives this parameter one: the checker
            // rejects any other argument, and the push is never reached. Proof: `outputs` is
            // the ports of `main`'s header, and the builder declares `m.stdout` or `m.stderr`
            // there exactly when the body first pushes to it or passes it whole as an argument
            // (zedc-syntax ast/builder.rs, the two `first_use` of `uses.1`; ast/stmts.rs, the
            // loop over `MAIN_OUTPUTS`). So with `outputs` empty no output port exists but the
            // output port parameters, and by induction on the call chain from `main` none of
            // them is ever given one: zedc-check check/ports.rs rejects any argument for an
            // output port parameter that is not an output port ("Each argument for an output
            // port parameter is an output port") and any naming of such a function other than
            // as a callee ("named only as a callee"). A test row gives one only to a function
            // with an output port parameter, and then [`Elab::new`] adds `row.out0`, so
            // `outputs` is not empty. A unit with an error does not run.
            return Term::Push(port.into(), v);
        };
        let held = Term::Var(self.names[held].clone());
        rest.iter()
            .rev()
            .fold(Term::Push(last.clone(), v.clone()), |other, p| {
                Term::If(
                    Shared::new(Term::Prim(
                        Prim::Eq,
                        vec![held.clone(), Term::Lit(Value::str(p))],
                    )),
                    Shared::new(Term::Push(p.clone(), v.clone())),
                    Shared::new(other),
                )
            })
    }

    /// The function a name bound by `=` to a function stands for
    /// ([`Instancing::alias`](super::instances::Instancing::alias)), or `id` itself.
    pub(super) fn target(&self, id: usize) -> usize {
        self.inst.alias.get(&id).copied().unwrap_or(id)
    }

    /// The declared function that `e` names, directly or through names bound to it
    /// (`Instancing::alias`), if it names exactly one.
    pub(super) fn declared(&self, e: &Expr) -> Option<usize> {
        match (&e.kind, self.t.res.uses.get(&e.span)) {
            (ExprKind::Name(_), Some(Ref::Bound(ids))) if ids.len() == 1 => {
                let id = self.target(ids[0]);
                self.t.funcs.contains_key(&id).then_some(id)
            }
            _ => None,
        }
    }

    /// The type a type expression denotes ([`kernel_type()`]); each name of a port in it is an
    /// error. Its bounds were checked by the checker, which reads every written type.
    pub(super) fn ty(&mut self, t: &Type) -> Option<KType> {
        let mut ports = Vec::new();
        let k = kernel_type(t, &mut ports, None);
        for (span, message) in ports {
            self.error::<()>(span, message);
        }
        k
    }

    /// An `else` pattern: an atom, its payload matched by position or by name; a field
    /// written `f:` binds `f`.
    ///
    /// Patterns nest as deep as the source, so the atoms still open wait on a stack. The
    /// parts are elaborated in written order, and the first refused part ends the atom and
    /// each atom around it, as the recursion did (step T2-mid).
    pub(super) fn pattern(&mut self, p: &Pattern) -> Option<KPattern> {
        let mut stack = Vec::new();
        let mut finished = self.pattern_open(p, &mut stack);
        loop {
            let Some(top) = stack.last_mut() else {
                return finished.expect("the pattern's result");
            };
            let step = match (top, finished.take()) {
                (_, Some(None)) => Err(None),
                (OpenPattern::Items { name, items, done }, k) => {
                    let items: &[Pattern] = items;
                    done.extend(k.flatten());
                    match items.get(done.len()) {
                        Some(item) => Ok(item),
                        None => Err(Some(KPattern::Atom((*name).into(), std::mem::take(done)))),
                    }
                }
                (
                    OpenPattern::Fields {
                        name,
                        fields,
                        span,
                        done,
                    },
                    k,
                ) => {
                    let fields: &[(String, Option<Pattern>)] = fields;
                    if let Some(Some(k)) = k {
                        done.push((fields[done.len()].0.as_str().into(), k));
                    }
                    loop {
                        match fields.get(done.len()) {
                            None => {
                                let fs = std::mem::take(done);
                                break Err(Some(KPattern::Fields((*name).into(), fs)));
                            }
                            Some((_, Some(sub))) => break Ok(sub),
                            Some((f, None)) => {
                                let b = self.names[self.id(*span, f)].clone();
                                done.push((f.as_str().into(), KPattern::Bind(b)));
                            }
                        }
                    }
                }
            };
            match step {
                Ok(part) => finished = self.pattern_open(part, &mut stack),
                Err(k) => {
                    stack.pop();
                    finished = Some(k);
                }
            }
        }
    }

    /// Opens the atom pattern `p` on `stack`; or, when its shape is refused, its result.
    fn pattern_open<'p>(
        &mut self,
        p: &'p Pattern,
        stack: &mut Vec<OpenPattern<'p>>,
    ) -> Option<Option<KPattern>> {
        let Pattern::Atom {
            name,
            fields,
            items,
            span,
        } = p
        else {
            unreachable!("resolve rejects the forms of layer L2")
        };
        let (written, items) = (items.is_some(), items.as_deref().unwrap_or_default());
        // `#e()` matches the one value `#e()`, so it is the literal pattern of that value; the
        // kernel's `#e` with no parts matches the bare atom only (DESIGN.md sec:grammar, rule
        // AtomPattern: "`#e()` matches the atom whose payload is the empty tuple, and `#e`
        // the bare atom only").
        if written && fields.is_empty() && items.is_empty() {
            return Some(Some(KPattern::Lit(Value::atom_with(name.as_str(), vec![]))));
        }
        if fields.is_empty() {
            stack.push(OpenPattern::Items {
                name,
                items,
                done: Vec::new(),
            });
            return None;
        }
        if !items.is_empty() {
            return Some(self.error(
                *span,
                "this atom's payload gives some values by position and some by name, and a \
                 payload is given all by position or all by name. Write every value by position, \
                 or every value with its name.",
            ));
        }
        if let Some(f) = repeated(fields.iter().map(|(f, _)| f.as_str())) {
            return Some(self.error(
                *span,
                format!(
                    "the pattern names `{f}` twice, and a pattern names each field of the \
                     payload once. Remove one of the two."
                ),
            ));
        }
        stack.push(OpenPattern::Fields {
            name,
            fields,
            span: *span,
            done: Vec::new(),
        });
        None
    }
}

/// An atom pattern being elaborated by [`Elab::pattern`]: by position, the patterns of the
/// items done; by name, the fields done.
enum OpenPattern<'p> {
    Items {
        name: &'p str,
        items: &'p [Pattern],
        done: Vec<KPattern>,
    },
    Fields {
        name: &'p str,
        fields: &'p [(String, Option<Pattern>)],
        span: Span,
        done: Vec<(Arc<str>, KPattern)>,
    },
}

/// A name that occurs twice in `names`.
fn repeated<'n>(names: impl Iterator<Item = &'n str>) -> Option<&'n str> {
    let mut seen = HashSet::new();
    names.into_iter().find(|n| !seen.insert(*n))
}
