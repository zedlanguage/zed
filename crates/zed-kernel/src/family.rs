//! Demand-driven lazy family arena, open-range support, and multi-level
//! keypath algebra (`reindex`, disjoint union `⊎`, and empty-level handling).

use std::collections::BTreeMap;

use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::error::KernelError;
use crate::fix::FixSchedule;
use crate::pmap::PMapArena;
use crate::term::{DiscardMode, GuardPos, ReindexWitness, TermId};
use crate::value::{FamilyId, IntRange, Value};

/// Memoized decision for one key of a lazy [`LazyFamilyNode::Discard`].
#[derive(Clone, Debug)]
pub enum DiscardDecision {
    /// Entry was dropped along with any subtree beneath it.
    Drop,
    /// Entry was kept with its (possibly filtered) value.
    Keep(Value),
    /// Entry hit `#boundary` and was kept as set leaf `k -> k`.
    Boundary(Value),
}

/// Termination state of a lazy [`LazyFamilyNode::Gen`].
#[derive(Clone, Debug)]
pub enum GenEnd {
    /// Guard ended the loop normally.
    Stopped,
    /// Guard produced a failure atom that becomes the loop's value.
    Atom(Value),
}

/// Representation of a family inside [`FamilyArena`].
#[derive(Clone, Debug)]
pub enum LazyFamilyNode {
    /// Materialized finite extensional family.
    Concrete {
        /// Extensional entries in deterministic key order.
        entries: BTreeMap<Value, Value>,
        /// Whether keys form an integer interval (yielding `#outOfBounds` on miss).
        is_interval: bool,
    },
    /// Compact integer range (`a ..`, `a ..< b`, or `a ..= b`).
    Range(IntRange),
    /// Lazy `fam(domain, key_var -> body)`.
    Fam {
        /// Underlying domain family.
        domain: FamilyId,
        /// Bound key variable.
        key_var: SymId,
        /// Value body term.
        body: TermId,
        /// Captured lexical environment.
        captures: BTreeMap<SymId, Value>,
        /// Memoized entries evaluated by need (lookup-only cache).
        cache: FastHashMap<Value, Value>,
    },
    /// Lazy identity-key `reindex` (`source.map(f)`), preserving keys and
    /// staying demand-driven over open ranges.
    Map {
        /// Underlying source family.
        source: FamilyId,
        /// Bound key variable.
        key_var: SymId,
        /// Optional bound value variable.
        val_var: Option<SymId>,
        /// Value transform expression.
        new_val: TermId,
        /// Captured lexical environment.
        captures: BTreeMap<SymId, Value>,
        /// Memoized transformed entries (lookup-only cache).
        cache: FastHashMap<Value, Value>,
    },
    /// General key-transforming `reindex` (materialized on first demand with
    /// dynamic keypath collision detection and `UnboundKey` handling).
    Reindex {
        /// Underlying source family.
        source: FamilyId,
        /// Bound keypath variable.
        key_var: SymId,
        /// Optional bound leaf value variable.
        val_var: Option<SymId>,
        /// New key or keypath expression.
        new_key: TermId,
        /// Optional new value expression.
        new_val: Option<TermId>,
        /// Recorded injectivity witness.
        witness: ReindexWitness,
        /// Captured lexical environment.
        captures: BTreeMap<SymId, Value>,
        /// Cached materialized result once forced.
        materialized: Option<BTreeMap<Value, Value>>,
    },
    /// Lazy domain filter `discard(source, pred)`.
    Discard {
        /// Underlying source family.
        source: FamilyId,
        /// Bound key variable.
        key_var: SymId,
        /// Bound value variable.
        val_var: SymId,
        /// Selector predicate term.
        pred: TermId,
        /// Shallow level filter vs recursive top-down prefix-closed selector.
        mode: DiscardMode,
        /// Captured lexical environment.
        captures: BTreeMap<SymId, Value>,
        /// Per-key memoized filter decisions (lookup-only cache).
        decided: FastHashMap<Value, DiscardDecision>,
    },
    /// Demand-driven prefix `source.take(limit)`.
    Take {
        /// Underlying source family.
        source: FamilyId,
        /// Maximum number of entries to take.
        limit: usize,
    },
    /// Demand-driven suffix `source.drop(skip)`.
    Drop {
        /// Underlying source family.
        source: FamilyId,
        /// Number of leading entries to skip.
        skip: usize,
    },
    /// Demand-driven rank slice `source.slice(start, end)`.
    Slice {
        /// Underlying source family.
        source: FamilyId,
        /// Inclusive start rank.
        start: usize,
        /// Exclusive end rank.
        end: usize,
    },
    /// Lazy generation sequence `gen(init, step, guard)`.
    Gen {
        /// Bound previous-frame variable.
        state_var: SymId,
        /// Optional bound generation index variable (`0, 1, ...`).
        step_var: Option<SymId>,
        /// Step term.
        step: TermId,
        /// Guard term.
        guard: TermId,
        /// Before (`while`) vs after (`until`).
        guard_pos: GuardPos,
        /// Captured lexical environment.
        captures: BTreeMap<SymId, Value>,
        /// Committed frames: index `0` is sentinel `-1`, index `t + 1` is step `t`.
        frames: Vec<Value>,
        /// Termination status once guard stops or returns an atom.
        finished: Option<GenEnd>,
    },
    /// Demand-driven definedness `fix` partial map.
    DefinednessFix {
        /// Self-reference variable bound to this `FamilyId`.
        self_var: SymId,
        /// Key variable bound to the entry being computed.
        key_var: SymId,
        /// Optional domain restricting valid keys (`None` = any key allowed).
        domain: Option<FamilyId>,
        /// Step term computing the entry at `key_var`.
        step: TermId,
        /// Captured lexical environment.
        captures: BTreeMap<SymId, Value>,
        /// Already-defined entries seeded with `init` boundaries (lookup-only).
        defined: FastHashMap<Value, Value>,
        /// Active schedule (`Pull`, `Rounds`, or `Chaotic`).
        schedule: FixSchedule,
    },
    /// Arena-backed persistent balanced map (`O(log n)` update/lookup, zero `Rc`).
    PMap {
        /// Root node handle inside [`FamilyArena`]'s internal persistent tree pool.
        root: u32,
    },
}

/// Flat owning arena of lazy family nodes indexed by [`FamilyId`].
#[derive(Clone, Debug, Default)]
pub struct FamilyArena {
    nodes: Vec<LazyFamilyNode>,
    pub(crate) pmaps: PMapArena,
    pub(crate) drop_first_kept: BTreeMap<FamilyId, Option<Value>>,
}

impl FamilyArena {
    /// Creates an empty family arena.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            nodes: Vec::new(),
            pmaps: PMapArena::new(),
            drop_first_kept: BTreeMap::new(),
        }
    }

    /// Borrows the captured lexical environment of a lazy family node without cloning.
    #[must_use]
    pub(crate) fn captures_of(&self, id: FamilyId) -> Option<&BTreeMap<SymId, Value>> {
        match self.get(id)? {
            LazyFamilyNode::Fam { captures, .. }
            | LazyFamilyNode::Map { captures, .. }
            | LazyFamilyNode::Reindex { captures, .. }
            | LazyFamilyNode::Discard { captures, .. }
            | LazyFamilyNode::Gen { captures, .. }
            | LazyFamilyNode::DefinednessFix { captures, .. } => Some(captures),
            _ => None,
        }
    }

    /// Allocates a persistent map node wrapping `root`.
    pub(crate) fn alloc_pmap(&mut self, root: u32) -> FamilyId {
        self.alloc(LazyFamilyNode::PMap { root })
    }

    /// Allocates a new lazy family node and returns its [`FamilyId`].
    pub fn alloc(&mut self, node: LazyFamilyNode) -> FamilyId {
        let id = FamilyId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(node);
        id
    }

    /// Borrows the family node at `id`.
    #[must_use]
    pub fn get(&self, id: FamilyId) -> Option<&LazyFamilyNode> {
        self.nodes.get(id.0 as usize)
    }

    /// Mutably borrows the family node at `id`.
    #[must_use]
    pub fn get_mut(&mut self, id: FamilyId) -> Option<&mut LazyFamilyNode> {
        self.nodes.get_mut(id.0 as usize)
    }

    /// Wraps a `Value` that is already a `Family`, `Range`, or `Lazy` into a [`FamilyId`].
    pub fn ensure_family_id(&mut self, val: Value) -> Option<FamilyId> {
        match val {
            Value::Lazy(id) => Some(id),
            Value::Range(range) => Some(self.alloc(LazyFamilyNode::Range(range))),
            Value::Family(entries) => {
                let is_interval = is_contiguous_int_interval(&entries);
                Some(self.alloc(LazyFamilyNode::Concrete {
                    entries,
                    is_interval,
                }))
            }
            _ => None,
        }
    }

    /// Returns `true` if `id` is known to be unbounded (e.g. an open range or
    /// lazy transformation over one without a finite `Take`/`Slice`).
    #[must_use]
    pub fn is_unbounded(&self, mut id: FamilyId) -> bool {
        let mut steps = 0usize;
        while steps <= self.nodes.len() {
            steps += 1;
            let Some(node) = self.get(id) else {
                return false;
            };
            match node {
                LazyFamilyNode::Concrete { .. }
                | LazyFamilyNode::PMap { .. }
                | LazyFamilyNode::Take { .. }
                | LazyFamilyNode::Slice { .. }
                | LazyFamilyNode::Gen { .. } => return false,
                LazyFamilyNode::Range(r) => return r.is_unbounded(),
                LazyFamilyNode::Fam { domain, .. } => id = *domain,
                LazyFamilyNode::Map { source, .. }
                | LazyFamilyNode::Reindex { source, .. }
                | LazyFamilyNode::Discard { source, .. }
                | LazyFamilyNode::Drop { source, .. } => id = *source,
                LazyFamilyNode::DefinednessFix { domain, .. } => match domain {
                    Some(d) => id = *d,
                    None => return true,
                },
            }
        }
        false
    }

    /// Returns `true` if misses on `id` should report `#outOfBounds` rather
    /// than `#notFound` (i.e. integer intervals, ranges, or rank-preserving
    /// maps over them).
    #[must_use]
    pub fn is_interval_domain(&self, mut id: FamilyId) -> bool {
        let mut steps = 0usize;
        while steps <= self.nodes.len() {
            steps += 1;
            let Some(node) = self.get(id) else {
                return false;
            };
            match node {
                LazyFamilyNode::Concrete { is_interval, .. } => return *is_interval,
                LazyFamilyNode::PMap { root } => {
                    return self.pmaps.is_contiguous_int_interval(*root);
                }
                LazyFamilyNode::Range(_) | LazyFamilyNode::Gen { .. } => return true,
                LazyFamilyNode::Fam { domain, .. } => id = *domain,
                LazyFamilyNode::Map { source, .. } => id = *source,
                LazyFamilyNode::DefinednessFix { domain, .. } => match domain {
                    Some(d) => id = *d,
                    None => return false,
                },
                LazyFamilyNode::Reindex { .. }
                | LazyFamilyNode::Discard { .. }
                | LazyFamilyNode::Take { .. }
                | LazyFamilyNode::Drop { .. }
                | LazyFamilyNode::Slice { .. } => return false,
            }
        }
        false
    }
}

/// Returns `true` when `entries` is non-empty and its keys are a contiguous
/// integer interval `[a ..= b]`.
#[must_use]
pub fn is_contiguous_int_interval(entries: &BTreeMap<Value, Value>) -> bool {
    let mut prev: Option<&zed_num::Int> = None;
    for key in entries.keys() {
        let Value::Int(cur) = key else {
            return false;
        };
        if let Some(p) = prev
            && cur.sub(p) != zed_num::Int::one()
        {
            return false;
        }
        prev = Some(cur);
    }
    prev.is_some()
}

/// Flattens a nested extensional `BTreeMap` into `(keypath, leaf_value)` pairs.
///
/// An outer key pointing to an empty inner `Family({})` emits an early-ending
/// keypath with `Value::UnboundKey` as its leaf value so `reindex` can decide
/// whether to preserve or drop the empty level.
#[must_use]
pub fn flatten_keypaths(map: &BTreeMap<Value, Value>) -> Vec<(Vec<Value>, Value)> {
    let mut out = Vec::new();
    let mut stack: Vec<(Vec<Value>, &BTreeMap<Value, Value>)> = vec![(Vec::new(), map)];
    while let Some((prefix, cur)) = stack.pop() {
        let mut children = Vec::new();
        for (k, v) in cur {
            let mut next_path = prefix.clone();
            next_path.push(k.clone());
            match v {
                Value::Family(inner) if inner.is_empty() => {
                    children.push((next_path, None));
                }
                Value::Family(inner) => {
                    children.push((next_path, Some(inner)));
                }
                leaf => {
                    out.push((next_path, leaf.clone()));
                }
            }
        }
        for (path, maybe_inner) in children.into_iter().rev() {
            match maybe_inner {
                None => out.push((path, Value::UnboundKey)),
                Some(inner) => stack.push((path, inner)),
            }
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

/// Cuts a keypath at its first `Value::UnboundKey` component.
///
/// Returns `None` when the first component itself is `UnboundKey` (signaling
/// that the early-ending entry should be dropped, as in a transpose).
#[must_use]
pub fn cut_unbound_keypath(raw_key: Value) -> Option<(Vec<Value>, bool)> {
    match raw_key {
        Value::UnboundKey => None,
        Value::KeyPath(parts) => {
            let mut kept = Vec::with_capacity(parts.len());
            let mut hit_unbound = false;
            for part in parts {
                if matches!(part, Value::UnboundKey) {
                    hit_unbound = true;
                    break;
                }
                kept.push(part);
            }
            if kept.is_empty() {
                None
            } else {
                Some((kept, hit_unbound))
            }
        }
        single => Some((vec![single], false)),
    }
}

/// Inserts a keypath-value pair into a nested extensional `BTreeMap`,
/// returning [`KernelError::KeyCollision`] if a leaf already occupies that
/// keypath or a proper prefix/extension of it.
pub fn insert_keypath(
    root: &mut BTreeMap<Value, Value>,
    path: &[Value],
    leaf: Value,
) -> Result<(), KernelError> {
    let Some((last, parents)) = path.split_last() else {
        return Ok(());
    };
    let mut cur = root;
    for key in parents {
        let entry = cur
            .entry(key.clone())
            .or_insert_with(|| Value::Family(BTreeMap::new()));
        match entry {
            Value::Family(child) => {
                cur = child;
            }
            _ => {
                return Err(KernelError::KeyCollision {
                    key: Value::KeyPath(path.to_vec()),
                });
            }
        }
    }
    if cur.contains_key(last) {
        return Err(KernelError::KeyCollision {
            key: if path.len() == 1 {
                last.clone()
            } else {
                Value::KeyPath(path.to_vec())
            },
        });
    }
    cur.insert(last.clone(), leaf);
    Ok(())
}

/// Computes the disjoint keypath union `a ⊎ b` of two extensional families.
///
/// When both operands hold a key `k` whose values are both `Family`, unions
/// their subtrees iteratively using an explicit work stack; otherwise reports
/// a collision.
pub fn disjoint_union_maps(
    lhs: BTreeMap<Value, Value>,
    rhs: BTreeMap<Value, Value>,
) -> Result<BTreeMap<Value, Value>, KernelError> {
    struct MergeFrame {
        parent_key: Option<Value>,
        lhs: BTreeMap<Value, Value>,
        rhs_iter: std::collections::btree_map::IntoIter<Value, Value>,
    }

    let mut stack = vec![MergeFrame {
        parent_key: None,
        lhs,
        rhs_iter: rhs.into_iter(),
    }];

    loop {
        let Some(frame) = stack.last_mut() else {
            return Ok(BTreeMap::new());
        };
        if let Some((k, rv)) = frame.rhs_iter.next() {
            match frame.lhs.remove(&k) {
                None => {
                    frame.lhs.insert(k, rv);
                }
                Some(Value::Family(lm)) => match rv {
                    Value::Family(rm) => {
                        stack.push(MergeFrame {
                            parent_key: Some(k),
                            lhs: lm,
                            rhs_iter: rm.into_iter(),
                        });
                    }
                    _ => return Err(KernelError::KeyCollision { key: k }),
                },
                Some(_) => return Err(KernelError::KeyCollision { key: k }),
            }
        } else if let Some(done) = stack.pop() {
            match (done.parent_key, stack.last_mut()) {
                (Some(pk), Some(parent)) => {
                    parent.lhs.insert(pk, Value::Family(done.lhs));
                }
                _ => return Ok(done.lhs),
            }
        }
    }
}
