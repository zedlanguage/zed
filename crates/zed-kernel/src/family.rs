//! Demand-driven lazy family arena, open-range support, and multi-level
//! keypath algebra (`reindex`, disjoint union `⊎`, and empty-level handling).

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::family_stream::StreamCursor;
use crate::fix::FixSchedule;
use crate::pmap::PMapArena;
use crate::pseq::PSeqArena;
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
    /// Arena-backed persistent balanced array sequence (`O(log n)` push/pop/set/concat).
    PVec {
        /// Root node handle inside [`FamilyArena`]'s persistent sequence pool.
        root: u32,
    },
    /// Arena-backed persistent balanced byte sequence (`O(log n)` concat/slice/get).
    PBytes {
        /// Root node handle inside [`FamilyArena`]'s persistent byte pool.
        root: u32,
    },
}

/// Progressive cached rank-window state for sparse `Take`/`Slice` lookups.
#[derive(Clone, Debug)]
pub(crate) struct SliceScanCache {
    pub(crate) dom_id: FamilyId,
    pub(crate) cursor: Option<StreamCursor>,
    pub(crate) skipped: usize,
    pub(crate) first_kept: Option<Value>,
    pub(crate) last_seen: Option<Value>,
    pub(crate) kept_count: usize,
    pub(crate) complete: bool,
}

/// Flat owning arena of lazy family nodes indexed by [`FamilyId`].
#[derive(Clone, Debug, Default)]
pub struct FamilyArena {
    nodes: Vec<LazyFamilyNode>,
    unbounded_flags: Vec<bool>,
    pub(crate) pmaps: PMapArena,
    pub(crate) psets: BTreeSet<FamilyId>,
    pub(crate) pvecs: PSeqArena<Value, 32>,
    pub(crate) pbytes: PSeqArena<u8, 256>,
    pub(crate) drop_first_kept: BTreeMap<FamilyId, Option<Value>>,
    pub(crate) slice_scan_cache: BTreeMap<FamilyId, SliceScanCache>,
    pub(crate) origin_keypaths: BTreeMap<FamilyId, Vec<Value>>,
}

impl FamilyArena {
    /// Creates an empty family arena.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            nodes: Vec::new(),
            unbounded_flags: Vec::new(),
            pmaps: PMapArena::new(),
            psets: BTreeSet::new(),
            pvecs: PSeqArena::new(),
            pbytes: PSeqArena::new(),
            drop_first_kept: BTreeMap::new(),
            slice_scan_cache: BTreeMap::new(),
            origin_keypaths: BTreeMap::new(),
        }
    }

    /// Allocates a persistent vector sequence node wrapping `root`.
    pub(crate) fn alloc_pvec(&mut self, root: u32) -> FamilyId {
        self.alloc(LazyFamilyNode::PVec { root })
    }

    /// Allocates a persistent byte sequence node wrapping `root`.
    pub(crate) fn alloc_pbytes(&mut self, root: u32) -> FamilyId {
        self.alloc(LazyFamilyNode::PBytes { root })
    }

    /// Allocates a persistent set node wrapping `root` (`{ e -> e }` marked in `psets`).
    pub(crate) fn alloc_pset(&mut self, root: u32) -> FamilyId {
        let id = self.alloc_pmap(root);
        self.psets.insert(id);
        id
    }

    /// Returns `true` when `id` is a persistent set (or rank/predicate sub-view of one).
    #[must_use]
    pub(crate) fn is_pset(&self, mut id: FamilyId) -> bool {
        let mut steps = 0usize;
        while steps <= self.nodes.len() {
            if self.psets.contains(&id) {
                return true;
            }
            steps += 1;
            match self.get(id) {
                Some(
                    LazyFamilyNode::Discard {
                        source,
                        mode: DiscardMode::Shallow,
                        ..
                    }
                    | LazyFamilyNode::Take { source, .. }
                    | LazyFamilyNode::Drop { source, .. }
                    | LazyFamilyNode::Slice { source, .. },
                ) => id = *source,
                _ => return false,
            }
        }
        false
    }

    /// Returns `Some(root)` when `id` refers to a persistent array sequence.
    #[must_use]
    pub(crate) fn pvec_root(&self, id: FamilyId) -> Option<u32> {
        match self.get(id) {
            Some(LazyFamilyNode::PVec { root }) => Some(*root),
            _ => None,
        }
    }

    /// Returns `Some(root)` when `id` refers to a persistent byte sequence.
    #[must_use]
    pub(crate) fn pbytes_root(&self, id: FamilyId) -> Option<u32> {
        match self.get(id) {
            Some(LazyFamilyNode::PBytes { root }) => Some(*root),
            _ => None,
        }
    }

    /// Returns `true` when `val` is a genuine family/range/lazy-family (excluding `PVec`/`PBytes`).
    #[must_use]
    pub(crate) fn is_family_value(&self, val: &Value) -> bool {
        match val {
            Value::Family(_) | Value::Range(_) => true,
            Value::Lazy(fid) => !matches!(
                self.get(*fid),
                Some(LazyFamilyNode::PVec { .. } | LazyFamilyNode::PBytes { .. })
            ),
            _ => false,
        }
    }

    /// Records the producer's enclosing keypath captured at lazy family creation.
    pub(crate) fn record_origin_keypath(&mut self, id: FamilyId, kp: Vec<Value>) {
        if !kp.is_empty() {
            self.origin_keypaths.insert(id, kp);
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
        let unbounded = self.node_is_unbounded(&node);
        let id = FamilyId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(node);
        self.unbounded_flags.push(unbounded);
        id
    }

    fn node_is_unbounded(&self, node: &LazyFamilyNode) -> bool {
        match node {
            LazyFamilyNode::Concrete { .. }
            | LazyFamilyNode::PMap { .. }
            | LazyFamilyNode::PVec { .. }
            | LazyFamilyNode::PBytes { .. }
            | LazyFamilyNode::Take { .. }
            | LazyFamilyNode::Slice { .. }
            | LazyFamilyNode::Gen { .. } => false,
            LazyFamilyNode::Range(r) => r.is_unbounded(),
            LazyFamilyNode::Fam { domain, .. } => self.is_unbounded(*domain),
            LazyFamilyNode::Map { source, .. }
            | LazyFamilyNode::Reindex { source, .. }
            | LazyFamilyNode::Discard { source, .. }
            | LazyFamilyNode::Drop { source, .. } => self.is_unbounded(*source),
            LazyFamilyNode::DefinednessFix { domain, .. } => {
                domain.is_none_or(|d| self.is_unbounded(d))
            }
        }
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

    /// Wraps a `Value` that is already a `Family`, `Range`, or lazy family into a [`FamilyId`].
    pub fn ensure_family_id(&mut self, mut val: Value) -> Option<FamilyId> {
        match val {
            Value::Lazy(id) => (!matches!(
                self.get(id),
                Some(LazyFamilyNode::PVec { .. } | LazyFamilyNode::PBytes { .. })
            ))
            .then_some(id),
            Value::Range(ref range) => Some(self.alloc(LazyFamilyNode::Range(range.clone()))),
            Value::Family(ref mut entries) => {
                let entries = std::mem::take(entries);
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
    /// lazy transformation over one without a finite `Take`/`Slice`), in `O(1)`.
    #[must_use]
    pub fn is_unbounded(&self, id: FamilyId) -> bool {
        self.unbounded_flags
            .get(id.0 as usize)
            .copied()
            .unwrap_or(false)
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
                LazyFamilyNode::Take { source, limit } => {
                    if *limit == 0 {
                        return false;
                    }
                    id = *source;
                }
                LazyFamilyNode::Slice { source, start, end } => {
                    if *end <= *start {
                        return false;
                    }
                    id = *source;
                }
                LazyFamilyNode::Reindex { .. }
                | LazyFamilyNode::Discard { .. }
                | LazyFamilyNode::Drop { .. }
                | LazyFamilyNode::PVec { .. }
                | LazyFamilyNode::PBytes { .. } => return false,
            }
        }
        false
    }
}

pub use crate::family_ops::{
    cut_unbound_keypath, disjoint_union_maps, flatten_keypaths, insert_keypath,
    is_contiguous_int_interval,
};
