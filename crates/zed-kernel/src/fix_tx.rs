//! Speculative `fix` transaction journaling (`S2-02`), multi-dependency
//! discovery (`S2-24`/`S2-38`), active-fix tracking (`S2-01`), and zero-clone
//! borrowed variable indexing (`S2-37`).

use std::collections::BTreeMap;

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};

use crate::analysis::free_vars;
use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession};
use crate::family::{GenEnd, LazyFamilyNode};
use crate::port::{BufferedPush, PortTxMark};
use crate::term::TermId;
use crate::value::{FamilyId, Value};

/// Internal non-user sentinel symbol returned during multi-dependency discovery
/// so independent sub-expressions continue evaluating and report all undefined
/// dependencies of an active `fix` in a single pass.
pub(crate) const FIX_PENDING_SYM: SymId = SymId(u32::MAX);

/// Returns `true` when `val` is the internal multi-dependency discovery sentinel.
#[must_use]
pub(crate) fn is_fix_pending(val: &Value) -> bool {
    matches!(val, Value::Atom { name, .. } if *name == FIX_PENDING_SYM)
}

/// Returns the internal discovery placeholder atom.
#[must_use]
pub(crate) const fn fix_pending_atom() -> Value {
    Value::atom(FIX_PENDING_SYM)
}

/// Iteratively checks whether `val` or any nested compound sub-value contains
/// the internal `FIX_PENDING_SYM` sentinel (zero recursion).
#[must_use]
pub(crate) fn value_contains_fix_pending(val: &Value) -> bool {
    let mut stack = vec![val];
    while let Some(cur) = stack.pop() {
        match cur {
            Value::Atom { name, payload } => {
                if *name == FIX_PENDING_SYM {
                    return true;
                }
                stack.extend(payload.iter());
            }
            Value::Tuple(xs) | Value::KeyPath(xs) => stack.extend(xs.iter()),
            Value::Record(fs) => stack.extend(fs.values()),
            Value::Family(m) => {
                for (k, v) in m {
                    stack.push(k);
                    stack.push(v);
                }
            }
            _ => {}
        }
    }
    false
}

/// Outcome of one transactional definedness-`fix` key attempt.
pub(crate) enum AttemptResult {
    Defined(Value, Vec<BufferedPush>),
    Deferred(Vec<Value>),
}

pub(crate) fn restore_env_binding(
    env: &mut BTreeMap<SymId, Value>,
    key: SymId,
    prev: Option<Value>,
) {
    match prev {
        Some(old) => {
            env.insert(key, old);
        }
        None => {
            env.remove(&key);
        }
    }
}

/// Active multi-dependency collector attached during one definedness `fix` attempt.
#[derive(Clone, Debug)]
pub(crate) struct FixDiscovery {
    pub(crate) fix_id: FamilyId,
    pub(crate) deps: Vec<Value>,
    pub(crate) seen: FastHashSet<Value>,
}

impl FixDiscovery {
    pub(crate) fn new(fix_id: FamilyId) -> Self {
        Self {
            fix_id,
            deps: Vec::new(),
            seen: FastHashSet::default(),
        }
    }

    pub(crate) fn record(&mut self, key: Value) {
        if !is_fix_pending(&key) && self.seen.insert(key.clone()) {
            self.deps.push(key);
        }
    }
}

/// Undo record for memoized lazy caches and inner `fix` entries written during
/// a speculative `fix` attempt so rolling back on `UndefinedDep` never strands
/// cached values whose port pushes were discarded (`S2-02`).
#[derive(Clone, Debug)]
pub(crate) enum CacheUndo {
    FamInsert(FamilyId, Value),
    MapInsert(FamilyId, Value),
    DiscardInsert(FamilyId, Value),
    ReindexMaterialized(FamilyId),
    DropFirstKept(FamilyId),
    FixDefinedInsert(FamilyId, Value),
    GenTruncate {
        fid: FamilyId,
        prev_frames: usize,
        prev_finished: Option<GenEnd>,
    },
}

impl<'a> EvalSession<'a, '_> {
    /// Attaches an [`Interner`] so observable family traversal, `first`/`last`,
    /// float folds, `MapKeys`/`MapValues`, and `fix` port flushes order `Atom`
    /// and `Record` symbols by canonical UTF-8 name rather than numeric `SymId` (`S2-10`).
    #[must_use]
    pub const fn with_interner(mut self, interner: &'a Interner) -> Self {
        self.interner = Some(interner);
        self
    }

    /// Enables recording of definedness-`fix` key attempt order for schedule-diversity
    /// testing (`S2-24`).
    #[must_use]
    pub fn with_fix_trace(mut self) -> Self {
        self.fix_trace = Some(Vec::new());
        self
    }

    /// Returns the sequence of definedness-`fix` keys attempted in this session
    /// when [`Self::with_fix_trace`] was enabled.
    #[must_use]
    pub fn fix_attempt_trace(&self) -> &[Value] {
        self.fix_trace.as_deref().unwrap_or(&[])
    }

    /// Computes and caches the free-variable set for `(root, bound)` and builds
    /// the captured environment from `self.env` + active family captures (`S2-37`).
    pub(crate) fn capture_free_vars(
        &mut self,
        root: TermId,
        bound: &[SymId],
    ) -> BTreeMap<SymId, Value> {
        let key = (root, bound.to_vec());
        let fvs = if let Some(cached) = self.fv_cache.get(&key) {
            cached.clone()
        } else {
            let computed: Vec<SymId> = free_vars(self.arena, root, bound).into_iter().collect();
            self.fv_cache.insert(key, computed.clone());
            computed
        };
        let mut captures = BTreeMap::new();
        for sym in fvs {
            if let Some(val) = self.lookup_var_ref(sym) {
                captures.insert(sym, val.clone());
            }
        }
        captures
    }

    /// Returns `true` when `fid` is currently being evaluated on the active `fix` stack.
    #[must_use]
    pub(crate) fn is_fix_active(&self, fid: FamilyId) -> bool {
        self.active_fixes.iter().any(|(id, _)| *id == fid)
    }

    /// Returns `true` once the current `fix` attempt has hit at least one
    /// undefined dependency and is continuing solely to discover sibling deps.
    #[must_use]
    pub(crate) fn in_fix_discovery(&self) -> bool {
        self.fix_discovery
            .as_ref()
            .is_some_and(|d| !d.deps.is_empty())
    }

    /// Records `key` as an undefined dependency of `fix_id` if multi-dep discovery
    /// is active for `fix_id`; returns `true` when discovery absorbed the dep.
    pub(crate) fn try_record_fix_dep(&mut self, fix_id: FamilyId, key: &Value) -> bool {
        if let Some(disc) = &mut self.fix_discovery
            && disc.fix_id == fix_id
        {
            disc.record(key.clone());
            return true;
        }
        false
    }

    /// Borrows `sym` from local `self.env` first, then from the active family's
    /// arena-owned `captures` map without cloning the map (`S2-37`).
    #[must_use]
    pub(crate) fn lookup_var_ref(&self, sym: SymId) -> Option<&Value> {
        if let Some(v) = self.env.get(&sym) {
            return Some(v);
        }
        let fid = (*self.active_cap_fids.last()?)?;
        self.families.captures_of(fid)?.get(&sym)
    }

    /// Inserts `key -> val` into a `Fam` cache, journaling undo if inside a `fix` tx
    /// and skipping cache insertion while in speculative dependency discovery.
    pub(crate) fn cache_fam_entry(&mut self, fid: FamilyId, key: Value, val: Value) {
        if self.in_fix_discovery() || is_fix_pending(&val) {
            return;
        }
        if let Some(LazyFamilyNode::Fam { cache, .. }) = self.families.get_mut(fid)
            && cache.insert(key.clone(), val).is_none()
            && self.tx_journal_depth > 0
        {
            self.cache_journal.push(CacheUndo::FamInsert(fid, key));
        }
    }

    /// Inserts `key -> val` into a `Map` cache with transactional undo journaling.
    pub(crate) fn cache_map_entry(&mut self, fid: FamilyId, key: Value, val: Value) {
        if self.in_fix_discovery() || is_fix_pending(&val) {
            return;
        }
        if let Some(LazyFamilyNode::Map { cache, .. }) = self.families.get_mut(fid)
            && cache.insert(key.clone(), val).is_none()
            && self.tx_journal_depth > 0
        {
            self.cache_journal.push(CacheUndo::MapInsert(fid, key));
        }
    }

    /// Inserts a `Discard` decision with transactional undo journaling.
    pub(crate) fn cache_discard_entry(
        &mut self,
        fid: FamilyId,
        key: Value,
        dec: crate::family::DiscardDecision,
    ) {
        if self.in_fix_discovery() {
            return;
        }
        if let Some(LazyFamilyNode::Discard { decided, .. }) = self.families.get_mut(fid)
            && decided.insert(key.clone(), dec).is_none()
            && self.tx_journal_depth > 0
        {
            self.cache_journal.push(CacheUndo::DiscardInsert(fid, key));
        }
    }

    /// Stores a materialized `Reindex` map with transactional undo journaling.
    pub(crate) fn cache_reindex_map(&mut self, fid: FamilyId, out: BTreeMap<Value, Value>) {
        if self.in_fix_discovery() {
            return;
        }
        if let Some(LazyFamilyNode::Reindex { materialized, .. }) = self.families.get_mut(fid) {
            if materialized.is_none() && self.tx_journal_depth > 0 {
                self.cache_journal.push(CacheUndo::ReindexMaterialized(fid));
            }
            *materialized = Some(out);
        }
    }

    /// Caches the first kept key of a `Drop` node with transactional undo journaling.
    pub(crate) fn cache_drop_first_kept(&mut self, fid: FamilyId, first: Option<Value>) {
        if self.in_fix_discovery() {
            return;
        }
        if self.families.drop_first_kept.insert(fid, first).is_none() && self.tx_journal_depth > 0 {
            self.cache_journal.push(CacheUndo::DropFirstKept(fid));
        }
    }

    /// Records a `Gen` frame push / termination change in the undo journal when inside a `fix` tx.
    pub(crate) fn journal_gen_snapshot(&mut self, fid: FamilyId) {
        if self.tx_journal_depth == 0 {
            return;
        }
        if let Some(LazyFamilyNode::Gen {
            frames, finished, ..
        }) = self.families.get(fid)
        {
            self.cache_journal.push(CacheUndo::GenTruncate {
                fid,
                prev_frames: frames.len(),
                prev_finished: finished.clone(),
            });
        }
    }

    /// Undoes all cache and inner-`fix` mutations recorded since `mark`.
    pub(crate) fn rollback_cache_journal(&mut self, mark: usize) {
        while self.cache_journal.len() > mark {
            let Some(entry) = self.cache_journal.pop() else {
                break;
            };
            match entry {
                CacheUndo::FamInsert(fid, k) => {
                    if let Some(LazyFamilyNode::Fam { cache, .. }) = self.families.get_mut(fid) {
                        cache.remove(&k);
                    }
                }
                CacheUndo::MapInsert(fid, k) => {
                    if let Some(LazyFamilyNode::Map { cache, .. }) = self.families.get_mut(fid) {
                        cache.remove(&k);
                    }
                }
                CacheUndo::DiscardInsert(fid, k) => {
                    if let Some(LazyFamilyNode::Discard { decided, .. }) =
                        self.families.get_mut(fid)
                    {
                        decided.remove(&k);
                    }
                }
                CacheUndo::ReindexMaterialized(fid) => {
                    if let Some(LazyFamilyNode::Reindex { materialized, .. }) =
                        self.families.get_mut(fid)
                    {
                        *materialized = None;
                    }
                }
                CacheUndo::DropFirstKept(fid) => {
                    self.families.drop_first_kept.remove(&fid);
                }
                CacheUndo::FixDefinedInsert(fid, k) => {
                    if let Some(LazyFamilyNode::DefinednessFix { defined, .. }) =
                        self.families.get_mut(fid)
                    {
                        defined.remove(&k);
                    }
                }
                CacheUndo::GenTruncate {
                    fid,
                    prev_frames,
                    prev_finished,
                } => {
                    if let Some(LazyFamilyNode::Gen {
                        frames, finished, ..
                    }) = self.families.get_mut(fid)
                    {
                        frames.truncate(prev_frames);
                        *finished = prev_finished;
                    }
                }
            }
        }
    }

    /// Finalizes a speculative definedness-`fix` attempt: commits buffered port
    /// pushes on success, or rolls back ports + cache journal on `UndefinedDep`
    /// / discovered dependencies / error.
    pub(crate) fn finish_attempt_result(
        &mut self,
        fix_id: FamilyId,
        tx_mark: PortTxMark,
        journal_mark: usize,
        mut deps: Vec<Value>,
        result: Result<EvalOutcome, KernelError>,
    ) -> Result<AttemptResult, EvalBreak> {
        if let Err(KernelError::OutOfFuel) = result {
            self.ports.rollback_tx(tx_mark);
            self.rollback_cache_journal(journal_mark);
            return Err(EvalBreak::Err(KernelError::OutOfFuel));
        }
        if let Ok(EvalOutcome::UndefinedDep {
            fix_id: dep_fix,
            key: dep_key,
        }) = result
        {
            self.ports.rollback_tx(tx_mark);
            self.rollback_cache_journal(journal_mark);
            if dep_fix == fix_id {
                if !is_fix_pending(&dep_key) && !deps.contains(&dep_key) {
                    deps.push(dep_key);
                }
                return Ok(AttemptResult::Deferred(deps));
            }
            return Err(EvalBreak::UndefinedDep {
                fix_id: dep_fix,
                key: dep_key,
            });
        }
        if !deps.is_empty() {
            self.ports.rollback_tx(tx_mark);
            self.rollback_cache_journal(journal_mark);
            return Ok(AttemptResult::Deferred(deps));
        }
        match result {
            Ok(EvalOutcome::Value(val)) => {
                let pushes = self.ports.take_tx(tx_mark);
                if self.tx_journal_depth == 0 {
                    self.cache_journal.clear();
                }
                Ok(AttemptResult::Defined(val, pushes))
            }
            Err(err) => {
                self.ports.rollback_tx(tx_mark);
                self.rollback_cache_journal(journal_mark);
                Err(EvalBreak::Err(err))
            }
            Ok(EvalOutcome::UndefinedDep { .. }) => Err(EvalBreak::Err(KernelError::OutOfFuel)),
        }
    }

    /// Evaluates a read `fix_id[key]` when `fix_id` is currently active on
    /// `self.active_fixes`, returning either the defined value, the domain miss
    /// atom, the discovery placeholder atom (`S2-38`), or `EvalBreak::UndefinedDep`.
    pub(crate) fn lookup_active_fix_value(
        &mut self,
        fix_id: FamilyId,
        key: &Value,
    ) -> Result<Value, EvalBreak> {
        if is_fix_pending(key) {
            return Ok(fix_pending_atom());
        }
        if let Some(val) = self.lookup_defined_entry(fix_id, key) {
            return Ok(val);
        }
        let domain = match self.families.get(fix_id) {
            Some(LazyFamilyNode::DefinednessFix { domain, .. }) => *domain,
            _ => None,
        };
        if let Some(dom_id) = domain
            && !self.family_contains_key(dom_id, key)?
        {
            return Ok(self.miss_atom_for(dom_id));
        }
        if self.try_record_fix_dep(fix_id, key) {
            return Ok(fix_pending_atom());
        }
        Err(EvalBreak::UndefinedDep {
            fix_id,
            key: key.clone(),
        })
    }
}
