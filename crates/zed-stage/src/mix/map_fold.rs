//! Compile-time constant-map tracking and S0 partial-evaluation folding for
//! `MapMake`, `MapSet`, `MapRemove`, `MapGet`, `MapContains`, and `MapLen`
//! inside [`MixEngine`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::hash::hash_const;
use zed_zir::{ConstVal, EdgeFact, NodeId, PrimOp, RegionId, ValueId};

use crate::eval_ops::const_val_mem_bytes;
use crate::mix::engine::{MixEngine, NODE_ARENA_BYTES, UndoEntry};
use crate::residual::folded_const_edge_fact;

/// Compile-time constant map representation tracked lazily by [`MixEngine`].
///
/// Entries preserve deterministic insertion order for on-demand `MapMake`
/// materialization while supporting `O(1)` lookup, overwrite, and removal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct StaticConstMap {
    entries: Vec<(ConstVal, ConstVal)>,
    index: FastHashMap<Digest, usize>,
}

impl StaticConstMap {
    /// Creates an empty constant map.
    #[must_use]
    pub(crate) fn new() -> Self {
        Self {
            entries: Vec::new(),
            index: FastHashMap::default(),
        }
    }

    /// Returns the number of entries in this constant map.
    #[must_use]
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    /// Inserts or overwrites `(key, val)` using last-write-wins semantics.
    pub(crate) fn set(&mut self, key: ConstVal, val: ConstVal, interner: &Interner) {
        let dig = const_key_digest(&key, interner);
        if let Some(&pos) = self.index.get(&dig)
            && self.entries[pos].0 == key
        {
            self.entries[pos].1 = val;
            return;
        }
        let pos = self.entries.len();
        self.entries.push((key, val));
        self.index.insert(dig, pos);
    }

    /// Removes `key` from the map if present, updating the swap-removed index.
    pub(crate) fn remove(&mut self, key: &ConstVal, interner: &Interner) {
        let dig = const_key_digest(key, interner);
        let Some(&pos) = self.index.get(&dig) else {
            return;
        };
        if self.entries[pos].0 != *key {
            return;
        }
        self.index.remove(&dig);
        self.entries.swap_remove(pos);
        if pos < self.entries.len() {
            let moved_dig = const_key_digest(&self.entries[pos].0, interner);
            self.index.insert(moved_dig, pos);
        }
    }

    /// Looks up `key` in `O(1)` time.
    #[must_use]
    pub(crate) fn get(&self, key: &ConstVal, interner: &Interner) -> Option<&ConstVal> {
        let dig = const_key_digest(key, interner);
        let &pos = self.index.get(&dig)?;
        (self.entries[pos].0 == *key).then_some(&self.entries[pos].1)
    }

    /// Returns `true` when `key` is present in this constant map.
    #[must_use]
    pub(crate) fn contains_key(&self, key: &ConstVal, interner: &Interner) -> bool {
        self.get(key, interner).is_some()
    }

    /// Estimated byte footprint charged against `StageLimits::mem_limit_bytes`.
    #[must_use]
    pub(crate) fn mem_bytes(&self) -> usize {
        self.entries.iter().fold(NODE_ARENA_BYTES, |acc, (k, v)| {
            acc.saturating_add(const_val_mem_bytes(k))
                .saturating_add(const_val_mem_bytes(v))
        })
    }
}

/// Returns `true` when `cval` has exact structural equality matching `zed-kernel`
/// map keys (excluding floating-point keys to avoid `-0.0`/`NaN` hash subtleties).
#[must_use]
pub(crate) const fn is_foldable_map_key(cval: &ConstVal) -> bool {
    matches!(
        cval,
        ConstVal::Unit
            | ConstVal::Bool(_)
            | ConstVal::Int(_)
            | ConstVal::Rat(_)
            | ConstVal::Str(_)
            | ConstVal::Bytes(_)
            | ConstVal::Atom(_)
    )
}

fn const_key_digest(cval: &ConstVal, interner: &Interner) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    hash_const(&mut h, cval, interner);
    h.finish()
}

impl MixEngine<'_> {
    /// Returns the tracked compile-time constant map for `vid`, if any.
    #[inline]
    pub(crate) fn get_const_map(&self, vid: ValueId) -> Option<&StaticConstMap> {
        let &cm_id = self.val_const_maps.get(&vid)?;
        self.const_map_pool.get(cm_id as usize)
    }

    /// Returns the arena handle of the tracked constant map for `vid`, if any.
    #[inline]
    pub(crate) fn get_const_map_id(&self, vid: ValueId) -> Option<u32> {
        self.val_const_maps.get(&vid).copied()
    }

    /// Binds an arena-pooled constant map handle (with optional SSA value) onto `vid`.
    pub(crate) fn bind_const_map_id(&mut self, vid: ValueId, val: Option<ValueId>, cm_id: u32) {
        let idx = vid.index();
        if idx >= self.val_map.len() {
            return;
        }
        let prev_cm = self.val_const_maps.insert(vid, cm_id);
        self.const_map_undo
            .push((self.undo_log.len(), vid, prev_cm));
        self.undo_log.push(UndoEntry {
            vid,
            prev_val: self.val_map[idx],
            prev_const: self.val_consts[idx].clone(),
        });
        self.val_map[idx] = val;
        self.val_consts[idx] = None;
    }

    /// Allocates `cmap` in `const_map_pool` and records it lazily onto `vid`.
    pub(crate) fn record_const_map(&mut self, vid: ValueId, cmap: StaticConstMap) {
        let Ok(cm_id) = u32::try_from(self.const_map_pool.len()) else {
            return;
        };
        self.const_map_pool.push(cmap);
        self.bind_const_map_id(vid, None, cm_id);
    }

    /// Materializes a pooled constant map by handle into `dst_region`.
    pub(crate) fn materialize_const_map_id(
        &mut self,
        vid: ValueId,
        cm_id: u32,
        dst_region: RegionId,
        span: Span,
    ) -> ValueId {
        let Some(cmap) = self.const_map_pool.get(cm_id as usize).cloned() else {
            return ValueId(0);
        };
        self.materialize_const_map(vid, &cmap, dst_region, span)
    }

    /// Attempts to fold a pure constant-map primitive (`MapMake`, `MapSet`,
    /// `MapRemove`, `MapGet`, `MapContains`, `MapLen`) at S0 compile time.
    pub(crate) fn try_fold_map_prim(
        &mut self,
        op: PrimOp,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
    ) -> bool {
        let Some(&out_vid) = old_outs.first() else {
            return false;
        };
        match op {
            PrimOp::MapMake => self.try_fold_map_make(old_ins, out_vid),
            PrimOp::MapSet => self.try_fold_map_set(old_ins, out_vid),
            PrimOp::MapRemove => self.try_fold_map_remove(old_ins, out_vid),
            PrimOp::MapGet => self.try_fold_map_get(old_ins, out_vid),
            PrimOp::MapContains => self.try_fold_map_contains(old_ins, out_vid),
            PrimOp::MapLen => self.try_fold_map_len(old_ins, out_vid),
            _ => false,
        }
    }

    fn try_fold_map_make(&mut self, old_ins: &[ValueId], out_vid: ValueId) -> bool {
        if !old_ins.len().is_multiple_of(2) {
            return false;
        }
        let mut pairs = Vec::with_capacity(old_ins.len() / 2);
        for chunk in old_ins.as_chunks::<2>().0 {
            let (Some(k), Some(v)) = (self.get_const(chunk[0]), self.get_const(chunk[1])) else {
                return false;
            };
            if !is_foldable_map_key(k) {
                return false;
            }
            pairs.push((k.clone(), v.clone()));
        }
        let mut cmap = StaticConstMap::new();
        for (k, v) in pairs {
            cmap.set(k, v, self.interner);
        }
        if !self.budget.charge_work(1) || !self.budget.charge_mem(cmap.mem_bytes()) {
            return false;
        }
        self.record_const_map(out_vid, cmap);
        self.stats.folded_values += 1;
        true
    }

    fn try_fold_map_set(&mut self, old_ins: &[ValueId], out_vid: ValueId) -> bool {
        let [m_vid, k_vid, v_vid] = old_ins else {
            return false;
        };
        let (Some(base), Some(k), Some(v)) = (
            self.get_const_map(*m_vid),
            self.get_const(*k_vid),
            self.get_const(*v_vid),
        ) else {
            return false;
        };
        if !is_foldable_map_key(k) {
            return false;
        }
        let mut next = base.clone();
        next.set(k.clone(), v.clone(), self.interner);
        if !self.budget.charge_work(1) || !self.budget.charge_mem(next.mem_bytes()) {
            return false;
        }
        self.record_const_map(out_vid, next);
        self.stats.folded_values += 1;
        true
    }

    fn try_fold_map_remove(&mut self, old_ins: &[ValueId], out_vid: ValueId) -> bool {
        let [m_vid, k_vid] = old_ins else {
            return false;
        };
        let (Some(base), Some(k)) = (self.get_const_map(*m_vid), self.get_const(*k_vid)) else {
            return false;
        };
        if !is_foldable_map_key(k) {
            return false;
        }
        let mut next = base.clone();
        next.remove(k, self.interner);
        if !self.budget.charge_work(1) || !self.budget.charge_mem(next.mem_bytes()) {
            return false;
        }
        self.record_const_map(out_vid, next);
        self.stats.folded_values += 1;
        true
    }

    fn try_fold_map_get(&mut self, old_ins: &[ValueId], out_vid: ValueId) -> bool {
        let [m_vid, k_vid] = old_ins else {
            return false;
        };
        let (Some(cmap), Some(k)) = (self.get_const_map(*m_vid), self.get_const(*k_vid)) else {
            return false;
        };
        if !is_foldable_map_key(k) {
            return false;
        }
        let val = match cmap.get(k, self.interner).cloned() {
            Some(v) => v,
            None => ConstVal::Atom(self.interner.intern("notFound")),
        };
        if !self.budget.charge_work(1) || !self.budget.charge_mem(const_val_mem_bytes(&val)) {
            return false;
        }
        self.record_const_val(out_vid, val);
        self.stats.folded_values += 1;
        true
    }

    fn try_fold_map_contains(&mut self, old_ins: &[ValueId], out_vid: ValueId) -> bool {
        let [m_vid, k_vid] = old_ins else {
            return false;
        };
        let (Some(cmap), Some(k)) = (self.get_const_map(*m_vid), self.get_const(*k_vid)) else {
            return false;
        };
        if !is_foldable_map_key(k) {
            return false;
        }
        let hit = cmap.contains_key(k, self.interner);
        if !self.budget.charge_work(1) {
            return false;
        }
        self.record_const_val(out_vid, ConstVal::Bool(hit));
        self.stats.folded_values += 1;
        true
    }

    fn try_fold_map_len(&mut self, old_ins: &[ValueId], out_vid: ValueId) -> bool {
        let [m_vid] = old_ins else {
            return false;
        };
        let Some(cmap) = self.get_const_map(*m_vid) else {
            return false;
        };
        let len = cmap.len() as u64;
        if !self.budget.charge_work(1) {
            return false;
        }
        self.record_const_val(out_vid, ConstVal::Int(Int::from(len)));
        self.stats.folded_values += 1;
        true
    }

    /// Materializes a lazily tracked [`StaticConstMap`] into a `PrimOp::MapMake`
    /// node in `dst_region` when consumed by a dynamic operation or region result.
    pub(crate) fn materialize_const_map(
        &mut self,
        vid: ValueId,
        cmap: &StaticConstMap,
        dst_region: RegionId,
        span: Span,
    ) -> ValueId {
        let mut flat_ins = Vec::with_capacity(cmap.entries.len() * 2);
        for (k, v) in &cmap.entries {
            let kf = folded_const_edge_fact(k, None);
            let _ = self
                .budget
                .charge_mem(NODE_ARENA_BYTES.saturating_add(const_val_mem_bytes(k)));
            let kres = self.builder.emit_const(dst_region, k.clone(), kf, span);
            let (_, kv) = self.latch_zir(kres, (NodeId(0), ValueId(0)));
            flat_ins.push(kv);

            let vf = folded_const_edge_fact(v, None);
            let _ = self
                .budget
                .charge_mem(NODE_ARENA_BYTES.saturating_add(const_val_mem_bytes(v)));
            let vres = self.builder.emit_const(dst_region, v.clone(), vf, span);
            let (_, vv) = self.latch_zir(vres, (NodeId(0), ValueId(0)));
            flat_ins.push(vv);
        }
        let fact = self
            .src
            .edge_fact(vid)
            .cloned()
            .unwrap_or_else(EdgeFact::unknown);
        let _ = self.budget.charge_mem(NODE_ARENA_BYTES);
        let res = self
            .builder
            .emit_prim(dst_region, PrimOp::MapMake, &flat_ins, fact, span);
        let (_, nv) = self.latch_zir(res, (NodeId(0), ValueId(0)));
        nv
    }
}

#[cfg(test)]
mod map_fold_unit_tests {
    use super::*;
    use crate::bta::{BtaConfig, analyze_bta};
    use crate::mix::env::MixBudget;
    use crate::mix::{MixBudgetPolicy, MixConfig};
    use crate::{BtaSeeds, MixResidualCache, StageLimits};
    use zed_span::Span;
    use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec, ZirModule};

    fn dummy_module(interner: &mut Interner) -> ZirModule {
        let mut b = ModuleBuilder::new();
        let sym = interner.intern("f");
        let spec = ParamSpec {
            name: None,
            fact: EdgeFact::unknown(),
        };
        let (_, entry, _) = b
            .begin_function(sym, &[spec], true, Span::synthetic())
            .unwrap();
        let (_, k) = b
            .emit_const(
                entry,
                ConstVal::Int(Int::from(1)),
                EdgeFact::unknown(),
                Span::synthetic(),
            )
            .unwrap();
        let (_, v) = b
            .emit_const(
                entry,
                ConstVal::Int(Int::from(2)),
                EdgeFact::unknown(),
                Span::synthetic(),
            )
            .unwrap();
        let (_, m) = b
            .emit_prim(
                entry,
                PrimOp::MapMake,
                &[k, v],
                EdgeFact::unknown(),
                Span::synthetic(),
            )
            .unwrap();
        b.set_region_results(entry, &[m]).unwrap();
        b.finish()
    }

    #[test]
    fn map_fold_defensive_arity_bounds_undo_and_budget_paths() {
        let mut interner = Interner::new();
        let module = dummy_module(&mut interner);
        let seeds = BtaSeeds::default();
        let bta = analyze_bta(&module, &seeds, &interner, BtaConfig::default()).unwrap();
        let mut cache = MixResidualCache::default();
        let mut cfg = MixConfig::default().with_budget_policy(MixBudgetPolicy::ResidualizeOnLimit);
        cfg.limits = StageLimits {
            work_limit: 100,
            ..StageLimits::default()
        };
        let mut st = MixEngine::new(
            &module,
            &bta,
            &seeds,
            zed_hash::Digest::ZERO,
            &mut interner,
            cfg,
            &mut cache,
        );
        let v0 = ValueId(0);
        let v1 = ValueId(1);
        let v2 = ValueId(2);
        assert!(!st.try_fold_map_prim(PrimOp::MapMake, &[], &[]));
        assert!(!st.try_fold_map_prim(PrimOp::MapMake, &[v0], &[v1]));
        assert!(!st.try_fold_map_prim(PrimOp::MapSet, &[v0], &[v1]));
        assert!(!st.try_fold_map_prim(PrimOp::MapRemove, &[v0], &[v1]));
        assert!(!st.try_fold_map_prim(PrimOp::MapGet, &[v0], &[v1]));
        assert!(!st.try_fold_map_prim(PrimOp::MapContains, &[v0], &[v1]));
        assert!(!st.try_fold_map_prim(PrimOp::MapLen, &[v0, v1], &[v2]));
        st.bind_const_map_id(ValueId(999), None, 0);
        assert_eq!(
            st.materialize_const_map_id(v0, 999, RegionId(0), Span::synthetic()),
            ValueId(0)
        );
        let mark0 = st.undo_mark();
        let mut cm = StaticConstMap::new();
        cm.set(
            ConstVal::Int(Int::from(1)),
            ConstVal::Int(Int::from(9)),
            st.interner,
        );
        st.record_const_map(v0, cm);
        let mark1 = st.undo_mark();
        st.bind_entry(v0, Some(v1), None);
        assert!(st.get_const_map_id(v0).is_none());
        st.rewind_to(mark1);
        assert!(st.get_const_map_id(v0).is_some());
        st.bind_const(v1, Some(ConstVal::Int(Int::from(1))));
        st.bind_const(v2, Some(ConstVal::Int(Int::from(2))));
        st.budget = MixBudget::new(
            StageLimits {
                work_limit: 0,
                ..StageLimits::default()
            },
            MixBudgetPolicy::ResidualizeOnLimit,
        );
        assert!(!st.try_fold_map_prim(PrimOp::MapMake, &[v1, v2], &[v0]));
        assert!(!st.try_fold_map_prim(PrimOp::MapSet, &[v0, v1, v2], &[v0]));
        assert!(!st.try_fold_map_prim(PrimOp::MapRemove, &[v0, v1], &[v0]));
        assert!(!st.try_fold_map_prim(PrimOp::MapGet, &[v0, v1], &[v0]));
        assert!(!st.try_fold_map_prim(PrimOp::MapContains, &[v0, v1], &[v0]));
        assert!(!st.try_fold_map_prim(PrimOp::MapLen, &[v0], &[v0]));
        st.rewind_to(mark0);
    }
}
