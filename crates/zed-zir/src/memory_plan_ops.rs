//! Internal live-state lattice, undo-log rollback helpers, and primitive classifiers
//! backing [`crate::memory_plan_eval`].

#![forbid(unsafe_code)]

use zed_ds::{BitSet, DenseMap, Id};

use crate::ir::{FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};
use crate::memory_plan::{MemoryPlanSeedViolation, NodeElisionPlan, StaticCard};
use crate::rc_borrow::value_needs_rc;
use crate::rc_model::{ModuleRcPlan, RcOp};
use crate::rc_plan::OwnershipMode;

/// Internal live per-value refcount abstraction along a region's linear schedule.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct LiveState {
    /// Number of local owned handles held inside the current region.
    pub(crate) local_handles: u32,
    /// Exact runtime refcount when `!escaped` (`0` = unknown).
    pub(crate) exact_rc: u32,
    /// `true` once any copy escaped into a container, closure, call, or external alias.
    pub(crate) escaped: bool,
    /// Static cardinality summary (`Scalar`/`Borrowed`/`Unique`/`KnownShared`/`Dynamic`).
    pub(crate) card: StaticCard,
    /// `true` if `v` was created as a fresh non-escaping candidate in `origin_region`.
    pub(crate) fresh_alloc: bool,
    /// Enclosing function/loop region where a `fresh_alloc` was created.
    pub(crate) origin_region: Option<RegionId>,
    /// `true` if `v` was explicitly consumed via a `unique_drop` or `unconditional_reuse`.
    pub(crate) linearly_consumed_locally: bool,
}

impl LiveState {
    pub(crate) const fn scalar() -> Self {
        Self {
            local_handles: 0,
            exact_rc: 0,
            escaped: false,
            card: StaticCard::Scalar,
            fresh_alloc: false,
            origin_region: None,
            linearly_consumed_locally: false,
        }
    }

    pub(crate) const fn borrowed() -> Self {
        Self {
            local_handles: 0,
            exact_rc: 0,
            escaped: true,
            card: StaticCard::Borrowed,
            fresh_alloc: false,
            origin_region: None,
            linearly_consumed_locally: false,
        }
    }

    pub(crate) const fn unique(origin_region: Option<RegionId>, fresh_alloc: bool) -> Self {
        Self {
            local_handles: 1,
            exact_rc: 1,
            escaped: false,
            card: StaticCard::Unique,
            fresh_alloc,
            origin_region,
            linearly_consumed_locally: false,
        }
    }

    pub(crate) const fn dynamic() -> Self {
        Self {
            local_handles: 1,
            exact_rc: 0,
            escaped: true,
            card: StaticCard::Dynamic,
            fresh_alloc: false,
            origin_region: None,
            linearly_consumed_locally: false,
        }
    }

    pub(crate) const fn known_shared() -> Self {
        Self {
            local_handles: 1,
            exact_rc: 0,
            escaped: true,
            card: StaticCard::KnownShared,
            fresh_alloc: false,
            origin_region: None,
            linearly_consumed_locally: false,
        }
    }

    pub(crate) const fn is_provably_unique(self) -> bool {
        !self.escaped && self.exact_rc == 1 && self.local_handles == 1
    }

    pub(crate) const fn is_provably_shared(self) -> bool {
        self.exact_rc >= 2 || matches!(self.card, StaticCard::KnownShared)
    }

    /// Returns `true` iff `self` is a locally tracked, non-escaped, non-immortal,
    /// non-atomic heap object with exact runtime `rc >= 2` so `RcOp::Drop` can
    /// emit an unconditional non-branching `rc -= 1`.
    pub(crate) const fn is_provably_non_immortal_shared(self) -> bool {
        !self.escaped && self.exact_rc >= 2
    }
}

/// Returns `true` iff `op` unconditionally allocates a brand-new heap container/aggregate with `rc == 1`.
#[must_use]
pub(crate) const fn is_fresh_alloc_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::TupleMake
            | PrimOp::ArrayMake
            | PrimOp::RecordMake
            | PrimOp::MapMake
            | PrimOp::SetMake
            | PrimOp::BytesMake
            | PrimOp::SeqMake
            | PrimOp::ArrayConcat
            | PrimOp::BytesConcat
            | PrimOp::SeqConcat
            | PrimOp::SetUnion
            | PrimOp::SetInter
            | PrimOp::SetDiff
            | PrimOp::MapKeys
            | PrimOp::MapValues
            | PrimOp::MapImage
            | PrimOp::GrammarParseRecover
    )
}

/// Returns `true` iff `op` mutates its owned container input slot `0` in-place when `rc == 1`
/// and produces a fresh `rc == 1` output container in slot `0`.
#[must_use]
pub(crate) const fn is_linear_cow_mutator(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::ArrayPush
            | PrimOp::ArraySet
            | PrimOp::MapSet
            | PrimOp::MapRemove
            | PrimOp::SetInsert
            | PrimOp::SetRemove
            | PrimOp::RecordWith(_)
    )
}

pub(crate) const fn clamp_param_seed(
    needs_rc: bool,
    mode: OwnershipMode,
    seed: Option<StaticCard>,
) -> StaticCard {
    if !needs_rc {
        StaticCard::Scalar
    } else if matches!(mode, OwnershipMode::Borrowed) {
        StaticCard::Borrowed
    } else {
        match seed {
            Some(StaticCard::Unique) => StaticCard::Unique,
            Some(StaticCard::KnownShared) => StaticCard::KnownShared,
            _ => StaticCard::Dynamic,
        }
    }
}

pub(crate) const fn state_from_param_card(card: StaticCard, in_par: bool) -> LiveState {
    match card {
        StaticCard::Scalar => LiveState::scalar(),
        StaticCard::Borrowed => LiveState::borrowed(),
        StaticCard::Unique if !in_par => LiveState::unique(None, false),
        StaticCard::KnownShared => LiveState::known_shared(),
        _ => LiveState::dynamic(),
    }
}

pub(crate) const fn state_from_joined_card(card: StaticCard, in_par: bool) -> LiveState {
    match card {
        StaticCard::Scalar => LiveState::scalar(),
        StaticCard::Unique if !in_par => LiveState::unique(None, false),
        StaticCard::KnownShared => LiveState::known_shared(),
        _ => LiveState::dynamic(),
    }
}

pub(crate) fn has_dup_for(ops: &[RcOp], target: ValueId) -> bool {
    ops.iter()
        .any(|op| matches!(op, RcOp::Dup(v) if *v == target))
}

pub(crate) fn dup_slot_in(ins: &[ValueId], slot: usize, target: ValueId) -> bool {
    ins.iter()
        .enumerate()
        .any(|(idx, &v)| idx != slot && v == target)
}

pub(crate) fn vec_to_dense<I: Id, V>(items: Vec<V>) -> DenseMap<I, V> {
    let mut out = DenseMap::with_capacity(items.len());
    for (idx, val) in items.into_iter().enumerate() {
        if let Ok(raw) = u32::try_from(idx) {
            out.insert(I::from_u32(raw), val);
        }
    }
    out
}

pub(crate) fn is_outer_in_theta(
    module: &ZirModule,
    vid: ValueId,
    rid: RegionId,
    in_theta: bool,
) -> bool {
    in_theta && module.values.get(vid).is_some_and(|d| d.region != rid)
}

pub(crate) fn build_external_root_mask(module: &ZirModule) -> BitSet {
    let nf = module.funcs.len();
    let mut mask = BitSet::with_capacity(nf);
    if let Some(entry) = module.entry
        && entry.index() < nf
    {
        mask.insert(entry.index());
    }
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if fdef.exported {
            mask.insert(fid.index());
        }
    }
    for &fid in &module.memoized_funcs {
        if fid.index() < nf {
            mask.insert(fid.index());
        }
    }
    for tv in &module.tier_variants {
        if tv.base_func.index() < nf {
            mask.insert(tv.base_func.index());
        }
        if tv.variant_func.index() < nf {
            mask.insert(tv.variant_func.index());
        }
    }
    for tag in &module.intrinsics {
        if tag.func.index() < nf {
            mask.insert(tag.func.index());
        }
    }
    mask
}

pub(crate) const fn escapes_container_elements(kind: NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Prim(
            PrimOp::TupleMake
                | PrimOp::ArrayMake
                | PrimOp::RecordMake
                | PrimOp::MapMake
                | PrimOp::SetMake
                | PrimOp::SeqMake
                | PrimOp::AtomWrap(_)
                | PrimOp::BoxAllocZeroed
                | PrimOp::WriteHoleSlot
                | PrimOp::CollPatch
                | PrimOp::ArrayPush
                | PrimOp::ArraySet
                | PrimOp::MapSet
                | PrimOp::SetInsert
                | PrimOp::RecordWith(_)
        ) | NodeKind::Lambda { .. }
            | NodeKind::Apply { .. }
            | NodeKind::PortCall { .. }
    )
}

pub(crate) fn record_call_site_cards(
    observed: &mut [Option<Vec<StaticCard>>],
    fid: FuncId,
    in_cards: &[StaticCard],
    in_par: bool,
) {
    let Some(slot) = observed.get_mut(fid.index()) else {
        return;
    };
    let eff = |c: StaticCard| {
        if in_par && !matches!(c, StaticCard::Scalar | StaticCard::Borrowed) {
            StaticCard::Dynamic
        } else {
            c
        }
    };
    match slot {
        None => *slot = Some(in_cards.iter().copied().map(eff).collect()),
        Some(prev) => {
            if prev.len() < in_cards.len() {
                prev.resize(in_cards.len(), StaticCard::Dynamic);
            }
            for (dst, &c) in prev.iter_mut().zip(in_cards.iter()) {
                *dst = dst.join(eff(c));
            }
        }
    }
}

pub(crate) fn validate_observed_seeds(
    module: &ZirModule,
    rc: &ModuleRcPlan,
    external_roots: &BitSet,
    raw_claimed: &DenseMap<FuncId, Vec<StaticCard>>,
    observed: &[Option<Vec<StaticCard>>],
) -> Result<(), MemoryPlanSeedViolation> {
    for (fid, fdef) in module.funcs.iter_enumerated() {
        let fi = fid.index();
        let Some(seeds) = raw_claimed.get(fid) else {
            continue;
        };
        let pmodes = rc.func_params(fid);
        let reg = module.regions.get(fdef.body);
        let is_ext = external_roots.contains(fi);
        let obs = observed.get(fi).and_then(Option::as_deref);
        for (pi, &seed) in seeds.iter().enumerate() {
            if !matches!(seed, StaticCard::Unique | StaticCard::KnownShared) {
                continue;
            }
            let vid = reg.and_then(|r| r.params.get(pi)).copied();
            let needs_rc = vid.is_some_and(|v| value_needs_rc(module, v));
            let mode = pmodes.get(pi).copied().unwrap_or(OwnershipMode::Owned);
            if !needs_rc || mode == OwnershipMode::Borrowed {
                return Err(MemoryPlanSeedViolation {
                    func: fid,
                    param_index: pi,
                    claimed: seed,
                    reason: "scalar or Borrowed parameter cannot claim Unique or KnownShared seed",
                });
            }
            if is_ext {
                return Err(MemoryPlanSeedViolation {
                    func: fid,
                    param_index: pi,
                    claimed: seed,
                    reason: "external/exported/entry/memoized/tier fn cannot claim Unique/KnownShared seed",
                });
            }
            let Some(obs_args) = obs else {
                return Err(MemoryPlanSeedViolation {
                    func: fid,
                    param_index: pi,
                    claimed: seed,
                    reason: "function has zero direct call sites to justify non-default param seed",
                });
            };
            let obs_c = obs_args.get(pi).copied().unwrap_or(StaticCard::Dynamic);
            if obs_c != seed {
                return Err(MemoryPlanSeedViolation {
                    func: fid,
                    param_index: pi,
                    claimed: seed,
                    reason: "direct call-site argument cardinality does not satisfy claimed param seed",
                });
            }
        }
    }
    Ok(())
}

pub(crate) fn build_func_seed_tables(
    module: &ZirModule,
    rc: &ModuleRcPlan,
    param_seeds: &DenseMap<FuncId, Vec<StaticCard>>,
    external_roots: &BitSet,
    strict_seeds: bool,
) -> (Vec<Vec<StaticCard>>, Vec<Vec<StaticCard>>) {
    let nf = module.funcs.len();
    let (mut seeds_out, mut rets_out) = (Vec::with_capacity(nf), Vec::with_capacity(nf));
    for (fid, fdef) in module.funcs.iter_enumerated() {
        let pmodes = rc.func_params(fid);
        let reg = module.regions.get(fdef.body);
        let pcount = reg.map_or(0, |r| r.params.len());
        let req = param_seeds.get(fid).map(Vec::as_slice).unwrap_or(&[]);
        let is_ext = external_roots.contains(fid.index());
        let mut clamped = Vec::with_capacity(pcount);
        for idx in 0..pcount {
            let vid = reg.and_then(|r| r.params.get(idx)).copied();
            let needs_rc = vid.is_some_and(|v| value_needs_rc(module, v));
            let mode = pmodes.get(idx).copied().unwrap_or(OwnershipMode::Owned);
            let seed_req = if !strict_seeds && is_ext {
                None
            } else {
                req.get(idx).copied()
            };
            clamped.push(clamp_param_seed(needs_rc, mode, seed_req));
        }
        seeds_out.push(clamped);
        rets_out.push(vec![
            StaticCard::Dynamic;
            reg.map_or(0, |r| r.results.len())
        ]);
    }
    (seeds_out, rets_out)
}

pub(crate) fn check_pre_reuse_dismantle(
    module: &ZirModule,
    live: &[LiveState],
    rid: RegionId,
    nid: NodeId,
    pre: &[RcOp],
    in_par: bool,
    in_theta: bool,
) -> NodeElisionPlan {
    let mut el = NodeElisionPlan::default();
    if in_par {
        return el;
    }
    for &op in pre {
        match op {
            RcOp::TryReuse { from, target_node } if target_node == nid => {
                let st = live
                    .get(from.index())
                    .copied()
                    .unwrap_or(LiveState::dynamic());
                if st.is_provably_unique()
                    && !is_outer_in_theta(module, from, rid, in_theta)
                    && !has_dup_for(pre, from)
                {
                    el.unconditional_reuse = true;
                }
            }
            RcOp::DismantleTake { agg, .. } => {
                let st = live
                    .get(agg.index())
                    .copied()
                    .unwrap_or(LiveState::dynamic());
                if st.is_provably_unique()
                    && !is_outer_in_theta(module, agg, rid, in_theta)
                    && !has_dup_for(pre, agg)
                {
                    el.unconditional_dismantle = true;
                }
            }
            _ => {}
        }
    }
    el
}

pub(crate) fn snapshot_input_cards(
    module: &ZirModule,
    live: &[LiveState],
    rid: RegionId,
    ins: &[ValueId],
    modes: &[OwnershipMode],
    in_par: bool,
    in_theta: bool,
) -> Vec<StaticCard> {
    ins.iter()
        .enumerate()
        .map(|(idx, &v)| {
            let mode = modes.get(idx).copied().unwrap_or(OwnershipMode::Owned);
            if !value_needs_rc(module, v) {
                StaticCard::Scalar
            } else if mode == OwnershipMode::Borrowed {
                StaticCard::Borrowed
            } else {
                let st = live.get(v.index()).copied().unwrap_or(LiveState::dynamic());
                if st.is_provably_unique()
                    && !in_par
                    && !is_outer_in_theta(module, v, rid, in_theta)
                    && !dup_slot_in(ins, idx, v)
                {
                    StaticCard::Unique
                } else if st.is_provably_shared() {
                    StaticCard::KnownShared
                } else {
                    StaticCard::Dynamic
                }
            }
        })
        .collect()
}
