//! `SharePlan` integration for Cranelift SSA codegen.
//!
//! Connects [`zed_zir::analyze_share`] + [`zed_zir::verify_share_plan`] to
//! Cranelift lowering so that:
//! - Proven thread-local heap values (`RcKind::NonAtomic`) emit zero-overhead
//!   `zed_rt_inc_rc` / `zed_rt_dec_rc` calls and zero promotions.
//! - Shared heap values (`RcKind::Atomic`) emit `zed_rt_inc_rc_atomic` /
//!   `zed_rt_dec_rc_atomic`.
//! - Every verified [`zed_zir::PromoteSite`] emits `zed_rt_promote_rc_atomic` before the
//!   value crosses a parallel node/region/function, shared closure capture, or
//!   inter-thread port channel boundary.

use cranelift_codegen::ir::{InstBuilder, Value, condcodes::IntCC};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, PromoteKind, RcKind, RegionId, ShareError, ShareMode,
    SharePlan, ShareRoots, ShareStats, ValueId, ValueOrigin, ZirModule, analyze_share,
    verify_share_plan,
};

use crate::CodegenError;
use crate::abi_map::{RtSymbols, box_to_word};
use crate::ssa_lower::FuncLowerCtx;

const SCAN_STRAT_BLELLOCH_PAR: i64 = 2;

/// Derives default [`ShareRoots`] from `zir`, seeding inter-thread ports and
/// any `#parallel` Blelloch [`PrimOp::PrefixScan`] nodes as parallel roots.
#[must_use]
pub fn derive_share_roots(zir: &ZirModule) -> ShareRoots {
    let mut roots = ShareRoots::new();
    for (nid, node) in zir.nodes.iter_enumerated() {
        if matches!(node.kind, NodeKind::Prim(PrimOp::PrefixScan))
            && is_parallel_scan_node(zir, nid)
        {
            roots.parallel_nodes.insert(nid);
        }
    }
    roots
}

fn is_parallel_scan_node(zir: &ZirModule, nid: NodeId) -> bool {
    if let Some(&flags_vid) = zir.node_inputs(nid).and_then(|ins| ins.get(1))
        && let Some(vdef) = zir.values.get(flags_vid)
        && let ValueOrigin::NodeOutput { node: cnid, .. } = vdef.origin
        && let Some(NodeKind::Const(cid)) = zir.nodes.get(cnid).map(|n| n.kind)
        && let Some(ConstVal::Int(flags)) = zir.consts.get(cid)
    {
        return flags
            .as_small()
            .is_some_and(|v| ((v >> 2) & 3) == SCAN_STRAT_BLELLOCH_PAR);
    }
    false
}

/// Returns `true` iff `roots` and `zir` contain zero parallel or inter-thread
/// sharing roots (making `ShareMode::Local` fallback strictly single-threaded).
#[must_use]
pub fn has_no_sharing_roots(zir: &ZirModule, roots: &ShareRoots) -> bool {
    roots.parallel_regions.is_empty()
        && roots.parallel_nodes.is_empty()
        && roots.parallel_funcs.is_empty()
        && roots.shared_values.is_empty()
        && !roots.exported_may_run_parallel
        && (!roots.ports_share_values
            || !zir
                .nodes
                .iter_enumerated()
                .any(|(_, n)| matches!(n.kind, NodeKind::PortCall { .. })))
        && !zir.nodes.iter_enumerated().any(|(_, n)| {
            matches!(
                n.kind,
                NodeKind::ParBool {
                    full_scan: false,
                    ..
                } | NodeKind::ParFork {
                    fork_mode: zed_zir::ForkMode::Always | zed_zir::ForkMode::Guarded,
                    ..
                } | NodeKind::DagSchedule {
                    fork_mode: zed_zir::ForkMode::Always | zed_zir::ForkMode::Guarded,
                    ..
                }
            )
        })
}

/// Runs [`analyze_share`] followed by independent [`verify_share_plan`] validation.
pub fn analyze_and_verify_share_plan(
    zir: &ZirModule,
    roots: &ShareRoots,
) -> Result<SharePlan, CodegenError> {
    let plan = analyze_share(zir, roots)?;
    verify_share_plan(zir, roots, &plan)?;
    Ok(plan)
}

/// Indexed view of a verified [`SharePlan`] for `O(1)` codegen lookup.
#[derive(Debug)]
pub(crate) struct ShareLowerIndex {
    plan: SharePlan,
    stats: ShareStats,
    promote_before_node: FastHashMap<NodeId, Vec<ValueId>>,
    port_payloads: FastHashSet<ValueId>,
    promote_at_region_exit: FastHashMap<RegionId, Vec<ValueId>>,
}

impl ShareLowerIndex {
    /// Builds and verifies a [`ShareLowerIndex`] using explicit `override_roots`
    /// or [`derive_share_roots`] when `None`.
    pub(crate) fn build(
        zir: &ZirModule,
        override_roots: Option<&ShareRoots>,
        strict_zir: bool,
    ) -> Result<Self, CodegenError> {
        let derived;
        let roots = match override_roots {
            Some(r) => r,
            None => {
                derived = derive_share_roots(zir);
                &derived
            }
        };
        let plan = match analyze_and_verify_share_plan(zir, roots) {
            Ok(plan) => plan,
            Err(CodegenError::InvalidSharePlan(ShareError::InvalidZir(_)))
                if !strict_zir && has_no_sharing_roots(zir, roots) =>
            {
                return Ok(Self::fallback_local(zir));
            }
            Err(err) => return Err(err),
        };
        let stats = plan.stats(zir);
        let mut promote_before_node: FastHashMap<NodeId, Vec<ValueId>> = FastHashMap::default();
        let mut promote_at_region_exit: FastHashMap<RegionId, Vec<ValueId>> =
            FastHashMap::default();
        let mut seen_before_node: FastHashSet<(NodeId, ValueId)> = FastHashSet::default();
        let mut seen_at_region_exit: FastHashSet<(RegionId, ValueId)> = FastHashSet::default();
        let mut port_payloads = FastHashSet::default();
        for site in &plan.promote_to_atomic {
            if site.kind == PromoteKind::PortChannelEscape {
                port_payloads.insert(site.value);
                continue;
            }
            if let Some(nid) = site.node {
                if seen_before_node.insert((nid, site.value)) {
                    promote_before_node.entry(nid).or_default().push(site.value);
                }
            } else if seen_at_region_exit.insert((site.region, site.value)) {
                promote_at_region_exit
                    .entry(site.region)
                    .or_default()
                    .push(site.value);
            }
        }
        Ok(Self {
            plan,
            stats,
            port_payloads,
            promote_before_node,
            promote_at_region_exit,
        })
    }

    fn fallback_local(zir: &ZirModule) -> Self {
        let mut value_modes = DenseMap::with_capacity(zir.values.len());
        for (vid, _) in zir.values.iter_enumerated() {
            value_modes.insert(vid, ShareMode::Local);
        }
        let mut region_parallel = DenseMap::with_capacity(zir.regions.len());
        for (rid, _) in zir.regions.iter_enumerated() {
            region_parallel.insert(rid, false);
        }
        let plan = SharePlan {
            value_modes,
            func_summaries: DenseMap::new(),
            region_parallel,
            promote_to_atomic: Vec::new(),
            digest: zed_hash::Digest::ZERO,
        };
        let stats = plan.stats(zir);
        Self {
            plan,
            stats,
            port_payloads: FastHashSet::default(),
            promote_before_node: FastHashMap::default(),
            promote_at_region_exit: FastHashMap::default(),
        }
    }

    #[inline]
    pub(crate) fn is_atomic(&self, zir: &ZirModule, vid: ValueId) -> bool {
        self.plan.rc_kind(zir, vid) == RcKind::Atomic
    }

    #[inline]
    pub(crate) fn value_is_shared(&self, vid: ValueId) -> bool {
        self.plan.value_mode(vid).is_shared()
    }

    #[inline]
    pub(crate) fn is_region_parallel(&self, rid: RegionId) -> bool {
        self.plan.is_region_parallel(rid)
    }

    #[inline]
    pub(crate) fn rc_inc_for_flag(&self, rt: &RtSymbols, atomic: bool) -> ClifFuncId {
        if atomic { rt.inc_rc_atomic } else { rt.inc_rc }
    }

    #[inline]
    pub(crate) fn rc_dec_for_flag(&self, rt: &RtSymbols, atomic: bool) -> ClifFuncId {
        if atomic { rt.dec_rc_atomic } else { rt.dec_rc }
    }

    #[inline]
    pub(crate) fn rc_inc_sym(&self, zir: &ZirModule, rt: &RtSymbols, vid: ValueId) -> ClifFuncId {
        self.rc_inc_for_flag(rt, self.is_atomic(zir, vid))
    }

    #[inline]
    pub(crate) fn rc_dec_sym(&self, zir: &ZirModule, rt: &RtSymbols, vid: ValueId) -> ClifFuncId {
        self.rc_dec_for_flag(rt, self.is_atomic(zir, vid))
    }

    #[inline]
    pub(crate) fn has_node_promotions(&self, nid: NodeId) -> bool {
        self.promote_before_node.contains_key(&nid)
    }

    #[inline]
    pub(crate) fn has_region_exit_promotions(&self, rid: RegionId) -> bool {
        self.promote_at_region_exit.contains_key(&rid)
    }

    pub(crate) fn into_plan_and_stats(self) -> (SharePlan, ShareStats) {
        (self.plan, self.stats)
    }
}

/// Emits the unconditional promotions attached to `nid`.
pub(crate) fn emit_node_promotions<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, nid: NodeId) {
    let Some(vids) = fl.mctx.share.promote_before_node.get(&nid).cloned() else {
        return;
    };
    emit_promote_vids(fl, &vids);
}

/// A synchronous host call borrows its operands. Only a successful push or sync
/// needs its planned port escapes promoted before the caller releases them.
pub(crate) fn emit_port_promotions<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    result_tag: Value,
) {
    let payloads: Vec<_> = inputs
        .iter()
        .skip(1)
        .copied()
        .filter(|v| fl.mctx.share.port_payloads.contains(v))
        .collect();
    if payloads.is_empty() {
        return;
    }
    let promote = fl.builder.create_block();
    let done = fl.builder.create_block();
    let failed = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::Equal, result_tag, zed_rt::tag::ATOM as i64);
    fl.builder.ins().brif(failed, done, &[], promote, &[]);
    fl.builder.switch_to_block(promote);
    fl.builder.seal_block(promote);
    emit_promote_vids(fl, &payloads);
    fl.builder.ins().jump(done, &[]);
    fl.builder.switch_to_block(done);
    fl.builder.seal_block(done);
}

/// Emits `zed_rt_promote_rc_atomic` for region-exit outer-capture promotions.
pub(crate) fn emit_region_exit_promotions<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
) {
    let Some(vids) = fl.mctx.share.promote_at_region_exit.get(&rid).cloned() else {
        return;
    };
    emit_promote_vids(fl, &vids);
}

fn emit_promote_vids<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, vids: &[ValueId]) {
    let mut callee: Option<cranelift_codegen::ir::FuncRef> = None;
    for &vid in vids {
        let Some(&val) = fl.val_map.get(vid) else {
            continue;
        };
        let (wt, wp) = box_to_word(&mut fl.builder, val);
        let func_ref = *callee.get_or_insert_with(|| {
            fl.mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.promote_rc_atomic, fl.builder.func)
        });
        fl.builder.ins().call(func_ref, &[fl.ctx_val, wt, wp]);
    }
}
