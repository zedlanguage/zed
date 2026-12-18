//! Strictly iterative `O(V + E)` `Theta` and `Gamma` tuple scalarization for
//! reverse-mode AD ZIR (`optimize_ad_module`).
//!
//! Unboxes loop-carried `Tuple` slots in `Theta` (including write-only slots
//! whose loop parameter is unused or only projected via `TupleGet`) and
//! branch-result `Tuple` slots in `Gamma` into direct scalar parameters/results
//! so differentiated loops keep primal and adjoint `f64` values in registers
//! with zero per-iteration `TupleMake` heap allocations. Preserves all
//! `FuncId`s, function signatures, strict IEEE-754 semantics, and `@cryptosafe`
//! regions.

#![forbid(unsafe_code)]

#[path = "scalarize_emit.rs"]
mod scalarize_emit;

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_zir::{
    FuncId, IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirError, ZirModule,
    ZirType,
};

use self::scalarize_emit::{copy_scalarized_node, expand_tuple_results};
use crate::ad_opt::AdOptStats;
use crate::ad_opt::rebuild::{AdBuilder, CopyJob, region_param_specs};
use crate::ad_opt::rebuild_par::build_par_fork_plan_index;

const MAX_SCALARIZE_ARITY: usize = 16;

pub(super) struct ScalarizePlan {
    pub(super) theta_slots: FastHashMap<NodeId, Vec<Option<Vec<ZirType>>>>,
    pub(super) theta_bodies: FastHashMap<RegionId, Vec<Option<Vec<ZirType>>>>,
    pub(super) gamma_outs: FastHashMap<NodeId, Vec<Option<Vec<ZirType>>>>,
    pub(super) gamma_branches: FastHashMap<RegionId, Vec<Option<Vec<ZirType>>>>,
    pub(super) elems_unboxed: usize,
}

impl ScalarizePlan {
    fn is_empty(&self) -> bool {
        self.theta_slots.is_empty() && self.gamma_outs.is_empty()
    }
}

/// Scalarizes eligible `Theta` loop-carried tuples and `Gamma` result tuples in
/// `src`. Returns `None` without rebuilding when no tuple slot qualifies.
pub(super) fn scalarize_module_tuples(
    src: &ZirModule,
    topo_orders: &[Vec<NodeId>],
    crypto_regs: &[bool],
    stats: &mut AdOptStats,
) -> Option<ZirModule> {
    let plan = analyze_scalarizable_tuples(src, crypto_regs);
    if plan.is_empty() {
        return None;
    }
    let out = rebuild_scalarized(src, topo_orders, crypto_regs, &plan).ok()?;
    stats.tuple_projections_folded += plan.elems_unboxed;
    Some(out)
}

struct TupleUseProfile {
    has_tuple_get: Vec<bool>,
    has_other_use: Vec<bool>,
}

impl TupleUseProfile {
    fn tg_only(&self, val: ValueId) -> bool {
        self.has_tuple_get
            .get(val.index())
            .copied()
            .unwrap_or(false)
            && !self.has_other_use.get(val.index()).copied().unwrap_or(true)
    }

    fn no_other_use(&self, val: ValueId) -> bool {
        !self.has_other_use.get(val.index()).copied().unwrap_or(true)
    }
}

fn compute_tuple_use_profile(src: &ZirModule) -> TupleUseProfile {
    let mut has_tuple_get = vec![false; src.values.len()];
    let mut has_other_use = vec![false; src.values.len()];
    for (_, reg) in src.regions.iter_enumerated() {
        for &rv in &reg.results {
            if let Some(slot) = has_other_use.get_mut(rv.index()) {
                *slot = true;
            }
        }
        for &nid in &reg.nodes {
            let kind = src.nodes.get(nid).map(|n| n.kind);
            let ins = src.node_inputs(nid).unwrap_or(&[]);
            if let Some(NodeKind::Prim(PrimOp::TupleGet(_))) = kind
                && ins.len() == 1
            {
                if let Some(slot) = has_tuple_get.get_mut(ins[0].index()) {
                    *slot = true;
                }
            } else {
                for &iv in ins {
                    if let Some(slot) = has_other_use.get_mut(iv.index()) {
                        *slot = true;
                    }
                }
            }
        }
    }
    TupleUseProfile {
        has_tuple_get,
        has_other_use,
    }
}

pub(super) fn tuple_make_inputs_matching<'a>(
    src: &'a ZirModule,
    rid: RegionId,
    val: ValueId,
    elem_tys: &[ZirType],
) -> Option<&'a [ValueId]> {
    let vdef = src.values.get(val)?;
    if vdef.region != rid {
        return None;
    }
    let ValueOrigin::NodeOutput {
        node,
        index: output_index,
    } = vdef.origin
    else {
        return None;
    };
    if output_index != 0 || src.nodes.get(node)?.kind != NodeKind::Prim(PrimOp::TupleMake) {
        return None;
    }
    let ins = src.node_inputs(node)?;
    if ins.len() != elem_tys.len() {
        return None;
    }
    let types_match = ins
        .iter()
        .zip(elem_tys)
        .all(|(&iv, et)| src.edge_fact(iv).is_some_and(|f| &f.ty == et));
    types_match.then_some(ins)
}

fn analyze_scalarizable_tuples(src: &ZirModule, crypto_regs: &[bool]) -> ScalarizePlan {
    let uses = compute_tuple_use_profile(src);
    let mut plan = ScalarizePlan {
        theta_slots: FastHashMap::default(),
        theta_bodies: FastHashMap::default(),
        gamma_outs: FastHashMap::default(),
        gamma_branches: FastHashMap::default(),
        elems_unboxed: 0,
    };
    for (rid, reg) in src.regions.iter_enumerated() {
        if crypto_regs.get(rid.index()).copied().unwrap_or(false) {
            continue;
        }
        for &nid in &reg.nodes {
            let kind = src.nodes.as_slice()[nid.index()].kind;
            match kind {
                NodeKind::Theta { body }
                    if !crypto_regs.get(body.index()).copied().unwrap_or(false) =>
                {
                    analyze_theta(src, nid, body, &uses, &mut plan);
                }
                NodeKind::Gamma { branches } => {
                    analyze_gamma(src, nid, branches, crypto_regs, &uses, &mut plan);
                }
                _ => {}
            }
        }
    }
    plan
}

fn analyze_theta(
    src: &ZirModule,
    nid: NodeId,
    body: RegionId,
    uses: &TupleUseProfile,
    plan: &mut ScalarizePlan,
) {
    let breg = &src.regions.as_slice()[body.index()];
    let ins = src.node_inputs(nid).unwrap_or(&[]);
    let outs = src.node_outputs(nid).unwrap_or(&[]);
    let k = ins.len();
    if outs.len() != k || breg.params.len() != k || breg.results.len() != k + 1 {
        return;
    }
    let mut slots: Vec<Option<Vec<ZirType>>> = vec![None; k];
    let mut any = false;
    for s in 0..k {
        let p = breg.params[s];
        if !uses.no_other_use(p) {
            continue;
        }
        let Some(ZirType::Tuple(elem_tys)) = src.edge_fact(p).map(|f| &f.ty) else {
            continue;
        };
        if !(2..=MAX_SCALARIZE_ARITY).contains(&elem_tys.len()) {
            continue;
        }
        let tup_ty = ZirType::Tuple(elem_tys.clone());
        let same_ends = [ins[s], outs[s], breg.results[s + 1]]
            .iter()
            .all(|&v| src.edge_fact(v).is_some_and(|f| f.ty == tup_ty));
        if same_ends
            && tuple_make_inputs_matching(src, body, breg.results[s + 1], elem_tys).is_some()
        {
            plan.elems_unboxed += elem_tys.len();
            slots[s] = Some(elem_tys.clone());
            any = true;
        }
    }
    if any {
        plan.theta_bodies.insert(body, slots.clone());
        plan.theta_slots.insert(nid, slots);
    }
}

fn analyze_gamma(
    src: &ZirModule,
    nid: NodeId,
    branches: IdSpan,
    crypto_regs: &[bool],
    uses: &TupleUseProfile,
    plan: &mut ScalarizePlan,
) {
    let brs = src.gamma_branches(branches).unwrap_or(&[]);
    if brs.is_empty()
        || brs
            .iter()
            .any(|b| crypto_regs.get(b.index()).copied().unwrap_or(false))
    {
        return;
    }
    let outs = src.node_outputs(nid).unwrap_or(&[]);
    let mut slot_specs: Vec<Option<Vec<ZirType>>> = vec![None; outs.len()];
    let mut any = false;
    for (s, &ov) in outs.iter().enumerate() {
        if !uses.tg_only(ov) {
            continue;
        }
        let Some(ZirType::Tuple(elem_tys)) = src.edge_fact(ov).map(|f| &f.ty) else {
            continue;
        };
        if !(2..=MAX_SCALARIZE_ARITY).contains(&elem_tys.len()) {
            continue;
        }
        let all_br_make = brs.iter().all(|&br| {
            src.regions
                .get(br)
                .and_then(|r| r.results.get(s))
                .is_some_and(|&rv| tuple_make_inputs_matching(src, br, rv, elem_tys).is_some())
        });
        if all_br_make {
            plan.elems_unboxed += elem_tys.len();
            slot_specs[s] = Some(elem_tys.clone());
            any = true;
        }
    }
    if any {
        for &br in brs {
            plan.gamma_branches.insert(br, slot_specs.clone());
        }
        plan.gamma_outs.insert(nid, slot_specs);
    }
}

pub(super) struct ScalarizeCtx<'a> {
    pub(super) src: &'a ZirModule,
    pub(super) topo_orders: &'a [Vec<NodeId>],
    pub(super) crypto_regs: &'a [bool],
    pub(super) plan: &'a ScalarizePlan,
    pub(super) par_fork_plan_idx: FastHashMap<NodeId, usize>,
    pub(super) val_map: FastHashMap<ValueId, ValueId>,
    pub(super) unboxed_elems: FastHashMap<ValueId, Vec<ValueId>>,
    pub(super) worklist: Vec<CopyJob>,
}

fn rebuild_scalarized(
    src: &ZirModule,
    topo_orders: &[Vec<NodeId>],
    crypto_regs: &[bool],
    plan: &ScalarizePlan,
) -> Result<ZirModule, ZirError> {
    let mut b = AdBuilder::new();
    let par_fork_plan_idx = build_par_fork_plan_index(src);
    let mut ctx = ScalarizeCtx {
        src,
        topo_orders,
        crypto_regs,
        plan,
        par_fork_plan_idx,
        val_map: FastHashMap::default(),
        unboxed_elems: FastHashMap::default(),
        worklist: Vec::with_capacity(src.regions.len()),
    };
    for (_, fdef) in src.funcs.iter_enumerated() {
        let specs = region_param_specs(src, fdef.body);
        let (_, dst_body, dst_params) =
            b.begin_function(fdef.name, &specs, fdef.exported, fdef.span);
        ctx.worklist.push(CopyJob {
            orig_rid: fdef.body,
            dst_rid: dst_body,
            dst_params,
        });
    }
    if let Some(entry) = src.entry {
        b.set_entry(entry);
    }
    let id_map: Vec<FuncId> = (0..src.funcs.len())
        .map(|i| FuncId(u32::try_from(i).unwrap_or(u32::MAX)))
        .collect();
    b.inner.copy_linalg_ad_metadata(src, &id_map);
    b.inner.copy_module_tags(src);
    for tag in &src.intrinsics {
        b.inner.record_intrinsic(tag.func, tag.id);
    }
    while let Some(job) = ctx.worklist.pop() {
        copy_scalarized_region(&mut ctx, &mut b, job);
    }
    b.finish()
}

fn copy_scalarized_region(ctx: &mut ScalarizeCtx<'_>, b: &mut AdBuilder, job: CopyJob) {
    let orig_reg = &ctx.src.regions.as_slice()[job.orig_rid.index()];
    if let Some(slots) = ctx.plan.theta_bodies.get(&job.orig_rid) {
        let mut dp_idx = 0usize;
        for (&op, slot) in orig_reg.params.iter().zip(slots.iter()) {
            if let Some(etys) = slot {
                let elems = job.dst_params[dp_idx..dp_idx + etys.len()].to_vec();
                ctx.unboxed_elems.insert(op, elems);
                dp_idx += etys.len();
            } else {
                ctx.val_map.insert(op, job.dst_params[dp_idx]);
                dp_idx += 1;
            }
        }
    } else {
        for (&op, &dp) in orig_reg.params.iter().zip(job.dst_params.iter()) {
            ctx.val_map.insert(op, dp);
        }
    }
    let nodes = ctx
        .topo_orders
        .get(job.orig_rid.index())
        .map_or(orig_reg.nodes.as_slice(), Vec::as_slice);
    let is_crypto = ctx
        .crypto_regs
        .get(job.orig_rid.index())
        .copied()
        .unwrap_or(false);
    for &nid in nodes {
        copy_scalarized_node(ctx, b, job.dst_rid, nid, is_crypto);
    }
    let dst_res = build_region_results(ctx, job.orig_rid, &orig_reg.results);
    b.set_region_results(job.dst_rid, &dst_res);
}

fn build_region_results(
    ctx: &ScalarizeCtx<'_>,
    orig_rid: RegionId,
    orig_results: &[ValueId],
) -> Vec<ValueId> {
    if let Some(slots) = ctx.plan.theta_bodies.get(&orig_rid) {
        let mut out = Vec::with_capacity(orig_results.len());
        if let Some(&cond) = orig_results.first() {
            out.push(ctx.val_map[&cond]);
        }
        expand_tuple_results(ctx, orig_rid, &orig_results[1..], slots, &mut out);
        return out;
    }
    if let Some(slots) = ctx.plan.gamma_branches.get(&orig_rid) {
        let mut out = Vec::with_capacity(orig_results.len());
        expand_tuple_results(ctx, orig_rid, orig_results, slots, &mut out);
        return out;
    }
    orig_results.iter().map(|v| ctx.val_map[v]).collect()
}
