//! Bottom-up inner-`Theta` and `ElseHandle`-interior loop-invariant scalar
//! expression and guarded-load hoisting (`O(|V| + |E|)`).
//!
//! Hoists pure non-trapping scalar prims (including row-offset products `i * n`,
//! invariant array lengths, and invariant record/tuple projections) out of both
//! direct `Theta` bodies and `ElseHandle.body` subregions into the enclosing
//! parent region before the `Theta`, deduplicating identical hoisted prims. Also
//! hoists loop-invariant pure guarded scalar `ElseHandle` loads (such as
//! `a[i * n + k] else #outOfBounds -> 0.0` out of an inner `j` loop).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet, FxHashMap};
use zed_span::Span;
use zed_zir::{
    ElseArm, IdSpan, NodeId, NodeKind, PrimOp, Purity, RegionId, RegionKind, ValueId, ValueOrigin,
    ZirError, ZirModule, validate_module,
};

use crate::laws::clone::clone_region_tree;
use crate::laws::compact::compact_module;
use crate::laws::index::{ModuleIndex, RewriteBatch};
use crate::vectorize::types::is_guarded_scalar_load_else;
use crate::wave_o8_util::compute_region_preorder_and_crypto;

use super::super::signs::peel_load_param;
use super::super::util::{collect_external_values, collect_subtree_regions};
use super::super::{
    LoopEmit, LoopNestOptReport, append_theta_slot, emit_const_before, node_output_facts,
    set_node_io,
};

/// Hoists loop-invariant scalar expressions and guarded scalar loads out of
/// inner `Theta` loops (and their `ElseHandle.body` subregions) in place.
///
/// # Errors
/// Returns [`ZirError`] if `module` fails structural validation.
pub fn hoist_inner_loop_invariants(module: &mut ZirModule) -> Result<usize, ZirError> {
    validate_module(module)?;
    let mut rep = LoopNestOptReport::default();
    hoist_inner_invariants_in_place(module, &mut rep);
    if rep.inner_invariants_hoisted > 0 {
        validate_module(module)?;
    }
    Ok(rep.inner_invariants_hoisted)
}

pub(crate) fn hoist_inner_invariants_in_place(
    module: &mut ZirModule,
    report: &mut LoopNestOptReport,
) {
    let orig_regions = module.regions.len();
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let idx = ModuleIndex::build(module);
    let mut batch = RewriteBatch::new(module, usize::MAX);
    for parent_rid in preorder.into_iter().rev() {
        let nodes = module
            .regions
            .get(parent_rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for theta_nid in nodes {
            let Some(NodeKind::Theta { body: body_rid }) =
                module.nodes.get(theta_nid).map(|n| n.kind)
            else {
                continue;
            };
            if in_crypto.get(parent_rid.index()).copied().unwrap_or(false)
                || in_crypto.get(body_rid.index()).copied().unwrap_or(false)
            {
                continue;
            }
            let ctx = (parent_rid, theta_nid, body_rid);
            hoist_theta_invariants(module, &idx, orig_regions, &mut batch, ctx, report);
        }
    }
    if report.inner_invariants_hoisted > 0
        && let Ok(compacted) = compact_module(module, &mut batch)
    {
        *module = compacted;
    }
}

fn is_hoistable_scalar_prim(op: PrimOp) -> bool {
    use PrimOp as P;
    matches!(
        op,
        P::Add
            | P::Sub
            | P::Mul
            | P::Neg
            | P::Abs
            | P::BitAnd
            | P::BitOr
            | P::BitXor
            | P::BitNot
            | P::Shl
            | P::Shr
            | P::Eq
            | P::Ne
            | P::Lt
            | P::Le
            | P::Gt
            | P::Ge
            | P::And
            | P::Or
            | P::Not
            | P::Xor
            | P::ArrayLen
            | P::BytesLen
            | P::StrLen
            | P::RecordGet(_)
            | P::TupleGet(_)
            | P::CastToF64
    )
}

struct ThetaHoistState {
    ctx: (RegionId, NodeId, RegionId),
    subtree: FastHashSet<RegionId>,
    outer_of: FastHashMap<ValueId, ValueId>,
    body_of: FastHashMap<ValueId, ValueId>,
    prim_cse: FastHashMap<(PrimOp, Vec<ValueId>), (ValueId, ValueId)>,
    t_ins: Vec<ValueId>,
    t_outs: Vec<ValueId>,
    sp: Span,
    hoisted: usize,
}

impl ThetaHoistState {
    fn resolve_outer(
        &self,
        module: &ZirModule,
        eh_map: Option<&FastHashMap<ValueId, ValueId>>,
        v: ValueId,
    ) -> Option<ValueId> {
        let mut cur = peel_load_param(module, v);
        if let Some(em) = eh_map
            && let Some(&mapped) = em.get(&cur)
        {
            cur = peel_load_param(module, mapped);
        }
        if let Some(&ov) = self.outer_of.get(&cur) {
            return Some(ov);
        }
        let def = module.values.get(cur)?;
        if !self.subtree.contains(&def.region) {
            return Some(cur);
        }
        if let ValueOrigin::NodeOutput { node, .. } = def.origin
            && matches!(
                module.nodes.get(node).map(|n| n.kind),
                Some(NodeKind::Const(_))
            )
        {
            return Some(cur);
        }
        None
    }

    fn materialize_input(
        &mut self,
        module: &mut ZirModule,
        eh_map: Option<&FastHashMap<ValueId, ValueId>>,
        v: ValueId,
    ) -> Option<ValueId> {
        let cand = self.resolve_outer(module, eh_map, v)?;
        if !module
            .values
            .get(cand)
            .is_some_and(|d| self.subtree.contains(&d.region))
        {
            return Some(cand);
        }
        let cv = module
            .values
            .get(cand)
            .and_then(|d| match d.origin {
                ValueOrigin::NodeOutput { node, .. } => Some(node),
                _ => None,
            })
            .and_then(|n| match module.nodes.get(n)?.kind {
                NodeKind::Const(cid) => module.const_val(cid).cloned(),
                _ => None,
            })?;
        let fact = module.edge_fact(cand).cloned().unwrap_or_default();
        let ov = emit_const_before(module, self.ctx.0, self.ctx.1, cv, fact);
        self.outer_of.insert(cand, ov);
        Some(ov)
    }

    fn add_invariant_slot(
        &mut self,
        module: &mut ZirModule,
        batch: &mut RewriteBatch,
        outer_val: ValueId,
    ) -> ValueId {
        if let Some(&bp) = self.body_of.get(&outer_val) {
            return bp;
        }
        let fact = module.edge_fact(outer_val).cloned().unwrap_or_default();
        let bp = append_theta_slot(
            module,
            self.ctx,
            outer_val,
            &fact,
            (&mut self.t_ins, &mut self.t_outs),
        );
        if let Some(breg) = module.regions.get_mut(self.ctx.2) {
            breg.results.push(bp);
        }
        batch
            .subst
            .resize(batch.subst.len().max(module.values.len()), None);
        self.outer_of.insert(bp, outer_val);
        self.body_of.insert(outer_val, bp);
        bp
    }
}

fn hoist_theta_invariants(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    orig_regions: usize,
    batch: &mut RewriteBatch,
    ctx: (RegionId, NodeId, RegionId),
    report: &mut LoopNestOptReport,
) {
    let (_, theta_nid, body_rid) = ctx;
    let t_ins = module.node_inputs(theta_nid).unwrap_or(&[]).to_vec();
    let t_outs = module.node_outputs(theta_nid).unwrap_or(&[]).to_vec();
    let Some((params, results, body_nodes)) = module
        .regions
        .get(body_rid)
        .map(|r| (r.params.clone(), r.results.clone(), r.nodes.clone()))
    else {
        return;
    };
    let (mut outer_of, mut body_of) = (FastHashMap::default(), FastHashMap::default());
    for ((&bp, &init_v), &next_v) in params.iter().zip(&t_ins).zip(results.iter().skip(1)) {
        if peel_load_param(module, next_v) == bp {
            outer_of.insert(bp, init_v);
            body_of.insert(init_v, bp);
        }
    }
    let mut st = ThetaHoistState {
        ctx,
        subtree: collect_subtree_regions(module, body_rid),
        outer_of,
        body_of,
        prim_cse: FastHashMap::default(),
        t_ins,
        t_outs,
        sp: module.node_span(theta_nid).unwrap_or_else(Span::synthetic),
        hoisted: 0,
    };

    for nid in body_nodes {
        match module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Prim(op)) if is_hoistable_scalar_prim(op) => {
                try_hoist_prim(module, batch, &mut st, None, nid, op);
            }
            Some(NodeKind::ElseHandle { body: eh_body, .. }) => {
                if !try_hoist_guarded_load(module, idx, orig_regions, batch, &mut st, nid) {
                    hoist_else_body_prims(module, batch, &mut st, nid, eh_body);
                }
            }
            _ => {}
        }
    }
    if st.hoisted > 0 {
        set_node_io(module, theta_nid, &st.t_ins, &st.t_outs);
        report.inner_invariants_hoisted += st.hoisted;
    }
}

fn try_hoist_prim(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    st: &mut ThetaHoistState,
    eh_map: Option<&FastHashMap<ValueId, ValueId>>,
    nid: NodeId,
    op: PrimOp,
) {
    let Some((out_v, fact)) = module
        .node_outputs(nid)
        .and_then(|outs| (outs.len() == 1).then(|| outs[0]))
        .and_then(|v| module.edge_fact(v).cloned().map(|f| (v, f)))
    else {
        return;
    };
    if fact.purity == Purity::Impure || fact.needs_rc() {
        return;
    }
    let ins = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    if ins.is_empty()
        || !ins
            .iter()
            .all(|&v| st.resolve_outer(module, eh_map, v).is_some())
    {
        return;
    }
    let Some(outer_ins) = ins
        .into_iter()
        .map(|v| st.materialize_input(module, eh_map, v))
        .collect::<Option<Vec<_>>>()
    else {
        return;
    };
    let (outer_v, body_v) = if let Some(&pair) = st.prim_cse.get(&(op, outer_ins.clone())) {
        pair
    } else {
        let ov = LoopEmit::new(module, batch, st.sp).prim(
            st.ctx.0,
            Some(st.ctx.1),
            op,
            &outer_ins,
            fact,
        );
        let bv = st.add_invariant_slot(module, batch, ov);
        st.prim_cse.insert((op, outer_ins), (ov, bv));
        (ov, bv)
    };
    st.outer_of.insert(out_v, outer_v);
    batch.substitute(out_v, body_v);
    batch.mark_dead(nid);
    st.hoisted += 1;
}

fn hoist_else_body_prims(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    st: &mut ThetaHoistState,
    eh_nid: NodeId,
    eh_body: RegionId,
) {
    let eh_ins = module.node_inputs(eh_nid).unwrap_or(&[]).to_vec();
    let Some((eh_params, eh_nodes)) = module
        .regions
        .get(eh_body)
        .map(|r| (r.params.clone(), r.nodes.clone()))
    else {
        return;
    };
    let eh_map: FastHashMap<ValueId, ValueId> = eh_params.into_iter().zip(eh_ins).collect();
    for enid in eh_nodes {
        if let Some(NodeKind::Prim(op)) = module.nodes.get(enid).map(|n| n.kind)
            && is_hoistable_scalar_prim(op)
        {
            try_hoist_prim(module, batch, st, Some(&eh_map), enid, op);
        }
    }
}

fn clone_else_handle_to_outer(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    st: &ThetaHoistState,
    nid: NodeId,
    (body, arm_list, default_arm): (RegionId, &[ElseArm], Option<RegionId>),
    (outer_ins, ext_map): (&[ValueId], &FxHashMap<ValueId, ValueId>),
) -> Option<ValueId> {
    let new_body = clone_region_tree(batch, module, idx, body, RegionKind::ElseBody, ext_map);
    let mut new_arms_vec = Vec::with_capacity(arm_list.len());
    for arm in arm_list {
        let h = clone_region_tree(
            batch,
            module,
            idx,
            arm.handler,
            RegionKind::ElseHandler,
            ext_map,
        );
        new_arms_vec.push(ElseArm {
            atom: arm.atom,
            handler: h,
        });
    }
    let new_def = default_arm
        .map(|d| clone_region_tree(batch, module, idx, d, RegionKind::ElseHandler, ext_map));
    let arm_start = module.else_arm_pool.len() as u32;
    let arm_len = new_arms_vec.len() as u32;
    module.else_arm_pool.extend(new_arms_vec);
    let kind = NodeKind::ElseHandle {
        body: new_body,
        arms: IdSpan::new(arm_start, arm_len),
        default_arm: new_def,
    };
    let ofacts = node_output_facts(module, nid);
    let (_, new_outs) = batch.emit_node(
        module,
        st.ctx.0,
        Some(st.ctx.1),
        kind,
        outer_ins,
        &ofacts,
        st.sp,
    );
    new_outs.first().copied()
}

fn try_hoist_guarded_load(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    orig_regions: usize,
    batch: &mut RewriteBatch,
    st: &mut ThetaHoistState,
    nid: NodeId,
) -> bool {
    hoist_guarded_load_opt(module, idx, orig_regions, batch, st, nid).is_some()
}

fn hoist_guarded_load_opt(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    orig_regions: usize,
    batch: &mut RewriteBatch,
    st: &mut ThetaHoistState,
    nid: NodeId,
) -> Option<()> {
    if !is_guarded_scalar_load_else(module, nid) {
        return None;
    }
    let Some((
        &[out_v],
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        },
    )) = module
        .node_outputs(nid)
        .zip(module.nodes.get(nid).map(|n| n.kind))
    else {
        return None;
    };
    if module
        .edge_fact(out_v)
        .is_none_or(|f| f.purity == Purity::Impure || f.needs_rc())
    {
        return None;
    }
    if body.index() >= orig_regions {
        return None;
    }
    let ins = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let arm_list: Vec<ElseArm> = module.else_arms(arms).unwrap_or(&[]).to_vec();
    let mut exts = collect_external_values(module, body);
    for a in &arm_list {
        exts.extend(collect_external_values(module, a.handler));
    }
    if let Some(d) = default_arm {
        exts.extend(collect_external_values(module, d));
    }
    if !ins
        .iter()
        .chain(exts.iter())
        .all(|&v| st.resolve_outer(module, None, v).is_some())
    {
        return None;
    }
    let outer_ins = ins
        .into_iter()
        .map(|v| st.materialize_input(module, None, v))
        .collect::<Option<Vec<_>>>()?;
    let ext_map: FxHashMap<ValueId, ValueId> = exts
        .into_iter()
        .filter_map(|v| Some((v, st.materialize_input(module, None, v)?)))
        .collect();
    clone_else_handle_to_outer(
        module,
        idx,
        batch,
        st,
        nid,
        (body, &arm_list, default_arm),
        (&outer_ins, &ext_map),
    )
    .map(|outer_v| {
        let body_v = st.add_invariant_slot(module, batch, outer_v);
        st.outer_of.insert(out_v, outer_v);
        batch.substitute(out_v, body_v);
        batch.mark_dead(nid);
        st.hoisted += 1;
    })
}
