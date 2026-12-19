//! Deterministic 4x inner-`Theta` unrolling / blocking for dense numeric and array loops
//! (`100% #![forbid(unsafe_code)]`, strictly `O(|V| + |E|)`).
//!
//! Transforms pure innermost counted `Theta` loops with unit-stride `i' = i + 1` and
//! loop-invariant upper bound `i' < limit` into:
//! - a `limit > 3 && i_init < limit - 3` guard,
//! - a 4x-unrolled main `Theta` executing 4 sequential iterations per backedge (exact
//!   left-to-right IEEE-754 order with zero floating-point reassociation), and
//! - a `i_after < limit` guarded scalar tail `Theta` for the remaining `0..3` trips.
//!
//! Strictly preserves `@cryptosafe` isolation, `@fuel`, failure-atom semantics, and
//! bit-identical 4-way differential parity (`zed-kernel == JIT == stripped AOT ELF`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FxHashMap;
use zed_span::Span;
use zed_zir::{
    EdgeFact, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ValueOrigin, ZirError,
    ZirModule, ZirType, validate_module,
};

use crate::laws::clone::{clone_region_tree, inline_region_filtered_with_map, set_region_results};
use crate::laws::compact::compact_module;
use crate::laws::index::{ModuleIndex, RewriteBatch};
use crate::wave_o8_util::compute_region_preorder_and_crypto;

use super::signs::{is_exact_int_carrier, is_float_carrier, is_unit_increment_of, peel_load_param};
use super::util::{push_owned_child_regions, region_subtree_is_pure};
use super::{LoopEmit, LoopNestOptReport, node_output_facts};

/// Unroll factor for pure innermost counted `Theta` loops.
pub const INNER_UNROLL_FACTOR: usize = 4;

/// Maximum full-subtree `ThetaBody` node count eligible for 4x unrolling (keeps AOT ELF `< 1 MB`).
const MAX_UNROLL_BODY_NODES: usize = 36;

/// Tighter full-subtree `ThetaBody` node cap for large multi-file modules (`> 2048` nodes).
const LARGE_MODULE_UNROLL_BODY_NODES: usize = 18;

/// Maximum owned subregions inside an unrolled `ThetaBody` (prevents 6x duplication of branchy loops).
const MAX_UNROLL_SUBREGIONS: usize = 4;

/// Module size threshold above which tighter unroll expansion caps apply.
const LARGE_MODULE_NODE_CAP: usize = 2048;

/// Module-wide net ZIR node expansion budget across all 4x-unrolled loops.
const MAX_UNROLL_EXPANDED_NODES_PER_MODULE: usize = 512;

/// Tighter module-wide net ZIR node expansion budget for large multi-file modules.
const LARGE_MODULE_UNROLL_EXPANDED_NODES: usize = 96;

struct UnrollCand {
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
    body_nodes: usize,
    iv_slot: usize,
    limit_outer: ValueId,
    limit_fact: EdgeFact,
}

/// Unrolls eligible pure innermost counted `Theta` loops by 4x across `module` in place.
///
/// # Errors
/// Returns [`ZirError`] if `module` fails structural validation.
pub fn unroll_inner_counted_thetas(module: &mut ZirModule) -> Result<usize, ZirError> {
    validate_module(module)?;
    let mut rep = LoopNestOptReport::default();
    unroll_inner_in_place(module, &mut rep);
    if rep.inner_loops_unrolled > 0 {
        validate_module(module)?;
    }
    Ok(rep.inner_loops_unrolled)
}

pub(crate) fn unroll_inner_in_place(module: &mut ZirModule, report: &mut LoopNestOptReport) {
    let large_mod = module.nodes.len() > LARGE_MODULE_NODE_CAP;
    let body_cap = if large_mod {
        LARGE_MODULE_UNROLL_BODY_NODES
    } else {
        MAX_UNROLL_BODY_NODES
    };
    let expand_cap = if large_mod {
        LARGE_MODULE_UNROLL_EXPANDED_NODES
    } else {
        MAX_UNROLL_EXPANDED_NODES_PER_MODULE
    };
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let mut cands = Vec::new();
    for parent_rid in preorder {
        for &nid in module.regions.get(parent_rid).map_or(&[][..], |r| &r.nodes) {
            let Some(NodeKind::Theta { body }) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            let is_crypto = in_crypto.get(parent_rid.index()).copied().unwrap_or(false)
                || in_crypto.get(body.index()).copied().unwrap_or(false);
            if !is_crypto
                && let Some(c) = match_unroll_candidate(module, parent_rid, nid, body, body_cap)
            {
                cands.push(c);
            }
        }
    }
    if cands.is_empty() {
        return;
    }
    // Prioritize smallest tight numeric kernels deterministically under the module-wide budget.
    cands.sort_by_key(|c| (c.body_nodes, c.theta_nid));
    let idx = ModuleIndex::build(module);
    let mut batch = RewriteBatch::new(module, usize::MAX);
    let mut expanded_nodes = 0usize;
    for c in cands {
        let added = (INNER_UNROLL_FACTOR + 1).saturating_mul(c.body_nodes);
        if expanded_nodes.saturating_add(added) > expand_cap {
            continue;
        }
        rewrite_theta_unroll4(module, &idx, &mut batch, &c);
        expanded_nodes += added;
        report.inner_loops_unrolled += 1;
    }
    if report.inner_loops_unrolled > 0
        && let Ok(compacted) = compact_module(module, &mut batch)
    {
        *module = compacted;
    }
}

fn node_is_numeric_work(module: &ZirModule, nid: NodeId, kind: NodeKind) -> bool {
    match kind {
        NodeKind::Prim(
            PrimOp::ArrayGet
            | PrimOp::ArraySet
            | PrimOp::BytesGet
            | PrimOp::StrByteAt
            | PrimOp::Mul,
        ) => true,
        NodeKind::Prim(PrimOp::Add | PrimOp::Sub | PrimOp::Div | PrimOp::Neg | PrimOp::Abs) => {
            module
                .node_outputs(nid)
                .and_then(|outs| outs.first())
                .and_then(|&v| module.edge_fact(v))
                .is_some_and(|f| is_float_carrier(&f.ty))
        }
        _ => false,
    }
}

fn body_is_innermost_numeric(
    module: &ZirModule,
    body_rid: RegionId,
    body_cap: usize,
) -> Option<usize> {
    let (mut total_nodes, mut sub_regions, mut has_work) = (0usize, 0usize, false);
    let mut stack = vec![body_rid];
    while let Some(rid) = stack.pop() {
        sub_regions += 1;
        if sub_regions > MAX_UNROLL_SUBREGIONS {
            return None;
        }
        for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            total_nodes += 1;
            if total_nodes > body_cap {
                return None;
            }
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            if matches!(
                node.kind,
                NodeKind::Theta { .. }
                    | NodeKind::PortCall { .. }
                    | NodeKind::Apply { .. }
                    | NodeKind::Lambda { .. }
            ) {
                return None;
            }
            if node_is_numeric_work(module, nid, node.kind) {
                has_work = true;
            }
            push_owned_child_regions(module, node.kind, &mut stack);
        }
    }
    (has_work && total_nodes >= 3).then_some(total_nodes)
}

fn match_unroll_candidate(
    module: &ZirModule,
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
    body_cap: usize,
) -> Option<UnrollCand> {
    let body_nodes = body_is_innermost_numeric(module, body_rid, body_cap)?;
    if !region_subtree_is_pure(module, body_rid) {
        return None;
    }
    let breg = module.regions.get(body_rid)?;
    let theta_ins = module.node_inputs(theta_nid)?;
    let cont_v = *breg.results.first()?;
    let ValueOrigin::NodeOutput { node: cmp_nid, .. } = module.values.get(cont_v)?.origin else {
        return None;
    };
    let cmp_nd = module.nodes.get(cmp_nid)?;
    if cmp_nd.region != body_rid || cmp_nd.kind != NodeKind::Prim(PrimOp::Lt) {
        return None;
    }
    let &[lhs, rhs] = module.node_inputs(cmp_nid)? else {
        return None;
    };
    let iv_slot = breg.params.iter().enumerate().find_map(|(slot, &bp)| {
        let next_v = breg.results[1 + slot];
        let is_iv = module
            .edge_fact(bp)
            .is_some_and(|f| is_exact_int_carrier(&f.ty))
            && is_unit_increment_of(module, body_rid, bp, next_v)
            && next_v == lhs;
        is_iv.then_some(slot)
    })?;
    let limit_outer = resolve_invariant_limit(module, body_rid, breg, theta_ins, rhs)?;
    let limit_fact = module.edge_fact(limit_outer)?.clone();
    is_exact_int_carrier(&limit_fact.ty).then_some(UnrollCand {
        parent_rid,
        theta_nid,
        body_rid,
        body_nodes,
        iv_slot,
        limit_outer,
        limit_fact,
    })
}

fn resolve_invariant_limit(
    module: &ZirModule,
    body_rid: RegionId,
    breg: &zed_zir::Region,
    theta_ins: &[ValueId],
    rhs: ValueId,
) -> Option<ValueId> {
    let peeled = peel_load_param(module, rhs);
    if let Some(pos) = breg.params.iter().position(|&p| p == peeled) {
        let is_passthrough = peel_load_param(module, breg.results[1 + pos]) == peeled;
        return is_passthrough.then_some(theta_ins[pos]);
    }
    let def_reg = module.values.get(rhs)?.region;
    (def_reg != body_rid).then_some(rhs)
}

fn build_quad_theta_body(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    c: &UnrollCand,
    lim_m3: ValueId,
    sp: Span,
) -> RegionId {
    let (mut param_facts, mut orig_results) = (Vec::new(), Vec::new());
    if let Some(breg) = module.regions.get(c.body_rid) {
        param_facts.extend(
            breg.params
                .iter()
                .map(|&v| module.edge_fact(v).cloned().unwrap_or_default()),
        );
        orig_results.extend_from_slice(&breg.results[1..]);
    }
    let (quad_body, quad_params) = batch.create_region(module, RegionKind::ThetaBody, &param_facts);
    let mut state = quad_params;
    for _ in 0..INNER_UNROLL_FACTOR {
        let mut vmap = FxHashMap::default();
        inline_region_filtered_with_map(
            batch,
            module,
            idx,
            c.body_rid,
            quad_body,
            None,
            &state,
            &[],
            &[],
            &mut vmap,
        );
        state = orig_results
            .iter()
            .map(|&r| vmap.get(&r).copied().unwrap_or(r))
            .collect();
    }
    let cont4 = LoopEmit::new(module, batch, sp).prim(
        quad_body,
        None,
        PrimOp::Lt,
        &[state[c.iv_slot], lim_m3],
        EdgeFact::typed(ZirType::Bool),
    );
    let mut q_res = Vec::with_capacity(state.len() + 1);
    q_res.push(cont4);
    q_res.extend_from_slice(&state);
    set_region_results(module, quad_body, q_res);
    quad_body
}

fn build_quad_branch(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    c: &UnrollCand,
    lim_m3: ValueId,
    (theta_ins, out_facts): (&[ValueId], &[EdgeFact]),
    sp: Span,
) -> RegionId {
    let (br_quad, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    let quad_body = build_quad_theta_body(module, idx, batch, c, lim_m3, sp);
    let q_outs =
        LoopEmit::new(module, batch, sp).theta(br_quad, None, quad_body, theta_ins, out_facts);
    let has_tail = LoopEmit::new(module, batch, sp).prim(
        br_quad,
        None,
        PrimOp::Lt,
        &[q_outs[c.iv_slot], c.limit_outer],
        EdgeFact::typed(ZirType::Bool),
    );
    let (br_done, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    set_region_results(module, br_done, q_outs.clone());
    let (br_tail, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    let tail_body = clone_region_tree(
        batch,
        module,
        idx,
        c.body_rid,
        RegionKind::ThetaBody,
        &FxHashMap::default(),
    );
    let tail_outs =
        LoopEmit::new(module, batch, sp).theta(br_tail, None, tail_body, &q_outs, out_facts);
    set_region_results(module, br_tail, tail_outs);
    let quad_final = LoopEmit::new(module, batch, sp).gamma2(
        br_quad,
        None,
        (br_done, br_tail),
        &[has_tail],
        out_facts,
    );
    set_region_results(module, br_quad, quad_final);
    br_quad
}

fn rewrite_theta_unroll4(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    c: &UnrollCand,
) {
    let sp = module
        .node_span(c.theta_nid)
        .unwrap_or_else(Span::synthetic);
    let theta_ins = module.node_inputs(c.theta_nid).unwrap_or(&[]).to_vec();
    let theta_outs = module.node_outputs(c.theta_nid).unwrap_or(&[]).to_vec();
    let out_facts = node_output_facts(module, c.theta_nid);

    let (lim_m3, can_quad) = emit_unroll_preloop_guard(module, batch, c, theta_ins[c.iv_slot], sp);

    // False branch (`0..3` trips): cloned original scalar `Theta`.
    let br_scalar =
        emit_scalar_theta_branch(module, idx, batch, c.body_rid, &theta_ins, &out_facts, sp);

    // True branch (`>= 4` trips): 4x unrolled `Theta` + guarded `0..3` scalar tail.
    let br_quad = build_quad_branch(module, idx, batch, c, lim_m3, (&theta_ins, &out_facts), sp);

    let g_outs = LoopEmit::new(module, batch, sp).gamma2(
        c.parent_rid,
        Some(c.theta_nid),
        (br_scalar, br_quad),
        &[can_quad],
        &out_facts,
    );
    for (old_o, new_o) in theta_outs.into_iter().zip(g_outs) {
        batch.substitute(old_o, new_o);
    }
    batch.mark_dead(c.theta_nid);
}

fn emit_unroll_preloop_guard(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    c: &UnrollCand,
    iv_init: ValueId,
    sp: Span,
) -> (ValueId, ValueId) {
    let mut em = LoopEmit::new(module, batch, sp);
    let three = em.c_int(c.parent_rid, Some(c.theta_nid), 3);
    let gt3 = em.prim(
        c.parent_rid,
        Some(c.theta_nid),
        PrimOp::Gt,
        &[c.limit_outer, three],
        EdgeFact::typed(ZirType::Bool),
    );
    let lm3 = em.prim(
        c.parent_rid,
        Some(c.theta_nid),
        PrimOp::Sub,
        &[c.limit_outer, three],
        c.limit_fact.clone(),
    );
    let iv_lt = em.prim(
        c.parent_rid,
        Some(c.theta_nid),
        PrimOp::Lt,
        &[iv_init, lm3],
        EdgeFact::typed(ZirType::Bool),
    );
    let cq = em.prim(
        c.parent_rid,
        Some(c.theta_nid),
        PrimOp::And,
        &[gt3, iv_lt],
        EdgeFact::typed(ZirType::Bool),
    );
    (lm3, cq)
}

fn emit_scalar_theta_branch(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    body_rid: RegionId,
    theta_ins: &[ValueId],
    out_facts: &[EdgeFact],
    sp: Span,
) -> RegionId {
    let (br, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    let empty = FxHashMap::default();
    let body = clone_region_tree(batch, module, idx, body_rid, RegionKind::ThetaBody, &empty);
    let outs = LoopEmit::new(module, batch, sp).theta(br, None, body, theta_ins, out_facts);
    set_region_results(module, br, outs);
    br
}
