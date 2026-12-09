//! Group A3 law (Law 6): `DisjointUnionDistribution`.

use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    EdgeFact, NodeId, NodeKind, NodeRemapInfo, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirType,
};

use super::clone::{node_span, set_region_results};
use super::group_a1::collect_prim_nodes;
use super::guards::{
    debug_filter_allows, is_pure_total_lambda_val, is_pure_total_node, lambda_arity,
};
use super::index::{ModuleIndex, RewriteBatch};
use super::{LawConfig, LawWitnessDetail};

/// Law 6 (`DisjointUnionDistribution`): `op(A ⊔ B) ≡ op(A) ⊔ op(B)` for linear
/// `Reindex` and `Discard` over `ArrayConcat` / `SeqConcat` / `SetUnion`.
pub(crate) fn apply_disjoint_union_distribution(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    let mut candidates = collect_prim_nodes(module, PrimOp::Reindex);
    candidates.extend(collect_prim_nodes(module, PrimOp::Discard));
    for (rid, nid) in candidates {
        if !batch.can_visit(nid) {
            continue;
        }
        try_distribute_over_union(module, idx, config, batch, rid, nid);
    }
}

fn try_distribute_over_union(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let Some((op, info, u_nid, u_op)) =
        match_union_dist(module, idx, batch, rid, nid, &inputs, &outputs)
    else {
        return;
    };
    let u_in = module.node_inputs(u_nid).unwrap_or(&[]).to_vec();
    let (sp_n, sp_u) = (node_span(module, nid), node_span(module, u_nid));
    if u_in.len() != 2
        || !debug_filter_allows(
            AlgebraLawId::DisjointUnionDistribution,
            &[sp_u, sp_n],
            config,
        )
    {
        return;
    }
    let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
    let mut a_args = vec![batch.resolve(u_in[0])];
    let mut b_args = vec![batch.resolve(u_in[1])];
    for &fn_v in inputs.iter().skip(1) {
        let rv = batch.resolve(fn_v);
        batch.downgrade_unique(module, rv);
        a_args.push(rv);
        b_args.push(rv);
    }
    if !idx.is_single_use(inputs[0]) {
        batch.downgrade_unique(module, a_args[0]);
        batch.downgrade_unique(module, b_args[0]);
    }
    let (na, va) = batch.emit_prim(module, rid, Some(nid), op, &a_args, out_fact.clone(), sp_n);
    let (nb, vb) = batch.emit_prim(module, rid, Some(nid), op, &b_args, out_fact.clone(), sp_n);
    module.remaps.push(NodeRemapInfo {
        node: na,
        ..info.clone()
    });
    module.remaps.push(NodeRemapInfo { node: nb, ..info });
    let (_, merged) = batch.emit_prim(module, rid, Some(nid), u_op, &[va, vb], out_fact, sp_u);
    batch.substitute(outputs[0], merged);
    batch.mark_dead(nid);
    batch.add_matched(u_nid);
    if idx.is_single_use(inputs[0]) {
        batch.mark_dead(u_nid);
    }
    batch.record_fire(
        nid,
        AlgebraLawId::DisjointUnionDistribution,
        LawWitnessDetail::Distribute {
            root: nid.0,
            child: u_nid.0,
        },
        None,
    );
}

fn match_union_dist(
    module: &ZirModule,
    idx: &ModuleIndex,
    batch: &RewriteBatch,
    rid: RegionId,
    nid: NodeId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Option<(PrimOp, NodeRemapInfo, NodeId, PrimOp)> {
    let NodeKind::Prim(op) = module.nodes.get(nid)?.kind else {
        return None;
    };
    let info = idx.remap_of(module, nid)?.clone();
    let u_nid = (!info.may_collide
        && inputs.len() >= 2
        && outputs.len() == 1
        && inputs
            .iter()
            .skip(1)
            .all(|&f| is_pure_total_lambda_val(module, idx, f)))
    .then(|| idx.producer(inputs[0]))
    .flatten()?;
    let NodeKind::Prim(u_op @ (PrimOp::ArrayConcat | PrimOp::SeqConcat | PrimOp::SetUnion)) =
        module.nodes.get(u_nid)?.kind
    else {
        return None;
    };
    (!batch.is_dead(u_nid)
        && module.nodes.get(u_nid)?.region == rid
        && is_pure_total_node(module, idx, u_nid)
        && position_free(module, idx, op, u_op, inputs))
    .then_some((op, info, u_nid, u_op))
}

/// Concatenation shifts every right-operand position by the left length, so
/// over `ArrayConcat` / `SeqConcat` only a value-only `Discard` predicate
/// distributes; `SetUnion` keys are the elements themselves.
fn position_free(
    module: &ZirModule,
    idx: &ModuleIndex,
    op: PrimOp,
    u_op: PrimOp,
    inputs: &[ValueId],
) -> bool {
    u_op == PrimOp::SetUnion
        || (op == PrimOp::Discard
            && inputs.len() == 2
            && lambda_arity(module, idx, inputs[1]) == Some((1, 1)))
}

/// Emits a closed-over composition lambda `λx. second_fn(first_fn(x))` with
/// explicit `Lambda` captures so `plan_module_rc` and codegen stay valid.
pub(crate) fn emit_composed_unary_lambda(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    first_fn: ValueId,
    second_fn: ValueId,
    span: Span,
) -> ValueId {
    let (f1, f2) = (batch.resolve(first_fn), batch.resolve(second_fn));
    let f1_fact = module.edge_fact(f1).cloned().unwrap_or_default();
    let f2_fact = module.edge_fact(f2).cloned().unwrap_or_default();
    let (body, params) = batch.create_region(
        module,
        RegionKind::Lambda,
        &[EdgeFact::default(), f1_fact, f2_fact],
    );
    let (_, mid) = batch.emit_apply_indirect(
        module,
        body,
        None,
        &[params[1], params[0]],
        EdgeFact::default(),
        span,
    );
    let (_, res) = batch.emit_apply_indirect(
        module,
        body,
        None,
        &[params[2], mid],
        EdgeFact::default(),
        span,
    );
    set_region_results(module, body, vec![res]);
    batch
        .emit_lambda(
            module,
            rid,
            Some(anchor),
            body,
            &[f1, f2],
            vec![ZirType::Unknown],
            vec![ZirType::Unknown],
            span,
        )
        .1
}
