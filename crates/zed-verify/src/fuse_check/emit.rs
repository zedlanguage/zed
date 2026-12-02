//! Shared RVSDG loop-emission primitives backing vertical and horizontal replay.

use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirType,
};

use super::index::{EditBatch, set_region_results};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SourceKind {
    Array,
    Range,
    Map,
}

pub(crate) struct SourceIter {
    pub(crate) src: ValueId,
    pub(crate) len_val: ValueId,
    pub(crate) kind: SourceKind,
    pub(crate) keys_arr: Option<ValueId>,
    pub(crate) vals_arr: Option<ValueId>,
    pub(crate) key_fact: EdgeFact,
    pub(crate) elem_fact: EdgeFact,
}

pub(crate) fn source_kind_of(module: &ZirModule, src: ValueId) -> Option<SourceKind> {
    match &module.edge_fact(src)?.ty {
        ZirType::Array(_) => Some(SourceKind::Array),
        ZirType::Range(_) => Some(SourceKind::Range),
        ZirType::Map(_, _) => Some(SourceKind::Map),
        _ => None,
    }
}

pub(crate) fn emit_source_setup(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    rid: RegionId,
    anchor: NodeId,
    root_src: ValueId,
    span: Span,
) -> Option<SourceIter> {
    let src = batch.resolve(root_src);
    let ty = module.edge_fact(src)?.ty.clone();
    let int_fact = EdgeFact::typed(ZirType::Int);
    match ty {
        ZirType::Array(elem_ty) => {
            let (_, len_val) = batch.emit_prim(
                module,
                rid,
                Some(anchor),
                PrimOp::ArrayLen,
                &[src],
                int_fact.clone(),
                span,
            );
            Some(SourceIter {
                src,
                len_val,
                kind: SourceKind::Array,
                keys_arr: None,
                vals_arr: None,
                key_fact: int_fact,
                elem_fact: EdgeFact::typed(*elem_ty),
            })
        }
        ZirType::Range(elem_ty) => {
            let (_, len_val) = batch.emit_prim(
                module,
                rid,
                Some(anchor),
                PrimOp::RangeLen,
                &[src],
                int_fact.clone(),
                span,
            );
            Some(SourceIter {
                src,
                len_val,
                kind: SourceKind::Range,
                keys_arr: None,
                vals_arr: None,
                key_fact: int_fact,
                elem_fact: EdgeFact::typed(*elem_ty),
            })
        }
        ZirType::Map(k_ty, v_ty) => Some(emit_map_source_setup(
            module, batch, rid, anchor, src, &k_ty, &v_ty, span,
        )),
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "map source setup emits MapLen, MapKeys, and MapValues once outside the fused loop"
)]
fn emit_map_source_setup(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    rid: RegionId,
    anchor: NodeId,
    src: ValueId,
    k_ty: &ZirType,
    v_ty: &ZirType,
    span: Span,
) -> SourceIter {
    let int_fact = EdgeFact::typed(ZirType::Int);
    let (_, len_val) = batch.emit_prim(
        module,
        rid,
        Some(anchor),
        PrimOp::MapLen,
        &[src],
        int_fact,
        span,
    );
    let (_, keys_arr) = batch.emit_prim(
        module,
        rid,
        Some(anchor),
        PrimOp::MapKeys,
        &[src],
        EdgeFact::typed(ZirType::Array(Box::new(k_ty.clone()))),
        span,
    );
    let (_, vals_arr) = batch.emit_prim(
        module,
        rid,
        Some(anchor),
        PrimOp::MapValues,
        &[src],
        EdgeFact::typed(ZirType::Array(Box::new(v_ty.clone()))),
        span,
    );
    SourceIter {
        src,
        len_val,
        kind: SourceKind::Map,
        keys_arr: Some(keys_arr),
        vals_arr: Some(vals_arr),
        key_fact: EdgeFact::typed(k_ty.clone()),
        elem_fact: EdgeFact::typed(v_ty.clone()),
    }
}

pub(crate) fn emit_source_elem(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    body: RegionId,
    iter: &SourceIter,
    idx_val: ValueId,
    span: Span,
) -> (ValueId, ValueId) {
    let elem_fact = iter.elem_fact.clone();
    match iter.kind {
        SourceKind::Array => {
            let (_, elem) = batch.emit_prim(
                module,
                body,
                None,
                PrimOp::ArrayGet,
                &[iter.src, idx_val],
                elem_fact,
                span,
            );
            (idx_val, elem)
        }
        SourceKind::Range => {
            let (_, elem) = batch.emit_prim(
                module,
                body,
                None,
                PrimOp::RangeGet,
                &[iter.src, idx_val],
                elem_fact,
                span,
            );
            (elem, elem)
        }
        SourceKind::Map => {
            let keys = iter.keys_arr.unwrap_or(iter.src);
            let vals = iter.vals_arr.unwrap_or(iter.src);
            let (_, k) = batch.emit_prim(
                module,
                body,
                None,
                PrimOp::ArrayGet,
                &[keys, idx_val],
                iter.key_fact.clone(),
                span,
            );
            let (_, v) = batch.emit_prim(
                module,
                body,
                None,
                PrimOp::ArrayGet,
                &[vals, idx_val],
                elem_fact,
                span,
            );
            (k, v)
        }
    }
}

pub(crate) fn emit_step_advance(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    body: RegionId,
    idx_param: ValueId,
    len_val: ValueId,
    span: Span,
) -> (ValueId, ValueId) {
    let int_fact = EdgeFact::typed(ZirType::Int);
    let (_, one) = batch.emit_const(
        module,
        body,
        None,
        ConstVal::Int(Int::one()),
        int_fact.clone(),
        span,
    );
    let (_, next_i) = batch.emit_prim(
        module,
        body,
        None,
        PrimOp::Add,
        &[idx_param, one],
        int_fact,
        span,
    );
    let (_, cont) = batch.emit_prim(
        module,
        body,
        None,
        PrimOp::Lt,
        &[next_i, len_val],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    (next_i, cont)
}

#[expect(
    clippy::too_many_arguments,
    reason = "guarded theta emission builds empty branch, loop branch, theta body, and gamma wrapper"
)]
pub(crate) fn emit_guarded_theta<F>(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    rid: RegionId,
    anchor: NodeId,
    iter: &SourceIter,
    init_accs: &[ValueId],
    acc_facts: &[EdgeFact],
    span: Span,
    build_body: F,
) -> (NodeId, Vec<ValueId>)
where
    F: FnOnce(&mut ZirModule, &mut EditBatch, RegionId, ValueId, &[ValueId]) -> Vec<ValueId>,
{
    let int_fact = EdgeFact::typed(ZirType::Int);
    let (zero, has_elems) = emit_zero_lt_len(module, batch, rid, anchor, iter.len_val, span);
    let (empty_br, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    let resolved_inits: Vec<ValueId> = init_accs.iter().map(|&v| batch.resolve(v)).collect();
    set_region_results(module, empty_br, resolved_inits.clone());

    let (loop_br, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    let mut theta_param_facts = Vec::with_capacity(acc_facts.len() + 1);
    theta_param_facts.push(int_fact);
    theta_param_facts.extend(acc_facts.iter().cloned());
    let (theta_body, theta_params) =
        batch.create_region(module, RegionKind::ThetaBody, &theta_param_facts);

    let (idx_param, acc_params) = (theta_params[0], theta_params[1..].to_vec());
    let next_accs = build_body(module, batch, theta_body, idx_param, &acc_params);
    let (next_i, cont) =
        emit_step_advance(module, batch, theta_body, idx_param, iter.len_val, span);
    let mut theta_results = Vec::with_capacity(next_accs.len() + 2);
    theta_results.extend([cont, next_i]);
    theta_results.extend(next_accs);
    set_region_results(module, theta_body, theta_results);

    let mut theta_inputs = Vec::with_capacity(resolved_inits.len() + 1);
    theta_inputs.push(zero);
    theta_inputs.extend_from_slice(&resolved_inits);
    let (theta_nid, theta_outs) = batch.emit_node(
        module,
        loop_br,
        None,
        NodeKind::Theta { body: theta_body },
        &theta_inputs,
        &theta_param_facts,
        span,
    );
    set_region_results(module, loop_br, theta_outs[1..].to_vec());
    let gamma_outs = emit_two_branch_gamma(
        module,
        batch,
        rid,
        Some(anchor),
        has_elems,
        empty_br,
        loop_br,
        acc_facts,
        span,
    );
    (theta_nid, gamma_outs)
}

fn emit_zero_lt_len(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    rid: RegionId,
    anchor: NodeId,
    len_val: ValueId,
    span: Span,
) -> (ValueId, ValueId) {
    let (_, zero) = batch.emit_const(
        module,
        rid,
        Some(anchor),
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        span,
    );
    let (_, has_elems) = batch.emit_prim(
        module,
        rid,
        Some(anchor),
        PrimOp::Lt,
        &[zero, len_val],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    (zero, has_elems)
}

#[expect(
    clippy::too_many_arguments,
    reason = "two-branch gamma emission needs region, anchor, selector, branch regions, facts, and span"
)]
pub(crate) fn emit_two_branch_gamma(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    rid: RegionId,
    anchor: Option<NodeId>,
    sel: ValueId,
    false_br: RegionId,
    true_br: RegionId,
    out_facts: &[EdgeFact],
    span: Span,
) -> Vec<ValueId> {
    let start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
    module.region_pool.push(false_br);
    module.region_pool.push(true_br);
    let branches = IdSpan::new(start, 2);
    batch
        .emit_node(
            module,
            rid,
            anchor,
            NodeKind::Gamma { branches },
            &[sel],
            out_facts,
            span,
        )
        .1
}
