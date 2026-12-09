//! Shared RVSDG loop-emission and lambda-inlining primitives used by both
//! vertical (`emit_vertical`) and horizontal (`emit_horizontal`) Weld fusion.

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirType,
};

use crate::laws::clone::{inline_region_into, set_region_results};
use crate::laws::index::{ModuleIndex, RewriteBatch};

/// Prepared iteration header over an `Array`, `Range`, or `Map` root source.
pub(crate) struct SourceIter {
    pub(crate) src: ValueId,
    pub(crate) len_val: ValueId,
    pub(crate) kind: SourceKind,
    pub(crate) keys_arr: Option<ValueId>,
    pub(crate) vals_arr: Option<ValueId>,
    pub(crate) key_fact: EdgeFact,
    pub(crate) elem_fact: EdgeFact,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SourceKind {
    Array,
    Range,
    Map,
}

/// Purely classifies `src` without emitting any IR nodes.
pub(crate) fn source_kind_of(module: &ZirModule, src: ValueId) -> Option<SourceKind> {
    match &module.edge_fact(src)?.ty {
        ZirType::Array(_) => Some(SourceKind::Array),
        ZirType::Range(_) => Some(SourceKind::Range),
        ZirType::Map(_, _) => Some(SourceKind::Map),
        _ => None,
    }
}

/// Classifies `root_src` and emits its loop-invariant `len` (plus `MapKeys`/`MapValues`
/// for `Map` sources) before `anchor` in `rid`.
pub(crate) fn emit_source_setup(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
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
    batch: &mut RewriteBatch,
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

/// Emits `(key_val, elem_val)` for induction index `idx_val` inside `body`.
pub(crate) fn emit_source_elem(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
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

/// Emits `next_i = Add(idx_param, 1)` and `cont = Lt(next_i, len_val)` inside `body`.
pub(crate) fn emit_step_advance(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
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

/// Emits an empty-guarded counted `Theta` loop:
/// `Gamma(0 < iter.len_val, [empty_br -> init_accs, loop_br -> Theta(0, init_accs...)])`,
/// returning `(theta_nid, gamma_outputs)`.
#[expect(
    clippy::too_many_arguments,
    reason = "guarded theta emission builds empty branch, loop branch, theta body, and gamma wrapper"
)]
pub(crate) fn emit_guarded_theta<F>(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    iter: &SourceIter,
    init_accs: &[ValueId],
    acc_facts: &[EdgeFact],
    span: Span,
    build_body: F,
) -> (NodeId, Vec<ValueId>)
where
    F: FnOnce(&mut ZirModule, &mut RewriteBatch, RegionId, ValueId, &[ValueId]) -> Vec<ValueId>,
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
    batch: &mut RewriteBatch,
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

/// Emits a 2-branch `Gamma` (`[false_br, true_br]`) with zero forwarded params.
#[expect(
    clippy::too_many_arguments,
    reason = "two-branch gamma emission needs region, anchor, selector, both branch regions, output facts, and span"
)]
pub(crate) fn emit_two_branch_gamma(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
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
    let (_, outs) = batch.emit_node(
        module,
        rid,
        anchor,
        NodeKind::Gamma { branches },
        &[sel],
        out_facts,
        span,
    );
    outs
}

/// Evaluates `lam_val` on `args` inside `dst_region`, directly inlining its
/// `Lambda` body (with explicit captures and `LoadParam` resolution) when known,
/// or falling back to `ApplyTarget::Indirect`.
#[expect(
    clippy::too_many_arguments,
    reason = "lambda call inliner needs batch, index, destination region, callee, args, output fact, and span"
)]
pub(crate) fn eval_lambda_in_region(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    idx: &ModuleIndex,
    dst_region: RegionId,
    lam_val: ValueId,
    args: &[ValueId],
    out_fact: EdgeFact,
    span: Span,
) -> ValueId {
    let resolved = batch.resolve(lam_val);
    if let Some(prod) = idx.producer(resolved)
        && let Some(NodeKind::Lambda {
            body,
            param_count,
            result_count: 1,
        }) = module.nodes.get(prod).map(|n| n.kind)
        && param_count as usize == args.len()
    {
        let captures = module.node_inputs(prod).unwrap_or(&[]).to_vec();
        let mut all_args = Vec::with_capacity(args.len() + captures.len());
        all_args.extend(args.iter().map(|&v| batch.resolve(v)));
        all_args.extend(captures.into_iter().map(|v| batch.resolve(v)));
        let res = inline_region_into(batch, module, idx, body, dst_region, None, &all_args);
        if let Some(&v) = res.first() {
            return v;
        }
    }
    let mut call_args = vec![resolved];
    call_args.extend(args.iter().map(|&v| batch.resolve(v)));
    batch
        .emit_apply_indirect(module, dst_region, None, &call_args, out_fact, span)
        .1
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_zir::{ModuleBuilder, ParamSpec};

    #[test]
    fn indirect_apply_follows_pending_substitutions() {
        let mut builder = ModuleBuilder::new();
        let span = Span::synthetic();
        let int = EdgeFact::typed(ZirType::Int);
        let fun = ParamSpec::new(EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }));
        let (_, rid, p) = builder
            .begin_function(
                zed_intern::SymId(0),
                &[
                    fun.clone(),
                    fun,
                    ParamSpec::new(int.clone()),
                    ParamSpec::new(int.clone()),
                ],
                true,
                span,
            )
            .unwrap();
        let mut module = builder.finish();
        let idx = ModuleIndex::build(&module);
        let mut batch = RewriteBatch::new(&module, 1);
        batch.substitute(p[0], p[1]);
        batch.substitute(p[2], p[3]);
        let result =
            eval_lambda_in_region(&mut module, &mut batch, &idx, rid, p[0], &[p[2]], int, span);
        let (node, _) = module.nodes.iter_enumerated().next_back().unwrap();
        assert_eq!(module.node_outputs(node), Some(&[result][..]));
        assert_eq!(module.node_inputs(node), Some(&[p[1], p[3]][..]));
    }
}
