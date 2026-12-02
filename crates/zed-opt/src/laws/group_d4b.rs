//! Group D4b law (Law 28): `OrderReversalDualFold` (strictly guarded against
//! IEEE-754 float reassociation and short-circuiting boolean failure atoms).

use zed_verify::AlgebraLawId;
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ZirModule, ZirType};

use crate::fold_plan::MonoidOp;

use super::clone::node_span;
use super::group_a1::collect_prim_nodes;
use super::group_b2::{classify_scan_monoid, const_i64, is_collection_type};
use super::group_d4::{SORT_FLAG_ELIDE_NOOP, SORT_FLAG_HAS_KEY_FN, SORT_FLAG_REVERSE_ONLY};
use super::guards::{debug_filter_allows, is_float_type, type_admits_atom};
use super::index::{ModuleIndex, RewriteBatch};
use super::{LawConfig, LawWitnessDetail};

/// Law 28 (`OrderReversalDualFold`): Eliminates `SeqSort(REVERSE_ONLY)` feeding
/// a scalar fold over an exact commutative associative monoid (STRICTLY refusing
/// IEEE `f64`/`f32`, non-commutative combiners, and atom-admitting `And`/`Or`).
pub(crate) fn apply_order_reversal_dual_fold(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, PrimOp::PrefixScan) {
        if !batch.can_visit(nid) {
            continue;
        }
        try_dual_fold_one(module, idx, config, batch, rid, nid);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "dual-fold matcher checks monoid, element atom safety, and reverse flags"
)]
fn match_dual_fold(
    module: &ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &RewriteBatch,
    inputs: &[zed_zir::ValueId],
    outputs: &[zed_zir::ValueId],
    out_ty: &ZirType,
    sp_n: zed_span::Span,
) -> Option<(NodeId, Vec<zed_zir::ValueId>)> {
    if inputs.len() < 3 || outputs.len() != 1 || is_collection_type(out_ty) || is_float_type(out_ty)
    {
        return None;
    }
    let flags = const_i64(module, idx, inputs[1]).unwrap_or(0);
    let (spec, _) = classify_scan_monoid(module, idx, inputs[2], flags, out_ty)?;
    let elem_safe = !matches!(spec.op, MonoidOp::And | MonoidOp::Or)
        || (!type_admits_atom(out_ty)
            && module.edge_fact(inputs[0]).is_some_and(|f| match &f.ty {
                ZirType::Array(t) | ZirType::Set(t) | ZirType::Range(t) => !type_admits_atom(t),
                _ => false,
            }));
    let rev_nid =
        (spec.props.exact && spec.props.associative && spec.props.commutative && elem_safe)
            .then(|| idx.producer(inputs[0]))
            .flatten()?;
    let rev_in = module.node_inputs(rev_nid)?.to_vec();
    let rev_flags = rev_in.get(1).and_then(|&fv| const_i64(module, idx, fv))?;
    let ok = !batch.is_dead(rev_nid)
        && matches!(
            module.nodes.get(rev_nid).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::SeqSort))
        )
        && (rev_flags & SORT_FLAG_REVERSE_ONLY) != 0
        && (rev_flags & (SORT_FLAG_HAS_KEY_FN | SORT_FLAG_ELIDE_NOOP)) == 0
        && debug_filter_allows(
            AlgebraLawId::OrderReversalDualFold,
            &[node_span(module, rev_nid), sp_n],
            config,
        );
    ok.then_some((rev_nid, rev_in))
}

fn try_dual_fold_one(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let out_fact = outputs
        .first()
        .and_then(|&v| module.edge_fact(v))
        .cloned()
        .unwrap_or_default();
    let sp_n = node_span(module, nid);
    let Some((rev_nid, rev_in)) = match_dual_fold(
        module,
        idx,
        config,
        batch,
        &inputs,
        &outputs,
        &out_fact.ty,
        sp_n,
    ) else {
        return;
    };
    let mut new_in = vec![
        batch.resolve(rev_in[0]),
        batch.resolve(inputs[1]),
        batch.resolve(inputs[2]),
    ];
    new_in.extend(inputs.get(3).map(|&v| batch.resolve(v)));
    let (_, new_scan) = batch.emit_prim(
        module,
        rid,
        Some(nid),
        PrimOp::PrefixScan,
        &new_in,
        out_fact,
        sp_n,
    );
    batch.substitute(outputs[0], new_scan);
    batch.mark_dead(nid);
    batch.add_matched(rev_nid);
    if idx.is_single_use(inputs[0]) {
        batch.mark_dead(rev_nid);
    }
    batch.record_fire(
        nid,
        AlgebraLawId::OrderReversalDualFold,
        LawWitnessDetail::Fuse {
            outer: nid.0,
            inner: rev_nid.0,
        },
        None,
    );
}
