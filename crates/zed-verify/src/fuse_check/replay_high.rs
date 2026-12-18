//! High-ZIR consumer vertical fusion replay (`PrefixScan`, `Group`, `Reindex`,
//! `Discard`) backing [`super::replay_vert`].

use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, EdgeFact, NodeId, NodeRemapInfo, PrimOp, ValueId, ZirModule, ZirType,
    ZirWitnessDetail,
};

use super::FuseCheckError;
use super::analyze::{HighNode, HighOp};
use super::emit::{emit_guarded_theta, emit_source_elem, emit_source_setup, source_kind_of};
use super::emit_stages::{ProducerStage, emit_pipeline_body};
use super::emit_terminal::{GroupTerminalSpec, ScanTerminalSpec, TerminalBuilder};
use super::guards_algebra::{reindex_is_strictly_order_preserving, remap_layout_flags};
use super::index::{EditBatch, VerifyIndex, node_span};
use super::replay_vert::VerticalChain;

type PreparedHigh<'a> = (
    Vec<ValueId>,
    Vec<EdgeFact>,
    TerminalBuilder<'a>,
    usize,
    bool,
);

pub(crate) fn emit_vertical_high<'a>(
    module: &mut ZirModule,
    idx: &VerifyIndex,
    hn: &'a HighNode,
    chain: &mut VerticalChain<'a>,
    batch: &mut EditBatch,
    step_idx: usize,
) -> Result<(NodeId, Vec<bool>, bool), FuseCheckError> {
    source_kind_of(module, batch.resolve(chain.root_src)).ok_or(
        FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "unsupported root source for High-ZIR consumer",
        },
    )?;
    let anchor = hn.node;
    let span = node_span(module, anchor);
    let (init_accs, acc_facts, terminal, out_slot, u_pres) =
        prepare_high_consumer(module, batch, hn, chain, span, step_idx)?;
    let iter = emit_source_setup(module, batch, hn.region, anchor, chain.root_src, span).ok_or(
        FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "cannot emit source setup for High-ZIR consumer",
        },
    )?;
    let slot_unique: Vec<bool> = acc_facts
        .iter()
        .map(|f| matches!(f.alias, AliasClass::Unique))
        .collect();
    let (theta_nid, fused_outs) = emit_guarded_theta(
        module,
        batch,
        hn.region,
        anchor,
        &iter,
        &init_accs,
        &acc_facts,
        span,
        |m, b, body, idx_param, acc_params| {
            let (cur_key, cur_elem) = emit_source_elem(m, b, body, &iter, idx_param, span);
            emit_pipeline_body(
                m,
                b,
                idx,
                body,
                idx_param,
                cur_key,
                cur_elem,
                acc_params,
                &acc_facts,
                &chain.stages,
                &terminal,
                span,
            )
        },
    );
    batch.substitute(hn.out_val, fused_outs[out_slot]);
    batch.mark_dead(hn.node);
    for &pn in &chain.producer_nodes {
        batch.mark_dead(pn);
    }
    Ok((theta_nid, slot_unique, u_pres))
}

fn prepare_high_consumer<'a>(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    hn: &'a HighNode,
    chain: &mut VerticalChain<'a>,
    span: Span,
    step_idx: usize,
) -> Result<PreparedHigh<'a>, FuseCheckError> {
    let reord_node = chain.first_reordering.unwrap_or(chain.producer_nodes[0]);
    match &hn.op {
        HighOp::PrefixScan {
            step_fn,
            init,
            exclusive,
            ..
        } => {
            if !chain.order_preserving {
                return Err(FuseCheckError::OrderViolation {
                    producer: reord_node,
                    consumer: hn.node,
                });
            }
            Ok(prepare_high_scan(
                module, batch, hn, *step_fn, *init, *exclusive, span,
            ))
        }
        HighOp::Group {
            key_fn, key_arity, ..
        } => prepare_high_group_checked(
            module, batch, hn, chain, reord_node, *key_fn, *key_arity, span, step_idx,
        ),
        HighOp::Reindex {
            src,
            key_fn,
            val_fn,
            info,
        } => prepare_high_reindex(module, batch, hn, chain, *src, *key_fn, *val_fn, info, span),
        HighOp::Discard {
            pred_fn,
            pred_arity,
            ..
        } => prepare_high_discard(module, batch, hn, chain, *pred_fn, *pred_arity, span),
        HighOp::WhereMap { .. } => Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "WhereMap cannot act as a vertical fusion consumer",
        }),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "group consumer check validates order/key guards before allocating output map"
)]
fn prepare_high_group_checked<'a>(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    hn: &'a HighNode,
    chain: &VerticalChain<'a>,
    reord_node: NodeId,
    key_fn: ValueId,
    key_arity: usize,
    span: Span,
    step_idx: usize,
) -> Result<PreparedHigh<'a>, FuseCheckError> {
    if !chain.order_preserving {
        return Err(FuseCheckError::OrderViolation {
            producer: reord_node,
            consumer: hn.node,
        });
    }
    if !chain.key_valid {
        return Err(FuseCheckError::KeyValidityViolation {
            node: hn.node,
            reason: "Group consumer requires valid logical keys for inner bucket maps",
        });
    }
    prepare_high_group(module, batch, hn, key_fn, key_arity, span, step_idx)
}

#[expect(
    clippy::too_many_arguments,
    reason = "reindex consumer pushes final HighReindex stage and merges layout flags"
)]
fn prepare_high_reindex<'a>(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    hn: &'a HighNode,
    chain: &mut VerticalChain<'a>,
    src: ValueId,
    key_fn: ValueId,
    val_fn: Option<ValueId>,
    info: &zed_zir::NodeRemapInfo,
    span: Span,
) -> Result<PreparedHigh<'a>, FuseCheckError> {
    if !chain.key_valid {
        return Err(FuseCheckError::KeyValidityViolation {
            node: hn.node,
            reason: "Reindex consumer requires valid logical keys",
        });
    }
    let flags = remap_layout_flags(info);
    chain.layout.merge(flags);
    if !reindex_is_strictly_order_preserving(module, src, info) {
        chain.order_preserving = false;
    }
    chain.stages.push(ProducerStage::HighReindex {
        node: hn.node,
        key_fn,
        val_fn,
        info: info.clone(),
        affine_stride_ok: flags.linear_stride_eligible,
        is_array_out: matches!(hn.out_fact.ty, ZirType::Array(_)),
    });
    let allow_array_out = chain.index_preserving && reindex_is_dense_identity(info);
    prepare_high_appender(
        module,
        batch,
        hn,
        chain.order_preserving,
        true,
        allow_array_out,
        span,
    )
}

fn prepare_high_discard<'a>(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    hn: &'a HighNode,
    chain: &mut VerticalChain<'a>,
    pred_fn: ValueId,
    pred_arity: usize,
    span: Span,
) -> Result<PreparedHigh<'a>, FuseCheckError> {
    if pred_arity == 2 && !chain.key_valid {
        return Err(FuseCheckError::KeyValidityViolation {
            node: hn.node,
            reason: "2-arg Discard consumer requires valid logical keys",
        });
    }
    chain.stages.push(ProducerStage::HighDiscard {
        node: hn.node,
        pred_fn,
        pred_arity,
        is_array_out: matches!(hn.out_fact.ty, ZirType::Array(_)),
    });
    prepare_high_appender(
        module,
        batch,
        hn,
        chain.order_preserving,
        chain.key_valid,
        false,
        span,
    )
}

fn prepare_high_scan<'a>(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    hn: &HighNode,
    step_fn: ValueId,
    init: ValueId,
    exclusive: bool,
    span: Span,
) -> PreparedHigh<'a> {
    let acc_fact = module.edge_fact(init).cloned().unwrap_or_default();
    let mut arr_fact = hn.out_fact.clone();
    arr_fact.alias = AliasClass::Unique;
    let (_, empty_arr) = batch.emit_prim(
        module,
        hn.region,
        Some(hn.node),
        PrimOp::ArrayMake,
        &[],
        arr_fact.clone(),
        span,
    );
    (
        vec![init, empty_arr],
        vec![acc_fact.clone(), arr_fact.clone()],
        TerminalBuilder::PrefixScan(Box::new(ScanTerminalSpec {
            step_fn,
            exclusive,
            acc_fact,
            arr_fact,
        })),
        1,
        true,
    )
}

fn prepare_high_group<'a>(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    hn: &HighNode,
    key_fn: ValueId,
    key_arity: usize,
    span: Span,
    step_idx: usize,
) -> Result<PreparedHigh<'a>, FuseCheckError> {
    let ZirType::Map(k, v) = &hn.out_fact.ty else {
        return Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "Group consumer must produce Map output",
        });
    };
    if !matches!(v.as_ref(), ZirType::Map(_, _)) {
        return Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "Group consumer must produce nested Map(K2, Map(K1, V)) output",
        });
    }
    let (key_fact, bucket_fact) = (
        EdgeFact::typed((**k).clone()),
        EdgeFact::typed((**v).clone()),
    );
    let mut map_fact = hn.out_fact.clone();
    map_fact.alias = AliasClass::Unique;
    let (_, empty_map) = batch.emit_prim(
        module,
        hn.region,
        Some(hn.node),
        PrimOp::MapMake,
        &[],
        map_fact.clone(),
        span,
    );
    Ok((
        vec![empty_map],
        vec![map_fact.clone()],
        TerminalBuilder::HighGroup(Box::new(GroupTerminalSpec {
            key_fn,
            key_arity,
            key_fact,
            bucket_fact,
            map_fact,
        })),
        0,
        true,
    ))
}

fn prepare_high_appender<'a>(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    hn: &HighNode,
    order_preserving: bool,
    key_valid: bool,
    allow_array_out: bool,
    span: Span,
) -> Result<PreparedHigh<'a>, FuseCheckError> {
    let is_map_out = match &hn.out_fact.ty {
        ZirType::Map(_, _) if key_valid => true,
        ZirType::Array(_) if allow_array_out && order_preserving => false,
        ZirType::Array(_) if !order_preserving => {
            return Err(FuseCheckError::OrderViolation {
                producer: hn.node,
                consumer: hn.node,
            });
        }
        _ => {
            return Err(FuseCheckError::KeyValidityViolation {
                node: hn.node,
                reason: "High-ZIR consumer output type incompatible with logical key validity",
            });
        }
    };
    let mut out_fact = hn.out_fact.clone();
    out_fact.alias = AliasClass::Unique;
    let init_op = if is_map_out {
        PrimOp::MapMake
    } else {
        PrimOp::ArrayMake
    };
    let (_, init_coll) = batch.emit_prim(
        module,
        hn.region,
        Some(hn.node),
        init_op,
        &[],
        out_fact.clone(),
        span,
    );
    Ok((
        vec![init_coll],
        vec![out_fact.clone()],
        TerminalBuilder::HighAppender {
            is_map_out,
            out_fact: Box::new(out_fact),
        },
        0,
        true,
    ))
}

fn reindex_is_dense_identity(info: &NodeRemapInfo) -> bool {
    info.cert.as_ref().is_some_and(|c| match &c.detail {
        ZirWitnessDetail::Identity => true,
        ZirWitnessDetail::MonotoneIntAffine { slope, offset } => {
            *slope == Int::one() && offset.is_zero()
        }
        _ => false,
    })
}
