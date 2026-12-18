//! High-ZIR consumer vertical fusion (`PrefixScan`, `Group`, `Reindex`,
//! `Discard`) backing [`super::emit_vertical`].

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_verify::BuilderKind;
use zed_zir::{
    AliasClass, EdgeFact, NodeRemapInfo, PrimOp, ValueId, ZirModule, ZirType, ZirWitnessDetail,
};

use crate::laws::clone::node_span;
use crate::laws::index::{ModuleIndex, RewriteBatch};

use super::analyze::{HighNode, HighOp, ModuleFuseView};
use super::emit_common::{emit_guarded_theta, emit_source_elem, emit_source_setup, source_kind_of};
use super::emit_stages::{ProducerStage, emit_pipeline_body};
use super::emit_terminal::{GroupTerminalSpec, ScanTerminalSpec, TerminalBuilder};
use super::emit_vertical::{ProducerChain, collect_producer_chain, mark_claimed};
use super::guards::{reindex_is_strictly_order_preserving, remap_layout_flags};
use super::prune::keypath_source_uses;
use super::{FusionDirection, PendingFusion};

type PreparedHigh<'a> = (
    BuilderKind,
    Vec<ValueId>,
    Vec<EdgeFact>,
    TerminalBuilder<'a>,
    usize,
    bool,
);

pub(crate) fn try_fuse_high_consumer(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    view: &ModuleFuseView,
    hn: &HighNode,
    claimed: &mut [bool],
    batch: &mut RewriteBatch,
) -> Option<PendingFusion> {
    let mut chain = collect_producer_chain(
        module,
        idx,
        view,
        hn.region,
        hn.op.src(),
        1 + keypath_source_uses(module, hn.out_val, hn.op.src()),
        claimed,
        batch,
    )?;
    source_kind_of(module, batch.resolve(chain.root_src))?;
    let anchor = hn.node;
    let span = node_span(module, anchor);
    let (builder, init_accs, acc_facts, terminal, out_slot, unique_reuse) =
        prepare_high_consumer(module, batch, hn, &mut chain, span)?;
    let iter = emit_source_setup(module, batch, hn.region, anchor, chain.root_src, span)?;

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
    mark_claimed(claimed, hn.node);
    let mut prod_ids = Vec::with_capacity(chain.producer_nodes.len());
    for &pn in &chain.producer_nodes {
        batch.mark_dead(pn);
        mark_claimed(claimed, pn);
        prod_ids.push(pn.0);
    }

    Some(PendingFusion {
        builder,
        direction: FusionDirection::Vertical,
        producers: prod_ids.clone(),
        consumers: vec![hn.node.0],
        pre_compact_theta: theta_nid,
        deforested_intermediates: prod_ids,
        has_layout_bijection: chain.layout.has_bijection,
        is_affine_layout: chain.layout.is_affine,
        linear_stride_eligible: chain.layout.linear_stride_eligible,
        preserves_unique_reuse: unique_reuse,
        fold_plans: Vec::new(),
    })
}

fn prepare_high_consumer<'a>(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    hn: &'a HighNode,
    chain: &mut ProducerChain<'a>,
    span: zed_span::Span,
) -> Option<PreparedHigh<'a>> {
    match &hn.op {
        HighOp::PrefixScan {
            step_fn,
            init,
            exclusive,
            ..
        } => {
            // PrefixScan is strictly order-sensitive!
            if !chain.order_preserving {
                return None;
            }
            prepare_high_scan(module, batch, hn, *step_fn, *init, *exclusive, span)
        }
        HighOp::Group {
            key_fn, key_arity, ..
        } => {
            // Group builds nested `Map(K2, Map(K1, V))` buckets keyed by `cur.key`,
            // so valid logical keys and element order are required for every arity.
            if !chain.order_preserving || !chain.key_valid {
                return None;
            }
            prepare_high_group(module, batch, hn, *key_fn, *key_arity, span)
        }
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
        HighOp::WhereMap { .. } => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "reindex high consumer validates keys, merges layout flags, and sets dense identity guard"
)]
fn prepare_high_reindex<'a>(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    hn: &'a HighNode,
    chain: &mut ProducerChain<'a>,
    src: ValueId,
    key_fn: ValueId,
    val_fn: Option<ValueId>,
    info: &zed_zir::NodeRemapInfo,
    span: zed_span::Span,
) -> Option<PreparedHigh<'a>> {
    if !chain.key_valid {
        return None;
    }
    let flags = remap_layout_flags(info);
    chain.layout.merge(flags);
    if !reindex_is_strictly_order_preserving(module, src, info) {
        chain.order_preserving = false;
    }
    chain.stages.push(ProducerStage::HighReindex {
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
    batch: &mut RewriteBatch,
    hn: &'a HighNode,
    chain: &mut ProducerChain<'a>,
    pred_fn: ValueId,
    pred_arity: usize,
    span: zed_span::Span,
) -> Option<PreparedHigh<'a>> {
    if pred_arity == 2 && !chain.key_valid {
        return None;
    }
    chain.stages.push(ProducerStage::HighDiscard {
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
    batch: &mut RewriteBatch,
    hn: &HighNode,
    step_fn: ValueId,
    init: ValueId,
    exclusive: bool,
    span: zed_span::Span,
) -> Option<PreparedHigh<'a>> {
    super::fusion_budget(batch)?;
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
    Some((
        BuilderKind::Merger,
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
    ))
}

fn prepare_high_group<'a>(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    hn: &HighNode,
    key_fn: ValueId,
    key_arity: usize,
    span: zed_span::Span,
) -> Option<PreparedHigh<'a>> {
    let ZirType::Map(k, v) = &hn.out_fact.ty else {
        return None;
    };
    if !matches!(v.as_ref(), ZirType::Map(_, _)) {
        return None;
    }
    super::fusion_budget(batch)?;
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
    Some((
        BuilderKind::GroupMerger,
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
    batch: &mut RewriteBatch,
    hn: &HighNode,
    order_preserving: bool,
    key_valid: bool,
    allow_array_out: bool,
    span: zed_span::Span,
) -> Option<PreparedHigh<'a>> {
    // Reject `Unknown`, `Set`, or other unsupported output types explicitly;
    // `Map` output requires a valid logical `cur.key` for `MapSet`, and `Array`
    // output requires `allow_array_out && order_preserving`.
    let is_map_out = match &hn.out_fact.ty {
        ZirType::Map(_, _) if key_valid => true,
        ZirType::Array(_) if allow_array_out && order_preserving => false,
        _ => return None,
    };
    super::fusion_budget(batch)?;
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
    Some((
        BuilderKind::Appender,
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
