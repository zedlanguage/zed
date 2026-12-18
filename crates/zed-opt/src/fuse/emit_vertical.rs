//! Vertical producer-consumer Weld builder fusion and deforestation across all
//! 5 [`BuilderKind`]s (`Appender`, `Merger`, `DictMerger`, `GroupMerger`,
//! `VecMerger`), dispatching counted `Theta` consumers directly and High-ZIR
//! consumers via [`super::emit_vertical_high`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FxHashSet;
use zed_verify::BuilderKind;
use zed_zir::{AliasClass, NodeId, RegionId, ValueId, ZirModule, ZirWitnessDetail};

use crate::laws::clone::node_span;
use crate::laws::index::{ModuleIndex, RewriteBatch};

use super::analyze::{AppShape, CountedLoop, HighOp, LoopRole, ModuleFuseView};
use super::emit_common::{
    SourceKind, emit_guarded_theta, emit_source_elem, emit_source_setup, source_kind_of,
};
use super::emit_stages::{ProducerStage, emit_pipeline_body};
use super::emit_terminal::TerminalBuilder;
use super::emit_vertical_high::try_fuse_high_consumer;
use super::guards::{
    LayoutFlags, reindex_is_strictly_order_preserving, remap_layout_flags,
    value_exclusively_consumed,
};
use super::prune::keypath_source_uses;
use super::{FuseConfig, FusionDirection, PendingFusion};

pub(crate) struct ProducerChain<'a> {
    pub(crate) root_src: ValueId,
    pub(crate) stages: Vec<ProducerStage<'a>>,
    pub(crate) producer_nodes: Vec<NodeId>,
    pub(crate) layout: LayoutFlags,
    pub(crate) index_preserving: bool,
    pub(crate) key_valid: bool,
    pub(crate) order_preserving: bool,
    pub(crate) may_shrink_to_empty: bool,
}

/// Runs one `O(V + E)` vertical fusion sweep targeting `target_builder`.
pub(crate) fn run_vertical_fusion_sweep(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    view: &ModuleFuseView,
    target_builder: BuilderKind,
    config: &FuseConfig,
    batch: &mut RewriteBatch,
) -> Vec<PendingFusion> {
    let mut claimed = vec![false; module.nodes.len()];
    let mut out = Vec::new();

    for cl in view.loops.iter().rev() {
        if cl.role.builder_kind() != target_builder
            || batch.is_dead(cl.outer_node)
            || is_claimed(&claimed, cl.outer_node)
        {
            continue;
        }
        if let Some(pf) =
            try_fuse_theta_consumer(module, idx, view, cl, config, &mut claimed, batch)
        {
            batch.remaining_budget = batch.remaining_budget.saturating_sub(1);
            out.push(pf);
        }
    }

    for hn in view.high_nodes.iter().rev() {
        if hn.op.consumer_builder_kind() != Some(target_builder)
            || batch.is_dead(hn.node)
            || is_claimed(&claimed, hn.node)
            || (target_builder == BuilderKind::Appender
                && deferred_to_downstream_consumer(module, idx, view, hn, batch))
        {
            continue;
        }
        if let Some(pf) = try_fuse_high_consumer(module, idx, view, hn, &mut claimed, batch) {
            batch.remaining_budget = batch.remaining_budget.saturating_sub(1);
            out.push(pf);
        }
    }
    out
}

fn deferred_to_downstream_consumer(
    module: &ZirModule,
    idx: &ModuleIndex,
    view: &ModuleFuseView,
    hn: &super::analyze::HighNode,
    batch: &RewriteBatch,
) -> bool {
    let v = hn.out_val;
    if view.loops.iter().any(|cl| {
        cl.region == hn.region
            && cl.src == v
            && !batch.is_dead(cl.outer_node)
            && value_exclusively_consumed(idx, v, cl.src_internal_uses)
    }) {
        return true;
    }
    view.high_nodes.iter().any(|other| {
        other.node != hn.node
            && other.region == hn.region
            && other.op.src() == v
            && !batch.is_dead(other.node)
            && value_exclusively_consumed(idx, v, 1 + keypath_source_uses(module, other.out_val, v))
    })
}

pub(crate) fn is_claimed(claimed: &[bool], nid: NodeId) -> bool {
    claimed.get(nid.index()).copied().unwrap_or(false)
}

pub(crate) fn mark_claimed(claimed: &mut [bool], nid: NodeId) {
    if let Some(slot) = claimed.get_mut(nid.index()) {
        *slot = true;
    }
}

/// Returns `true` iff `cl.len_val` (and `cl.guard_val`, if guarded) has no live
/// uses outside `cl` itself so deforesting `cl.src` cannot leave a dangling
/// `ArrayLen(mid)` / `RangeLen(mid)` alive.
pub(crate) fn loop_len_and_guard_exclusive(idx: &ModuleIndex, cl: &CountedLoop) -> bool {
    let expected_len_uses = if cl.is_guarded { 2 } else { 1 };
    value_exclusively_consumed(idx, cl.len_val, expected_len_uses)
        && cl
            .guard_val
            .is_none_or(|gv| value_exclusively_consumed(idx, gv, 1))
}

/// Walks backwards from `start_src` collecting a maximal chain of exclusively
/// consumed, same-region, unclaimed fusible producers in `O(chain_len)`.
#[expect(
    clippy::too_many_arguments,
    reason = "producer-chain walker threads module, index, view, region, start, and batch"
)]
pub(crate) fn collect_producer_chain<'a>(
    module: &ZirModule,
    idx: &ModuleIndex,
    view: &'a ModuleFuseView,
    rid: RegionId,
    start_src: ValueId,
    start_internal_uses: u32,
    claimed: &[bool],
    batch: &RewriteBatch,
) -> Option<ProducerChain<'a>> {
    let mut rev_stages: Vec<ProducerStage<'a>> = Vec::new();
    let mut producer_nodes: Vec<NodeId> = Vec::new();
    let mut layout = LayoutFlags::none();
    let mut order_preserving = true;
    let mut cur_val = start_src;
    let mut cur_uses = start_internal_uses;
    let mut seen_vals: FxHashSet<ValueId> = FxHashSet::default();

    while seen_vals.insert(cur_val) {
        if !value_exclusively_consumed(idx, cur_val, cur_uses) {
            break;
        }
        if let Some(pl) = view.loop_for_val(cur_val)
            && pl.region == rid
            && matches!(pl.role, LoopRole::Appender { .. })
            && pl.out_vals.len() == 1
            && !batch.is_dead(pl.outer_node)
            && !is_claimed(claimed, pl.outer_node)
        {
            producer_nodes.push(pl.outer_node);
            rev_stages.push(ProducerStage::ThetaApp(pl));
            if !loop_len_and_guard_exclusive(idx, pl) {
                cur_val = pl.src;
                break;
            }
            cur_val = pl.src;
            cur_uses = pl.src_internal_uses;
            continue;
        }
        if let Some((next_src, next_uses)) = try_step_high_producer(
            module,
            view,
            rid,
            cur_val,
            claimed,
            batch,
            &mut layout,
            &mut order_preserving,
            &mut producer_nodes,
            &mut rev_stages,
        ) {
            cur_val = next_src;
            cur_uses = next_uses;
            continue;
        }
        break;
    }

    if rev_stages.is_empty() {
        return None;
    }
    rev_stages.reverse();
    let (index_preserving, key_valid, may_shrink_to_empty) = verify_stage_properties(&rev_stages)?;
    Some(ProducerChain {
        root_src: cur_val,
        stages: rev_stages,
        producer_nodes,
        layout,
        index_preserving,
        key_valid,
        order_preserving,
        may_shrink_to_empty,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "high-producer chain stepper inspects Reindex/Discard nodes and merges layout/order flags"
)]
fn try_step_high_producer<'a>(
    module: &ZirModule,
    view: &'a ModuleFuseView,
    rid: RegionId,
    cur_val: ValueId,
    claimed: &[bool],
    batch: &RewriteBatch,
    layout: &mut LayoutFlags,
    order_preserving: &mut bool,
    producer_nodes: &mut Vec<NodeId>,
    rev_stages: &mut Vec<ProducerStage<'a>>,
) -> Option<(ValueId, u32)> {
    let ph = view.high_for_val(cur_val)?;
    if ph.region != rid || batch.is_dead(ph.node) || is_claimed(claimed, ph.node) {
        return None;
    }
    match &ph.op {
        HighOp::Reindex {
            src,
            key_fn,
            val_fn,
            info,
        } => {
            let flags = remap_layout_flags(info);
            layout.merge(flags);
            if !reindex_is_strictly_order_preserving(module, *src, info) {
                *order_preserving = false;
            }
            producer_nodes.push(ph.node);
            rev_stages.push(ProducerStage::HighReindex {
                key_fn: *key_fn,
                val_fn: *val_fn,
                info: info.clone(),
                affine_stride_ok: flags.linear_stride_eligible,
                is_array_out: matches!(ph.out_fact.ty, zed_zir::ZirType::Array(_)),
            });
            Some((*src, 1 + keypath_source_uses(module, ph.out_val, *src)))
        }
        HighOp::Discard {
            src,
            pred_fn,
            pred_arity,
        } => {
            producer_nodes.push(ph.node);
            rev_stages.push(ProducerStage::HighDiscard {
                pred_fn: *pred_fn,
                pred_arity: *pred_arity,
                is_array_out: matches!(ph.out_fact.ty, zed_zir::ZirType::Array(_)),
            });
            Some((*src, 1 + keypath_source_uses(module, ph.out_val, *src)))
        }
        HighOp::WhereMap {
            src,
            map_fn,
            map_arity,
            skip_sym,
        } => {
            producer_nodes.push(ph.node);
            rev_stages.push(ProducerStage::HighWhereMap {
                map_fn: *map_fn,
                map_arity: *map_arity,
                skip_sym: *skip_sym,
                is_array_out: matches!(ph.out_fact.ty, zed_zir::ZirType::Array(_)),
            });
            Some((*src, 1 + keypath_source_uses(module, ph.out_val, *src)))
        }
        HighOp::Group { .. } | HighOp::PrefixScan { .. } => None,
    }
}

fn verify_stage_properties(stages: &[ProducerStage<'_>]) -> Option<(bool, bool, bool)> {
    let mut index_preserving = true;
    let mut key_valid = true;
    let mut may_shrink = false;
    for st in stages {
        match st {
            ProducerStage::ThetaApp(pl) => {
                if !index_preserving && pl.uses_idx_in_body {
                    return None;
                }
                if !pl.is_guarded && may_shrink {
                    return None;
                }
                if matches!(
                    pl.role,
                    LoopRole::Appender {
                        shape: AppShape::Map { .. },
                        ..
                    }
                ) {
                    key_valid = index_preserving;
                } else {
                    index_preserving = false;
                    key_valid = false;
                    may_shrink = true;
                }
            }
            ProducerStage::HighDiscard {
                pred_arity,
                is_array_out,
                ..
            }
            | ProducerStage::HighWhereMap {
                map_arity: pred_arity,
                is_array_out,
                ..
            } => {
                if *pred_arity == 2 && !key_valid {
                    return None;
                }
                index_preserving = false;
                may_shrink = true;
                if *is_array_out {
                    key_valid = false;
                }
            }
            ProducerStage::HighReindex {
                info, is_array_out, ..
            } => {
                if !key_valid {
                    return None;
                }
                let is_identity = info
                    .cert
                    .as_ref()
                    .is_some_and(|c| matches!(c.detail, ZirWitnessDetail::Identity));
                if !is_identity {
                    index_preserving = false;
                    if *is_array_out {
                        key_valid = false;
                    }
                }
            }
        }
    }
    Some((index_preserving, key_valid, may_shrink))
}

fn consumer_compatible_with_chain(
    module: &ZirModule,
    batch: &RewriteBatch,
    consumer: &CountedLoop,
    chain: &ProducerChain<'_>,
    config: &FuseConfig,
) -> bool {
    if !chain.index_preserving && consumer.uses_idx_in_body {
        return false;
    }
    if !consumer.is_guarded && chain.may_shrink_to_empty {
        return false;
    }
    if !chain.order_preserving
        && !consumer
            .role
            .is_order_independent(consumer.acc_params.len(), config)
    {
        return false;
    }
    let Some(root_kind) = source_kind_of(module, batch.resolve(chain.root_src)) else {
        return false;
    };
    !(root_kind == SourceKind::Map && consumer.uses_idx_in_body)
}

fn try_fuse_theta_consumer(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    view: &ModuleFuseView,
    consumer: &CountedLoop,
    config: &FuseConfig,
    claimed: &mut [bool],
    batch: &mut RewriteBatch,
) -> Option<PendingFusion> {
    if !loop_len_and_guard_exclusive(idx, consumer) {
        return None;
    }
    let chain = collect_producer_chain(
        module,
        idx,
        view,
        consumer.region,
        consumer.src,
        consumer.src_internal_uses,
        claimed,
        batch,
    )?;
    if !consumer_compatible_with_chain(module, batch, consumer, &chain, config) {
        return None;
    }
    super::fusion_budget(batch)?;
    let anchor = consumer.outer_node;
    let span = node_span(module, anchor);
    let iter = emit_source_setup(module, batch, consumer.region, anchor, chain.root_src, span)?;

    let mut acc_facts = consumer.acc_facts.clone();
    if let Some(first) = acc_facts.first_mut() {
        if consumer.role.preserves_unique_reuse() {
            first.alias = AliasClass::Unique;
        } else if matches!(first.alias, AliasClass::Unique)
            && !matches!(consumer.role, LoopRole::Merger { .. })
        {
            first.alias = AliasClass::Shared;
        }
    }
    let terminal = TerminalBuilder::ThetaLoop(consumer);
    let (theta_nid, fused_outs) = emit_guarded_theta(
        module,
        batch,
        consumer.region,
        anchor,
        &iter,
        &consumer.acc_inits,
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

    Some(finalize_theta_fusion(
        consumer,
        &chain,
        theta_nid,
        &fused_outs,
        claimed,
        batch,
    ))
}

fn finalize_theta_fusion(
    consumer: &CountedLoop,
    chain: &ProducerChain<'_>,
    theta_nid: NodeId,
    fused_outs: &[ValueId],
    claimed: &mut [bool],
    batch: &mut RewriteBatch,
) -> PendingFusion {
    for (&old_v, &new_v) in consumer.out_vals.iter().zip(fused_outs.iter()) {
        batch.substitute(old_v, new_v);
    }
    batch.mark_dead(consumer.outer_node);
    mark_claimed(claimed, consumer.outer_node);
    let mut prod_ids = Vec::with_capacity(chain.producer_nodes.len());
    for &pn in &chain.producer_nodes {
        batch.mark_dead(pn);
        mark_claimed(claimed, pn);
        prod_ids.push(pn.0);
    }
    PendingFusion {
        builder: consumer.role.builder_kind(),
        direction: FusionDirection::Vertical,
        producers: prod_ids.clone(),
        consumers: vec![consumer.outer_node.0],
        pre_compact_theta: theta_nid,
        deforested_intermediates: prod_ids,
        has_layout_bijection: chain.layout.has_bijection,
        is_affine_layout: chain.layout.is_affine,
        linear_stride_eligible: chain.layout.linear_stride_eligible,
        preserves_unique_reuse: consumer.role.preserves_unique_reuse(),
        fold_plans: consumer.role.fold_plans(),
    }
}
