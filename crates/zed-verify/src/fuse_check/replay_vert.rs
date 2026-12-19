//! Strictly `O(V + E)` vertical producer-consumer fusion replay and stage-chain verification.

use zed_hash::{FxHashMap, FxHashSet};
use zed_zir::{AliasClass, NodeId, RegionId, ValueId, ZirModule, ZirType};

use crate::cert::FusionCert;

use super::analyze::{AnalyzedNode, CountedLoop, HighNode, HighOp, LoopRole};
use super::analyze_loop::check_loop_len_guard_exclusive;
use super::emit::{
    SourceKind, emit_guarded_theta, emit_source_elem, emit_source_setup, source_kind_of,
};
use super::emit_stages::{ProducerStage, emit_pipeline_body};
use super::emit_terminal::TerminalBuilder;
use super::guards_algebra::{
    LayoutFlags, reindex_is_strictly_order_preserving, remap_layout_flags,
};
use super::index::{EditBatch, VerifyIndex, node_span};
use super::replay::{ReplayedFusion, finish_replay, verify_stage_properties};
use super::replay_high::emit_vertical_high;
use super::{FuseCheckContext, FuseCheckError};

pub(crate) struct VerticalChain<'a> {
    pub(crate) root_src: ValueId,
    pub(crate) stages: Vec<ProducerStage<'a>>,
    pub(crate) producer_nodes: Vec<NodeId>,
    pub(crate) layout: LayoutFlags,
    pub(crate) index_preserving: bool,
    pub(crate) key_valid: bool,
    pub(crate) order_preserving: bool,
    pub(crate) first_reordering: Option<NodeId>,
    pub(crate) may_shrink_to_empty: bool,
}

pub(crate) fn replay_vertical(
    before: &ZirModule,
    idx: &VerifyIndex,
    fusion: &FusionCert,
    ctx: &FuseCheckContext,
    prod_map: &FxHashMap<NodeId, AnalyzedNode>,
    cons_map: &FxHashMap<NodeId, AnalyzedNode>,
    step_idx: usize,
) -> Result<ReplayedFusion, FuseCheckError> {
    let (theta_consumers, high_consumers) = collect_sorted_consumers(fusion, cons_map)?;
    let mut module = before.clone();
    let mut batch = EditBatch::new(&module);
    let mut claimed: FxHashSet<NodeId> = FxHashSet::default();
    let mut pre_thetas: Vec<(NodeId, Vec<bool>)> = Vec::new();
    let mut total_deforested = 0usize;
    let mut all_affine = true;
    let mut all_unique = true;

    for cl in theta_consumers {
        check_loop_len_guard_exclusive(idx, cl)?;
        let chain = collect_vertical_chain(
            before,
            idx,
            prod_map,
            cl.region,
            cl.src,
            cl.src_internal_uses,
            &mut claimed,
            step_idx,
        )?;
        let (tn, slot_u, u_pres) =
            emit_vertical_theta(&mut module, idx, cl, &chain, ctx, &mut batch, step_idx)?;
        total_deforested += chain.producer_nodes.len();
        all_affine &= chain.layout.is_affine;
        all_unique &= u_pres;
        pre_thetas.push((tn, slot_u));
    }

    for hn in high_consumers {
        let mut chain = collect_vertical_chain(
            before,
            idx,
            prod_map,
            hn.region,
            hn.op.src(),
            1 + keypath_source_uses(before, hn.out_val, hn.op.src()),
            &mut claimed,
            step_idx,
        )?;
        let (tn, slot_u, u_pres) =
            emit_vertical_high(&mut module, idx, hn, &mut chain, &mut batch, step_idx)?;
        total_deforested += chain.producer_nodes.len();
        all_affine &= chain.layout.is_affine;
        all_unique &= u_pres;
        pre_thetas.push((tn, slot_u));
    }

    if claimed.len() != prod_map.len() {
        return Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "unconsumed producer node listed in fusion certificate",
        });
    }
    finish_replay(
        &mut module,
        &mut batch,
        pre_thetas,
        total_deforested,
        all_affine,
        all_unique,
        step_idx,
    )
}

fn collect_sorted_consumers<'a>(
    fusion: &FusionCert,
    cons_map: &'a FxHashMap<NodeId, AnalyzedNode>,
) -> Result<(Vec<&'a CountedLoop>, Vec<&'a HighNode>), FuseCheckError> {
    let mut theta_consumers: Vec<&CountedLoop> = Vec::new();
    let mut high_consumers: Vec<&HighNode> = Vec::new();
    for a in cons_map.values() {
        match a {
            AnalyzedNode::Loop(cl) => {
                let inferred = cl.role.builder_kind();
                if inferred != fusion.builder {
                    return Err(FuseCheckError::BuilderMismatch {
                        declared: fusion.builder,
                        inferred,
                    });
                }
                theta_consumers.push(cl);
            }
            AnalyzedNode::High(hn) => {
                let Some(inferred) = hn.op.consumer_builder_kind() else {
                    return Err(FuseCheckError::ReplayMismatch {
                        step: 0,
                        reason: "High-ZIR op cannot act as a vertical fusion consumer",
                    });
                };
                if inferred != fusion.builder {
                    return Err(FuseCheckError::BuilderMismatch {
                        declared: fusion.builder,
                        inferred,
                    });
                }
                high_consumers.push(hn);
            }
        }
    }
    theta_consumers.sort_by_key(|a| std::cmp::Reverse((a.region, a.pos_in_region)));
    high_consumers.sort_by_key(|a| std::cmp::Reverse((a.region, a.pos_in_region)));
    Ok((theta_consumers, high_consumers))
}

struct ChainAccum<'a> {
    rev_stages: Vec<ProducerStage<'a>>,
    producer_nodes: Vec<NodeId>,
    layout: LayoutFlags,
    order_preserving: bool,
    first_reordering: Option<NodeId>,
}

#[expect(
    clippy::too_many_arguments,
    reason = "vertical chain walker threads module, index, producers, region, start, and step"
)]
fn collect_vertical_chain<'a>(
    before: &ZirModule,
    idx: &VerifyIndex,
    prod_map: &'a FxHashMap<NodeId, AnalyzedNode>,
    rid: RegionId,
    start_src: ValueId,
    start_uses: u32,
    claimed: &mut FxHashSet<NodeId>,
    step_idx: usize,
) -> Result<VerticalChain<'a>, FuseCheckError> {
    let mut acc = ChainAccum {
        rev_stages: Vec::new(),
        producer_nodes: Vec::new(),
        layout: LayoutFlags::none(),
        order_preserving: true,
        first_reordering: None,
    };
    let mut cur_val = start_src;
    let mut cur_uses = start_uses;
    let mut seen_vals: FxHashSet<ValueId> = FxHashSet::default();

    while seen_vals.insert(cur_val) {
        let Some(prod_nid) = idx.producer(cur_val) else {
            break;
        };
        let Some(analyzed) = prod_map.get(&prod_nid) else {
            break;
        };
        if !claimed.insert(prod_nid) || idx.use_count(cur_val) != cur_uses {
            return Err(FuseCheckError::EscapingIntermediate { value: cur_val });
        }
        let (next_val, next_uses) =
            step_chain_producer(before, idx, prod_map, rid, analyzed, &mut acc, step_idx)?;
        cur_val = next_val;
        cur_uses = next_uses;
    }
    if acc.rev_stages.is_empty() {
        return Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "consumer has no matching producer chain in certificate",
        });
    }
    acc.rev_stages.reverse();
    let (index_preserving, key_valid, may_shrink_to_empty) =
        verify_stage_properties(&acc.rev_stages, step_idx)?;
    Ok(VerticalChain {
        root_src: cur_val,
        stages: acc.rev_stages,
        producer_nodes: acc.producer_nodes,
        layout: acc.layout,
        index_preserving,
        key_valid,
        order_preserving: acc.order_preserving,
        first_reordering: acc.first_reordering,
        may_shrink_to_empty,
    })
}

fn step_chain_producer<'a>(
    before: &ZirModule,
    idx: &VerifyIndex,
    prod_map: &FxHashMap<NodeId, AnalyzedNode>,
    rid: RegionId,
    analyzed: &'a AnalyzedNode,
    acc: &mut ChainAccum<'a>,
    step_idx: usize,
) -> Result<(ValueId, u32), FuseCheckError> {
    match analyzed {
        AnalyzedNode::Loop(pl) => {
            if pl.region != rid
                || !matches!(pl.role, LoopRole::Appender { .. })
                || pl.out_vals.len() != 1
            {
                return Err(FuseCheckError::ReplayMismatch {
                    step: step_idx,
                    reason: "intermediate producer must be a single-output Appender loop in the same region",
                });
            }
            acc.producer_nodes.push(pl.outer_node);
            acc.rev_stages.push(ProducerStage::ThetaApp(pl));
            if idx
                .producer(pl.src)
                .is_some_and(|prev| prod_map.contains_key(&prev))
            {
                check_loop_len_guard_exclusive(idx, pl)?;
            }
            Ok((pl.src, pl.src_internal_uses))
        }
        AnalyzedNode::High(ph) => step_high_producer(before, rid, ph, acc, step_idx),
    }
}

pub(crate) fn keypath_source_uses(module: &ZirModule, out_val: ValueId, src: ValueId) -> u32 {
    u32::try_from(
        module
            .keypaths
            .iter()
            .filter(|kp| kp.value == out_val && kp.source == Some(src))
            .count(),
    )
    .unwrap_or(u32::MAX)
}

fn step_high_producer<'a>(
    before: &ZirModule,
    rid: RegionId,
    ph: &'a HighNode,
    acc: &mut ChainAccum<'a>,
    step_idx: usize,
) -> Result<(ValueId, u32), FuseCheckError> {
    if ph.region != rid {
        return Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "High-ZIR producer must reside in the consumer region",
        });
    }
    match &ph.op {
        HighOp::Reindex {
            src,
            key_fn,
            val_fn,
            info,
        } => {
            let flags = remap_layout_flags(info);
            acc.layout.merge(flags);
            if !reindex_is_strictly_order_preserving(before, *src, info) {
                acc.order_preserving = false;
                acc.first_reordering.get_or_insert(ph.node);
            }
            acc.producer_nodes.push(ph.node);
            acc.rev_stages.push(ProducerStage::HighReindex {
                node: ph.node,
                key_fn: *key_fn,
                val_fn: *val_fn,
                info: info.clone(),
                affine_stride_ok: flags.linear_stride_eligible,
                is_array_out: matches!(ph.out_fact.ty, ZirType::Array(_)),
            });
            Ok((*src, 1 + keypath_source_uses(before, ph.out_val, *src)))
        }
        HighOp::Discard {
            src,
            pred_fn,
            pred_arity,
        } => {
            acc.producer_nodes.push(ph.node);
            acc.rev_stages.push(ProducerStage::HighDiscard {
                node: ph.node,
                pred_fn: *pred_fn,
                pred_arity: *pred_arity,
                is_array_out: matches!(ph.out_fact.ty, ZirType::Array(_)),
            });
            Ok((*src, 1 + keypath_source_uses(before, ph.out_val, *src)))
        }
        HighOp::WhereMap {
            src,
            map_fn,
            map_arity,
            skip_sym,
        } => {
            acc.producer_nodes.push(ph.node);
            acc.rev_stages.push(ProducerStage::HighWhereMap {
                node: ph.node,
                map_fn: *map_fn,
                map_arity: *map_arity,
                skip_sym: *skip_sym,
                is_array_out: matches!(ph.out_fact.ty, ZirType::Array(_)),
            });
            Ok((*src, 1 + keypath_source_uses(before, ph.out_val, *src)))
        }
        HighOp::Group { .. } | HighOp::PrefixScan { .. } => Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "Group/PrefixScan cannot act as an intermediate vertical producer",
        }),
    }
}

fn check_theta_consumer_compat(
    module: &ZirModule,
    batch: &EditBatch,
    consumer: &CountedLoop,
    chain: &VerticalChain<'_>,
    ctx: &FuseCheckContext,
    step_idx: usize,
) -> Result<(), FuseCheckError> {
    if !chain.index_preserving && consumer.uses_idx_in_body {
        return Err(FuseCheckError::KeyValidityViolation {
            node: consumer.outer_node,
            reason: "consumer reads induction index after index-shifting producer",
        });
    }
    if !consumer.is_guarded && chain.may_shrink_to_empty {
        return Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "unguarded Theta consumer follows a shrinking producer",
        });
    }
    if !chain.order_preserving {
        let reord = chain.first_reordering.unwrap_or(chain.producer_nodes[0]);
        consumer
            .role
            .check_order_compatible(reord, consumer.outer_node, ctx)?;
    }
    let root_kind = source_kind_of(module, batch.resolve(chain.root_src)).ok_or(
        FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "unsupported root source collection type",
        },
    )?;
    if root_kind == SourceKind::Map && consumer.uses_idx_in_body {
        return Err(FuseCheckError::KeyValidityViolation {
            node: consumer.outer_node,
            reason: "consumer reads ordinal index over Map root source",
        });
    }
    Ok(())
}

fn emit_vertical_theta(
    module: &mut ZirModule,
    idx: &VerifyIndex,
    consumer: &CountedLoop,
    chain: &VerticalChain<'_>,
    ctx: &FuseCheckContext,
    batch: &mut EditBatch,
    step_idx: usize,
) -> Result<(NodeId, Vec<bool>, bool), FuseCheckError> {
    check_theta_consumer_compat(module, batch, consumer, chain, ctx, step_idx)?;
    let anchor = consumer.outer_node;
    let span = node_span(module, anchor);
    let iter = emit_source_setup(module, batch, consumer.region, anchor, chain.root_src, span)
        .ok_or(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "cannot emit source setup for root collection",
        })?;
    let mut acc_facts = consumer.acc_facts.clone();
    let u_pres = consumer.role.preserves_unique_reuse();
    if let Some(first) = acc_facts.first_mut() {
        if u_pres {
            first.alias = AliasClass::Unique;
        } else if matches!(first.alias, AliasClass::Unique)
            && !matches!(consumer.role, LoopRole::Merger { .. })
        {
            first.alias = AliasClass::Shared;
        }
    }
    let slot_unique: Vec<bool> = acc_facts
        .iter()
        .map(|f| matches!(f.alias, AliasClass::Unique))
        .collect();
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
    for (&old_v, &new_v) in consumer.out_vals.iter().zip(fused_outs.iter()) {
        batch.substitute(old_v, new_v);
    }
    batch.mark_dead(consumer.outer_node);
    for &pn in &chain.producer_nodes {
        batch.mark_dead(pn);
    }
    Ok((theta_nid, slot_unique, u_pres))
}
