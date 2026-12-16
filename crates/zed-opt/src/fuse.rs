//! Weld builder loop and map-filter-fold fusion engine over RVSDG [`ZirModule`]
//! with self-contained [`zed_verify::VerifyCert`] (`StepJustification::Fusion`)
//! emission (`design/05-compilation-and-runtime/03-optimization-and-certs.md`
//! §1, §4.1–§4.3, §7.1, §8).

#![forbid(unsafe_code)]

mod analyze;
mod analyze_high;
pub(crate) mod analyze_loop;
mod analyze_roles;
mod emit_common;
mod emit_horizontal;
mod emit_stages;
mod emit_stages_ext;
mod emit_terminal;
mod emit_vertical;
mod emit_vertical_high;
pub(crate) mod guards;
pub(crate) mod prune;
mod types;

pub use self::types::{
    FuseConfig, FusePassResult, FusePlan, FuseStats, FusionDirection, PipelineOptConfig,
    PipelineOptResult,
};

use zed_ds::Id;
use zed_hash::ContentAddress;
use zed_intern::Interner;
use zed_verify::{
    BuilderKind, FusionCert, RewriteStep as VerifyRewriteStep, StepJustification, VerifyCert,
    validate_verify_cert,
};
use zed_zir::{NodeId, ZirModule, alpha_hash_module, validate_module};

use crate::OptError;
use crate::laws::compact::compact_module_with_node_map;
use crate::laws::index::{ModuleIndex, RewriteBatch};
use crate::laws::optimize_laws;

use self::analyze::ModuleFuseView;
use self::emit_horizontal::run_horizontal_fusion_sweep;
use self::emit_vertical::run_vertical_fusion_sweep;
use self::guards::debug_fusion_allowed;
use self::types::{BUILDER_ORDER, PendingFusion, builder_slot};

/// Runs the bounded deterministic Weld builder loop and map-filter-fold fusion
/// pass over `module`, returning the fused module, validated [`VerifyCert`],
/// exported [`FusePlan`] records, and [`FuseStats`].
///
/// # Errors
/// Returns [`OptError::InvalidZir`] if `module` (or any fused graph) fails
/// [`validate_module`], or [`OptError::InvalidCert`] if certificate checks fail.
pub fn fuse_module(
    module: &ZirModule,
    interner: &Interner,
    config: &FuseConfig,
) -> Result<FusePassResult, OptError> {
    fuse_module_owned(module.clone(), interner, config)
}

pub(crate) fn fuse_module_owned(
    mut current: ZirModule,
    interner: &Interner,
    config: &FuseConfig,
) -> Result<FusePassResult, OptError> {
    validate_module(&current)?;
    let initial = alpha_hash_module(&current, interner)?;
    let mut cursor = initial;
    let mut steps = Vec::new();
    let mut plans: Vec<FusePlan> = Vec::new();
    let mut stats = FuseStats::default();
    let mut remaining = config.max_fusions;

    if debug_fusion_allowed(config) && config.max_passes > 0 {
        loop {
            if remaining > 0 {
                if stats.passes_run == config.max_passes {
                    break;
                }
                stats.passes_run += 1;
            }
            // At zero budget the sweep probes the final graph without emitting.
            stats.budget_exhausted = false;
            if !run_fuse_round(
                &mut current,
                interner,
                config,
                &mut remaining,
                &mut cursor,
                &mut steps,
                &mut plans,
                &mut stats,
            )? {
                break;
            }
        }
    }
    let cert = VerifyCert {
        initial,
        final_addr: cursor,
        steps,
    };
    validate_verify_cert(&cert)?;
    stats.cert_steps = cert.steps.len();
    Ok(FusePassResult {
        module: current,
        cert,
        plans,
        stats,
    })
}

fn fusion_budget(batch: &mut RewriteBatch) -> Option<()> {
    let available = batch.has_budget();
    batch.budget_hit |= !available;
    available.then_some(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "single fixpoint round orchestrates horizontal and per-builder vertical sweeps"
)]
fn run_fuse_round(
    current: &mut ZirModule,
    interner: &Interner,
    config: &FuseConfig,
    remaining: &mut usize,
    cursor: &mut ContentAddress,
    steps: &mut Vec<VerifyRewriteStep>,
    plans: &mut Vec<FusePlan>,
    stats: &mut FuseStats,
) -> Result<bool, OptError> {
    let mut round_changed = false;
    if config.enable_horizontal {
        for builder in BUILDER_ORDER {
            if !config.is_builder_enabled(builder) {
                continue;
            }
            if run_horizontal_pass(
                current, interner, builder, config, remaining, cursor, steps, plans, stats,
            )? {
                round_changed = true;
            }
        }
    }
    for builder in BUILDER_ORDER {
        if !config.is_builder_enabled(builder) {
            continue;
        }
        if run_vertical_pass(
            current, interner, builder, config, remaining, cursor, steps, plans, stats,
        )? {
            round_changed = true;
        }
    }
    Ok(round_changed)
}

/// Runs [`optimize_laws`] followed by [`fuse_module`] and merges their steps
/// into a single contiguous BLAKE3 [`VerifyCert`].
///
/// # Errors
/// Returns [`OptError::InvalidZir`] or [`OptError::InvalidCert`] if either pass
/// or the combined certificate fails validation.
pub fn optimize_module(
    module: &ZirModule,
    interner: &Interner,
    config: &PipelineOptConfig,
) -> Result<PipelineOptResult, OptError> {
    let law_res = optimize_laws(module, interner, &config.laws)?;
    let fuse_res = fuse_module_owned(law_res.module, interner, &config.fuse)?;
    let law_step_offset = law_res.cert.steps.len();
    let mut combined_steps = law_res.cert.steps;
    combined_steps.extend(fuse_res.cert.steps);
    let cert = VerifyCert {
        initial: law_res.cert.initial,
        final_addr: fuse_res.cert.final_addr,
        steps: combined_steps,
    };
    validate_verify_cert(&cert)?;
    let mut fuse_plans = fuse_res.plans;
    for plan in &mut fuse_plans {
        plan.step_index += law_step_offset;
    }
    Ok(PipelineOptResult {
        module: fuse_res.module,
        cert,
        law_witnesses: law_res.witnesses,
        law_stats: law_res.stats,
        fuse_plans,
        fuse_stats: fuse_res.stats,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "horizontal fusion sweep threads module, interner, builder kind, config, budget, cursor, cert steps, plans, and stats"
)]
fn run_horizontal_pass(
    module: &mut ZirModule,
    interner: &Interner,
    builder: BuilderKind,
    config: &FuseConfig,
    remaining: &mut usize,
    cursor: &mut ContentAddress,
    steps: &mut Vec<VerifyRewriteStep>,
    plans: &mut Vec<FusePlan>,
    stats: &mut FuseStats,
) -> Result<bool, OptError> {
    let idx = ModuleIndex::build(module);
    let view = ModuleFuseView::build(module, &idx, interner, config);
    let mut batch = RewriteBatch::new(module, *remaining);
    let pending = run_horizontal_fusion_sweep(module, &idx, &view, builder, config, &mut batch);
    if batch.budget_hit {
        stats.budget_exhausted = true;
    }
    if pending.is_empty() {
        return Ok(false);
    }
    *remaining = batch.remaining_budget;
    commit_fusion_sweep(
        module, interner, batch, pending, cursor, steps, plans, stats,
    )?;
    Ok(true)
}

#[expect(
    clippy::too_many_arguments,
    reason = "vertical fusion sweep threads module, interner, builder kind, config, budget, cursor, cert steps, plans, and stats"
)]
fn run_vertical_pass(
    module: &mut ZirModule,
    interner: &Interner,
    builder: BuilderKind,
    config: &FuseConfig,
    remaining: &mut usize,
    cursor: &mut ContentAddress,
    steps: &mut Vec<VerifyRewriteStep>,
    plans: &mut Vec<FusePlan>,
    stats: &mut FuseStats,
) -> Result<bool, OptError> {
    let idx = ModuleIndex::build(module);
    let view = ModuleFuseView::build(module, &idx, interner, config);
    let mut batch = RewriteBatch::new(module, *remaining);
    let pending = run_vertical_fusion_sweep(module, &idx, &view, builder, config, &mut batch);
    if batch.budget_hit {
        stats.budget_exhausted = true;
    }
    if pending.is_empty() {
        return Ok(false);
    }
    *remaining = batch.remaining_budget;
    commit_fusion_sweep(
        module, interner, batch, pending, cursor, steps, plans, stats,
    )?;
    Ok(true)
}

#[expect(
    clippy::too_many_arguments,
    reason = "compaction commit updates module, node maps, cursor, steps, plans, and stats atomically"
)]
fn commit_fusion_sweep(
    module: &mut ZirModule,
    interner: &Interner,
    mut batch: RewriteBatch,
    pending: Vec<PendingFusion>,
    cursor: &mut ContentAddress,
    steps: &mut Vec<VerifyRewriteStep>,
    plans: &mut Vec<FusePlan>,
    stats: &mut FuseStats,
) -> Result<(), OptError> {
    prune::prune_orphaned_pure_defs(module, &mut batch);
    let (mut compacted, node_map) = compact_module_with_node_map(module, &mut batch)?;
    prune::downgrade_shared_container_aliases(&mut compacted);
    validate_module(&compacted)?;
    let after = alpha_hash_module(&compacted, interner)?;

    for prev in plans.iter_mut() {
        if let Some(old_final) = prev.final_fused {
            prev.final_fused = node_map.get(old_final.index()).copied().flatten();
        }
    }

    let step_index = steps.len();
    let step_builder = pending[0].builder;
    let (all_producers, all_consumers, primary_fused) =
        record_pending_plans(pending, &node_map, step_index, plans, stats);

    let mut matched = Vec::with_capacity(all_producers.len() + all_consumers.len());
    matched.extend_from_slice(&all_producers);
    matched.extend_from_slice(&all_consumers);
    matched.sort_unstable();
    matched.dedup();

    steps.push(VerifyRewriteStep {
        before: *cursor,
        after,
        matched,
        justification: StepJustification::Fusion(FusionCert {
            builder: step_builder,
            producers: all_producers,
            consumers: all_consumers,
            fused: primary_fused.map_or(0, |n| n.0),
        }),
    });
    *cursor = after;
    *module = compacted;
    Ok(())
}

fn record_pending_plans(
    pending: Vec<PendingFusion>,
    node_map: &[Option<NodeId>],
    step_index: usize,
    plans: &mut Vec<FusePlan>,
    stats: &mut FuseStats,
) -> (Vec<u32>, Vec<u32>, Option<NodeId>) {
    let mut all_producers = Vec::new();
    let mut all_consumers = Vec::new();
    let mut primary_fused: Option<NodeId> = None;

    for mut item in pending {
        item.producers.sort_unstable();
        item.producers.dedup();
        item.consumers.sort_unstable();
        item.consumers.dedup();
        item.deforested_intermediates.sort_unstable();
        item.deforested_intermediates.dedup();
        let mapped_theta = node_map
            .get(item.pre_compact_theta.index())
            .copied()
            .flatten()
            .unwrap_or(item.pre_compact_theta);
        if primary_fused.is_none() {
            primary_fused = Some(mapped_theta);
        }
        all_producers.extend_from_slice(&item.producers);
        all_consumers.extend_from_slice(&item.consumers);

        stats.fusions_applied += 1;
        if item.direction == FusionDirection::Horizontal {
            stats.horizontal_fusions += 1;
        }
        stats.deforested_intermediates += item.deforested_intermediates.len();
        let slot = builder_slot(item.builder);
        stats.per_builder[slot] = stats.per_builder[slot].saturating_add(1);

        plans.push(FusePlan {
            step_index,
            builder: item.builder,
            direction: item.direction,
            producers: item.producers,
            consumers: item.consumers,
            fused: mapped_theta,
            final_fused: Some(mapped_theta),
            deforested_intermediates: item.deforested_intermediates,
            has_layout_bijection: item.has_layout_bijection,
            is_affine_layout: item.is_affine_layout,
            linear_stride_eligible: item.linear_stride_eligible,
            preserves_unique_reuse: item.preserves_unique_reuse,
            fold_plans: item.fold_plans,
        });
    }
    all_producers.sort_unstable();
    all_producers.dedup();
    all_consumers.sort_unstable();
    all_consumers.dedup();
    (all_producers, all_consumers, primary_fused)
}
