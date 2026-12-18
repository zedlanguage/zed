//! `UMP-8D` StreamPlan & Faceted Generator Bridge for Zero-Allocation Stream Fusion.
//!
//! Unifies Zed's `StreamPlan` / `FusedPushPull`, `Range`, `::bytes` (`StrBytes`),
//! `::chars` (`StrCodepoints`), `StrSplit`, `Bytes`, and `Array` pipelines feeding
//! `.where`, `.whereMap`, `.map`, `.any`, `.all`, `.none`, `.find`, and `.fold`
//! consumers under UMP Tier-0 (`Elided::FusedStream`).

#![forbid(unsafe_code)]

mod analyze;
mod analyze_stage;
mod guards;
mod lower;
mod lower_emit;
mod types;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_builders;
#[cfg(test)]
mod tests_edges;
#[cfg(test)]
mod tests_else_sc;
#[cfg(test)]
mod tests_guards;

use zed_ds::Id;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_zir::{ZirModule, alpha_hash_module, validate_module};

use crate::laws::compact::compact_module_with_node_map;
use crate::laws::index::{ModuleIndex, RewriteBatch};
use crate::stream_fuse::{StreamFuseConfig, optimize_stream_plan};

pub use types::{
    ElidedStreamMeta, SkipReason, StreamBridgeCert, StreamBridgeConfig, StreamBridgeError,
    StreamBridgeOutcome, StreamBridgeReport, StreamBridgeSite, StreamBridgeSkip, StreamSourceKind,
    StreamStageOp, StreamTerminalKind, UMP_TIER0_FUSED_STREAM_TAG,
};

/// Normalizes and fuses eligible stream, range, and faceted-generator pipelines
/// in `module` into single allocation-less `Theta` loops under UMP Tier-0
/// (`Elided::FusedStream`), and bridges attached `ZirModule::stream_plans` into
/// `FusedPushPull`.
///
/// # Errors
/// Returns [`StreamBridgeError::InvalidZir`] if the input or fused module fails
/// ZIR structural validation, or [`StreamBridgeError::StreamPlan`] if an attached
/// `StreamPlan` fails validation/certification.
pub fn fuse_stream_pipelines(
    module: &ZirModule,
    config: &StreamBridgeConfig,
) -> Result<StreamBridgeOutcome, StreamBridgeError> {
    validate_module(module)?;
    let interner = Interner::new();
    let before_digest = alpha_hash_module(module, &interner).unwrap_or(Digest::from_bytes([0; 32]));

    let mut work = module.clone();
    let idx = ModuleIndex::build(&work);
    let analysis = analyze::analyze_stream_pipelines(&work, &idx, config);

    let mut report = StreamBridgeReport {
        fused_sites: Vec::new(),
        skipped_sites: analysis.skips,
        total_elided_streams: 0,
        bridged_stream_plans: 0,
    };

    if !analysis.pipelines.is_empty() {
        let mut batch = RewriteBatch::new(&work, config.max_pipelines);
        let lowered =
            lower::lower_stream_pipelines(&mut work, &idx, &analysis.pipelines, &mut batch);
        let (compacted, node_map) = compact_module_with_node_map(&mut work, &mut batch)?;
        work = compacted;
        for (mut site, old_fused_nid) in lowered {
            site.fused_node = node_map.get(old_fused_nid.index()).copied().flatten();
            report.total_elided_streams += site.elided_intermediates;
            report.fused_sites.push(site);
        }
    }

    if config.enable_stream_plans && !work.stream_plans.is_empty() {
        bridge_attached_stream_plans(&mut work, &mut report)?;
    }

    validate_module(&work)?;
    let after_digest = alpha_hash_module(&work, &interner).unwrap_or(Digest::from_bytes([0; 32]));
    let cert = StreamBridgeCert::build(before_digest, after_digest, &report);

    Ok(StreamBridgeOutcome {
        module: work,
        report,
        cert,
    })
}

fn bridge_attached_stream_plans(
    module: &mut ZirModule,
    report: &mut StreamBridgeReport,
) -> Result<(), StreamBridgeError> {
    let sp_cfg = StreamFuseConfig::default();
    let mut updated = Vec::with_capacity(module.stream_plans.len());
    for (plan_index, plan) in module.stream_plans.iter().enumerate() {
        let res = optimize_stream_plan(plan, &sp_cfg)?;
        let fused_chains = res.stats.chains_fused;
        if fused_chains > 0 {
            report.bridged_stream_plans += 1;
            report.total_elided_streams += fused_chains;
            report.fused_sites.push(StreamBridgeSite {
                original_consumer: zed_zir::NodeId(0),
                fused_node: None,
                source_kind: StreamSourceKind::StreamPlanSource { plan_index },
                stages: vec![StreamStageOp::Where, StreamStageOp::Map],
                terminal: StreamTerminalKind::StreamPlanFused,
                elided_intermediates: fused_chains,
                elided_meta: Vec::new(),
            });
        }
        updated.push(res.optimized);
    }
    module.stream_plans = updated;
    Ok(())
}
