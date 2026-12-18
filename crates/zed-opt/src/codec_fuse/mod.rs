//! UMP-8B: Multi-Stage Allocation-Less Push-Automaton Codec Fusion (`Law M6`).
//!
//! Composes multi-stage codec and structured-data pipelines:
//! `raw: Bytes -> Stage 1 (1-to-N) -> Stage 2 (N-to-1 / RecordMake) -> Stage 3 (where/map) -> Sink`
//! iteratively into ONE single allocation-less `Theta` loop with `0 B` intermediate
//! buffer allocations, then hands off structured `RecordMake`/`RecordGet` sites to
//! [`crate::loop_record_sroa::sroa_loop_records_validated`] so every record field
//! scalarizes into SSA registers.

#![forbid(unsafe_code)]

pub mod cert;
mod clone;
mod emit;
mod fuse_pair;
pub mod graph;
mod scan;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_cov;
#[cfg(test)]
mod tests_cov_extra;
#[cfg(test)]
mod tests_multistage;

use thiserror::Error;
use zed_ds::Id;
use zed_intern::Interner;
use zed_zir::{FuncId, ZirError, ZirModule, alpha_hash_module, validate_module};

use crate::codec_fuse::cert::build_codec_fuse_cert;
pub use crate::codec_fuse::cert::{
    CarrierKind, CodecFuseCert, CodecFuseCertError, CodecStageSummary, StageRole,
    compute_codec_fuse_cert_digest, verify_codec_fuse_cert,
};
use crate::codec_fuse::fuse_pair::fuse_producer_consumer;
pub use crate::codec_fuse::graph::RejectReason;
use crate::codec_fuse::graph::scan_region_stage_graph;
use crate::loop_record_sroa::sroa_loop_records_validated;
use crate::wave_o8_util::compute_region_preorder_and_crypto;

/// Default maximum fixed-point composition rounds per function.
pub const DEFAULT_MAX_ROUNDS: usize = 16;

/// Configuration for [`fuse_codec_pipelines`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodecFuseConfig {
    /// Master enable switch.
    pub enabled: bool,
    /// Maximum fixed-point fusion rounds per region.
    pub max_rounds: usize,
    /// When `true`, run `loop_record_sroa` after fusion to scalarize direct `RecordMake`s.
    pub run_sroa_handoff: bool,
    /// When `true`, emit and independently verify a framed [`CodecFuseCert`].
    pub certify: bool,
}

impl CodecFuseConfig {
    /// Standard release-mode configuration with SROA handoff and certification enabled.
    #[must_use]
    pub const fn release() -> Self {
        Self {
            enabled: true,
            max_rounds: DEFAULT_MAX_ROUNDS,
            run_sroa_handoff: true,
            certify: true,
        }
    }

    /// Disabled configuration (no-op pass).
    #[must_use]
    pub const fn disabled() -> Self {
        Self {
            enabled: false,
            max_rounds: 0,
            run_sroa_handoff: false,
            certify: false,
        }
    }
}

impl Default for CodecFuseConfig {
    fn default() -> Self {
        Self::release()
    }
}

/// Summary counters and diagnostics produced by [`fuse_codec_pipelines`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CodecFuseReport {
    /// Number of pairwise stage fusions performed across all fixed-point rounds.
    pub stages_fused: usize,
    /// Number of non-escaping intermediate buffers eliminated.
    pub buffers_eliminated: usize,
    /// Number of producer emit sites rewritten into inline consumer transitions.
    pub emit_sites_rewritten: usize,
    /// Number of `RecordMake` allocations eliminated by post-fusion SROA handoff.
    pub sroa_records_eliminated: usize,
    /// Number of `RecordGet` projections folded by post-fusion SROA handoff.
    pub sroa_gets_folded: usize,
    /// Fail-closed rejection reasons recorded for non-fusible candidate stages.
    pub rejections: Vec<RejectReason>,
}

impl CodecFuseReport {
    /// Returns `true` iff at least one stage pair was fused.
    #[must_use]
    pub const fn changed(&self) -> bool {
        self.stages_fused > 0
    }
}

/// Complete outcome of [`fuse_codec_pipelines`], including optional [`CodecFuseCert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodecFuseResult {
    /// Quantitative fusion statistics and fail-closed rejection diagnostics.
    pub report: CodecFuseReport,
    /// Framed BLAKE3 certificate emitted when `config.certify` is `true` and fusion fired.
    pub cert: Option<CodecFuseCert>,
}

/// Errors returned by [`fuse_codec_pipelines`].
#[derive(Debug, Error)]
pub enum CodecFuseError {
    /// Input or output ZIR failed structural validation or α-hashing.
    #[error("zir error in codec fusion: {0}")]
    Zir(#[from] ZirError),
    /// Independent certificate verification failed.
    #[error("codec-fuse certificate verification failed: {0}")]
    Cert(#[from] CodecFuseCertError),
}

/// Runs iterative multi-stage push-automaton codec fusion (`Law M6`) across `module`.
///
/// # Errors
/// Returns [`CodecFuseError`] if `module` fails ZIR validation before or after
/// rewriting, or if certificate self-verification fails.
pub fn fuse_codec_pipelines(
    module: &mut ZirModule,
    interner: &Interner,
    config: &CodecFuseConfig,
) -> Result<CodecFuseResult, CodecFuseError> {
    if !config.enabled || config.max_rounds == 0 {
        return Ok(CodecFuseResult {
            report: CodecFuseReport::default(),
            cert: None,
        });
    }
    validate_module(module)?;
    let before_snapshot = if config.certify {
        Some((module.clone(), alpha_hash_module(module, interner)?))
    } else {
        None
    };

    let mut report = CodecFuseReport::default();
    let mut cert_stages = Vec::new();
    run_fusion_rounds(module, config.max_rounds, &mut report, &mut cert_stages);

    if report.changed() {
        if config.run_sroa_handoff {
            let sroa = sroa_loop_records_validated(module);
            report.sroa_records_eliminated = sroa.record_makes_eliminated;
            report.sroa_gets_folded = sroa.record_gets_folded;
        }
        validate_module(module)?;
    }

    let cert = if let Some((before_mod, before_digest)) = before_snapshot
        && !cert_stages.is_empty()
    {
        let after_digest = alpha_hash_module(module, interner)?;
        let c = build_codec_fuse_cert(
            before_digest,
            after_digest,
            cert_stages,
            report.sroa_records_eliminated as u32,
        );
        verify_codec_fuse_cert(&before_mod, module, interner, &c)?;
        Some(c)
    } else {
        None
    };

    Ok(CodecFuseResult { report, cert })
}

fn run_fusion_rounds(
    module: &mut ZirModule,
    max_rounds: usize,
    report: &mut CodecFuseReport,
    cert_stages: &mut Vec<CodecStageSummary>,
) {
    let region_to_func = map_regions_to_funcs(module);
    for _round in 0..max_rounds {
        let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
        let mut round_fused = false;
        for &rid in &preorder {
            let is_crypto = in_crypto.get(rid.index()).copied().unwrap_or(false);
            let sg = scan_region_stage_graph(module, rid, is_crypto);
            for r in sg.rejections {
                if !report.rejections.contains(&r) {
                    report.rejections.push(r);
                }
            }
            if let Some((prod, cons)) = sg.next_pair
                && fuse_producer_consumer(module, rid, &prod, &cons).is_some()
            {
                let func = region_to_func
                    .get(rid.index())
                    .copied()
                    .unwrap_or(FuncId(0));
                report.stages_fused += 1;
                report.buffers_eliminated += 1;
                report.emit_sites_rewritten += prod.emit_sites as usize;
                cert_stages.push(CodecStageSummary {
                    func,
                    producer_role: prod.role,
                    consumer_role: cons.role,
                    carrier: prod.carrier,
                    emit_sites_rewritten: prod.emit_sites,
                    carried_state_slots: cons.state_slots.len() as u32,
                    has_early_stop: cons.early_stop_pred.is_some(),
                });
                round_fused = true;
                break;
            }
        }
        if !round_fused {
            break;
        }
    }
}

fn map_regions_to_funcs(module: &ZirModule) -> Vec<FuncId> {
    let mut owners = vec![FuncId(0); module.regions.len()];
    let mut stack = Vec::new();
    for (fid, fdef) in module.funcs.iter_enumerated() {
        stack.push((fdef.body, false));
        while let Some((rid, _)) = stack.pop() {
            for slot in owners.get_mut(rid.index()).as_mut_slice() {
                **slot = fid;
            }
            for reg in module.regions.get(rid).as_slice() {
                for &nid in &reg.nodes {
                    for n in module.nodes.get(nid).as_slice() {
                        crate::wave_o8_util::push_child_regions(module, n.kind, false, &mut stack);
                    }
                }
            }
        }
    }
    owners
}
