//! Recursive deforestation, Value-Hole TRMC stage fusion, and recursive container
//! stage fusion pass over RVSDG [`ZirModule`] with independent `zed-verify`
//! [`RecFuseCert`] emission (`R4-02b/rec-fuse`, `design/05-01 §2.4.3`,
//! `design/05-03 §4.3 & §7`).

#[path = "rec_fuse_analyze.rs"]
pub(crate) mod analyze;
#[path = "rec_fuse_analyze_effects.rs"]
pub(crate) mod analyze_effects;
#[path = "rec_fuse_analyze_rec.rs"]
pub(crate) mod analyze_rec;
#[path = "rec_fuse_analyze_reindex.rs"]
mod analyze_reindex;
#[path = "rec_fuse_analyze_stream.rs"]
mod analyze_stream;
#[path = "rec_fuse_batch.rs"]
mod batch;
#[path = "rec_fuse_builder.rs"]
mod builder;
#[path = "rec_fuse_eval.rs"]
mod eval;
#[path = "rec_fuse_lower.rs"]
mod lower;
#[path = "rec_fuse_lower_dispatch.rs"]
mod lower_dispatch;
#[path = "rec_fuse_lower_emit.rs"]
mod lower_emit;
#[path = "rec_fuse_lower_stream.rs"]
mod lower_stream;
#[path = "rec_fuse_lower_trmc.rs"]
mod lower_trmc;

pub use self::eval::{
    RecFuseChainSpec, RecFuseEvalResult, RecFuseEvalStats, RecFuseFoldOp, RecFuseParityReport,
    RecFuseStageOp, eval_rec_fuse_deforest_in_place, eval_rec_fuse_fused, eval_rec_fuse_reference,
    eval_rec_fuse_trmc_in_place, verify_rec_fuse_chain_parity,
};

use thiserror::Error;
use zed_ds::Id;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_verify::rec_fuse_check::{
    FuncNodeFenwick, RecFuseModuleHasher, SpliceIndexState, compact_live_module,
    compute_func_node_counts, splice_func_patch,
};
use zed_verify::{
    RecFuseCert, RecFuseCheckError, RecFuseKind, RecFuseStep, compute_rec_fuse_cert_digest,
    encode_rec_fuse_cert, verify_rec_fuse_cert,
};
use zed_zir::{FuncId, NodeKind, ZirError, ZirModule, alpha_hash_module, validate_module};

use crate::laws::OptLevel;

use self::analyze::{AnalyzeIdx, FusionCandidate};
use self::batch::collect_caller_batch;
use self::lower::OptCloneScratch;
use self::lower_dispatch::build_batch_patch;

/// Configuration for [`optimize_rec_fuse`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecFuseConfig {
    /// Optimization level (`OptLevel::Fast` disables fusion by default).
    pub opt_level: OptLevel,
    /// Enables [`RecFuseKind::RecDeforest`] (recursive producer -> fold consumer).
    pub enable_deforest: bool,
    /// Enables [`RecFuseKind::TrmcStageFuse`] (chained Value-Hole TRMC stages).
    pub enable_trmc_stage_fuse: bool,
    /// Enables [`RecFuseKind::RecContainerFuse`] (`Theta` stream & bijective `Reindex`).
    pub enable_container_fuse: bool,
    /// Allows linear stride-stepping metadata on affine layout bijections (`is_affine == true`).
    /// Never enables linear stride-stepping on Entry-10 non-affine XOR swizzles.
    pub allow_affine_stride: bool,
    /// Explicit budget on fusion steps applied in one invocation (`usize::MAX` = unbounded).
    pub max_fusions: usize,
    /// Independently runs [`verify_rec_fuse_cert`] before returning.
    pub verify_after: bool,
    /// Embeds canonical binary certificate bytes via [`encode_rec_fuse_cert`].
    pub emit_binary_cert: bool,
}

impl Default for RecFuseConfig {
    fn default() -> Self {
        Self::release()
    }
}

impl RecFuseConfig {
    /// Release configuration: all 3 recursive/container fusion classes + TCB verification enabled,
    /// with unbounded fusion budget (`usize::MAX`).
    #[must_use]
    pub const fn release() -> Self {
        Self {
            opt_level: OptLevel::Release,
            enable_deforest: true,
            enable_trmc_stage_fuse: true,
            enable_container_fuse: true,
            allow_affine_stride: true,
            max_fusions: usize::MAX,
            verify_after: true,
            emit_binary_cert: true,
        }
    }

    /// Debug configuration: disables fusion while emitting a verified zero-step certificate.
    #[must_use]
    pub const fn debug() -> Self {
        Self {
            opt_level: OptLevel::Fast,
            enable_deforest: false,
            enable_trmc_stage_fuse: false,
            enable_container_fuse: false,
            allow_affine_stride: false,
            max_fusions: 0,
            verify_after: true,
            emit_binary_cert: false,
        }
    }
}

/// Summary statistics emitted by [`optimize_rec_fuse`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RecFuseStats {
    /// Total certified fusion steps applied.
    pub steps_applied: usize,
    /// Count of [`RecFuseKind::RecDeforest`] steps applied.
    pub deforest_fusions: usize,
    /// Count of [`RecFuseKind::TrmcStageFuse`] steps applied.
    pub trmc_stage_fusions: usize,
    /// Count of [`RecFuseKind::RecContainerFuse`] steps applied.
    pub container_stage_fusions: usize,
    /// Total eliminated intermediate heap allocation sites.
    pub deforested_allocs: u64,
    /// `true` iff `max_fusions` halted further rewriting.
    pub budget_exhausted: bool,
}

/// Complete output of [`optimize_rec_fuse`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecFuseResult {
    /// Fused, validated [`ZirModule`].
    pub module: ZirModule,
    /// Self-contained [`RecFuseCert`] verifiable by `zed-verify`.
    pub cert: RecFuseCert,
    /// Optional canonical binary encoding of `cert`.
    pub cert_bytes: Option<Vec<u8>>,
    /// Summary statistics.
    pub stats: RecFuseStats,
}

/// Typed errors returned by [`optimize_rec_fuse`] and chain parity checks.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RecFuseError {
    /// Input or rewritten ZIR failed structural validation.
    #[error("invalid ZIR module: {0}")]
    InvalidZir(#[from] ZirError),
    /// Independent `zed-verify` TCB verification rejected the emitted certificate.
    #[error("RecFuseCert verification failed: {0}")]
    VerifyFailed(#[from] RecFuseCheckError),
    /// Value-Hole or deforestation stream execution parity check failed.
    #[error("recursive fusion parity mismatch: {reason}")]
    ParityMismatch {
        /// Static diagnostic reason.
        reason: &'static str,
    },
}

/// Runs the certified recursive deforestation, Value-Hole TRMC stage fusion, and
/// recursive container stage fusion pass over `module` in strictly
/// `O((V + E) log F)` time, borrowing `module` lazily until a fusion applies.
///
/// # Errors
/// Returns [`RecFuseError::InvalidZir`] on invalid ZIR, or
/// [`RecFuseError::VerifyFailed`] if `config.verify_after` fails.
pub fn optimize_rec_fuse(
    module: &ZirModule,
    interner: &Interner,
    config: &RecFuseConfig,
) -> Result<RecFuseResult, RecFuseError> {
    validate_module(module)?;
    let before_digest = alpha_hash_module(module, interner)?;
    let mut cursor = before_digest;
    let mut steps: Vec<RecFuseStep> = Vec::new();
    let mut stats = RecFuseStats::default();

    let has_unclonable_par = module.nodes.iter_enumerated().any(|(_, n)| {
        matches!(
            n.kind,
            NodeKind::ParBool { .. } | NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. }
        )
    });
    let any_enabled =
        (config.enable_deforest || config.enable_trmc_stage_fuse || config.enable_container_fuse)
            && module.cryptosafe_funcs.is_empty()
            && !has_unclonable_par;
    let out_module =
        if config.opt_level == OptLevel::Release && config.max_fusions > 0 && any_enabled {
            run_incremental_fusion(
                module,
                before_digest,
                interner,
                config,
                &mut cursor,
                &mut steps,
                &mut stats,
            )?
        } else {
            module.clone()
        };

    let mut cert = RecFuseCert {
        before_digest,
        after_digest: cursor,
        steps,
        cert_digest: Digest::from_bytes([0u8; 32]),
    };
    cert.cert_digest = compute_rec_fuse_cert_digest(&cert);

    if config.verify_after {
        verify_rec_fuse_cert(module, &out_module, &cert, interner)?;
    }
    let cert_bytes = config.emit_binary_cert.then(|| encode_rec_fuse_cert(&cert));
    Ok(RecFuseResult {
        module: out_module,
        cert,
        cert_bytes,
        stats,
    })
}

fn run_incremental_fusion(
    module: &ZirModule,
    before_digest: Digest,
    interner: &Interner,
    config: &RecFuseConfig,
    cursor: &mut Digest,
    steps: &mut Vec<RecFuseStep>,
    stats: &mut RecFuseStats,
) -> Result<ZirModule, RecFuseError> {
    let mut idx = AnalyzeIdx::build(module)?;
    let fcount = module.funcs.len();
    let Some((first_fi, first_batch)) =
        find_first_batch_borrowed(module, &idx, interner, config, 0..fcount)
    else {
        return Ok(module.clone());
    };

    let mut current = module.clone();
    let mut fenwick = FuncNodeFenwick::new(compute_func_node_counts(&current));
    let mut hasher = RecFuseModuleHasher::new(
        &current,
        &idx.region_orders,
        &idx.remap_index,
        &idx.keypath_index,
        before_digest,
        interner,
    )?;
    let mut scratch = OptCloneScratch::new();
    let mut next_batch = Some(first_batch);
    let mut fi = first_fi;

    while fi < fcount {
        let budget_left = config.max_fusions.saturating_sub(steps.len());
        let batch = match next_batch.take() {
            Some(b) => b,
            None => collect_caller_batch(
                &current,
                &idx,
                interner,
                config,
                FuncId(fi as u32),
                budget_left.max(1),
            ),
        };
        if batch.is_empty() {
            fi += 1;
            continue;
        }
        if budget_left == 0 {
            stats.budget_exhausted = true;
            break;
        }
        apply_caller_batch(
            &mut current,
            &mut idx,
            &mut fenwick,
            &mut hasher,
            &mut scratch,
            &batch,
            config.allow_affine_stride,
            interner,
            cursor,
            steps,
            stats,
        )?;
    }
    Ok(compact_live_module(
        &current,
        &idx.region_orders,
        &idx.remap_index,
        &idx.keypath_index,
    )?)
}

fn find_first_batch_borrowed(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    interner: &Interner,
    config: &RecFuseConfig,
    range: std::ops::Range<usize>,
) -> Option<(usize, Vec<FusionCandidate>)> {
    for fi in range {
        let b = collect_caller_batch(
            module,
            idx,
            interner,
            config,
            FuncId(fi as u32),
            config.max_fusions,
        );
        if !b.is_empty() {
            return Some((fi, b));
        }
    }
    None
}

#[expect(
    clippy::too_many_arguments,
    reason = "applies one O(|caller| + log F) batched caller rewrite and updates indices/hasher"
)]
fn apply_caller_batch(
    current: &mut ZirModule,
    idx: &mut AnalyzeIdx,
    fenwick: &mut FuncNodeFenwick,
    hasher: &mut RecFuseModuleHasher,
    scratch: &mut OptCloneScratch,
    batch: &[FusionCandidate],
    allow_affine_stride: bool,
    interner: &Interner,
    cursor: &mut Digest,
    steps: &mut Vec<RecFuseStep>,
    stats: &mut RecFuseStats,
) -> Result<(), RecFuseError> {
    let built = build_batch_patch(current, idx, fenwick, batch, allow_affine_stride, scratch)?;
    let mut sidx = SpliceIndexState {
        region_orders: &mut idx.region_orders,
        use_counts: &mut idx.use_counts,
        remap_index: &mut idx.remap_index,
        keypath_index: &mut idx.keypath_index,
        keypath_regions: &mut idx.keypath_regions,
    };
    let new_nodes = splice_func_patch(
        current,
        built.caller_func,
        built.old_body,
        built.patch,
        &mut sidx,
    )?;
    fenwick.set(built.caller_func.index(), new_nodes);
    idx.refresh_func_roles(current, built.caller_func);
    let next_digest = hasher.update_func(
        current,
        &idx.region_orders,
        &idx.remap_index,
        &idx.keypath_index,
        built.caller_func,
        interner,
    )?;
    let last_j = built.witnesses.len() - 1;
    for (j, (kind, witness)) in built.witnesses.into_iter().enumerate() {
        stats.steps_applied += 1;
        stats.deforested_allocs += u64::from(witness.deforested_allocs());
        match kind {
            RecFuseKind::RecDeforest => stats.deforest_fusions += 1,
            RecFuseKind::TrmcStageFuse => stats.trmc_stage_fusions += 1,
            RecFuseKind::RecContainerFuse => stats.container_stage_fusions += 1,
        }
        steps.push(RecFuseStep {
            kind,
            witness,
            before_step_digest: *cursor,
            after_step_digest: if j == last_j { next_digest } else { *cursor },
        });
    }
    *cursor = next_digest;
    Ok(())
}

impl FusionCandidate {
    pub(crate) const fn kind(&self) -> RecFuseKind {
        match self {
            Self::Deforest(_) => RecFuseKind::RecDeforest,
            Self::TrmcStage(_) => RecFuseKind::TrmcStageFuse,
            Self::ThetaStream(_) | Self::ReindexMap(_) => RecFuseKind::RecContainerFuse,
        }
    }
}

#[cfg(test)]
mod tests {
    use zed_hash::Digest;
    use zed_intern::Interner;
    use zed_zir::{NodeId, Region, RegionKind, ZirModule};

    use super::{RecFuseConfig, RecFuseError, RecFuseStats, run_incremental_fusion};

    #[test]
    fn run_incremental_fusion_propagates_invalid_zir_error() {
        let interner = Interner::new();
        let mut bad = ZirModule::default();
        bad.regions.push(Region {
            kind: RegionKind::Function,
            params: Vec::new(),
            nodes: vec![NodeId(99)],
            results: Vec::new(),
        });
        let mut cursor = Digest::ZERO;
        let mut steps = Vec::new();
        let mut stats = RecFuseStats::default();
        let res = run_incremental_fusion(
            &bad,
            Digest::ZERO,
            &interner,
            &RecFuseConfig::release(),
            &mut cursor,
            &mut steps,
            &mut stats,
        );
        assert!(matches!(res, Err(RecFuseError::InvalidZir(_))));
    }
}
