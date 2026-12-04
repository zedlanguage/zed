//! Independent tiny-TCB certificate verifier for recursive deforestation,
//! Value-Hole TRMC stage fusion, and recursive container stage fusion
//! (`R4-02b/rec-fuse`, `design/05-01 §2.4.3`, `design/05-03 §4.3 & §7`).
//!
//! Strictly TCB-isolated: depends ONLY on Layer 0/1 primitives (`zed-ds`,
//! `zed-hash`, `zed-intern`, `zed-num`, `zed-span`, `zed-zir`) and NEVER on
//! `zed-opt`, `zed-check`, `zed-domains`, `zed-stage`, or `zed-codegen`.

use thiserror::Error;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_zir::{
    FuncId, NodeId, RcPlanError, RegionId, ValueId, ZirError, ZirModule, alpha_hash_module,
    plan_module_rc, validate_module, verify_rc_balance,
};

use crate::Grade;
use crate::fuse_check::find_multi_use_unique_values;

#[path = "rec_fuse_check_builder.rs"]
mod builder;
#[path = "rec_fuse_check_codec.rs"]
mod codec;
#[path = "rec_fuse_check_emit.rs"]
mod emit;
#[path = "rec_fuse_check_emit_deforest.rs"]
mod emit_deforest;
#[path = "rec_fuse_check_emit_rec.rs"]
mod emit_rec;
#[path = "rec_fuse_check_emit_stream.rs"]
mod emit_stream;
#[path = "rec_fuse_check_hash.rs"]
mod hash;
#[path = "rec_fuse_check_hash_region.rs"]
mod hash_region;
#[path = "rec_fuse_check_precond.rs"]
mod precond;
#[path = "rec_fuse_check_precond_rec.rs"]
mod precond_rec;
#[path = "rec_fuse_check_precond_reindex.rs"]
mod precond_reindex;
#[path = "rec_fuse_check_precond_stream.rs"]
mod precond_stream;
#[path = "rec_fuse_check_precond_trmc.rs"]
mod precond_trmc;
#[path = "rec_fuse_check_reindex_bind.rs"]
mod reindex_bind;
#[path = "rec_fuse_check_reindex_int.rs"]
mod reindex_int;
#[path = "rec_fuse_check_replay.rs"]
mod replay;
#[path = "rec_fuse_check_splice.rs"]
mod splice;

pub use self::codec::{
    KIND_REC_FUSE_CERT, REC_FUSE_CERT_HASH_TAG, compute_rec_fuse_cert_digest, decode_rec_fuse_cert,
    encode_rec_fuse_cert,
};
pub use self::hash::RecFuseModuleHasher;
pub use self::reindex_bind::verify_reindex_cert_and_key_fn;
pub use self::reindex_int::verify_reindex_map_and_init_pure_int;
pub use self::splice::{
    FuncNodeFenwick, SpliceIndexState, compact_live_module, compute_func_node_counts,
    compute_module_region_orders, splice_func_patch,
};

/// Certified recursive/container fusion rewrite kind (`R4-02b/rec-fuse`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecFuseKind {
    /// Recursive constructor-building producer fused directly into a single-use
    /// tail-recursive consumer fold (`O(1)` stack, `0` intermediate heap cells).
    RecDeforest,
    /// Chained Value-Hole TRMC constructor-tail passes composed into a single
    /// two-phase `O(1)`-stack Value-Hole TRMC `Theta` loop.
    TrmcStageFuse,
    /// Multi-stage container pipeline fusion (`Theta` producer -> consumer fold,
    /// or bijective `Reindex` -> commutative fold with Entry-10 `is_affine` guard).
    RecContainerFuse,
}

/// Concrete sub-pattern for [`RecFuseKind::RecContainerFuse`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContainerFuseSubKind {
    /// `Theta` array-building producer (`ArrayPush`) fused into a guarded `Theta` fold.
    ThetaStreamToFold,
    /// Bijective `PrimOp::Reindex` fused out before `MapValues` -> exact integer
    /// commutative/associative fold, guarded by Entry-10 `is_affine`.
    ReindexMapFold,
}

/// Self-contained structural witness backing one [`RecFuseStep`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecFuseWitness {
    /// Witness for [`RecFuseKind::RecDeforest`].
    RecDeforest {
        /// Enclosing caller function containing the producer/consumer call pair.
        caller_func: FuncId,
        /// Enclosing caller region containing both calls.
        caller_region: RegionId,
        /// Recursive constructor-building producer function.
        producer_func: FuncId,
        /// Tail-recursive list-folding consumer function.
        consumer_func: FuncId,
        /// Producer `Apply(Direct(producer_func))` node in `before`.
        producer_call: NodeId,
        /// Consumer `Apply(Direct(consumer_func))` node in `before`.
        consumer_call: NodeId,
        /// Single-use intermediate value flowing from `producer_call` to `consumer_call`.
        intermediate_value: ValueId,
        /// Input slot (`0` or `1`) of `consumer_call` receiving `intermediate_value`.
        consumer_list_slot: u32,
        /// Fused `Theta` node emitted in `after`.
        fused_theta: NodeId,
        /// Eliminated intermediate constructor allocation sites (must equal derived count).
        deforested_allocs: u32,
    },
    /// Witness for [`RecFuseKind::TrmcStageFuse`].
    TrmcStageFuse {
        /// Enclosing caller function containing the chained TRMC calls.
        caller_func: FuncId,
        /// Enclosing caller region containing both calls.
        caller_region: RegionId,
        /// First Value-Hole TRMC constructor-tail stage function.
        stage1_func: FuncId,
        /// Second Value-Hole TRMC constructor-tail stage function.
        stage2_func: FuncId,
        /// Stage-1 `Apply(Direct(stage1_func))` node in `before`.
        stage1_call: NodeId,
        /// Stage-2 `Apply(Direct(stage2_func))` node in `before`.
        stage2_call: NodeId,
        /// Single-use intermediate list flowing from `stage1_call` to `stage2_call`.
        intermediate_value: ValueId,
        /// Constructor hole slot index (must equal `1` for `(head, tail)` cells).
        hole_field_index: u32,
        /// Fused Phase-1 Value-Hole `Theta` node emitted in `after`.
        fused_theta: NodeId,
        /// Eliminated intermediate constructor allocation sites (must equal derived count).
        deforested_allocs: u32,
    },
    /// Witness for [`RecFuseKind::RecContainerFuse`].
    RecContainerFuse {
        /// Container fusion sub-pattern.
        sub_kind: ContainerFuseSubKind,
        /// Enclosing caller function.
        caller_func: FuncId,
        /// Enclosing caller region.
        caller_region: RegionId,
        /// Producer node (`Theta` for `ThetaStreamToFold`, `PrimOp::Reindex` for `ReindexMapFold`).
        producer_node: NodeId,
        /// Consumer node (`Gamma` guarding fold `Theta`, or `PrimOp::MapValues`).
        consumer_node: NodeId,
        /// Single-use intermediate container value.
        intermediate_value: ValueId,
        /// Auxiliary node (`ArrayLen` for `ThetaStreamToFold`, fold `Gamma`/`Theta` for `ReindexMapFold`).
        aux_node: Option<NodeId>,
        /// Target fused node in `after`.
        fused_node: NodeId,
        /// `true` iff the fused layout bijection is integer/rational-affine (`is_affine_layout_bijection`).
        is_affine_layout: bool,
        /// `true` iff linear stride-stepping was assumed (FORBIDDEN when `!is_affine_layout`!).
        uses_linear_stride: bool,
        /// Eliminated intermediate container allocations (must equal derived count).
        deforested_allocs: u32,
    },
}

impl RecFuseWitness {
    /// Returns the matching [`RecFuseKind`] discriminant for this witness.
    #[must_use]
    pub const fn kind(&self) -> RecFuseKind {
        match self {
            Self::RecDeforest { .. } => RecFuseKind::RecDeforest,
            Self::TrmcStageFuse { .. } => RecFuseKind::TrmcStageFuse,
            Self::RecContainerFuse { .. } => RecFuseKind::RecContainerFuse,
        }
    }

    /// Returns the enclosing `(caller_func, caller_region)` targeted by this witness.
    #[must_use]
    pub(crate) const fn caller(&self) -> (FuncId, RegionId) {
        match *self {
            Self::RecDeforest {
                caller_func,
                caller_region,
                ..
            }
            | Self::TrmcStageFuse {
                caller_func,
                caller_region,
                ..
            }
            | Self::RecContainerFuse {
                caller_func,
                caller_region,
                ..
            } => (caller_func, caller_region),
        }
    }

    /// Returns the claimed eliminated allocation count for this step.
    #[must_use]
    pub const fn deforested_allocs(&self) -> u32 {
        match *self {
            Self::RecDeforest {
                deforested_allocs, ..
            }
            | Self::TrmcStageFuse {
                deforested_allocs, ..
            }
            | Self::RecContainerFuse {
                deforested_allocs, ..
            } => deforested_allocs,
        }
    }
}

/// One atomic certified recursive/container fusion transition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RecFuseStep {
    /// Fusion transformation class (must match `witness.kind()`).
    pub kind: RecFuseKind,
    /// Self-contained structural witness for independent TCB replay.
    pub witness: RecFuseWitness,
    /// α-invariant BLAKE3 module digest immediately before this step.
    pub before_step_digest: Digest,
    /// α-invariant BLAKE3 module digest immediately after this step.
    pub after_step_digest: Digest,
}

/// Self-contained certificate covering an ordered chain of [`RecFuseStep`]s.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecFuseCert {
    /// α-invariant BLAKE3 digest of the unoptimized `before` module.
    pub before_digest: Digest,
    /// α-invariant BLAKE3 digest of the fused `after` module.
    pub after_digest: Digest,
    /// Ordered fusion steps linking `before_digest` to `after_digest`.
    pub steps: Vec<RecFuseStep>,
    /// Framed `Domain::Zir` BLAKE3 commitment over `(before_digest, after_digest, steps)`.
    pub cert_digest: Digest,
}

/// Verified audit report returned by [`verify_rec_fuse_cert`] / [`verify_rec_fuse_step`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RecFuseAuditReport {
    /// Number of independently verified and replayed fusion steps.
    pub steps_verified: usize,
    /// Count of verified [`RecFuseKind::RecDeforest`] steps.
    pub deforest_steps: usize,
    /// Count of verified [`RecFuseKind::TrmcStageFuse`] steps.
    pub trmc_stage_steps: usize,
    /// Count of verified [`RecFuseKind::RecContainerFuse`] steps.
    pub container_stage_steps: usize,
    /// Total eliminated intermediate allocations across all steps (derived from replay).
    pub total_deforested_allocs: u64,
    /// `true` iff `before` and `after` passed Perceus RC balance.
    pub rc_balanced: bool,
    /// `true` iff zero multi-use `AliasClass::Unique` violations exist on `before` and `after`.
    pub unique_aliases_clean: bool,
    /// Proof grade (`Grade::Proved` on successful verification).
    pub grade: Grade,
}

/// Fail-closed error taxonomy for independent `R4-02b/rec-fuse` certificate verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RecFuseCheckError {
    /// Input, intermediate, or output ZIR failed structural validation.
    #[error("invalid ZIR module: {0}")]
    InvalidZir(#[from] ZirError),
    /// Perceus RC planning or static RC balance check failed.
    #[error("Perceus RC balance violation: {0}")]
    RcBalance(#[from] RcPlanError),
    /// `cert.cert_digest` does not match recomputed BLAKE3 commitment.
    #[error("RecFuseCert digest commitment mismatch")]
    CertDigestMismatch,
    /// `cert.before_digest` disagrees with `alpha_hash_module(before)`.
    #[error("RecFuseCert before_digest mismatch")]
    BeforeDigestMismatch,
    /// `cert.after_digest` disagrees with `alpha_hash_module(after)`.
    #[error("RecFuseCert after_digest mismatch")]
    AfterDigestMismatch,
    /// Step `step_index` breaks contiguous BLAKE3 hash chaining.
    #[error("broken RecFuseCert hash chain at step {step_index}")]
    StepChainBroken {
        /// Zero-based step index.
        step_index: usize,
    },
    /// Step `kind` disagrees with `witness.kind()` or carries invalid handles/counts.
    #[error("invalid witness at step {step_index}: {reason}")]
    InvalidStepWitness {
        /// Zero-based step index.
        step_index: usize,
        /// Static diagnostic reason.
        reason: &'static str,
    },
    /// Intermediate producer output escapes or is used more than permitted.
    #[error("intermediate value {value:?} escapes or aliases at step {step_index}")]
    IntermediateEscapes {
        /// Zero-based step index.
        step_index: usize,
        /// Offending intermediate value.
        value: ValueId,
    },
    /// Step attempted to reorder impure or state-bearing operations.
    #[error("impure or state-bearing node {node:?} forbids fusion at step {step_index}")]
    ImpureReorderForbidden {
        /// Zero-based step index.
        step_index: usize,
        /// Offending node (or `NodeId(0)` for a state parameter).
        node: NodeId,
    },
    /// Step would drop or reorder observable failure atoms.
    #[error("failure-atom ordering violation at step {step_index}: {reason}")]
    FailureOrderViolation {
        /// Zero-based step index.
        step_index: usize,
        /// Static diagnostic reason.
        reason: &'static str,
    },
    /// Value-Hole TRMC structural linearity or constructor-tail invariant violated.
    #[error("TRMC linearity violation at step {step_index}: {reason}")]
    InvalidTrmcLinearity {
        /// Zero-based step index.
        step_index: usize,
        /// Static diagnostic reason.
        reason: &'static str,
    },
    /// Entry-10 non-affine XOR swizzle (`is_affine == false`) attempted linear stride-stepping.
    #[error(
        "non-affine Entry-10 swizzle forbids linear stride-stepping on node {node:?} at step {step_index}"
    )]
    NonAffineSwizzleStride {
        /// Zero-based step index.
        step_index: usize,
        /// Offending `PrimOp::Reindex` node.
        node: NodeId,
    },
    /// Multi-use `AliasClass::Unique` violation detected in ZIR module.
    #[error("multi-use AliasClass::Unique violation on value {value:?}")]
    MultiUseUniqueViolation {
        /// Offending SSA value.
        value: ValueId,
    },
    /// Function signature or module entry mutated across fusion step.
    #[error("function signature mismatch on {func:?} at step {step_index}: {reason}")]
    SignatureMismatch {
        /// Zero-based step index.
        step_index: usize,
        /// Offending function.
        func: FuncId,
        /// Static diagnostic reason.
        reason: &'static str,
    },
    /// Independent TCB replay produced a different α-invariant BLAKE3 module digest.
    #[error("independent replay digest mismatch at step {step_index}")]
    ReplayDigestMismatch {
        /// Zero-based step index.
        step_index: usize,
    },
}

/// Independently verifies a full [`RecFuseCert`] against `(before, after)` in
/// strictly `O((V + E) log F)` time, replaying every step from Layer-0/1
/// primitives alone (`zed-zir`, `zed-hash`, `zed-ds`) and checking Perceus RC
/// balance, `AliasClass::Unique` conservation, failure-atom ordering, TRMC
/// linearity, cert-to-`key_fn` binding, and Entry-10 `is_affine` guards.
///
/// # Errors
/// Returns the first typed [`RecFuseCheckError`] rejecting the certificate.
pub fn verify_rec_fuse_cert(
    before: &ZirModule,
    after: &ZirModule,
    cert: &RecFuseCert,
    interner: &Interner,
) -> Result<RecFuseAuditReport, RecFuseCheckError> {
    let actual_before = audit_and_hash_module(before, interner)?;
    let actual_after = audit_and_hash_module(after, interner)?;
    emit::check_function_signatures(before, after, 0)?;

    if cert.cert_digest != compute_rec_fuse_cert_digest(cert) {
        return Err(RecFuseCheckError::CertDigestMismatch);
    }
    if cert.before_digest != actual_before {
        return Err(RecFuseCheckError::BeforeDigestMismatch);
    }
    if cert.after_digest != actual_after {
        return Err(RecFuseCheckError::AfterDigestMismatch);
    }
    if cert.steps.is_empty() {
        return empty_cert_report(actual_before, actual_after);
    }

    let mut state = replay::VerifyReplayState::new(before, actual_before, interner)?;
    let mut cursor = actual_before;
    let mut report = RecFuseAuditReport {
        steps_verified: 0,
        deforest_steps: 0,
        trmc_stage_steps: 0,
        container_stage_steps: 0,
        total_deforested_allocs: 0,
        rc_balanced: true,
        unique_aliases_clean: true,
        grade: Grade::Proved,
    };

    let mut idx = 0;
    while idx < cert.steps.len() {
        let first = &cert.steps[idx];
        if first.before_step_digest != cursor {
            return Err(RecFuseCheckError::StepChainBroken { step_index: idx });
        }
        let caller = first.witness.caller();
        let mut end = idx;
        while cert.steps[end].after_step_digest == cursor
            && end + 1 < cert.steps.len()
            && cert.steps[end + 1].before_step_digest == cursor
            && cert.steps[end + 1].witness.caller() == caller
        {
            end += 1;
        }
        let batch = &cert.steps[idx..=end];
        let next_digest = state.replay_batch(batch, idx, interner)?;
        if next_digest != cert.steps[end].after_step_digest {
            return Err(RecFuseCheckError::ReplayDigestMismatch { step_index: end });
        }
        for step in batch {
            tally_step(&mut report, step);
        }
        cursor = next_digest;
        idx = end + 1;
    }

    if cursor != actual_after {
        return Err(RecFuseCheckError::AfterDigestMismatch);
    }
    Ok(report)
}

/// Independently verifies a single [`RecFuseStep`] transition `(before -> after)`.
///
/// # Errors
/// Returns the first typed [`RecFuseCheckError`] rejecting the step.
pub fn verify_rec_fuse_step(
    before: &ZirModule,
    after: &ZirModule,
    step: &RecFuseStep,
    interner: &Interner,
) -> Result<RecFuseAuditReport, RecFuseCheckError> {
    let mut cert = RecFuseCert {
        before_digest: step.before_step_digest,
        after_digest: step.after_step_digest,
        steps: vec![*step],
        cert_digest: Digest::from_bytes([0u8; 32]),
    };
    cert.cert_digest = compute_rec_fuse_cert_digest(&cert);
    verify_rec_fuse_cert(before, after, &cert, interner)
}

fn empty_cert_report(
    actual_before: Digest,
    actual_after: Digest,
) -> Result<RecFuseAuditReport, RecFuseCheckError> {
    if actual_before != actual_after {
        return Err(RecFuseCheckError::AfterDigestMismatch);
    }
    Ok(RecFuseAuditReport {
        steps_verified: 0,
        deforest_steps: 0,
        trmc_stage_steps: 0,
        container_stage_steps: 0,
        total_deforested_allocs: 0,
        rc_balanced: true,
        unique_aliases_clean: true,
        grade: Grade::Proved,
    })
}

fn audit_and_hash_module(
    module: &ZirModule,
    interner: &Interner,
) -> Result<Digest, RecFuseCheckError> {
    validate_module(module)?;
    let rc_plan = plan_module_rc(module)?;
    verify_rc_balance(module, &rc_plan)?;
    if let Some(&bad_val) = find_multi_use_unique_values(module).first() {
        return Err(RecFuseCheckError::MultiUseUniqueViolation { value: bad_val });
    }
    Ok(alpha_hash_module(module, interner)?)
}

fn tally_step(report: &mut RecFuseAuditReport, step: &RecFuseStep) {
    report.steps_verified += 1;
    report.total_deforested_allocs += u64::from(step.witness.deforested_allocs());
    match step.kind {
        RecFuseKind::RecDeforest => report.deforest_steps += 1,
        RecFuseKind::TrmcStageFuse => report.trmc_stage_steps += 1,
        RecFuseKind::RecContainerFuse => report.container_stage_steps += 1,
    }
}
