//! Unified mixed-step certificate replay verifier for `Law` + `Fusion` +
//! `DomainFact` chains emitted by `zed-opt::optimize_module`.
//!
//! Strictly TCB-isolated: depends ONLY on Layer 0/1 primitives and internal
//! `law_replay`, `fuse_check`, and `farkas` verifiers—never on `zed-opt`,
//! `zed-domains`, `zed-check`, `zed-stage`, or `zed-codegen`.

#[path = "cert_replay_err.rs"]
mod err;

pub use self::err::CombinedReplayError;

use zed_ds::DenseMap;
use zed_hash::ContentAddress;
use zed_intern::Interner;
use zed_zir::{FuncId, ZirError, ZirModule, alpha_hash_module_with_funcs, validate_module};

use crate::Grade;
use crate::cert::{RewriteStep, StepJustification, VerifyCert};
use crate::cert_validate::validate_verify_cert;
use crate::domain_fact::verify_domain_fact_step;
use crate::fuse_check::{
    FuseCheckContext, FusionAuditReport, check_export_bindings_only, check_rc_balance_only,
    check_unique_aliases_only, replay_single_fusion_intermediate, verify_single_fusion_final,
};
use crate::law_replay::{IncrementalReplayState, LawReplayContext, replay_step_inner};

/// Combined policy context for unified `Law` + `Fusion` + `DomainFact`
/// certificate verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CombinedReplayContext {
    /// Policy context for algebraic 28-law steps.
    pub law: LawReplayContext,
    /// Policy context for Weld builder fusion steps.
    pub fuse: FuseCheckContext,
}

impl Default for CombinedReplayContext {
    fn default() -> Self {
        Self::strict()
    }
}

impl CombinedReplayContext {
    /// Constructs the normative fail-closed strict verification context.
    #[must_use]
    pub fn strict() -> Self {
        Self {
            law: LawReplayContext::strict(),
            fuse: FuseCheckContext::strict(),
        }
    }

    /// Constructs a verification context permitting relaxed IEEE float determinism.
    #[must_use]
    pub fn relaxed() -> Self {
        Self {
            law: LawReplayContext::strict().with_determinism_relaxed(true),
            fuse: FuseCheckContext::relaxed(),
        }
    }

    /// Replaces the algebraic law replay policy context.
    #[must_use]
    pub fn with_law(mut self, law: LawReplayContext) -> Self {
        self.law = law;
        self
    }

    /// Replaces the Weld fusion verification policy context.
    #[must_use]
    pub const fn with_fuse(mut self, fuse: FuseCheckContext) -> Self {
        self.fuse = fuse;
        self
    }
}

/// Verified audit summary returned by [`verify_combined_cert`] and
/// [`verify_combined_trace`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CombinedAuditReport {
    /// Overall evidence grade (`Grade::Proved` on successful verification).
    pub grade: Grade,
    /// Number of independently replayed algebraic law steps.
    pub law_steps: usize,
    /// Ordered per-step Weld fusion audit reports.
    pub fusion_reports: Vec<FusionAuditReport>,
    /// Number of independently verified `DomainFact` witness steps.
    pub domain_fact_steps: usize,
}

fn validate_and_hash_with_funcs(
    module: &ZirModule,
    interner: &Interner,
) -> Result<(ContentAddress, DenseMap<FuncId, ContentAddress>), ZirError> {
    validate_module(module)?;
    alpha_hash_module_with_funcs(module, interner)
}

struct CombinedStepAcc {
    law_steps: usize,
    fusion_reports: Vec<FusionAuditReport>,
    domain_fact_steps: usize,
    current: Option<ZirModule>,
    inc: Option<IncrementalReplayState>,
    cur_rc_audited: bool,
}

impl CombinedStepAcc {
    fn ensure_incremental(
        &mut self,
        before: &ZirModule,
        step_before_hash: ContentAddress,
        interner: &Interner,
    ) -> &mut IncrementalReplayState {
        let base = self.current.as_ref().unwrap_or(before);
        self.inc
            .get_or_insert_with(|| IncrementalReplayState::new(base, step_before_hash, interner))
    }

    fn materialize_for_fusion<'a>(
        &'a mut self,
        before: &'a ZirModule,
        expected_before: ContentAddress,
        step_idx: usize,
        interner: &Interner,
    ) -> Result<&'a ZirModule, CombinedReplayError> {
        if let Some(mut inc) = self.inc.take() {
            let mat = match inc.finish_and_materialize(expected_before, step_idx, interner) {
                Ok(m) => m,
                Err(source) => {
                    return Err(CombinedReplayError::Law {
                        step: step_idx.saturating_sub(1),
                        source,
                    });
                }
            };
            self.current = Some(mat);
        }
        Ok(self.current.as_ref().unwrap_or(before))
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "single combined-step dispatcher updates state across Law, DomainFact, and Fusion variants"
)]
fn replay_combined_step(
    before: &ZirModule,
    after: &ZirModule,
    after_hash: ContentAddress,
    after_funcs: &DenseMap<FuncId, ContentAddress>,
    step: &RewriteStep,
    step_idx: usize,
    is_last: bool,
    interner: &Interner,
    ctx: &CombinedReplayContext,
    acc: &mut CombinedStepAcc,
) -> Result<(), CombinedReplayError> {
    match &step.justification {
        StepJustification::Law { .. } | StepJustification::LawMulti { .. } => {
            let inc = acc.ensure_incremental(before, step.before, interner);
            inc.apply_law_step(step, step_idx, interner, &ctx.law)
                .map_err(|source| CombinedReplayError::Law {
                    step: step_idx,
                    source,
                })?;
            acc.law_steps += 1;
            acc.cur_rc_audited = false;
        }
        StepJustification::DomainFact { kind, witness } => {
            if let Some(inc) = acc.inc.as_ref() {
                inc.verify_domain_fact(step, *kind, witness, step_idx)?;
            } else {
                let state_before = acc.current.as_ref().unwrap_or(before);
                verify_domain_fact_step(state_before, step, *kind, witness, step_idx)?;
            }
            acc.domain_fact_steps += 1;
            acc.cur_rc_audited = false;
        }
        StepJustification::Fusion(fusion) if is_last => {
            let check_before_rc = !acc.cur_rc_audited;
            let state_before =
                acc.materialize_for_fusion(before, step.before, step_idx, interner)?;
            let rep = verify_single_fusion_final(
                state_before,
                after,
                after_hash,
                after_funcs,
                step,
                fusion,
                step_idx,
                interner,
                &ctx.fuse,
                check_before_rc,
            )
            .map_err(|source| CombinedReplayError::Fusion {
                step: step_idx,
                source,
            })?;
            acc.fusion_reports.push(rep);
            acc.cur_rc_audited = true;
        }
        StepJustification::Fusion(fusion) => {
            let check_before_rc = !acc.cur_rc_audited;
            let state_before =
                acc.materialize_for_fusion(before, step.before, step_idx, interner)?;
            let (next, rep) = replay_single_fusion_intermediate(
                state_before,
                step,
                fusion,
                step_idx,
                interner,
                &ctx.fuse,
                check_before_rc,
            )
            .map_err(|source| CombinedReplayError::Fusion {
                step: step_idx,
                source,
            })?;
            acc.fusion_reports.push(rep);
            acc.current = Some(next);
            acc.cur_rc_audited = true;
        }
    }
    Ok(())
}

/// Independently validates and replays a mixed `Law` + `Fusion` + `DomainFact`
/// [`VerifyCert`] directly from `before` to `after` without requiring
/// intermediate module snapshots.
///
/// Checks structural ZIR validity, `validate_verify_cert`, exact α-invariant
/// BLAKE3 step hashes, Perceus RC balance on endpoints and across fusion
/// boundaries, and exact final endpoint hash.
///
/// # Errors
/// Returns the first typed [`CombinedReplayError`] rejecting the certificate,
/// ZIR modules, RC balance, or any replayed step.
pub fn verify_combined_cert(
    before: &ZirModule,
    after: &ZirModule,
    cert: &VerifyCert,
    interner: &Interner,
    ctx: &CombinedReplayContext,
) -> Result<CombinedAuditReport, CombinedReplayError> {
    validate_verify_cert(cert)?;
    let (before_hash, before_funcs) = validate_and_hash_with_funcs(before, interner)
        .map_err(CombinedReplayError::InvalidBeforeZir)?;
    let (after_hash, after_funcs) = validate_and_hash_with_funcs(after, interner)
        .map_err(CombinedReplayError::InvalidAfterZir)?;
    if before_hash != cert.initial {
        return Err(CombinedReplayError::InitialHashMismatch);
    }
    if after_hash != cert.final_addr {
        return Err(CombinedReplayError::FinalHashMismatch);
    }
    check_rc_balance_only(before, false).map_err(CombinedReplayError::RcOrSignature)?;
    if cert.steps.is_empty() {
        check_export_bindings_only(before, after, &before_funcs, &after_funcs, interner)
            .map_err(CombinedReplayError::RcOrSignature)?;
        check_rc_balance_only(after, true).map_err(CombinedReplayError::RcOrSignature)?;
        return Ok(CombinedAuditReport {
            grade: Grade::Proved,
            law_steps: 0,
            fusion_reports: Vec::new(),
            domain_fact_steps: 0,
        });
    }

    let mut acc = CombinedStepAcc {
        law_steps: 0,
        fusion_reports: Vec::new(),
        domain_fact_steps: 0,
        current: None,
        inc: None,
        cur_rc_audited: true,
    };
    let last_idx = cert.steps.len() - 1;
    for (step_idx, step) in cert.steps.iter().enumerate() {
        replay_combined_step(
            before,
            after,
            after_hash,
            &after_funcs,
            step,
            step_idx,
            step_idx == last_idx,
            interner,
            ctx,
            &mut acc,
        )?;
    }
    finalize_combined_replay(
        before,
        after,
        cert,
        interner,
        &before_funcs,
        &after_funcs,
        &mut acc,
    )?;
    Ok(CombinedAuditReport {
        grade: Grade::Proved,
        law_steps: acc.law_steps,
        fusion_reports: acc.fusion_reports,
        domain_fact_steps: acc.domain_fact_steps,
    })
}

fn finalize_combined_replay(
    before: &ZirModule,
    after: &ZirModule,
    cert: &VerifyCert,
    interner: &Interner,
    before_funcs: &DenseMap<FuncId, ContentAddress>,
    after_funcs: &DenseMap<FuncId, ContentAddress>,
    acc: &mut CombinedStepAcc,
) -> Result<(), CombinedReplayError> {
    let last_idx = cert.steps.len() - 1;
    if let Some(inc) = acc.inc.as_mut() {
        let rep_funcs = inc
            .finish_with_func_digests(cert.final_addr, cert.steps.len(), interner)
            .map_err(|source| CombinedReplayError::Law {
                step: last_idx,
                source,
            })?;
        check_export_bindings_only(inc.module(), after, &rep_funcs, after_funcs, interner)
            .map_err(CombinedReplayError::RcOrSignature)?;
    } else if !acc.cur_rc_audited {
        match acc.current.as_ref() {
            Some(cur) => {
                let cur_funcs = zed_zir::hash::alpha_hash_funcs(cur, interner)
                    .map_err(CombinedReplayError::InvalidAfterZir)?;
                check_export_bindings_only(cur, after, &cur_funcs, after_funcs, interner)
                    .map_err(CombinedReplayError::RcOrSignature)?;
            }
            None => {
                check_export_bindings_only(before, after, before_funcs, after_funcs, interner)
                    .map_err(CombinedReplayError::RcOrSignature)?;
            }
        }
    }
    if !acc.cur_rc_audited {
        check_rc_balance_only(after, true).map_err(CombinedReplayError::RcOrSignature)?;
    }
    Ok(())
}

fn replay_trace_step(
    (prev, prev_funcs): (&ZirModule, &DenseMap<FuncId, ContentAddress>),
    next_state: &ZirModule,
    step: &RewriteStep,
    step_idx: usize,
    interner: &Interner,
    ctx: &CombinedReplayContext,
    acc: &mut CombinedStepAcc,
) -> Result<DenseMap<FuncId, ContentAddress>, CombinedReplayError> {
    let (next_hash, next_funcs) = validate_and_hash_with_funcs(next_state, interner)
        .map_err(CombinedReplayError::InvalidAfterZir)?;
    if next_hash != step.after {
        return Err(CombinedReplayError::AfterHashMismatch { step: step_idx });
    }
    check_unique_aliases_only(next_state).map_err(CombinedReplayError::RcOrSignature)?;
    match &step.justification {
        StepJustification::Law { .. } | StepJustification::LawMulti { .. } => {
            let replayed =
                replay_step_inner(prev, step, step_idx, interner, &ctx.law).map_err(|source| {
                    CombinedReplayError::Law {
                        step: step_idx,
                        source,
                    }
                })?;
            let rep_funcs = zed_zir::hash::alpha_hash_funcs(&replayed, interner)
                .map_err(CombinedReplayError::InvalidAfterZir)?;
            check_export_bindings_only(&replayed, next_state, &rep_funcs, &next_funcs, interner)
                .map_err(CombinedReplayError::RcOrSignature)?;
            acc.law_steps += 1;
            acc.cur_rc_audited = false;
        }
        StepJustification::DomainFact { kind, witness } => {
            verify_domain_fact_step(prev, step, *kind, witness, step_idx)?;
            check_export_bindings_only(prev, next_state, prev_funcs, &next_funcs, interner)
                .map_err(CombinedReplayError::RcOrSignature)?;
            acc.domain_fact_steps += 1;
            acc.cur_rc_audited = false;
        }
        StepJustification::Fusion(fusion) => {
            let rep = verify_single_fusion_final(
                prev,
                next_state,
                next_hash,
                &next_funcs,
                step,
                fusion,
                step_idx,
                interner,
                &ctx.fuse,
                !acc.cur_rc_audited,
            )
            .map_err(|source| CombinedReplayError::Fusion {
                step: step_idx,
                source,
            })?;
            acc.fusion_reports.push(rep);
            acc.cur_rc_audited = true;
        }
    }
    Ok(next_funcs)
}

/// Independently validates and replays a mixed `Law` + `Fusion` + `DomainFact`
/// [`VerifyCert`] against explicit post-step module snapshots `states_after`.
///
/// # Errors
/// Returns the first typed [`CombinedReplayError`] rejecting the certificate,
/// trace length, snapshots, RC balance, or any replayed step.
pub fn verify_combined_trace(
    initial: &ZirModule,
    states_after: &[&ZirModule],
    cert: &VerifyCert,
    interner: &Interner,
    ctx: &CombinedReplayContext,
) -> Result<CombinedAuditReport, CombinedReplayError> {
    validate_verify_cert(cert)?;
    if states_after.len() != cert.steps.len() {
        return Err(CombinedReplayError::TraceLengthMismatch {
            expected: cert.steps.len(),
            found: states_after.len(),
        });
    }
    let (init_hash, mut prev_funcs) = validate_and_hash_with_funcs(initial, interner)
        .map_err(CombinedReplayError::InvalidBeforeZir)?;
    if init_hash != cert.initial {
        return Err(CombinedReplayError::InitialHashMismatch);
    }
    check_rc_balance_only(initial, false).map_err(CombinedReplayError::RcOrSignature)?;
    if cert.steps.is_empty() {
        check_unique_aliases_only(initial).map_err(CombinedReplayError::RcOrSignature)?;
    }

    let mut acc = CombinedStepAcc {
        law_steps: 0,
        fusion_reports: Vec::new(),
        domain_fact_steps: 0,
        current: None,
        inc: None,
        cur_rc_audited: true,
    };
    let mut prev = initial;
    for (step_idx, (step, &next_state)) in cert.steps.iter().zip(states_after.iter()).enumerate() {
        prev_funcs = replay_trace_step(
            (prev, &prev_funcs),
            next_state,
            step,
            step_idx,
            interner,
            ctx,
            &mut acc,
        )?;
        prev = next_state;
    }
    if !acc.cur_rc_audited {
        check_rc_balance_only(prev, true).map_err(CombinedReplayError::RcOrSignature)?;
    }
    Ok(CombinedAuditReport {
        grade: Grade::Proved,
        law_steps: acc.law_steps,
        fusion_reports: acc.fusion_reports,
        domain_fact_steps: acc.domain_fact_steps,
    })
}
