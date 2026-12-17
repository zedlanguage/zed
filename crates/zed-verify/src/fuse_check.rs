//! Independent Weld builder fusion equivalence and Perceus memory-plan audit
//! pass (`R3-03b2/fuse-check`).
//!
//! Strictly TCB-isolated: depends ONLY on Layer 0/1 primitives (`zed-ds`,
//! `zed-hash`, `zed-intern`, `zed-num`, `zed-span`, `zed-zir`) and NEVER on
//! `zed-opt`, `zed-domains`, `zed-check`, `zed-stage`, or `zed-codegen`.

mod analyze;
mod analyze_high;
pub(crate) mod analyze_loop;
mod audit;
mod audit_hash;
mod audit_iso;
pub(crate) mod compact;
mod emit;
mod emit_stages;
mod emit_stages_ext;
mod emit_terminal;
mod error;
pub(crate) mod guards;
pub(crate) mod guards_algebra;
pub(crate) mod index;
mod inliner;
pub(crate) mod prune;
pub(crate) mod purity_cache;
mod replay;
mod replay_high;
mod replay_horiz;
mod replay_vert;
mod roles;
mod roles_ext;
mod unique_alias;
mod unique_alias_tree;

pub use self::error::FuseCheckError;
pub(crate) use self::unique_alias::downgrade_shared_container_aliases;
pub use self::unique_alias::{find_multi_use_unique_values, find_multi_use_unique_values_with_rc};

use zed_ds::DenseMap;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_zir::{
    FuncId, ZirModule, alpha_hash_module, alpha_hash_module_with_funcs, validate_module,
};

use crate::Grade;
use crate::cert::{BuilderKind, FusionCert, RewriteStep, StepJustification, VerifyCert};
use crate::cert_validate::validate_verify_cert;

use self::audit::{
    audit_after_module, audit_rc_module, check_export_bindings, check_function_signatures,
    check_no_multi_use_unique, validate_fusion_step_sets,
};
use self::replay::replay_fusion_step;

/// Policy context for independent Weld builder fusion verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FuseCheckContext {
    /// When `false` (default in [`Self::strict`]), rejects IEEE float
    /// reassociation and non-associative `#canonicalTree` `PrefixScan`
    /// sequentialization.
    pub determinism_relaxed: bool,
}

impl Default for FuseCheckContext {
    fn default() -> Self {
        Self::strict()
    }
}

impl FuseCheckContext {
    /// Returns the normative strict verification context (`determinism_relaxed: false`).
    #[must_use]
    pub const fn strict() -> Self {
        Self {
            determinism_relaxed: false,
        }
    }

    /// Returns a verification context permitting relaxed IEEE float determinism.
    #[must_use]
    pub const fn relaxed() -> Self {
        Self {
            determinism_relaxed: true,
        }
    }
}

/// Verified audit summary produced for one accepted fusion rewrite step.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FusionAuditReport {
    /// Verified Weld builder kind.
    pub builder: BuilderKind,
    /// Verified fused `Theta` node ID in the `after` module.
    pub fused: u32,
    /// `true` iff both `before` and `after` passed full Perceus RC planning and static balance verification.
    pub rc_balanced: bool,
    /// `true` iff loop-carried container slots preserve `AliasClass::Unique` reuse
    /// without forging.
    pub unique_alias_preserved: bool,
    /// Number of eliminated intermediate producer nodes in this step (`0` for horizontal fusion).
    pub deforested_count: usize,
    /// `true` iff every fused layout bijection satisfies `is_affine_layout_bijection()`
    /// (`false` on Entry-10 XOR swizzles).
    pub is_affine_layout: bool,
    /// Evidence grade (`Grade::Proved` on successful verification).
    pub grade: Grade,
}

/// Independently verifies one Weld builder fusion transition `(before -> after)`
/// against `step`, auditing structural ZIR validity, BLAKE3 endpoints, Perceus
/// RC balance, `AliasClass::Unique` provenance, soundness guards, and exact
/// independent fusion replay.
///
/// # Errors
/// Returns the first typed [`FuseCheckError`] rejecting the transition.
pub fn verify_fusion_step(
    before: &ZirModule,
    after: &ZirModule,
    step: &RewriteStep,
    interner: &Interner,
    ctx: &FuseCheckContext,
) -> Result<FusionAuditReport, FuseCheckError> {
    validate_module(before)?;
    validate_module(after)?;
    let fusion = extract_fusion_cert(step, 0)?;
    validate_fusion_step_sets(before, step, fusion)?;
    if alpha_hash_module(before, interner)? != step.before {
        return Err(FuseCheckError::BeforeHashMismatch);
    }
    let (after_hash, after_funcs) = alpha_hash_module_with_funcs(after, interner)?;
    if after_hash != step.after {
        return Err(FuseCheckError::AfterHashMismatch);
    }
    verify_step_body(
        before,
        after,
        after_hash,
        &after_funcs,
        fusion,
        0,
        interner,
        ctx,
        true,
    )
}

/// Independently validates and verifies a single-step or multi-step fusion
/// [`VerifyCert`] connecting `before` to `after` without requiring intermediate
/// module snapshots.
///
/// # Errors
/// Returns the first typed [`FuseCheckError`] rejecting the certificate or any step.
pub fn verify_fusion_cert(
    before: &ZirModule,
    after: &ZirModule,
    cert: &VerifyCert,
    interner: &Interner,
    ctx: &FuseCheckContext,
) -> Result<Vec<FusionAuditReport>, FuseCheckError> {
    validate_verify_cert(cert)?;
    validate_module(before)?;
    validate_module(after)?;

    let (before_hash, before_funcs) = alpha_hash_module_with_funcs(before, interner)?;
    if before_hash != cert.initial {
        return Err(FuseCheckError::InitialHashMismatch);
    }
    let (after_hash, after_funcs) = alpha_hash_module_with_funcs(after, interner)?;
    if after_hash != cert.final_addr {
        return Err(FuseCheckError::FinalHashMismatch);
    }
    audit_rc_module(before, false)?;
    if cert.steps.is_empty() {
        check_export_bindings(before, after, &before_funcs, &after_funcs, interner)?;
        audit_rc_module(after, true)?;
        return Ok(Vec::new());
    }

    let mut reports = Vec::with_capacity(cert.steps.len());
    let mut current: Option<ZirModule> = None;
    let last_idx = cert.steps.len() - 1;
    for (step_idx, step) in cert.steps.iter().enumerate() {
        let step_before = current.as_ref().unwrap_or(before);
        let fusion = extract_fusion_cert(step, step_idx)?;
        validate_fusion_step_sets(step_before, step, fusion)?;
        if step_idx == last_idx {
            let rep = verify_step_body(
                step_before,
                after,
                after_hash,
                &after_funcs,
                fusion,
                step_idx,
                interner,
                ctx,
                false,
            )?;
            reports.push(rep);
        } else {
            let (next_mod, rep) =
                replay_intermediate_step(step_before, step, fusion, step_idx, interner, ctx)?;
            reports.push(rep);
            current = Some(next_mod);
        }
    }
    Ok(reports)
}

/// Independently verifies a fusion [`VerifyCert`] against an explicit sequence
/// of post-step module snapshots `states_after` (one per certificate step).
///
/// # Errors
/// Returns the first typed [`FuseCheckError`] rejecting the certificate, trace
/// length, endpoints, or any individual step.
pub fn verify_fusion_trace(
    initial: &ZirModule,
    states_after: &[&ZirModule],
    cert: &VerifyCert,
    interner: &Interner,
    ctx: &FuseCheckContext,
) -> Result<Vec<FusionAuditReport>, FuseCheckError> {
    validate_verify_cert(cert)?;
    if states_after.len() != cert.steps.len() {
        return Err(FuseCheckError::TraceLengthMismatch {
            expected: cert.steps.len(),
            found: states_after.len(),
        });
    }
    validate_module(initial)?;
    if alpha_hash_module(initial, interner)? != cert.initial {
        return Err(FuseCheckError::InitialHashMismatch);
    }
    audit_rc_module(initial, false)?;
    if cert.steps.is_empty() {
        check_no_multi_use_unique(initial)?;
        return Ok(Vec::new());
    }

    let mut reports = Vec::with_capacity(cert.steps.len());
    let mut prev = initial;
    for (step_idx, (step, &next_state)) in cert.steps.iter().zip(states_after.iter()).enumerate() {
        validate_module(next_state)?;
        let fusion = extract_fusion_cert(step, step_idx)?;
        validate_fusion_step_sets(prev, step, fusion)?;
        let (next_hash, next_funcs) = alpha_hash_module_with_funcs(next_state, interner)?;
        if next_hash != step.after {
            return Err(FuseCheckError::AfterHashMismatch);
        }
        let rep = verify_step_body(
            prev,
            next_state,
            next_hash,
            &next_funcs,
            fusion,
            step_idx,
            interner,
            ctx,
            false,
        )?;
        reports.push(rep);
        prev = next_state;
    }
    Ok(reports)
}

fn extract_fusion_cert(step: &RewriteStep, step_idx: usize) -> Result<&FusionCert, FuseCheckError> {
    match &step.justification {
        StepJustification::Fusion(f) => Ok(f),
        other => Err(FuseCheckError::UnsupportedJustification {
            step: step_idx,
            rule: other.rule(),
        }),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "step audit body takes before/after modules, hash, cert, index, interner, ctx, and RC flag"
)]
fn verify_step_body(
    before: &ZirModule,
    after: &ZirModule,
    after_hash: Digest,
    after_funcs: &DenseMap<FuncId, Digest>,
    fusion: &FusionCert,
    step_idx: usize,
    interner: &Interner,
    ctx: &FuseCheckContext,
    check_before_rc: bool,
) -> Result<FusionAuditReport, FuseCheckError> {
    check_function_signatures(before, after)?;
    if check_before_rc {
        audit_rc_module(before, false)?;
    }
    audit_rc_module(after, true)?;

    let replayed = replay_fusion_step(before, fusion, interner, ctx, step_idx)?;
    audit_after_module(
        before,
        after,
        fusion,
        &replayed,
        step_idx,
        after_hash,
        Some(after_funcs),
        interner,
    )?;

    Ok(FusionAuditReport {
        builder: fusion.builder,
        fused: fusion.fused,
        rc_balanced: true,
        unique_alias_preserved: replayed.unique_alias_preserved,
        deforested_count: replayed.deforested_count,
        is_affine_layout: replayed.is_affine_layout,
        grade: Grade::Proved,
    })
}

fn replay_intermediate_step(
    before: &ZirModule,
    step: &RewriteStep,
    fusion: &FusionCert,
    step_idx: usize,
    interner: &Interner,
    ctx: &FuseCheckContext,
) -> Result<(ZirModule, FusionAuditReport), FuseCheckError> {
    let replayed = replay_fusion_step(before, fusion, interner, ctx, step_idx)?;
    validate_module(&replayed.module)?;
    audit_rc_module(&replayed.module, true)?;
    let replayed_hash = alpha_hash_module(&replayed.module, interner)?;
    if replayed_hash != step.after {
        return Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "intermediate replayed module hash does not match step.after",
        });
    }
    audit_after_module(
        before,
        &replayed.module,
        fusion,
        &replayed,
        step_idx,
        replayed_hash,
        None,
        interner,
    )?;
    let report = FusionAuditReport {
        builder: fusion.builder,
        fused: fusion.fused,
        rc_balanced: true,
        unique_alias_preserved: replayed.unique_alias_preserved,
        deforested_count: replayed.deforested_count,
        is_affine_layout: replayed.is_affine_layout,
        grade: Grade::Proved,
    };
    Ok((replayed.module, report))
}

pub(crate) fn check_rc_balance_only(module: &ZirModule, after: bool) -> Result<(), FuseCheckError> {
    audit_rc_module(module, after)
}

pub(crate) fn check_unique_aliases_only(module: &ZirModule) -> Result<(), FuseCheckError> {
    check_no_multi_use_unique(module)
}

pub(crate) fn check_export_bindings_only(
    expected: &ZirModule,
    after: &ZirModule,
    expected_funcs: &DenseMap<FuncId, Digest>,
    after_funcs: &DenseMap<FuncId, Digest>,
    interner: &Interner,
) -> Result<(), FuseCheckError> {
    check_export_bindings(expected, after, expected_funcs, after_funcs, interner)
}

#[expect(
    clippy::too_many_arguments,
    reason = "combined replayer delegates validated final fusion step directly into fuse_check"
)]
pub(crate) fn verify_single_fusion_final(
    before: &ZirModule,
    after: &ZirModule,
    after_hash: Digest,
    after_funcs: &DenseMap<FuncId, Digest>,
    step: &RewriteStep,
    fusion: &FusionCert,
    step_idx: usize,
    interner: &Interner,
    ctx: &FuseCheckContext,
    check_before_rc: bool,
) -> Result<FusionAuditReport, FuseCheckError> {
    validate_fusion_step_sets(before, step, fusion)?;
    verify_step_body(
        before,
        after,
        after_hash,
        after_funcs,
        fusion,
        step_idx,
        interner,
        ctx,
        check_before_rc,
    )
}

pub(crate) fn replay_single_fusion_intermediate(
    before: &ZirModule,
    step: &RewriteStep,
    fusion: &FusionCert,
    step_idx: usize,
    interner: &Interner,
    ctx: &FuseCheckContext,
    check_before_rc: bool,
) -> Result<(ZirModule, FusionAuditReport), FuseCheckError> {
    validate_fusion_step_sets(before, step, fusion)?;
    if check_before_rc {
        audit_rc_module(before, false)?;
    }
    replay_intermediate_step(before, step, fusion, step_idx, interner, ctx)
}
