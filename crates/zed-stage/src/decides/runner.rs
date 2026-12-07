//! Metered `StageLimits(W, M)` reflection runner strictly ordered AFTER `mix`
//! quiescence, producing sealed [`zed_verify::Theorem`] witnesses and
//! interface-pinned [`zed_verify::ProofCacheKey`] records (`design/04-06 §4.2–§4.3`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_verify::{
    Grade, LawContext, LawId, ProofCacheKey, ProofExpr, ProofKernel, ProofTerm, Theorem,
    expr_digest,
};

use crate::StageLimits;

use super::kernel_exec::run_staged_kernel_decider;
use super::norm_chain::{
    MonoidNormConfig, ReflectMeter, estimate_expr_bytes, run_monoid_normalizer,
};
use super::phase::MixQuiescenceProof;
use super::registry::{DecidesId, DecidesNormalizerKind, DecidesRegistry, verify_soundness_law};
use super::{DECIDES_VERDICT_HASH_TAG, DecidesError};

/// Input request to execute a registered `@decides` normalizer on a `#reflect` obligation.
#[derive(Clone, Copy, Debug)]
pub struct ReflectRequest<'a> {
    /// Registered `@decides` normalizer handle.
    pub normalizer: DecidesId,
    /// Interface-pinned theory digest expected by the caller.
    pub expected_theory_digest: Digest,
    /// Target proposition to discharge.
    pub goal: &'a ProofExpr,
    /// Reified formula submitted for reflection.
    pub reified_formula: &'a ProofExpr,
    /// Declared canonical `Domain::Cert` digest of `reified_formula`.
    pub declared_formula_digest: Digest,
    /// Private implementation digest of the bound provider model (explicitly
    /// excluded from [`ReflectVerdict::cache_key`] to prove provider-swap reuse!).
    pub provider_impl_digest: Digest,
}

/// Verified reflection verdict returned strictly after `mix` quiescence and
/// soundness-law proof-grade confirmation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReflectVerdict {
    /// Normalizer identifier that discharged the obligation.
    pub normalizer_id: DecidesId,
    /// Canonical BLAKE3 digest of the `@decides` procedure (entered into `cache_key`).
    pub decides_digest: Digest,
    /// Interface-pinned target theory digest (entered into `cache_key`).
    pub theory_interface_digest: Digest,
    /// Verified proof-grade soundness law identifier (`>= Grade::Proved`).
    pub soundness_law: LawId,
    /// Achieved grade (`>= Grade::Proved` ONLY when backed by a sealed
    /// `ProofKernel::verify` theorem; unsealed `StagedKernelTerm` runs are
    /// strictly capped at `Grade::Checked`).
    pub grade: Grade,
    /// Sealed `zed-verify` [`Theorem`] produced by [`ProofKernel::verify`] when
    /// backed by kernel reflection or a witness-producing `#chain` normalizer.
    pub sealed_theorem: Option<Theorem>,
    /// Emitted [`ProofTerm`] suitable for serialization into `zed.proof`.
    pub proof_term: Option<ProofTerm>,
    /// Interface-pinned cache key (strictly independent of `provider_impl_digest`!).
    pub cache_key: ProofCacheKey,
    /// Deterministic abstract work units consumed (`<= limits.work_limit`).
    pub work_steps: u64,
    /// Deterministic memory bytes charged (`<= limits.mem_limit_bytes`).
    pub mem_bytes: usize,
    /// Canonical BLAKE3 verdict digest.
    pub verdict_digest: Digest,
}

/// Executes a registered `@decides` normalizer strictly AFTER `mix` quiescence
/// (`_post_mix: &MixQuiescenceProof`) under deterministic [`StageLimits`] `(W, M)`.
///
/// Re-verifies fail-closed that:
/// 1. `sound` has exact shape `decide(f).implies(eval(f, env))` at `Grade >= Proved`;
/// 2. `req.expected_theory_digest == reg.theory_interface_digest`;
/// 3. `expr_digest(req.reified_formula) == req.declared_formula_digest` and
///    `req.reified_formula == req.goal`;
/// 4. Metered work and memory stay within `limits`;
/// 5. Independent [`ProofKernel::verify`] accepts every kernel-reflected or
///    witness-chain verdict before returning.
///
/// # Errors
/// Returns [`DecidesError`] on any soundness, reification, resource-limit, or
/// kernel verification failure.
pub fn run_decides_reflection(
    registry: &DecidesRegistry,
    _post_mix: &MixQuiescenceProof,
    law_ctx: &LawContext,
    req: &ReflectRequest<'_>,
    interner: &Interner,
    limits: StageLimits,
) -> Result<ReflectVerdict, DecidesError> {
    let Some(reg) = registry.get(req.normalizer) else {
        return Err(DecidesError::UnknownNormalizer { id: req.normalizer });
    };
    let name = interner.resolve(reg.name).unwrap_or("_").to_owned();
    let (sound_grade, _) = verify_soundness_law(
        reg.name,
        &name,
        &reg.soundness,
        &reg.kind,
        law_ctx,
        interner,
    )?;
    let actual_digest = validate_reflect_inputs(reg, req)?;

    let mut meter = ReflectMeter::new(limits);
    meter.tick(count_expr_nodes(req.reified_formula))?;
    meter.charge_bytes(estimate_expr_bytes(req.reified_formula))?;

    let (sealed_theorem, proof_term, grade) = dispatch_normalizer(
        &name,
        reg,
        sound_grade,
        actual_digest,
        law_ctx,
        req,
        limits,
        &mut meter,
    )?;

    let cache_key = ProofCacheKey::from_interface_provider(
        actual_digest,
        vec![reg.decides_digest],
        vec![reg.theory_interface_digest],
        req.provider_impl_digest,
    );
    let verdict_digest = compute_verdict_digest(
        reg.decides_digest,
        reg.theory_interface_digest,
        actual_digest,
        cache_key.key_digest(),
    );

    Ok(ReflectVerdict {
        normalizer_id: reg.id,
        decides_digest: reg.decides_digest,
        theory_interface_digest: reg.theory_interface_digest,
        soundness_law: reg.soundness.law_id,
        grade,
        sealed_theorem,
        proof_term,
        cache_key,
        work_steps: meter.work_used,
        mem_bytes: meter.mem_used,
        verdict_digest,
    })
}

fn validate_reflect_inputs(
    reg: &super::registry::RegisteredDecides,
    req: &ReflectRequest<'_>,
) -> Result<Digest, DecidesError> {
    if reg.theory_interface_digest != req.expected_theory_digest {
        return Err(DecidesError::TheoryMismatch {
            expected: reg.theory_interface_digest,
            found: req.expected_theory_digest,
        });
    }
    let actual_digest = expr_digest(req.reified_formula);
    if actual_digest != req.declared_formula_digest {
        return Err(DecidesError::ReificationMismatch {
            detail: format!(
                "declared formula digest {} disagrees with actual {}",
                req.declared_formula_digest, actual_digest
            ),
        });
    }
    if req.reified_formula != req.goal {
        return Err(DecidesError::ReificationMismatch {
            detail: "canonical `eval(formula, env)` does not match target obligation".to_owned(),
        });
    }
    Ok(actual_digest)
}

#[expect(
    clippy::too_many_arguments,
    reason = "dispatches metered execution across the four registered normalizer strategies"
)]
fn dispatch_normalizer(
    name: &str,
    reg: &super::registry::RegisteredDecides,
    sound_grade: Grade,
    actual_digest: Digest,
    law_ctx: &LawContext,
    req: &ReflectRequest<'_>,
    limits: StageLimits,
    meter: &mut ReflectMeter,
) -> Result<(Option<Theorem>, Option<ProofTerm>, Grade), DecidesError> {
    match &reg.kind {
        DecidesNormalizerKind::KernelReflect(_) => {
            let term = ProofTerm::Reflect {
                sound: reg.soundness.law_id,
                formula: Box::new(req.reified_formula.clone()),
                formula_digest: actual_digest,
            };
            let thm = ProofKernel::verify(law_ctx, req.goal, &term)?;
            Ok((Some(thm.clone()), Some(term), thm.grade().min(sound_grade)))
        }
        DecidesNormalizerKind::MonoidFlatten {
            op,
            identity,
            assoc_law,
            left_id_law,
            right_id_law,
            tautology_law,
        } => {
            let cfg = MonoidNormConfig {
                op: *op,
                identity: *identity,
                assoc_law: *assoc_law,
                comm_law: None,
                left_id_law: *left_id_law,
                right_id_law: *right_id_law,
                tautology_law: *tautology_law,
            };
            run_and_grade_monoid(name, cfg, sound_grade, law_ctx, req.goal, meter)
        }
        DecidesNormalizerKind::CommMonoidSort {
            op,
            identity,
            assoc_law,
            comm_law,
            left_id_law,
            right_id_law,
            tautology_law,
        } => {
            let cfg = MonoidNormConfig {
                op: *op,
                identity: *identity,
                assoc_law: *assoc_law,
                comm_law: Some(*comm_law),
                left_id_law: *left_id_law,
                right_id_law: *right_id_law,
                tautology_law: *tautology_law,
            };
            run_and_grade_monoid(name, cfg, sound_grade, law_ctx, req.goal, meter)
        }
        DecidesNormalizerKind::StagedKernelTerm {
            arena,
            root,
            input_var,
            atoms,
            tags,
            ..
        } => {
            let params = (arena, *root, *input_var, *atoms, **tags);
            run_and_grade_staged(
                name,
                params,
                sound_grade,
                req.reified_formula,
                limits,
                meter,
            )
        }
    }
}

type StagedParams<'a> = (
    &'a zed_kernel::TermArena,
    zed_kernel::TermId,
    zed_intern::SymId,
    zed_kernel::BuiltinAtoms,
    super::kernel_exec::EncodeTags,
);

fn run_and_grade_staged(
    name: &str,
    params: StagedParams<'_>,
    sound_grade: Grade,
    formula: &ProofExpr,
    limits: StageLimits,
    meter: &mut ReflectMeter,
) -> Result<(Option<Theorem>, Option<ProofTerm>, Grade), DecidesError> {
    let (arena, root, input_var, atoms, tags) = params;
    run_staged_kernel_decider(
        name, arena, root, input_var, atoms, tags, formula, limits, meter,
    )?;
    // Unsealed `StagedKernelTerm` execution never invokes `ProofKernel::verify`
    // and MUST NOT mint `Grade::Proved` without a sealed proof witness.
    Ok((None, None, sound_grade.min(Grade::Checked)))
}

fn run_and_grade_monoid(
    name: &str,
    cfg: MonoidNormConfig,
    sound_grade: Grade,
    law_ctx: &LawContext,
    goal: &ProofExpr,
    meter: &mut ReflectMeter,
) -> Result<(Option<Theorem>, Option<ProofTerm>, Grade), DecidesError> {
    let (thm, term) = run_monoid_normalizer(name, cfg, law_ctx, goal, meter)?;
    let g = thm.grade().min(sound_grade);
    Ok((Some(thm), Some(term), g))
}

fn count_expr_nodes(expr: &ProofExpr) -> u64 {
    let mut count = 0u64;
    let mut stack = vec![expr];
    while let Some(node) = stack.pop() {
        count = count.saturating_add(1);
        match node {
            ProofExpr::Val(_) | ProofExpr::Var(_) => {}
            ProofExpr::Unary { arg, .. } => stack.push(arg),
            ProofExpr::Binary { lhs, rhs, .. } => {
                stack.push(rhs);
                stack.push(lhs);
            }
            ProofExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                stack.push(else_branch);
                stack.push(then_branch);
                stack.push(cond);
            }
            ProofExpr::Tuple(xs) | ProofExpr::Call { args: xs, .. } => {
                for x in xs.iter().rev() {
                    stack.push(x);
                }
            }
            ProofExpr::Let { value, body, .. } => {
                stack.push(body);
                stack.push(value);
            }
        }
    }
    count
}

fn compute_verdict_digest(
    decides_dig: Digest,
    theory_dig: Digest,
    formula_dig: Digest,
    cache_key_dig: Digest,
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(DECIDES_VERDICT_HASH_TAG);
    h.write_digest(decides_dig);
    h.write_digest(theory_dig);
    h.write_digest(formula_dig);
    h.write_digest(cache_key_dig);
    h.finish()
}
