//! End-to-end post-`mix` wiring of staged `@decides` normalizers, `ProofKernel`
//! `#chain` replay, and metered `#reflect` execution inside
//! `compile_unit_interleaved` (`R7-03b/theories`, `design/04-06 §4.1–§4.3`).
//!
//! Executes strictly inside `pipeline::settle::finish` AFTER `mix` partial
//! evaluation reaches quiescence ([`MixQuiescenceProof`]), with an `O(1)`
//! zero-allocation fast path whenever `unit.typed.theories` is `None`.

#![forbid(unsafe_code)]

mod register;

use zed_check::theories::{ChainLinkKind, ChainRelation, TheoryId};
use zed_check::theories_wire::{TheoriesWireSummary, WiredChainEntry};
use zed_diag::DiagDoc;
use zed_hash::{Digest, FastHashMap};
use zed_intern::{Interner, SymId};
use zed_verify::{LawContext, LawId, Theorem, expr_digest};

use crate::decides::{
    DecidesId, DecidesRegistry, MixQuiescenceProof, ReflectRequest, ReflectVerdict,
    lower_theory_expr, register_theory_laws_in_kernel, run_decides_reflection,
    verify_chain_in_proof_kernel,
};
use crate::{StageLimits, StagedUnit};

use self::register::{register_tautology_law, register_wired_decides};

/// Permanent diagnostic code: `@decides` normalizer violated checker-stage rules
/// (fuel, external ports, unproved cycle, or missing target theory).
pub const E_DECIDES_STAGE_REJECTED: &str = "E_DECIDES_STAGE_REJECTED";

/// Permanent diagnostic code: post-`mix` `@decides` `#reflect` obligation failed
/// or was refuted by the normalizer or sealed `ProofKernel`.
pub const E_DECIDES_REFLECT_FAILED: &str = "E_DECIDES_REFLECT_FAILED";

/// Permanent diagnostic code: `#chain` derivation failed independent Layer-3
/// `zed-verify::ProofKernel` verification.
pub const E_DECIDES_KERNEL_CHAIN: &str = "E_DECIDES_KERNEL_CHAIN";

/// Sealed Layer-3 `@decides` and `ProofKernel` verification summary stored on
/// [`crate::ProductionStaging::decides`].
#[derive(Clone, Debug)]
pub struct DecidesWireSummary {
    /// Post-`mix` quiescence certificate observed before any `@decides` ran.
    pub quiescence: MixQuiescenceProof,
    /// Registered `(normalizer_name, decides_id, decides_digest)` entries.
    pub registered_normalizers: Vec<(SymId, DecidesId, Digest)>,
    /// Sealed `zed-verify` theorems produced by Layer-3 `#chain` kernel replay.
    pub sealed_chains: Vec<(String, Theorem)>,
    /// Sealed post-`mix` `@decides` reflection verdicts and interface-pinned cache keys.
    pub reflection_verdicts: Vec<(String, ReflectVerdict)>,
}

/// Runs post-`mix` `@decides` registration, Layer-3 `#chain` `ProofKernel`
/// verification, and metered `#reflect` execution on `unit`.
///
/// Zero allocations (`O(1)`) when `unit.typed.theories` is `None`.
pub fn run_unit_decides(unit: &mut StagedUnit, interner: &mut Interner, limits: StageLimits) {
    if unit.typed.theories.is_none() {
        return;
    }
    let quiescence = match MixQuiescenceProof::from_staged_unit(unit) {
        Ok(q) => q,
        Err(err) => {
            if let Some(th) = unit.typed.theories.as_deref()
                && (!th.decides_decls.is_empty() || !th.reflect_goals.is_empty())
            {
                unit.typed.diags.push(DiagDoc::error(
                    E_DECIDES_STAGE_REJECTED,
                    zed_span::Span::synthetic(),
                    err.to_string(),
                ));
            }
            return;
        }
    };

    let mut diags = Vec::new();
    let summary = unit.typed.theories.as_deref().and_then(|theories| {
        execute_post_mix_decides(unit, theories, quiescence, interner, limits, &mut diags)
    });
    unit.typed.diags.extend_docs(diags);
    if let Some(s) = summary {
        unit.staging.decides = Some(Box::new(s));
    }
}

fn execute_post_mix_decides(
    unit: &StagedUnit,
    theories: &TheoriesWireSummary,
    quiescence: MixQuiescenceProof,
    interner: &mut Interner,
    limits: StageLimits,
    diags: &mut Vec<DiagDoc>,
) -> Option<DecidesWireSummary> {
    let mut law_ctx = LawContext::new();
    let tautology_law = register_tautology_law(&mut law_ctx, interner);
    let (theory_by_name, theory_law_maps) = seed_theory_laws(theories, &mut law_ctx, interner);
    let mut registry = DecidesRegistry::new();
    let mut registered_normalizers = Vec::new();
    let mut normalizer_theory_digest = FastHashMap::default();
    let mut reflect_sound_laws = FastHashMap::default();
    for decl in &theories.decides_decls {
        register_wired_decides(
            unit,
            theories,
            decl,
            &theory_by_name,
            &theory_law_maps,
            tautology_law,
            &mut law_ctx,
            &mut registry,
            interner,
            diags,
            &mut registered_normalizers,
            &mut normalizer_theory_digest,
            &mut reflect_sound_laws,
        );
    }
    let sealed_chains = replay_wired_chains(
        &theories.chains,
        &theory_law_maps,
        &reflect_sound_laws,
        tautology_law,
        &mut law_ctx,
        diags,
    );
    let reflection_verdicts = run_wired_reflect_goals(
        theories,
        &registry,
        &quiescence,
        &law_ctx,
        &theory_by_name,
        &normalizer_theory_digest,
        interner,
        limits,
        diags,
    );
    if registered_normalizers.is_empty()
        && sealed_chains.is_empty()
        && reflection_verdicts.is_empty()
    {
        return None;
    }
    Some(DecidesWireSummary {
        quiescence,
        registered_normalizers,
        sealed_chains,
        reflection_verdicts,
    })
}

type TheoryByName = FastHashMap<String, (TheoryId, Digest)>;
type TheoryLawMaps = FastHashMap<TheoryId, FastHashMap<SymId, LawId>>;

fn seed_theory_laws(
    theories: &TheoriesWireSummary,
    law_ctx: &mut LawContext,
    interner: &Interner,
) -> (TheoryByName, TheoryLawMaps) {
    let mut theory_law_maps = FastHashMap::default();
    let mut theory_by_name = FastHashMap::default();
    for &(name_sym, tid, dig) in &theories.theories {
        let tname = interner.resolve(name_sym).unwrap_or("_").to_owned();
        theory_by_name.insert(tname, (tid, dig));
        if let Some(exp) = theories.registry.expanded(tid)
            && let Ok(map) = register_theory_laws_in_kernel(law_ctx, exp, false)
        {
            theory_law_maps.insert(tid, map);
        }
    }
    (theory_by_name, theory_law_maps)
}

fn replay_wired_chains(
    chains: &[WiredChainEntry],
    theory_law_maps: &TheoryLawMaps,
    reflect_sound_laws: &FastHashMap<SymId, LawId>,
    tautology_law: Option<LawId>,
    law_ctx: &mut LawContext,
    diags: &mut Vec<DiagDoc>,
) -> Vec<(String, Theorem)> {
    let mut sealed = Vec::new();
    for entry in chains {
        let mut lmap = entry
            .theory_id
            .and_then(|tid| theory_law_maps.get(&tid).cloned())
            .unwrap_or_default();
        for (extra_law, _) in &entry.extra_laws {
            if !lmap.contains_key(&extra_law.name)
                && let Ok(lid) = law_ctx.register_axiom(
                    extra_law.binders.clone(),
                    lower_theory_expr(&extra_law.full_prop()),
                )
            {
                lmap.insert(extra_law.name, lid);
            }
        }
        let kernel_supported = entry.derivation.steps.iter().all(|s| {
            matches!(s.relation, ChainRelation::Eq | ChainRelation::Implies)
                && !matches!(
                    s.justification,
                    ChainLinkKind::Hypothesis | ChainLinkKind::SymmetryHyp
                )
        });
        if !kernel_supported {
            continue;
        }
        let missing_reflect = entry.derivation.steps.iter().any(|s| {
            matches!(
                &s.justification,
                ChainLinkKind::ReflectHint { normalizer, .. }
                    if !reflect_sound_laws.contains_key(normalizer)
            )
        });
        if missing_reflect {
            diags.push(DiagDoc::error(
                E_DECIDES_KERNEL_CHAIN,
                entry.derivation.span,
                format!(
                    "`#chain` `{}` references an unregistered `@decides` normalizer",
                    entry.owner_name
                ),
            ));
            continue;
        }
        match verify_chain_in_proof_kernel(
            law_ctx,
            &entry.derivation,
            &lmap,
            reflect_sound_laws,
            tautology_law,
        ) {
            Ok(thm) => sealed.push((entry.owner_name.clone(), thm)),
            Err(err) => diags.push(DiagDoc::error(
                E_DECIDES_KERNEL_CHAIN,
                entry.derivation.span,
                format!(
                    "`#chain` `{}` failed ProofKernel replay: {err}",
                    entry.owner_name
                ),
            )),
        }
    }
    sealed
}

#[expect(
    clippy::too_many_arguments,
    reason = "executes all post-mix #reflect goals under metered StageLimits"
)]
fn run_wired_reflect_goals(
    theories: &TheoriesWireSummary,
    registry: &DecidesRegistry,
    quiescence: &MixQuiescenceProof,
    law_ctx: &LawContext,
    theory_by_name: &TheoryByName,
    normalizer_theory_digest: &FastHashMap<SymId, Digest>,
    interner: &Interner,
    limits: StageLimits,
    diags: &mut Vec<DiagDoc>,
) -> Vec<(String, ReflectVerdict)> {
    let mut out = Vec::new();
    for goal in &theories.reflect_goals {
        let Some(did) = registry.lookup_by_name(goal.normalizer_name) else {
            let nname = interner.resolve(goal.normalizer_name).unwrap_or("_");
            diags.push(DiagDoc::error(
                E_DECIDES_REFLECT_FAILED,
                goal.span,
                format!("`#reflect` targets unknown `@decides` normalizer `{nname}`"),
            ));
            continue;
        };
        let expected_theory_digest = match &goal.theory_name {
            Some(tname) => theory_by_name.get(tname).map_or(Digest::ZERO, |&(_, d)| d),
            None => normalizer_theory_digest
                .get(&goal.normalizer_name)
                .copied()
                .unwrap_or(Digest::ZERO),
        };
        let provider_impl_digest = theories
            .models
            .iter()
            .find(|m| m.report.caller_boundary.theory_interface_digest == expected_theory_digest)
            .map_or(Digest::ZERO, |m| m.impl_digest);
        let pexpr = lower_theory_expr(&goal.goal);
        let req = ReflectRequest {
            normalizer: did,
            expected_theory_digest,
            goal: &pexpr,
            reified_formula: &pexpr,
            declared_formula_digest: expr_digest(&pexpr),
            provider_impl_digest,
        };
        match run_decides_reflection(registry, quiescence, law_ctx, &req, interner, limits) {
            Ok(verdict) => out.push((goal.owner_name.clone(), verdict)),
            Err(err) => diags.push(DiagDoc::error(
                E_DECIDES_REFLECT_FAILED,
                goal.span,
                format!("`#reflect` in `{}` failed: {err}", goal.owner_name),
            )),
        }
    }
    out
}

#[cfg(test)]
#[path = "decides_wire_tests.rs"]
mod tests;
