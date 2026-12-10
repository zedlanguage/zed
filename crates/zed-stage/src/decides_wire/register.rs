//! Soundness-law registration, `CheckerStageProfile` audit, and normalizer-kind
//! construction for [`super::run_unit_decides`] (`R7-03b/theories`).

#![forbid(unsafe_code)]

use zed_check::descent::EndingVerdict;
use zed_check::facet::{CheckerStageProfile, ProofGrade};
use zed_check::theories::{ExpandedTheory, TheoryExpr, TheoryId, TheoryLaw, TheoryLawKind};
use zed_check::theories_wire::{TheoriesWireSummary, WiredDecidesDecl, WiredDecidesStrategy};
use zed_diag::DiagDoc;
use zed_hash::{Digest, FastHashMap};
use zed_intern::{Interner, SymId};
use zed_verify::{LawContext, LawId, ProofExpr, ProofKernel, ProofTerm, ReflectProc};

use crate::StagedUnit;
use crate::decides::{
    DecidesId, DecidesNormalizerKind, DecidesRegistry, DecidesSpec, SoundnessLawSpec,
};

use super::E_DECIDES_STAGE_REJECTED;

pub(super) fn register_tautology_law(
    ctx: &mut LawContext,
    interner: &mut Interner,
) -> Option<LawId> {
    let dec = interner.intern("__zed_tautology_decide");
    let ev = interner.intern("__zed_tautology_eval");
    let f = interner.intern("__zed_taut_f");
    let env = interner.intern("__zed_taut_env");
    let prop = ProofExpr::implies(
        ProofExpr::call(dec, vec![ProofExpr::var(f)]),
        ProofExpr::call(ev, vec![ProofExpr::var(f), ProofExpr::var(env)]),
    );
    let id = ctx.register_axiom(vec![f, env], prop).ok()?;
    ctx.bind_reflect_proc(id, ReflectProc::Tautology).ok()?;
    Some(id)
}

fn register_soundness_law(
    ctx: &mut LawContext,
    interner: &mut Interner,
    decide_name: &str,
    bind_proc: Option<ReflectProc>,
) -> Option<SoundnessLawSpec> {
    let decide_sym = interner.intern(&format!("__zed_decide_{decide_name}"));
    let eval_sym = interner.intern(&format!("__zed_eval_{decide_name}"));
    let formula_var = interner.intern("__zed_f");
    let env_var = interner.intern("__zed_env");
    let prop = ProofExpr::implies(
        ProofExpr::call(decide_sym, vec![ProofExpr::var(formula_var)]),
        ProofExpr::call(
            eval_sym,
            vec![ProofExpr::var(formula_var), ProofExpr::var(env_var)],
        ),
    );
    let ax_id = ctx
        .register_axiom(vec![formula_var, env_var], prop.clone())
        .ok()?;
    let law_id = if let Some(proc) = bind_proc {
        ctx.bind_reflect_proc(ax_id, proc).ok()?;
        ax_id
    } else {
        let thm = ProofKernel::verify(
            ctx,
            &prop,
            &ProofTerm::Use {
                rule: ax_id,
                args: vec![ProofExpr::var(formula_var), ProofExpr::var(env_var)],
            },
        )
        .ok()?;
        ctx.register_theorem(vec![formula_var, env_var], &thm)
            .ok()?
    };
    Some(SoundnessLawSpec {
        law_id,
        decide_sym,
        eval_sym,
        formula_var,
        env_var,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "registers one @decides normalizer with full stage-profile, theory-law, and soundness wiring"
)]
pub(super) fn register_wired_decides(
    unit: &StagedUnit,
    theories: &TheoriesWireSummary,
    decl: &WiredDecidesDecl,
    theory_by_name: &FastHashMap<String, (TheoryId, Digest)>,
    theory_law_maps: &FastHashMap<TheoryId, FastHashMap<SymId, LawId>>,
    tautology_law: Option<LawId>,
    law_ctx: &mut LawContext,
    registry: &mut DecidesRegistry,
    interner: &mut Interner,
    diags: &mut Vec<DiagDoc>,
    registered_normalizers: &mut Vec<(SymId, DecidesId, Digest)>,
    normalizer_theory_digest: &mut FastHashMap<SymId, Digest>,
    reflect_sound_laws: &mut FastHashMap<SymId, LawId>,
) {
    let norm_name = interner.resolve(decl.name).unwrap_or("_").to_owned();
    let (theory_id_opt, theory_digest) = if decl.theory_name.is_empty() {
        (None, Digest::ZERO)
    } else if let Some(&(tid, dig)) = theory_by_name.get(&decl.theory_name) {
        (Some(tid), dig)
    } else {
        diags.push(DiagDoc::error(
            E_DECIDES_STAGE_REJECTED,
            decl.span,
            format!(
                "`@decides` normalizer `{norm_name}` targets unregistered theory `{}`",
                decl.theory_name
            ),
        ));
        return;
    };

    let stage_profile = build_stage_profile(unit, decl, &norm_name);
    match register_decides_spec(
        decl,
        &norm_name,
        theory_digest,
        theory_id_opt.and_then(|id| theories.registry.expanded(id)),
        theory_id_opt.and_then(|id| theory_law_maps.get(&id)),
        tautology_law,
        stage_profile,
        law_ctx,
        registry,
        interner,
    ) {
        Ok((id, dig, sound_law_id)) => {
            registered_normalizers.push((decl.name, id, dig));
            normalizer_theory_digest.insert(decl.name, theory_digest);
            reflect_sound_laws.insert(decl.name, sound_law_id);
        }
        Err(msg) => diags.push(DiagDoc::error(E_DECIDES_STAGE_REJECTED, decl.span, msg)),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "builds normalizer kind, registers soundness law, and inserts spec into DecidesRegistry"
)]
fn register_decides_spec(
    decl: &WiredDecidesDecl,
    norm_name: &str,
    theory_digest: Digest,
    theory: Option<&ExpandedTheory>,
    law_map: Option<&FastHashMap<SymId, LawId>>,
    tautology_law: Option<LawId>,
    stage_profile: CheckerStageProfile,
    law_ctx: &mut LawContext,
    registry: &mut DecidesRegistry,
    interner: &mut Interner,
) -> Result<(DecidesId, Digest, LawId), String> {
    let kind = build_normalizer_kind(decl, theory, law_map, tautology_law, interner)?;
    let bind_proc = match &kind {
        DecidesNormalizerKind::KernelReflect(p) => Some(*p),
        _ => None,
    };
    let Some(soundness) = register_soundness_law(law_ctx, interner, norm_name, bind_proc) else {
        return Err(format!(
            "failed to register soundness law for `@decides` `{norm_name}`"
        ));
    };
    let sound_law_id = soundness.law_id;
    let spec = DecidesSpec {
        name: decl.name,
        theory_interface_digest: theory_digest,
        soundness,
        stage_profile,
        kind,
        span: decl.span,
    };
    let id = registry
        .register(spec, law_ctx, interner)
        .map_err(|err| err.to_string())?;
    let dig = registry.get(id).map_or(Digest::ZERO, |r| r.decides_digest);
    Ok((id, dig, sound_law_id))
}

fn build_stage_profile(
    unit: &StagedUnit,
    decl: &WiredDecidesDecl,
    norm_name: &str,
) -> CheckerStageProfile {
    let eff = unit.typed.effects.def_effects(decl.def_id);
    let term = unit.typed.termination_table().verdicts.get(&decl.def_id);
    CheckerStageProfile {
        name: norm_name.to_owned(),
        is_evidence: true,
        uses_fuel: term.is_some_and(|v| v.fuel_limit.is_some()),
        has_unproved_cycle: term.is_some_and(|v| matches!(v.ending, EndingVerdict::Unproved(_))),
        reaches_ports: eff.reads_external || eff.writes_external,
        has_residual_dynamic_branch: false,
        claims_axiom: false,
        soundness_grade: ProofGrade::Proved,
        span: decl.span,
    }
}

fn build_normalizer_kind(
    decl: &WiredDecidesDecl,
    theory: Option<&ExpandedTheory>,
    law_map: Option<&FastHashMap<SymId, LawId>>,
    tautology_law: Option<LawId>,
    interner: &Interner,
) -> Result<DecidesNormalizerKind, String> {
    match decl.strategy {
        WiredDecidesStrategy::PolyEq => Ok(DecidesNormalizerKind::KernelReflect(
            ReflectProc::NormalizedPolyEq,
        )),
        WiredDecidesStrategy::MonoidFlatten | WiredDecidesStrategy::CommMonoidSort => {
            let (Some(exp), Some(lmap)) = (theory, law_map) else {
                return Err(format!(
                    "`@decides` monoid strategy requires a registered theory (`{}`)",
                    decl.theory_name
                ));
            };
            let op_sym = decl
                .op_name
                .as_deref()
                .and_then(|s| interner.get(s))
                .or_else(|| exp.ops.iter().find(|o| o.arity == 2).map(|o| o.name))
                .ok_or_else(|| {
                    "monoid `@decides` strategy requires a binary operation".to_owned()
                })?;
            let id_sym = decl
                .identity_name
                .as_deref()
                .and_then(|s| interner.get(s))
                .or_else(|| exp.ops.iter().find(|o| o.arity == 0).map(|o| o.name));
            let assoc_law =
                find_law_by_kind(exp, lmap, |k| k == TheoryLawKind::Associative(op_sym))
                    .ok_or_else(|| {
                        "monoid `@decides` strategy requires an associativity law".to_owned()
                    })?;
            let (left_id_law, right_id_law) = find_identity_laws(exp, lmap, op_sym, id_sym);
            if decl.strategy == WiredDecidesStrategy::MonoidFlatten {
                Ok(DecidesNormalizerKind::MonoidFlatten {
                    op: op_sym,
                    identity: id_sym,
                    assoc_law,
                    left_id_law,
                    right_id_law,
                    tautology_law,
                })
            } else {
                let comm_law =
                    find_law_by_kind(exp, lmap, |k| k == TheoryLawKind::Commutative(op_sym))
                        .ok_or_else(|| {
                            "commutative monoid `@decides` strategy requires a commutativity law"
                                .to_owned()
                        })?;
                Ok(DecidesNormalizerKind::CommMonoidSort {
                    op: op_sym,
                    identity: id_sym,
                    assoc_law,
                    comm_law,
                    left_id_law,
                    right_id_law,
                    tautology_law,
                })
            }
        }
    }
}

fn find_law_by_kind(
    exp: &ExpandedTheory,
    lmap: &FastHashMap<SymId, LawId>,
    pred: impl Fn(TheoryLawKind) -> bool,
) -> Option<LawId> {
    exp.laws
        .iter()
        .find(|l| pred(l.kind))
        .and_then(|l| lmap.get(&l.name).copied())
}

fn find_identity_laws(
    exp: &ExpandedTheory,
    lmap: &FastHashMap<SymId, LawId>,
    op: SymId,
    id_opt: Option<SymId>,
) -> (Option<LawId>, Option<LawId>) {
    let Some(identity) = id_opt else {
        return (None, None);
    };
    let mut left = None;
    let mut right = None;
    for law in &exp.laws {
        if law.kind == (TheoryLawKind::Identity { op, identity })
            && let Some(&lid) = lmap.get(&law.name)
        {
            if is_left_identity_law(law, identity) {
                left = Some(lid);
            } else {
                right = Some(lid);
            }
        }
    }
    (left, right)
}

pub(super) fn is_left_identity_law(law: &TheoryLaw, identity: SymId) -> bool {
    let TheoryExpr::Binary { lhs, rhs, .. } = &law.conclusion else {
        return false;
    };
    let call_side = if matches!(lhs.as_ref(), TheoryExpr::Call { .. }) {
        lhs.as_ref()
    } else {
        rhs.as_ref()
    };
    matches!(
        call_side,
        TheoryExpr::Call { args, .. }
            if matches!(
                args.first(),
                Some(TheoryExpr::Call { func, args: a })
                    if *func == identity && a.is_empty()
            )
    )
}
