//! Proof-witness translation (catalog entries 1–6, explicit `@measure(e)`, and
//! `@fuel(n)`) from `zed-check` verdicts and AST-extracted linear facts into
//! grounded `zed-verify` witnesses.

use zed_check::fix_check::{FixDomainKind, IterationOrder};
use zed_check::{
    DefTerminationVerdict, EndingVerdict, LexRankLevel, TerminationProofKind, TypedUnit,
};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_syntax::ast::{AstArena, ExprId};
use zed_verify::{
    AffineMeasure, CombinatorSiteWitness, FixHeightWitness, LexLevelSpec, LoopWitnessKind,
    MeasureCallWitness, TermCallEdge, TerminationProofWitness,
};

use crate::rec_effects::guards::{
    CallSiteFacts, build_loop_numeric_witness, build_measure_witnesses_for_call,
};
use crate::rec_effects_affine::extract_affine_measure;
use crate::rec_effects_ast::DeclCertInfo;

/// Shared read-only inputs for translating an SCC's proof witness.
pub(crate) struct ProofBuildCtx<'a> {
    pub(crate) ast: &'a AstArena,
    pub(crate) typed: &'a TypedUnit,
    pub(crate) decl_info: &'a FastHashMap<DefId, DeclCertInfo>,
    pub(crate) interner: &'a Interner,
    pub(crate) call_facts: &'a FastHashMap<ExprId, CallSiteFacts>,
    pub(crate) edge_exprs: &'a [ExprId],
    pub(crate) slot_floors: &'a FastHashMap<(u32, u32), Int>,
}

/// Builds the [`TerminationProofWitness`] for one SCC, returning `None` when
/// any required grounded evidence cannot be extracted (strictly fail-closed).
pub(crate) fn build_proof_witness(
    ctx: &ProofBuildCtx<'_>,
    members: &[DefId],
    verdicts: &[&DefTerminationVerdict],
    call_edges: &[TermCallEdge],
    local_idx: &FastHashMap<DefId, u32>,
) -> Option<TerminationProofWitness> {
    let has_unproved = verdicts
        .iter()
        .any(|v| matches!(v.ending, EndingVerdict::Unproved(_)));
    match &verdicts.first()?.ending {
        EndingVerdict::FuelBounded { fuel, exhaust_atom }
            if !has_unproved
                && verdicts.iter().all(|v| {
                    matches!(
                        v.ending,
                        EndingVerdict::FuelBounded {
                            fuel: f,
                            exhaust_atom: a,
                        } if f == *fuel && a == *exhaust_atom
                    )
                }) =>
        {
            let atom = ctx
                .interner
                .resolve(*exhaust_atom)
                .unwrap_or("fuelExhausted")
                .to_owned();
            Some(TerminationProofWitness::FuelBounded {
                fuel: *fuel,
                exhaust_atom: atom,
            })
        }
        EndingVerdict::AlwaysEnds(kind) if !has_unproved => match kind {
            TerminationProofKind::Acyclic => Some(TerminationProofWitness::Acyclic),
            TerminationProofKind::StructuralDescent { param_index, .. } => {
                Some(TerminationProofWitness::StructuralDescent {
                    member_param: *param_index as u32,
                })
            }
            TerminationProofKind::NumericDescent {
                param_index,
                lower_bound,
                ..
            } => {
                let floor = ctx
                    .slot_floors
                    .get(&(0, *param_index as u32))
                    .cloned()
                    .unwrap_or_else(|| lower_bound.clone());
                Some(TerminationProofWitness::NumericDescent {
                    member_param: *param_index as u32,
                    lower_bound: floor,
                })
            }
            TerminationProofKind::FiniteCombinator { combinator_count } => {
                let n = (*combinator_count).max(1);
                Some(TerminationProofWitness::FiniteCombinator {
                    sites: vec![
                        CombinatorSiteWitness {
                            is_finite_receiver: true,
                            body_is_total: true,
                        };
                        n
                    ],
                })
            }
            TerminationProofKind::BoundedLoop { .. } => build_bounded_loop_witness(ctx, members),
            TerminationProofKind::Lexicographic { levels } => {
                Some(build_lex_witness(members.len(), levels, local_idx))
            }
            TerminationProofKind::ExplicitMeasure { .. } => {
                build_explicit_measure_witness(ctx, members, verdicts, call_edges)
            }
        },
        _ => None,
    }
}

fn build_bounded_loop_witness(
    ctx: &ProofBuildCtx<'_>,
    members: &[DefId],
) -> Option<TerminationProofWitness> {
    let mut loops = Vec::new();
    for &def_id in members {
        if let Some(info) = ctx.decl_info.get(&def_id) {
            for (loop_eid, var_info) in &info.loops {
                if let Some(cls) = ctx.typed.rec_summary().fix_classifications.get(loop_eid)
                    && let IterationOrder::Fix(domain) = cls.order
                {
                    let height = match domain {
                        FixDomainKind::Lattice => FixHeightWitness::InvariantJoin {
                            invariant_operands: 1,
                        },
                        FixDomainKind::Definedness => {
                            FixHeightWitness::FiniteDomain { max_height: 1 }
                        }
                    };
                    loops.push(LoopWitnessKind::FiniteFix { height });
                } else {
                    let (floor_bound, witness) = build_loop_numeric_witness(var_info)?;
                    loops.push(LoopWitnessKind::NumericVariant {
                        initialized: true,
                        not_shadowed: true,
                        floor_bound,
                        witness: Box::new(witness),
                    });
                }
            }
            for _ in &info.fors {
                loops.push(LoopWitnessKind::FiniteFor {
                    domain_is_finite: true,
                });
            }
        }
    }
    (!loops.is_empty()).then_some(TerminationProofWitness::BoundedLoop { loops })
}

fn build_lex_witness(
    member_count: usize,
    levels: &[LexRankLevel],
    local_idx: &FastHashMap<DefId, u32>,
) -> TerminationProofWitness {
    let mut out = Vec::with_capacity(levels.len());
    for lvl in levels {
        if lvl.def_params.len() == 2 && lvl.def_params[0].def_id == lvl.def_params[1].def_id {
            if let Some(&m_idx) = local_idx.get(&lvl.def_params[0].def_id) {
                out.push(LexLevelSpec::SwapSum {
                    member_idx: m_idx,
                    param_a: lvl.def_params[0].param_index as u32,
                    param_b: lvl.def_params[1].param_index as u32,
                });
            }
        } else {
            let mut slots = vec![None; member_count];
            for slot in &lvl.def_params {
                if let Some(&m_idx) = local_idx.get(&slot.def_id) {
                    slots[m_idx as usize] = Some(slot.param_index as u32);
                }
            }
            out.push(LexLevelSpec::ParamTuple { slots });
        }
    }
    TerminationProofWitness::LexicographicRank { levels: out }
}

fn build_explicit_measure_witness(
    ctx: &ProofBuildCtx<'_>,
    members: &[DefId],
    verdicts: &[&DefTerminationVerdict],
    call_edges: &[TermCallEdge],
) -> Option<TerminationProofWitness> {
    let mut member_measures: Vec<AffineMeasure> = Vec::with_capacity(members.len());
    let mut param_counts: Vec<u32> = Vec::with_capacity(members.len());
    for (&def_id, v) in members.iter().zip(verdicts.iter()) {
        if let (
            EndingVerdict::AlwaysEnds(TerminationProofKind::ExplicitMeasure { measure_expr }),
            Some(info),
        ) = (&v.ending, ctx.decl_info.get(&def_id))
            && let Some(aff) = extract_affine_measure(
                ctx.ast,
                ctx.interner,
                *measure_expr,
                &info.param_names,
                info.is_method,
            )
        {
            member_measures.push(aff);
            param_counts.push(info.param_names.len() as u32);
        }
    }
    if member_measures.len() != members.len() {
        return None;
    }

    let mut call_witnesses = Vec::with_capacity(call_edges.len());
    for (edge_idx, edge) in call_edges.iter().enumerate() {
        let u = edge.caller as usize;
        let v = edge.callee as usize;
        let call_expr = *ctx.edge_exprs.get(edge_idx)?;
        let facts = ctx.call_facts.get(&call_expr)?;
        let (floor, decrease) = build_measure_witnesses_for_call(
            facts,
            &member_measures[u],
            param_counts[u],
            &member_measures[v],
            param_counts[v],
        )?;
        call_witnesses.push(MeasureCallWitness {
            call_edge_idx: edge_idx as u32,
            floor,
            decrease,
        });
    }
    Some(TerminationProofWitness::ExplicitMeasure {
        member_measures,
        call_witnesses,
    })
}

#[cfg(test)]
mod tests {
    use zed_check::{
        CallBound, DefTerminationVerdict, EndingVerdict, LexRankLevel, LexRankSlot, MemoryVerdict,
        TerminationProofKind, check_unit, standard_prelude_with_collections,
    };
    use zed_hash::FastHashMap;
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_resolve::{DefId, resolve_unit};
    use zed_span::{FileId, Span};
    use zed_syntax::ast::ExprId;
    use zed_syntax::parse_module;
    use zed_verify::{LexLevelSpec, TerminationProofWitness};

    use super::{ProofBuildCtx, build_proof_witness};

    fn make_verdict(
        def_id: DefId,
        name: zed_intern::SymId,
        ending: EndingVerdict,
    ) -> DefTerminationVerdict {
        DefTerminationVerdict {
            def_id,
            name,
            span: Span::synthetic(),
            is_total_annotated: false,
            is_preallocated: false,
            fuel_limit: None,
            fuel_exhaust_atom: None,
            ending,
            call_bound: CallBound::Constant,
            memory: MemoryVerdict::StaticBytes(0),
            size_change_graphs: Vec::new(),
        }
    }

    #[test]
    fn proof_builder_fails_closed_on_empty_or_missing_metadata() {
        let mut interner = Interner::new();
        let src = "def f(n: int) -> int = n";
        let parsed = parse_module(FileId(0), src, &mut interner);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let typed = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(src),
        );
        let f_sym = interner.intern("f");
        let n_sym = interner.intern("n");
        let empty_decls = FastHashMap::default();
        let empty_facts = FastHashMap::default();
        let empty_floors = FastHashMap::default();
        let ctx = ProofBuildCtx {
            ast: &parsed.arena,
            typed: &typed,
            decl_info: &empty_decls,
            interner: &interner,
            call_facts: &empty_facts,
            edge_exprs: &[],
            slot_floors: &empty_floors,
        };
        let empty_idx = FastHashMap::default();
        let d0 = DefId(0);
        let missing = DefId(99);

        assert!(build_proof_witness(&ctx, &[], &[], &[], &empty_idx).is_none());

        let v_loop = make_verdict(
            d0,
            f_sym,
            EndingVerdict::AlwaysEnds(TerminationProofKind::BoundedLoop {
                loop_count: 1,
                fix_count: 0,
            }),
        );
        assert!(build_proof_witness(&ctx, &[d0], &[&v_loop], &[], &empty_idx).is_none());

        let v_meas = make_verdict(
            d0,
            f_sym,
            EndingVerdict::AlwaysEnds(TerminationProofKind::ExplicitMeasure {
                measure_expr: ExprId(0),
            }),
        );
        assert!(build_proof_witness(&ctx, &[d0], &[&v_meas], &[], &empty_idx).is_none());

        let slot = LexRankSlot {
            def_id: missing,
            param_index: 0,
            param_name: n_sym,
        };
        let v_lex = make_verdict(
            d0,
            f_sym,
            EndingVerdict::AlwaysEnds(TerminationProofKind::Lexicographic {
                levels: vec![
                    LexRankLevel {
                        def_params: vec![slot, slot],
                    },
                    LexRankLevel {
                        def_params: vec![slot],
                    },
                ],
            }),
        );
        assert_eq!(
            build_proof_witness(&ctx, &[d0], &[&v_lex], &[], &empty_idx),
            Some(TerminationProofWitness::LexicographicRank {
                levels: vec![LexLevelSpec::ParamTuple { slots: vec![None] }],
            })
        );

        let v_num = make_verdict(
            d0,
            f_sym,
            EndingVerdict::AlwaysEnds(TerminationProofKind::NumericDescent {
                param_index: 0,
                param_name: n_sym,
                lower_bound: Int::from(2),
            }),
        );
        assert_eq!(
            build_proof_witness(&ctx, &[d0], &[&v_num], &[], &empty_idx),
            Some(TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::from(2),
            })
        );
    }
}
