//! Closed 6-entry termination catalog dispatcher (`design/05-02 §4.2`) and
//! `@total`/`@preallocated` diagnostic synthesis (`R4-02a/descent-table`).

mod diag;

use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{DefId, DefKind, ResolvedUnit};

use self::diag::{check_fuel_return_type, check_scc_fuel_consistency, emit_verdict_diagnostics};
use crate::call_bound::{MemoryVerdict, static_frame_bytes, synthesize_call_and_memory_bounds};
use crate::descent::annots::DeclTermAnnots;
use crate::descent::bkn07::{BknRankResult, SccFnParams, infer_bkn07_ranking};
use crate::descent::facts::FnBodyAnalysis;
use crate::descent::loops::{LoopBoundSummary, verify_member_loops};
use crate::descent::{
    CycleWitness, CycleWitnessReason, DefTerminationVerdict, DescentOrigin, E_INVALID_FUEL,
    E_INVALID_MEASURE, EndingVerdict, SizeChangeGraph, SizeRel, TerminationProofKind,
};
use crate::env::{FnSig, TypeEnv};
use crate::infer::CheckInputs;
use crate::rec::NonTotalCallSite;

/// Analyzed member of a declaration SCC handed into catalog classification.
pub(crate) struct SccMemberData<'a> {
    pub(crate) def_id: DefId,
    pub(crate) sig: &'a FnSig,
    pub(crate) annots: DeclTermAnnots,
    pub(crate) analysis: FnBodyAnalysis,
    pub(crate) neg_rec_calls: Vec<NonTotalCallSite>,
}

/// Classifies every function inside one SCC (acyclic singleton or cyclic SCC),
/// synthesizes its [`EndingVerdict`], [`CallBound`](crate::CallBound), and
/// [`MemoryVerdict`], emits `@total`/`@preallocated` diagnostics when violated,
/// and stores the verdicts into `env.termination`.
pub(crate) fn classify_scc(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    is_recursive_scc: bool,
    members: Vec<SccMemberData<'_>>,
) {
    let mut scc_graphs: Vec<SizeChangeGraph> = Vec::new();
    for m in &members {
        scc_graphs.extend(m.analysis.intra_scc_calls.iter().cloned());
    }
    let is_recursive = is_recursive_scc || !scc_graphs.is_empty();
    let scc_bkn = (is_recursive && !scc_graphs.is_empty())
        .then(|| infer_scc_bkn07(env, &members, &scc_graphs));

    let scc_len = members.len();
    let scc_has_alloc = is_recursive && members.iter().any(|m| m.analysis.has_heap_alloc);
    let fuel_scc_mismatch = check_scc_fuel_consistency(env, inputs.interner, &members);
    let mut staged: Vec<(SccMemberData<'_>, LoopBoundSummary, EndingVerdict)> =
        Vec::with_capacity(scc_len);
    for member in members {
        let decl_measure = member.annots.measure.map(|(e, _)| e);
        let loop_sum = verify_member_loops(env, inputs, &member.analysis, decl_measure);
        let ending = if fuel_scc_mismatch {
            EndingVerdict::Unproved(CycleWitness {
                cycle_defs: vec![member.def_id],
                call_sites: member.analysis.intra_scc_calls.clone(),
                reason: CycleWitnessReason::NoLexicographicRank,
            })
        } else {
            decide_ending_verdict(
                env,
                inputs.resolved,
                &member,
                is_recursive,
                scc_len,
                &scc_graphs,
                scc_bkn.as_ref(),
                loop_sum,
            )
        };
        staged.push((member, loop_sum, ending));
    }
    if is_recursive {
        propagate_intra_scc_unproved(&mut staged);
    }
    let scc_static_bounds = is_recursive
        .then(|| aggregate_scc_static_bounds(&env.termination, &staged, scc_has_alloc))
        .flatten();
    for (member, loop_sum, ending) in staged {
        let callee_static = if is_recursive {
            scc_static_bounds.map(|(max_ext, max_frame)| {
                let own_frame = static_frame_bytes(member.sig, &member.analysis);
                max_ext.saturating_add(max_frame.saturating_sub(own_frame))
            })
        } else {
            callee_static_bytes(&env.termination, &member.analysis.external_callees)
        };
        finalize_scc_member(
            env,
            inputs.interner,
            member,
            loop_sum,
            ending,
            &scc_graphs,
            callee_static,
            fuel_scc_mismatch,
        );
    }
}

fn infer_scc_bkn07(
    env: &mut TypeEnv,
    members: &[SccMemberData<'_>],
    scc_graphs: &[SizeChangeGraph],
) -> Result<BknRankResult, CycleWitness> {
    env.termination.scc_graphs.push(scc_graphs.to_vec());
    let params: Vec<SccFnParams> = members
        .iter()
        .map(|m| SccFnParams {
            def_id: m.def_id,
            param_names: m.sig.params.iter().map(|p| p.name).collect(),
        })
        .collect();
    infer_bkn07_ranking(&params, scc_graphs)
}

fn aggregate_scc_static_bounds(
    table: &crate::descent::TerminationTable,
    staged: &[(SccMemberData<'_>, LoopBoundSummary, EndingVerdict)],
    scc_has_alloc: bool,
) -> Option<(u64, u64)> {
    if scc_has_alloc {
        return None;
    }
    let mut max_ext = 0u64;
    let mut max_frame = 0u64;
    for (m, _, _) in staged {
        let ext = callee_static_bytes(table, &m.analysis.external_callees)?;
        max_ext = max_ext.max(ext);
        max_frame = max_frame.max(static_frame_bytes(m.sig, &m.analysis));
    }
    Some((max_ext, max_frame))
}

fn propagate_intra_scc_unproved(
    staged: &mut [(SccMemberData<'_>, LoopBoundSummary, EndingVerdict)],
) {
    let Some(bad_def) = staged
        .iter()
        .find_map(|(m, _, e)| matches!(e, EndingVerdict::Unproved(_)).then_some(m.def_id))
    else {
        return;
    };
    for (m, _, ending) in staged {
        if matches!(ending, EndingVerdict::AlwaysEnds(_)) {
            *ending = EndingVerdict::Unproved(CycleWitness {
                cycle_defs: vec![m.def_id, bad_def],
                call_sites: m.analysis.intra_scc_calls.clone(),
                reason: CycleWitnessReason::UnprovedCallee { callee: bad_def },
            });
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "member finalization threads env, interner, member data, loop summary, verdict, SCC"
)]
fn finalize_scc_member(
    env: &mut TypeEnv,
    interner: &Interner,
    member: SccMemberData<'_>,
    loop_sum: LoopBoundSummary,
    ending: EndingVerdict,
    scc_graphs: &[SizeChangeGraph],
    callee_static: Option<u64>,
    fuel_scc_mismatch: bool,
) {
    let (call_bound, memory) = synthesize_call_and_memory_bounds(
        &ending,
        member.sig,
        &member.analysis,
        scc_graphs,
        loop_sum.has_log_loop,
        callee_static,
    );
    emit_verdict_diagnostics(env, interner, &member, &ending, &memory, fuel_scc_mismatch);

    let def_id = member.def_id;
    env.termination.verdicts.insert(
        def_id,
        DefTerminationVerdict {
            def_id,
            name: member.sig.name,
            span: member.sig.span,
            is_total_annotated: member.annots.is_total,
            is_preallocated: member.annots.is_preallocated,
            fuel_limit: member.annots.fuel,
            fuel_exhaust_atom: member.annots.fuel_exhaust_atom,
            ending,
            call_bound,
            memory,
            size_change_graphs: member.analysis.intra_scc_calls,
        },
    );
    env.termination.def_order.push(def_id);
}

fn callee_static_bytes(table: &crate::descent::TerminationTable, callees: &[DefId]) -> Option<u64> {
    let mut max_bytes = 0u64;
    for &c in callees {
        if let Some(v) = table.get(c) {
            match v.memory {
                MemoryVerdict::StaticBytes(b) => max_bytes = max_bytes.max(b),
                _ => return None,
            }
        }
    }
    Some(max_bytes)
}

#[expect(
    clippy::too_many_arguments,
    reason = "verdict decision threads env, resolved unit, member data, SCC metadata, BKN07 ranking"
)]
fn decide_ending_verdict(
    env: &mut TypeEnv,
    resolved: &ResolvedUnit,
    member: &SccMemberData<'_>,
    is_recursive_scc: bool,
    scc_len: usize,
    scc_graphs: &[SizeChangeGraph],
    scc_bkn: Option<&Result<BknRankResult, CycleWitness>>,
    loop_sum: LoopBoundSummary,
) -> EndingVerdict {
    if let (Some(fuel), Some(atom)) = (member.annots.fuel, member.annots.fuel_exhaust_atom) {
        if member.analysis.has_fuel_op_in_closure {
            emit_invalid_fuel_diag(
                env,
                member,
                "`loop`, `for`, `.patch`, or `.splice` inside a nested closure or local function \
                    cannot share an enclosing `@fuel(n)` budget",
                "hoist the fueled computation into a top-level `@fuel` function or place it directly \
                    in the fueled body",
            );
        }
        if member.analysis.local_rec_cycle.is_some() {
            emit_invalid_fuel_diag(
                env,
                member,
                "recursive local function cannot share an enclosing `@fuel(n)` budget",
                "hoist the recursive local function into a top-level `@fuel` function",
            );
        }
        let consumes_fuel = is_recursive_scc
            || !scc_graphs.is_empty()
            || !member.analysis.loop_exprs.is_empty()
            || !member.analysis.for_exprs.is_empty()
            || member.analysis.has_patch_or_splice;
        check_fuel_return_type(env, member, atom, consumes_fuel);
        if member.annots.is_total
            && let Some(early) =
                check_non_total_prerequisites(env, resolved, member, loop_sum, true)
        {
            return early;
        }
        return EndingVerdict::FuelBounded {
            fuel,
            exhaust_atom: atom,
        };
    }
    if let Some(early) = check_non_total_prerequisites(env, resolved, member, loop_sum, false) {
        return early;
    }
    if !is_recursive_scc || scc_graphs.is_empty() {
        return classify_acyclic_member(member, loop_sum);
    }
    if let Some(explicit) = check_explicit_measure(env, member) {
        return explicit;
    }
    match scc_bkn {
        Some(Ok(rank)) => classify_bkn_proof(member, scc_len, scc_graphs, rank),
        Some(Err(witness)) => EndingVerdict::Unproved(witness.clone()),
        None => EndingVerdict::AlwaysEnds(TerminationProofKind::Acyclic),
    }
}

fn emit_invalid_fuel_diag(env: &mut TypeEnv, member: &SccMemberData<'_>, msg: &str, note: &str) {
    let span = member.annots.fuel_span.unwrap_or(member.sig.span);
    env.push_diag(DiagDoc::error(E_INVALID_FUEL, span, msg).with_note(note));
}

fn check_non_total_prerequisites(
    env: &TypeEnv,
    resolved: &ResolvedUnit,
    member: &SccMemberData<'_>,
    loop_sum: LoopBoundSummary,
    has_fuel: bool,
) -> Option<EndingVerdict> {
    if !has_fuel && let Some(site) = member.neg_rec_calls.first() {
        return Some(EndingVerdict::Unproved(CycleWitness {
            cycle_defs: vec![member.def_id],
            call_sites: member.analysis.intra_scc_calls.clone(),
            reason: CycleWitnessReason::NegativeRecursiveCall {
                call_expr: site.call_expr,
                span: site.span,
            },
        }));
    }
    let bad_indirect = member
        .analysis
        .indirect_calls
        .iter()
        .copied()
        .find(|&(eid, _)| !has_fuel || !member.neg_rec_calls.iter().any(|s| s.call_expr == eid));
    if let Some((call_expr, span)) = bad_indirect {
        return Some(EndingVerdict::Unproved(CycleWitness {
            cycle_defs: vec![member.def_id],
            call_sites: member.analysis.intra_scc_calls.clone(),
            reason: CycleWitnessReason::IndirectCall { call_expr, span },
        }));
    }
    if let Some(callee) = member.analysis.local_rec_cycle
        && !env
            .termination
            .verdicts
            .get(&callee)
            .is_some_and(|cv| matches!(cv.ending, EndingVerdict::AlwaysEnds(_)))
    {
        return Some(EndingVerdict::Unproved(CycleWitness {
            cycle_defs: vec![member.def_id, callee],
            call_sites: member.analysis.intra_scc_calls.clone(),
            reason: CycleWitnessReason::UnprovedCallee { callee },
        }));
    }
    if let Some((loop_expr, span)) = loop_sum.unbounded {
        return Some(EndingVerdict::Unproved(CycleWitness {
            cycle_defs: vec![member.def_id],
            call_sites: member.analysis.intra_scc_calls.clone(),
            reason: CycleWitnessReason::UnboundedLoop { loop_expr, span },
        }));
    }
    if member.analysis.has_non_finite_combinator {
        return Some(EndingVerdict::Unproved(CycleWitness {
            cycle_defs: vec![member.def_id],
            call_sites: Vec::new(),
            reason: CycleWitnessReason::NonFiniteCombinator,
        }));
    }
    for &callee in &member.analysis.external_callees {
        let missing_verdict = !env.termination.verdicts.contains_key(&callee)
            && env.fn_sigs.get(&callee).is_some_and(|s| !s.is_prelude)
            && resolved
                .def(callee)
                .is_some_and(|d| matches!(d.kind, DefKind::Func | DefKind::Method { .. }));
        let unproved = env
            .termination
            .verdicts
            .get(&callee)
            .is_some_and(|cv| matches!(cv.ending, EndingVerdict::Unproved(_)));
        if unproved || missing_verdict {
            return Some(EndingVerdict::Unproved(CycleWitness {
                cycle_defs: vec![member.def_id, callee],
                call_sites: member.analysis.intra_scc_calls.clone(),
                reason: CycleWitnessReason::UnprovedCallee { callee },
            }));
        }
    }
    None
}

fn classify_acyclic_member(
    member: &SccMemberData<'_>,
    loop_sum: LoopBoundSummary,
) -> EndingVerdict {
    if loop_sum.bounded_loops > 0 {
        EndingVerdict::AlwaysEnds(TerminationProofKind::BoundedLoop {
            loop_count: loop_sum.bounded_loops,
            fix_count: loop_sum.fix_loops,
        })
    } else if member.analysis.finite_combinators > 0 {
        EndingVerdict::AlwaysEnds(TerminationProofKind::FiniteCombinator {
            combinator_count: member.analysis.finite_combinators,
        })
    } else {
        EndingVerdict::AlwaysEnds(TerminationProofKind::Acyclic)
    }
}

fn check_explicit_measure(env: &mut TypeEnv, member: &SccMemberData<'_>) -> Option<EndingVerdict> {
    if let Some((measure_expr, mspan)) = member.annots.measure {
        if member.analysis.measure_verified == Some(true)
            && !member.analysis.measure_origins.is_empty()
        {
            return Some(EndingVerdict::AlwaysEnds(
                TerminationProofKind::ExplicitMeasure { measure_expr },
            ));
        }
        env.push_diag(
            DiagDoc::error(
                E_INVALID_MEASURE,
                mspan,
                "explicit `@measure` could not be proved non-negative and strictly decreasing at every \
                    recursive call",
            )
            .with_note("ensure the measure is `>= 0` on entry and strictly smaller at every recursive \
                call site"),
        );
        return Some(EndingVerdict::Unproved(CycleWitness {
            cycle_defs: vec![member.def_id],
            call_sites: member.analysis.intra_scc_calls.clone(),
            reason: CycleWitnessReason::InvalidMeasure,
        }));
    }
    if member.annots.invalid_measure {
        return Some(EndingVerdict::Unproved(CycleWitness {
            cycle_defs: vec![member.def_id],
            call_sites: member.analysis.intra_scc_calls.clone(),
            reason: CycleWitnessReason::InvalidMeasure,
        }));
    }
    None
}

fn classify_bkn_proof(
    member: &SccMemberData<'_>,
    scc_len: usize,
    scc_graphs: &[SizeChangeGraph],
    rank: &BknRankResult,
) -> EndingVerdict {
    if scc_len == 1 && rank.levels.len() == 1 && !rank.used_swap_sum {
        let slot = rank.levels[0].def_params[0];
        let mut all_structural = true;
        let mut all_numeric = true;
        let mut saw_strict = false;
        for g in scc_graphs {
            for e in &g.edges {
                if e.src_param == slot.param_index
                    && e.dst_param == slot.param_index
                    && e.rel == SizeRel::Strict
                {
                    saw_strict = true;
                    match e.origin {
                        DescentOrigin::StructuralSubterm => all_numeric = false,
                        DescentOrigin::NumericDiff | DescentOrigin::NumericDiv(_) => {
                            all_structural = false;
                        }
                        DescentOrigin::ExplicitMeasure => {
                            all_structural = false;
                            all_numeric = false;
                        }
                    }
                }
            }
        }
        if saw_strict && all_structural {
            return EndingVerdict::AlwaysEnds(TerminationProofKind::StructuralDescent {
                param_index: slot.param_index,
                param_name: slot.param_name,
            });
        }
        if saw_strict && all_numeric {
            let lower_bound = member
                .analysis
                .param_lower_bounds
                .get(&slot.param_index)
                .cloned()
                .unwrap_or_else(Int::zero);
            return EndingVerdict::AlwaysEnds(TerminationProofKind::NumericDescent {
                param_index: slot.param_index,
                param_name: slot.param_name,
                lower_bound,
            });
        }
    }
    EndingVerdict::AlwaysEnds(TerminationProofKind::Lexicographic {
        levels: rank.levels.clone(),
    })
}
