//! Closed 6-entry termination catalog dispatcher (`design/05-02 §4.2`) and
//! `@total`/`@preallocated` diagnostic synthesis (`R4-02a/descent-table`).

use zed_diag::{DerivationStep, DiagDoc, Label};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;

use crate::call_bound::{MemoryVerdict, static_frame_bytes, synthesize_call_and_memory_bounds};
use crate::descent::annots::DeclTermAnnots;
use crate::descent::bkn07::{BknRankResult, SccFnParams, infer_bkn07_ranking};
use crate::descent::facts::FnBodyAnalysis;
use crate::descent::loops::{LoopBoundSummary, verify_member_loops};
use crate::descent::{
    CycleWitness, CycleWitnessReason, DefTerminationVerdict, DescentOrigin, E_INVALID_MEASURE,
    E_PREALLOCATED_UNBOUNDED, E_TOTAL_UNPROVED_TERMINATION, EndingVerdict, SizeChangeGraph,
    SizeRel, TerminationProofKind,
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

    let scc_bkn = if is_recursive && !scc_graphs.is_empty() {
        let params: Vec<SccFnParams> = members
            .iter()
            .map(|m| SccFnParams {
                def_id: m.def_id,
                param_names: m.sig.params.iter().map(|p| p.name).collect(),
            })
            .collect();
        Some(infer_bkn07_ranking(&params, &scc_graphs))
    } else {
        None
    };

    if is_recursive && !scc_graphs.is_empty() {
        env.termination.scc_graphs.push(scc_graphs.clone());
    }

    let scc_len = members.len();
    let scc_has_alloc = is_recursive && members.iter().any(|m| m.analysis.has_heap_alloc);
    let mut staged: Vec<(SccMemberData<'_>, LoopBoundSummary, EndingVerdict)> =
        Vec::with_capacity(scc_len);
    for member in members {
        let loop_sum = verify_member_loops(env, inputs, &member.analysis);
        let ending = decide_ending_verdict(
            env,
            &member,
            is_recursive,
            scc_len,
            &scc_graphs,
            scc_bkn.as_ref(),
            loop_sum,
        );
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
        );
    }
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

fn finalize_scc_member(
    env: &mut TypeEnv,
    interner: &Interner,
    member: SccMemberData<'_>,
    loop_sum: LoopBoundSummary,
    ending: EndingVerdict,
    scc_graphs: &[SizeChangeGraph],
    callee_static: Option<u64>,
) {
    let (call_bound, memory) = synthesize_call_and_memory_bounds(
        &ending,
        member.sig,
        &member.analysis,
        scc_graphs,
        loop_sum.has_log_loop,
        callee_static,
    );
    emit_verdict_diagnostics(env, interner, &member, &ending, &memory);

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

fn decide_ending_verdict(
    env: &mut TypeEnv,
    member: &SccMemberData<'_>,
    is_recursive_scc: bool,
    scc_len: usize,
    scc_graphs: &[SizeChangeGraph],
    scc_bkn: Option<&Result<BknRankResult, CycleWitness>>,
    loop_sum: LoopBoundSummary,
) -> EndingVerdict {
    if let (Some(fuel), Some(atom)) = (member.annots.fuel, member.annots.fuel_exhaust_atom) {
        return EndingVerdict::FuelBounded {
            fuel,
            exhaust_atom: atom,
        };
    }
    if let Some(early) = check_non_total_prerequisites(env, member, loop_sum) {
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

fn check_non_total_prerequisites(
    env: &TypeEnv,
    member: &SccMemberData<'_>,
    loop_sum: LoopBoundSummary,
) -> Option<EndingVerdict> {
    if let Some(site) = member.neg_rec_calls.first() {
        return Some(EndingVerdict::Unproved(CycleWitness {
            cycle_defs: vec![member.def_id],
            call_sites: member.analysis.intra_scc_calls.clone(),
            reason: CycleWitnessReason::NegativeRecursiveCall {
                call_expr: site.call_expr,
                span: site.span,
            },
        }));
    }
    if let Some((call_expr, span)) = member.analysis.indirect_call {
        return Some(EndingVerdict::Unproved(CycleWitness {
            cycle_defs: vec![member.def_id],
            call_sites: member.analysis.intra_scc_calls.clone(),
            reason: CycleWitnessReason::IndirectCall { call_expr, span },
        }));
    }
    if let Some(callee) = member.analysis.local_rec_cycle {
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
        if let Some(cv) = env.termination.verdicts.get(&callee)
            && matches!(cv.ending, EndingVerdict::Unproved(_))
        {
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
                "explicit `@measure` could not be proved non-negative and strictly decreasing at every recursive call",
            )
            .with_note("ensure the measure is `>= 0` on entry and strictly smaller at every recursive call site"),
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

fn emit_verdict_diagnostics(
    env: &mut TypeEnv,
    interner: &Interner,
    member: &SccMemberData<'_>,
    ending: &EndingVerdict,
    memory: &MemoryVerdict,
) {
    let fn_name = interner.resolve(member.sig.name).unwrap_or("?");
    if member.annots.is_total
        && let EndingVerdict::Unproved(witness) = ending
    {
        let span = member.annots.total_span.unwrap_or(member.sig.span);
        let detail = describe_witness_reason(witness);
        let mut doc = DiagDoc::error(
            E_TOTAL_UNPROVED_TERMINATION,
            span,
            format!("`@total` function `{fn_name}` could not be proved terminating: {detail}"),
        );
        for g in &witness.call_sites {
            let rel_summary = format_graph_edges(g);
            doc.labels.push(Label::secondary(
                g.span,
                format!("unranked recursive call ({rel_summary})"),
            ));
            doc.derivation
                .push(DerivationStep::new(Some(g.span), rel_summary));
        }
        if let CycleWitnessReason::NegativeRecursiveCall { span: cspan, .. }
        | CycleWitnessReason::UnboundedLoop { span: cspan, .. }
        | CycleWitnessReason::IndirectCall { span: cspan, .. } = witness.reason
        {
            doc.labels.push(Label::secondary(cspan, detail.to_owned()));
        }
        doc.notes.push(
            "supply a verified `@measure(expr)`, bound recursion with `@fuel(n)`, or rewrite recursion into the 6-entry termination catalog"
                .to_owned(),
        );
        env.push_diag(doc);
    }

    if member.annots.is_preallocated && !matches!(memory, MemoryVerdict::StaticBytes(_)) {
        let span = member.annots.preallocated_span.unwrap_or(member.sig.span);
        env.push_diag(
            DiagDoc::error(
                E_PREALLOCATED_UNBOUNDED,
                span,
                format!(
                    "`@preallocated` function `{fn_name}` does not have a static constant memory bound ({memory:?})"
                ),
            )
            .with_note("rewrite non-tail recursion into tail recursion and avoid heap allocations inside `@preallocated` functions"),
        );
    }
}

fn describe_witness_reason(witness: &CycleWitness) -> &'static str {
    match witness.reason {
        CycleWitnessReason::NoLexicographicRank => {
            "no polynomial BKN07 lexicographic ranking tuple decreases across all cycle call sites"
        }
        CycleWitnessReason::NegativeRecursiveCall { .. } => {
            "body calls through a negative recursive type (`Mu` with contravariant self-reference)"
        }
        CycleWitnessReason::UnboundedLoop { .. } => {
            "loop lacks a proven finite domain, decreasing numeric variant, or finite-height `fix` order"
        }
        CycleWitnessReason::InvalidMeasure => {
            "explicit `@measure` failed non-negativity or descent check"
        }
        CycleWitnessReason::UnprovedCallee { .. } => {
            "body invokes a callee whose termination is unproved"
        }
        CycleWitnessReason::NonFiniteCombinator => {
            "collection combinator operates on a non-finite domain"
        }
        CycleWitnessReason::IndirectCall { .. } => {
            "body invokes an unproved function value or indirect callback"
        }
    }
}

fn format_graph_edges(g: &SizeChangeGraph) -> String {
    if g.edges.is_empty() {
        return "no parameter descent edges".to_owned();
    }
    g.edges
        .iter()
        .map(|e| {
            let op = if e.rel == SizeRel::Strict { "<" } else { "<=" };
            format!("p{} {op} p{}", e.dst_param, e.src_param)
        })
        .collect::<Vec<_>>()
        .join(", ")
}
