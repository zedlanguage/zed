//! Structured `@total`, `@fuel`, and `@preallocated` diagnostic rendering
//! helpers backing [`super`] (`R4-02a/descent-table`).

use zed_diag::{DerivationStep, DiagDoc, Label};
use zed_intern::{Interner, SymId};
use zed_types::is_subtype;

use super::SccMemberData;
use crate::call_bound::MemoryVerdict;
use crate::descent::{
    CycleWitness, CycleWitnessReason, E_FUEL_SCC_MISMATCH, E_INVALID_FUEL,
    E_PREALLOCATED_UNBOUNDED, E_TOTAL_UNPROVED_TERMINATION, EndingVerdict, SizeChangeGraph,
    SizeRel,
};
use crate::env::TypeEnv;

pub(super) fn check_fuel_return_type(
    env: &mut TypeEnv,
    member: &SccMemberData<'_>,
    exhaust_atom: SymId,
    consumes_fuel: bool,
) {
    let Some(ret_span) = member.sig.ret_span else {
        return;
    };
    if !consumes_fuel {
        return;
    }
    let exhaust_ty = env.arena.atom(exhaust_atom);
    if !is_subtype(&env.arena, exhaust_ty, member.sig.ret_ty).unwrap_or(false) {
        env.push_diag(
            DiagDoc::error(
                E_INVALID_FUEL,
                ret_span,
                "explicit return type on `@fuel(n)` function must include `#fuelExhausted`",
            )
            .with_note(
                "widen the return type annotation with `| #fuelExhausted` or omit the return type annotation",
            ),
        );
    }
}

pub(super) fn check_scc_fuel_consistency(
    env: &mut TypeEnv,
    interner: &Interner,
    members: &[SccMemberData<'_>],
) -> bool {
    if members.len() <= 1 {
        return false;
    }
    let Some(anchor) = members
        .iter()
        .find(|m| m.annots.fuel.is_some() && m.annots.fuel_exhaust_atom.is_some())
    else {
        return false;
    };
    let expected = (anchor.annots.fuel, anchor.annots.fuel_exhaust_atom);
    let anchor_name = interner.resolve(anchor.sig.name).unwrap_or("?");
    let anchor_limit = anchor.annots.fuel.unwrap_or(0);
    let anchor_span = anchor.annots.fuel_span.unwrap_or(anchor.sig.span);
    let mut mismatch = false;
    for m in members {
        if (m.annots.fuel, m.annots.fuel_exhaust_atom) == expected {
            continue;
        }
        mismatch = true;
        let m_name = interner.resolve(m.sig.name).unwrap_or("?");
        let span = m.annots.fuel_span.unwrap_or(m.sig.span);
        let msg = match m.annots.fuel {
            Some(other_limit) => format!(
                "mutually recursive function `{m_name}` declares `@fuel({other_limit})`, which \
                    conflicts with `{anchor_name}`'s `@fuel({anchor_limit})`"
            ),
            None => format!(
                "mutually recursive function `{m_name}` is missing `@fuel({anchor_limit})` required by \
                    SCC peer `{anchor_name}`"
            ),
        };
        let mut doc = DiagDoc::error(E_FUEL_SCC_MISMATCH, span, msg);
        doc.labels.push(Label::secondary(
            anchor_span,
            format!("peer `{anchor_name}` declares `@fuel({anchor_limit})` here"),
        ));
        doc.notes.push(
            "annotate every function in a mutually recursive SCC with the exact same `@fuel(n)` limit"
                .to_owned(),
        );
        env.push_diag(doc);
    }
    mismatch
}

pub(super) fn emit_verdict_diagnostics(
    env: &mut TypeEnv,
    interner: &Interner,
    member: &SccMemberData<'_>,
    ending: &EndingVerdict,
    memory: &MemoryVerdict,
    fuel_scc_mismatch: bool,
) {
    let fn_name = interner.resolve(member.sig.name).unwrap_or("?");
    if member.annots.is_total
        && !fuel_scc_mismatch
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
            "supply a verified `@measure(expr)`, bound recursion with `@fuel(n)`, or rewrite recursion \
                into the 6-entry termination catalog"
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
                    "`@preallocated` function `{fn_name}` does not have a static constant memory bound \
                        ({memory:?})"
                ),
            )
            .with_note(
                "rewrite non-tail recursion into tail recursion and avoid heap allocations inside \
                    `@preallocated` functions",
            ),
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
