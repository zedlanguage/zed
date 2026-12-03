//! Closed-form call/step complexity bounds ([`CallBound`]) and memory verdicts
//! ([`MemoryVerdict`]) derived deterministically from termination proofs
//! (`design/05-02 §4.4`, `R4-02a/descent-table`).

use zed_intern::SymId;

use crate::descent::facts::FnBodyAnalysis;
use crate::descent::{
    DescentOrigin, EndingVerdict, SizeChangeGraph, SizeRel, TerminationProofKind,
};
use crate::env::FnSig;

/// Static stack-frame word size in bytes (matches `zed-rt::Word` 16-byte ABI).
const WORD_BYTES: u64 = 16;

/// Closed-form recurrence / step complexity bound (`design/05-02 §4.4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CallBound {
    /// `O(1)` constant call/step count (acyclic, fuel-bounded, or constant-height `fix`).
    Constant,
    /// `O(log n)` logarithmic call/step count (single-branch constant-factor division `n div c`).
    Log,
    /// `O(n)` linear call/step count (linear decrement `n - c`, structural descent, single loop/combinator).
    Linear,
    /// `O(n log n)` divide-and-conquer bound (2+-branch halving `n div c`).
    LinearLog,
    /// `O(n^k)` polynomial step bound (e.g. nested bounded loops of depth `k >= 2`).
    Poly(u32),
    /// Multi-parameter lexicographic / Ackermann-class terminating bound.
    LexBound,
    /// No closed-form bound (unproved termination).
    Unbounded,
}

/// Static memory usage verdict per definition (`design/05-02 §4.4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MemoryVerdict {
    /// Constant static stack frame of `b` bytes with zero heap allocation
    /// (satisfies `@preallocated`).
    StaticBytes(u64),
    /// Stack or heap usage grows linearly in the named parameter (`SymId`).
    LinearIn(SymId),
    /// Statically bounded non-constant memory (e.g. logarithmic stack or fuel-capped).
    Bounded,
    /// Unbounded or unproved memory consumption.
    Unbounded,
}

/// Synthesizes `(CallBound, MemoryVerdict)` from a definition's verified
/// [`EndingVerdict`], body analysis, intra-SCC [`SizeChangeGraph`]s, and
/// transitive callee static stack bound (`None` if any callee allocates or uses
/// unbounded stack).
pub(crate) fn synthesize_call_and_memory_bounds(
    ending: &EndingVerdict,
    sig: &FnSig,
    analysis: &FnBodyAnalysis,
    scc_graphs: &[SizeChangeGraph],
    has_log_loop: bool,
    callee_static_bytes: Option<u64>,
) -> (CallBound, MemoryVerdict) {
    let call_bound = synthesize_call_bound(ending, analysis, scc_graphs, has_log_loop);
    let memory = synthesize_memory_verdict(
        ending,
        call_bound,
        sig,
        analysis,
        scc_graphs,
        callee_static_bytes,
    );
    (call_bound, memory)
}

fn synthesize_call_bound(
    ending: &EndingVerdict,
    analysis: &FnBodyAnalysis,
    scc_graphs: &[SizeChangeGraph],
    has_log_loop: bool,
) -> CallBound {
    match ending {
        EndingVerdict::Unproved(_) => CallBound::Unbounded,
        EndingVerdict::FuelBounded { .. } => CallBound::Constant,
        EndingVerdict::AlwaysEnds(kind) => match kind {
            TerminationProofKind::Acyclic => CallBound::Constant,
            TerminationProofKind::FiniteCombinator { .. } => CallBound::Linear,
            TerminationProofKind::BoundedLoop {
                loop_count,
                fix_count,
            } => {
                if analysis.max_loop_depth >= 2 {
                    CallBound::Poly(analysis.max_loop_depth)
                } else if *fix_count == *loop_count && *fix_count > 0 {
                    CallBound::Constant
                } else if has_log_loop {
                    CallBound::Log
                } else {
                    CallBound::Linear
                }
            }
            TerminationProofKind::StructuralDescent { .. } => CallBound::Linear,
            TerminationProofKind::NumericDescent { param_index, .. } => {
                numeric_recurrence_bound(scc_graphs, *param_index, analysis.max_branch_rec_calls)
            }
            TerminationProofKind::Lexicographic { levels } => {
                lex_recurrence_bound(levels, scc_graphs, analysis.max_branch_rec_calls)
            }
            TerminationProofKind::ExplicitMeasure { .. } => {
                let all_div = !analysis.measure_origins.is_empty()
                    && analysis
                        .measure_origins
                        .iter()
                        .all(|o| matches!(o, DescentOrigin::NumericDiv(_)));
                if all_div {
                    if analysis.max_branch_rec_calls >= 2 {
                        CallBound::LinearLog
                    } else {
                        CallBound::Log
                    }
                } else if analysis.max_branch_rec_calls >= 2 {
                    CallBound::LexBound
                } else {
                    CallBound::Linear
                }
            }
        },
    }
}

fn numeric_recurrence_bound(
    scc_graphs: &[SizeChangeGraph],
    param_idx: usize,
    branch_fanout: usize,
) -> CallBound {
    let mut saw_strict = false;
    let mut all_div = true;
    for g in scc_graphs {
        for e in &g.edges {
            if e.src_param == param_idx && e.dst_param == param_idx && e.rel == SizeRel::Strict {
                saw_strict = true;
                if !matches!(e.origin, DescentOrigin::NumericDiv(_)) {
                    all_div = false;
                }
            }
        }
    }
    if saw_strict && all_div {
        if branch_fanout >= 2 {
            CallBound::LinearLog
        } else {
            CallBound::Log
        }
    } else if branch_fanout >= 2 {
        CallBound::LexBound
    } else {
        CallBound::Linear
    }
}

fn lex_recurrence_bound(
    levels: &[crate::descent::LexRankLevel],
    scc_graphs: &[SizeChangeGraph],
    branch_fanout: usize,
) -> CallBound {
    // Single-level mutual recursion (e.g. `even(n)` / `odd(n)`) with fanout <= 1
    // scales linearly (or logarithmically when every strict step divides by >= 2).
    if levels.len() == 1 && branch_fanout <= 1 {
        let mut saw_strict = false;
        let mut all_div = true;
        for g in scc_graphs {
            for e in &g.edges {
                if e.rel == SizeRel::Strict {
                    saw_strict = true;
                    if !matches!(e.origin, DescentOrigin::NumericDiv(_)) {
                        all_div = false;
                    }
                }
            }
        }
        if saw_strict && all_div {
            return CallBound::Log;
        }
        return CallBound::Linear;
    }
    // Multi-level lexicographic recursion (Ackermann `ack(m, n)`, dual-list merge, etc.).
    CallBound::LexBound
}

/// Computes the static stack-frame byte footprint for one callable.
pub(crate) fn static_frame_bytes(sig: &FnSig, analysis: &FnBodyAnalysis) -> u64 {
    let frame_words = (sig.params.len() + analysis.local_binding_count + 1) as u64;
    frame_words.saturating_mul(WORD_BYTES)
}

fn synthesize_memory_verdict(
    ending: &EndingVerdict,
    call_bound: CallBound,
    sig: &FnSig,
    analysis: &FnBodyAnalysis,
    scc_graphs: &[SizeChangeGraph],
    callee_static_bytes: Option<u64>,
) -> MemoryVerdict {
    if matches!(ending, EndingVerdict::Unproved(_)) {
        return MemoryVerdict::Unbounded;
    }

    let static_frame_bytes = static_frame_bytes(sig, analysis);

    let all_tail = scc_graphs.iter().all(|g| g.is_tail_call);
    let is_rec = !scc_graphs.is_empty();

    // Non-allocating acyclic or strictly tail-recursive functions whose callees
    // are also static-bytes run in O(1) static bytes (satisfies `@preallocated`).
    if !analysis.has_heap_alloc
        && (!is_rec || all_tail)
        && let Some(callee_b) = callee_static_bytes
        && !matches!(
            ending,
            EndingVerdict::AlwaysEnds(TerminationProofKind::FiniteCombinator { .. })
        )
    {
        return MemoryVerdict::StaticBytes(static_frame_bytes.saturating_add(callee_b));
    }

    if let EndingVerdict::FuelBounded { .. } = ending {
        return MemoryVerdict::Bounded;
    }

    match ending {
        EndingVerdict::AlwaysEnds(
            TerminationProofKind::StructuralDescent { param_name, .. }
            | TerminationProofKind::NumericDescent { param_name, .. },
        ) if matches!(call_bound, CallBound::Linear) => MemoryVerdict::LinearIn(*param_name),
        EndingVerdict::AlwaysEnds(TerminationProofKind::FiniteCombinator { .. }) => {
            if let Some(first_param) = sig.params.first() {
                MemoryVerdict::LinearIn(first_param.name)
            } else {
                MemoryVerdict::Bounded
            }
        }
        EndingVerdict::AlwaysEnds(TerminationProofKind::Acyclic) => {
            // Acyclic function with a fixed literal allocation uses bounded memory.
            MemoryVerdict::Bounded
        }
        _ => match call_bound {
            CallBound::Constant | CallBound::Log | CallBound::LinearLog | CallBound::Poly(_) => {
                MemoryVerdict::Bounded
            }
            CallBound::Linear => sig
                .params
                .first()
                .map_or(MemoryVerdict::Bounded, |p| MemoryVerdict::LinearIn(p.name)),
            CallBound::LexBound => MemoryVerdict::Bounded,
            CallBound::Unbounded => MemoryVerdict::Unbounded,
        },
    }
}
