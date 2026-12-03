//! Verified reference-vs-optimized parity helpers for [`super::optimize_reuse`]
//! and Value-Hole TRMC + unique reuse + `REFCOUNT_FRAME` workloads.

use zed_intern::Interner;
use zed_zir::{
    ValueHoleEvalResult, ValueHoleEvalStats, ValueHoleNode, ValueHoleProgram, ZirModule,
    eval_trmc_reference, eval_trmc_value_hole,
};

use super::{ReuseOptConfig, ReuseOptError, ReuseOptResult, optimize_reuse, verify_reuse_opt_cert};

/// Structured before-vs-after execution and memory parity report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReuseParityReport {
    /// Reference (unoptimized recursive) execution metrics.
    pub ref_stats: ValueHoleEvalStats,
    /// Optimized (Value-Hole TRMC + unique reuse + `REFCOUNT_FRAME`) execution metrics.
    pub opt_stats: ValueHoleEvalStats,
    /// Number of input elements processed.
    pub input_len: usize,
    /// `true` when the program exited via early failure atom abort.
    pub aborted_with_atom: bool,
}

/// Runs reference unoptimized evaluation against optimized Value-Hole TRMC +
/// Perceus unique reuse + `REFCOUNT_FRAME` evaluation, proving:
/// 1. Bit-identical outputs (both normal completion and early failure atoms),
/// 2. `O(1)` stack depth (`opt.max_stack_depth == 1`) regardless of input depth,
/// 3. Zero leaks (`live_objects == 0`) including mid-chain early abort,
/// 4. Strictly non-increasing heap allocations (`0` steady-state allocations on
///    unique reuse loops, `0` closure heap allocs on `FrameCallable` callbacks),
/// 5. Exact `REFCOUNT_FRAME` sentinel semantics (`Dup`/`Drop` no-op, `TryReuse` false).
pub fn verify_value_hole_parity(
    input: &[i64],
    prog: ValueHoleProgram,
) -> Result<ReuseParityReport, ReuseOptError> {
    let ref_res = eval_trmc_reference(input, prog);
    let mut cells = build_input_chain(input, if prog.input_unique { 1 } else { 2 });
    let head = (!input.is_empty()).then_some(0usize);
    let opt_res = eval_trmc_value_hole(&mut cells, head, prog);
    check_value_hole_outcomes(input.len(), prog, &ref_res, &opt_res)
}

fn check_value_hole_outcomes(
    input_len: usize,
    prog: ValueHoleProgram,
    ref_res: &ValueHoleEvalResult,
    opt_res: &ValueHoleEvalResult,
) -> Result<ReuseParityReport, ReuseOptError> {
    if ref_res.outcome != opt_res.outcome {
        return Err(ReuseOptError::ParityMismatch {
            reason: "reference and Value-Hole TRMC outputs diverged",
        });
    }
    if opt_res.stats.max_stack_depth != 1 {
        return Err(ReuseOptError::ParityMismatch {
            reason: "Value-Hole TRMC did not execute in O(1) stack depth",
        });
    }
    if ref_res.stats.live_objects != 0 || opt_res.stats.live_objects != 0 {
        return Err(ReuseOptError::ParityMismatch {
            reason: "non-zero live_objects after teardown (memory leak)",
        });
    }
    if !opt_res.stats.frame_sentinel_verified {
        return Err(ReuseOptError::ParityMismatch {
            reason: "REFCOUNT_FRAME sentinel invariant check failed",
        });
    }
    if prog.input_unique && opt_res.stats.heap_cell_allocs != 0 {
        return Err(ReuseOptError::ParityMismatch {
            reason: "unique input reuse loop performed unexpected steady-state heap allocations",
        });
    }
    if prog.frame_callable_step && opt_res.stats.closure_heap_allocs != 0 {
        return Err(ReuseOptError::ParityMismatch {
            reason: "FrameCallable step closure performed unexpected heap allocation",
        });
    }
    if opt_res.stats.heap_cell_allocs > ref_res.stats.heap_cell_allocs && ref_res.outcome.is_ok() {
        return Err(ReuseOptError::ParityMismatch {
            reason: "optimized path allocated more heap cells than reference path",
        });
    }
    Ok(ReuseParityReport {
        ref_stats: ref_res.stats,
        opt_stats: opt_res.stats,
        input_len,
        aborted_with_atom: ref_res.outcome.is_err(),
    })
}

/// Runs [`optimize_reuse`] and independently verifies the emitted
/// [`super::ReuseOptCert`], returning the verified [`ReuseOptResult`].
pub fn verify_reuse_module_invariants(
    module: &ZirModule,
    interner: &Interner,
    config: &ReuseOptConfig,
) -> Result<ReuseOptResult, ReuseOptError> {
    let res = optimize_reuse(module, interner, config)?;
    verify_reuse_opt_cert(
        module,
        &res.module,
        &res.rc_plan,
        &res.plan,
        &res.cert,
        interner,
    )?;
    Ok(res)
}

fn build_input_chain(input: &[i64], rc: isize) -> Vec<ValueHoleNode> {
    let len = input.len();
    input
        .iter()
        .enumerate()
        .map(|(i, &head)| ValueHoleNode {
            head,
            tail: (i + 1 < len).then_some(i + 1),
            rc,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use zed_zir::{ValueHoleEvalResult, ValueHoleEvalStats, ValueHoleOp, ValueHoleProgram};

    use super::{ReuseOptError, check_value_hole_outcomes};

    fn sample_outcomes() -> (ValueHoleProgram, ValueHoleEvalResult, ValueHoleEvalResult) {
        let prog = ValueHoleProgram {
            op: ValueHoleOp::MapAffine { scale: 2, bias: 1 },
            input_unique: true,
            frame_callable_step: true,
        };
        let ok_ref = ValueHoleEvalResult {
            outcome: Ok(vec![3]),
            stats: ValueHoleEvalStats {
                heap_cell_allocs: 1,
                closure_heap_allocs: 1,
                in_place_reuses: 0,
                max_stack_depth: 2,
                live_objects: 0,
                frame_sentinel_verified: true,
            },
        };
        let ok_opt = ValueHoleEvalResult {
            outcome: Ok(vec![3]),
            stats: ValueHoleEvalStats {
                heap_cell_allocs: 0,
                closure_heap_allocs: 0,
                in_place_reuses: 1,
                max_stack_depth: 1,
                live_objects: 0,
                frame_sentinel_verified: true,
            },
        };
        (prog, ok_ref, ok_opt)
    }

    #[test]
    fn parity_outcome_guard_rejects_outcome_stack_leak_and_sentinel() {
        let (prog, ok_ref, ok_opt) = sample_outcomes();
        assert!(check_value_hole_outcomes(1, prog, &ok_ref, &ok_opt).is_ok());
        let mut bad = ok_opt.clone();
        bad.outcome = Ok(vec![9]);
        assert!(matches!(
            check_value_hole_outcomes(1, prog, &ok_ref, &bad),
            Err(ReuseOptError::ParityMismatch { .. })
        ));
        let mut bad_depth = ok_opt.clone();
        bad_depth.stats.max_stack_depth = 2;
        assert!(matches!(
            check_value_hole_outcomes(1, prog, &ok_ref, &bad_depth),
            Err(ReuseOptError::ParityMismatch { .. })
        ));
        let mut bad_leak = ok_opt.clone();
        bad_leak.stats.live_objects = 1;
        assert!(matches!(
            check_value_hole_outcomes(1, prog, &ok_ref, &bad_leak),
            Err(ReuseOptError::ParityMismatch { .. })
        ));
        let mut bad_sent = ok_opt;
        bad_sent.stats.frame_sentinel_verified = false;
        assert!(matches!(
            check_value_hole_outcomes(1, prog, &ok_ref, &bad_sent),
            Err(ReuseOptError::ParityMismatch { .. })
        ));
    }

    #[test]
    fn parity_outcome_guard_rejects_alloc_regressions() {
        let (prog, ok_ref, ok_opt) = sample_outcomes();
        let mut bad_uniq = ok_opt.clone();
        bad_uniq.stats.heap_cell_allocs = 1;
        assert!(matches!(
            check_value_hole_outcomes(1, prog, &ok_ref, &bad_uniq),
            Err(ReuseOptError::ParityMismatch { .. })
        ));
        let mut bad_cls = ok_opt.clone();
        bad_cls.stats.closure_heap_allocs = 1;
        assert!(matches!(
            check_value_hole_outcomes(1, prog, &ok_ref, &bad_cls),
            Err(ReuseOptError::ParityMismatch { .. })
        ));
        let shared_prog = ValueHoleProgram {
            input_unique: false,
            frame_callable_step: false,
            ..prog
        };
        let mut bad_more = ok_opt;
        bad_more.stats.heap_cell_allocs = 2;
        assert!(matches!(
            check_value_hole_outcomes(1, shared_prog, &ok_ref, &bad_more),
            Err(ReuseOptError::ParityMismatch { .. })
        ));
    }
}
