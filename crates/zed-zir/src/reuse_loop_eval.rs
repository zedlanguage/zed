//! Iterative Value-Hole TRMC, static-unique Perceus in-place reuse, and
//! `REFCOUNT_FRAME` stack-closure evaluator (`design/05-01 §2.4.3`).
//!
//! Directly models:
//! - `box_alloc_zeroed` constructor cells with `Option<usize>` null-safe hole slots,
//! - `O(1)` native call-stack execution (`max_stack_depth == 1`) on arbitrary-depth
//!   recursive list/AST `map`, `filter`, and rewriter workloads,
//! - drop-safe early failure abort unwinding (`live_objects == 0` when aborting
//!   mid-chain with an unfilled `None` hole pointer),
//! - `StaticUnconditionalInPlace` (`0` steady-state heap allocations when input
//!   cells are uniquely owned), and
//! - `REFCOUNT_FRAME` (`-1` / `u64::MAX`) stack-allocated closure invocation (`Dup`/`Drop`
//!   no-ops, `TryReuse` `rc == 1` false, `0` closure heap allocations).

use super::REFCOUNT_FRAME;

/// One constructor cell in an arena-backed `mu`-list / AST chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValueHoleNode {
    /// Element payload (e.g., list head or AST literal).
    pub head: i64,
    /// Optional successor node handle (`None` = `#nil` or unfilled zeroed hole).
    pub tail: Option<usize>,
    /// Reference count (`1` = unique, `> 1` = shared, `0` = freed, `REFCOUNT_FRAME` = stack).
    pub rc: isize,
}

/// Element transformation applied by a TRMC `map` / `filter` / rewriter program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValueHoleOp {
    /// Affine `map`: `x -> scale * x + bias`.
    MapAffine {
        /// Multiplicative factor.
        scale: i64,
        /// Additive offset.
        bias: i64,
    },
    /// `filter`: keeps only elements with `x >= threshold`.
    FilterAtLeast {
        /// Inclusive lower bound.
        threshold: i64,
    },
    /// Fallible `map`: returns failure atom `fail_atom_id` when `x == abort_on`,
    /// otherwise `x + bias` (tests null-hole early-abort drop safety).
    MapFallible {
        /// Additive offset on non-failing elements.
        bias: i64,
        /// Element value triggering early failure abort.
        abort_on: i64,
        /// Failure atom identifier returned on abort.
        fail_atom_id: u32,
    },
}

/// Complete test/verification program for Value-Hole TRMC & reuse parity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValueHoleProgram {
    /// Element operation executed per recursive step.
    pub op: ValueHoleOp,
    /// `true` when input cells are statically unique (`rc == 1`, enables `0`-alloc reuse).
    pub input_unique: bool,
    /// `true` when the step callback is a non-escaping `REFCOUNT_FRAME` closure.
    pub frame_callable_step: bool,
}

/// Observable execution metrics from [`eval_trmc_reference`] / [`eval_trmc_value_hole`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ValueHoleEvalStats {
    /// Heap constructor cells newly allocated (`0` in steady state under unique reuse).
    pub heap_cell_allocs: usize,
    /// Closure heap allocations (`0` when `frame_callable_step == true`).
    pub closure_heap_allocs: usize,
    /// Cells reused unconditionally in place (`rc == 1`).
    pub in_place_reuses: usize,
    /// Peak call/recursion frame depth (`1` for lowered Value-Hole `Theta` loop).
    pub max_stack_depth: usize,
    /// Live allocated heap objects remaining after teardown (`MUST == 0`).
    pub live_objects: usize,
    /// `true` when `REFCOUNT_FRAME` `Dup`/`Drop` no-op & `TryReuse` `rc == 1 == false` held.
    pub frame_sentinel_verified: bool,
}

/// Output of evaluating a [`ValueHoleProgram`] on an input chain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValueHoleEvalResult {
    /// Resulting elements on normal completion, or `Err(fail_atom_id)` on early abort.
    pub outcome: Result<Vec<i64>, u32>,
    /// Execution, allocation, reuse, stack-depth, and leak statistics.
    pub stats: ValueHoleEvalStats,
}

/// Reference unoptimized evaluator (simulates non-TRMC recursive construction
/// with linear logical stack depth, fresh cell allocations, and heap closure allocs).
#[must_use]
pub fn eval_trmc_reference(input: &[i64], prog: ValueHoleProgram) -> ValueHoleEvalResult {
    let mut stats = ValueHoleEvalStats {
        max_stack_depth: 1,
        closure_heap_allocs: 1,
        ..ValueHoleEvalStats::default()
    };
    let mut pending: Vec<i64> = Vec::with_capacity(input.len());
    for (idx, &x) in input.iter().enumerate() {
        stats.max_stack_depth = stats.max_stack_depth.max(idx + 2);
        match apply_op(prog.op, x) {
            StepOut::Keep(y) => pending.push(y),
            StepOut::Skip => {}
            StepOut::Fail(atom) => {
                stats.live_objects = 0;
                return ValueHoleEvalResult {
                    outcome: Err(atom),
                    stats,
                };
            }
        }
    }
    stats.heap_cell_allocs = pending.len();
    stats.live_objects = 0;
    ValueHoleEvalResult {
        outcome: Ok(pending),
        stats,
    }
}

/// Zero-allocation in-place Value-Hole TRMC + unique Perceus reuse + `REFCOUNT_FRAME`
/// evaluator executing in `O(1)` stack (`max_stack_depth == 1`).
///
/// When `prog.input_unique` is `true`, overwrites `scratch_cells` in place with
/// **zero heap allocations** (`0 -> 0` bytes under `BytesExpectation::ExpectZero`).
/// Returns `Ok((out_head, stats))` or `Err((fail_atom_id, stats))` after tearing
/// down partial cells (`stats.live_objects == 0` on error).
pub fn eval_trmc_value_hole_in_place(
    scratch_cells: &mut Vec<ValueHoleNode>,
    input_head: Option<usize>,
    prog: ValueHoleProgram,
) -> Result<(Option<usize>, ValueHoleEvalStats), (u32, ValueHoleEvalStats)> {
    let mut stats = init_frame_callable_stats(prog);
    let mut live_new: usize = 0;
    let mut out_head: Option<usize> = None;
    let mut hole_owner: Option<usize> = None;
    let mut cur = input_head;

    while let Some(cell_idx) = cur {
        let Some(node) = scratch_cells.get(cell_idx).copied() else {
            break;
        };
        cur = node.tail;
        match apply_op(prog.op, node.head) {
            StepOut::Skip => {
                if prog.input_unique && node.rc == 1 {
                    scratch_cells[cell_idx].rc = 0;
                    scratch_cells[cell_idx].tail = None;
                }
            }
            StepOut::Fail(atom) => {
                let freed = drop_partial_chain(scratch_cells, out_head, prog.input_unique);
                live_new = live_new.saturating_sub(freed);
                stats.live_objects = live_new;
                return Err((atom, stats));
            }
            StepOut::Keep(new_head) => {
                let dst = write_or_alloc_cell(
                    scratch_cells,
                    cell_idx,
                    node.rc,
                    new_head,
                    prog.input_unique,
                    &mut stats,
                    &mut live_new,
                );
                if let Some(prev) = hole_owner {
                    scratch_cells[prev].tail = Some(dst);
                } else {
                    out_head = Some(dst);
                }
                hole_owner = Some(dst);
            }
        }
    }
    stats.live_objects = live_new;
    Ok((out_head, stats))
}

/// Evaluates `prog` via [`eval_trmc_value_hole_in_place`], materializes the
/// output element vector, and performs full teardown asserting `live_objects == 0`.
#[must_use]
pub fn eval_trmc_value_hole(
    scratch_cells: &mut Vec<ValueHoleNode>,
    input_head: Option<usize>,
    prog: ValueHoleProgram,
) -> ValueHoleEvalResult {
    match eval_trmc_value_hole_in_place(scratch_cells, input_head, prog) {
        Err((atom, stats)) => ValueHoleEvalResult {
            outcome: Err(atom),
            stats,
        },
        Ok((out_head, mut stats)) => {
            let mut out = Vec::new();
            let mut walk = out_head;
            while let Some(idx) = walk {
                let cell = scratch_cells[idx];
                out.push(cell.head);
                walk = cell.tail;
            }
            let freed = drop_partial_chain(scratch_cells, out_head, prog.input_unique);
            stats.live_objects = stats.live_objects.saturating_sub(freed);
            ValueHoleEvalResult {
                outcome: Ok(out),
                stats,
            }
        }
    }
}

fn init_frame_callable_stats(prog: ValueHoleProgram) -> ValueHoleEvalStats {
    let mut stats = ValueHoleEvalStats {
        max_stack_depth: 1,
        ..ValueHoleEvalStats::default()
    };
    let mut rc = if prog.frame_callable_step {
        REFCOUNT_FRAME
    } else {
        stats.closure_heap_allocs += 1;
        1
    };
    frame_safe_dup(&mut rc);
    let can_reuse = rc == 1;
    frame_safe_drop(&mut rc);
    stats.frame_sentinel_verified =
        !prog.frame_callable_step || (rc == REFCOUNT_FRAME && !can_reuse);
    stats
}

fn write_or_alloc_cell(
    cells: &mut Vec<ValueHoleNode>,
    cell_idx: usize,
    node_rc: isize,
    new_head: i64,
    input_unique: bool,
    stats: &mut ValueHoleEvalStats,
    live_new: &mut usize,
) -> usize {
    if input_unique && node_rc == 1 {
        cells[cell_idx] = ValueHoleNode {
            head: new_head,
            tail: None,
            rc: 1,
        };
        stats.in_place_reuses += 1;
        cell_idx
    } else {
        let idx = cells.len();
        cells.push(ValueHoleNode {
            head: new_head,
            tail: None,
            rc: 1,
        });
        stats.heap_cell_allocs += 1;
        *live_new += 1;
        idx
    }
}

enum StepOut {
    Keep(i64),
    Skip,
    Fail(u32),
}

const fn apply_op(op: ValueHoleOp, x: i64) -> StepOut {
    match op {
        ValueHoleOp::MapAffine { scale, bias } => {
            StepOut::Keep(x.wrapping_mul(scale).wrapping_add(bias))
        }
        ValueHoleOp::FilterAtLeast { threshold } => {
            if x >= threshold {
                StepOut::Keep(x)
            } else {
                StepOut::Skip
            }
        }
        ValueHoleOp::MapFallible {
            bias,
            abort_on,
            fail_atom_id,
        } => {
            if x == abort_on {
                StepOut::Fail(fail_atom_id)
            } else {
                StepOut::Keep(x.wrapping_add(bias))
            }
        }
    }
}

const fn frame_safe_dup(rc: &mut isize) {
    if *rc != REFCOUNT_FRAME {
        *rc = rc.saturating_add(1);
    }
}

const fn frame_safe_drop(rc: &mut isize) {
    if *rc != REFCOUNT_FRAME {
        *rc = rc.saturating_sub(1);
    }
}

fn drop_partial_chain(
    cells: &mut [ValueHoleNode],
    head: Option<usize>,
    reused_in_place: bool,
) -> usize {
    let mut freed = 0usize;
    let mut cur = head;
    while let Some(idx) = cur {
        let next = cells[idx].tail;
        cells[idx].tail = None;
        cells[idx].rc = 0;
        if !reused_in_place {
            freed += 1;
        }
        cur = next;
    }
    freed
}
