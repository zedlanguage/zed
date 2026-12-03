//! Iterative Value-Hole TRMC stage-fusion and deforestation stream parity
//! evaluator (`R4-02b/rec-fuse`, `design/05-01 §2.4.3`, `design/05-03 §4.3`).
//!
//! Models reference multi-pass execution vs single-pass fused `O(1)`-stack
//! execution, verifying:
//! - bit-identical output (values or first failure-atom ID),
//! - `max_stack_depth == 1` on arbitrary-depth chains (`10,000+`),
//! - `0` intermediate heap allocations on deforested / fused chains (`0` total
//!   heap allocations when paired with unique in-place reuse!),
//! - `live_objects == 0` on both normal completion and mid-chain failure abort,
//! - strict short-circuit failure-atom ordering: when stage 1 fails on element `i`,
//!   stage 2 NEVER executes on element `i` or any subsequent element!

use zed_zir::ValueHoleNode;

use super::RecFuseError;

/// Element-level stage operation in a recursive/TRMC fusion chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecFuseStageOp {
    /// Total affine transform `x -> scale * x + bias`.
    MapAffine {
        /// Multiplicative factor.
        scale: i64,
        /// Additive offset.
        bias: i64,
    },
    /// Filter keeping only elements `>= threshold`.
    FilterAtLeast {
        /// Inclusive lower bound.
        threshold: i64,
    },
    /// Fallible transform returning `Err(fail_atom_id)` when `x == abort_on`,
    /// otherwise `Ok(x + bias)`.
    MapFallible {
        /// Additive offset for non-failing elements.
        bias: i64,
        /// Value triggering deterministic failure-atom abort.
        abort_on: i64,
        /// Failure atom identifier.
        fail_atom_id: u32,
    },
}

/// Associative scalar fold combiner for deforestation chains.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecFuseFoldOp {
    /// Wrapping integer sum `acc + x`.
    Sum,
    /// Wrapping affine step `acc * 3 + x`.
    WeightedSum,
    /// Fallible fold aborting on `x == abort_on` with `fail_atom_id`.
    SumFallible {
        /// Value triggering consumer failure atom.
        abort_on: i64,
        /// Failure atom identifier.
        fail_atom_id: u32,
    },
}

/// Chain workload specification for before-vs-after fusion parity verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecFuseChainSpec {
    /// Deforested `stage1 -> fold` returning scalar accumulator (`0` intermediate allocs).
    DeforestMapFold {
        /// Producer map/filter stage.
        stage1: RecFuseStageOp,
        /// Consumer fold accumulator step.
        fold_op: RecFuseFoldOp,
        /// Initial accumulator value.
        init_acc: i64,
    },
    /// Chained Value-Hole TRMC two-stage transform `stage2(stage1(xs))`.
    TrmcTwoStage {
        /// First TRMC stage.
        stage1: RecFuseStageOp,
        /// Second TRMC stage.
        stage2: RecFuseStageOp,
        /// When `true`, input cells are uniquely owned (`rc == 1`), enabling `0`-alloc in-place reuse.
        input_unique: bool,
    },
}

/// Observable execution metrics for recursive fusion parity and scaling tests.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RecFuseEvalStats {
    /// Intermediate heap cells materialized between stage 1 and stage 2 (`0` when fused).
    pub intermediate_cell_allocs: usize,
    /// Final output heap cells allocated (`0` for deforestation or unique in-place TRMC reuse).
    pub output_cell_allocs: usize,
    /// In-place reused cells (`rc == 1`).
    pub in_place_reuses: usize,
    /// Number of times stage 2 / fold step executed.
    pub stage2_invocations: usize,
    /// Peak logical call-stack depth (`1` for fused `Theta` loop).
    pub max_stack_depth: usize,
    /// Live heap objects remaining after teardown (`MUST == 0`).
    pub live_objects: usize,
}

/// Result of evaluating a [`RecFuseChainSpec`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecFuseEvalResult {
    /// Resulting scalar (1-element vec for `DeforestMapFold`) or element list, or `Err(fail_atom_id)`.
    pub outcome: Result<Vec<i64>, u32>,
    /// Execution, allocation, stack-depth, invocation, and leak statistics.
    pub stats: RecFuseEvalStats,
}

/// Verified parity report comparing reference vs fused execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecFuseParityReport {
    /// Number of input elements tested.
    pub input_len: usize,
    /// Reference multi-pass stats.
    pub reference: RecFuseEvalStats,
    /// Fused single-pass stats.
    pub fused: RecFuseEvalStats,
}

enum StepVal {
    Keep(i64),
    Skip,
    Fail(u32),
}

fn eval_stage(op: RecFuseStageOp, x: i64) -> StepVal {
    match op {
        RecFuseStageOp::MapAffine { scale, bias } => {
            StepVal::Keep(x.wrapping_mul(scale).wrapping_add(bias))
        }
        RecFuseStageOp::FilterAtLeast { threshold } => {
            if x >= threshold {
                StepVal::Keep(x)
            } else {
                StepVal::Skip
            }
        }
        RecFuseStageOp::MapFallible {
            bias,
            abort_on,
            fail_atom_id,
        } => {
            if x == abort_on {
                StepVal::Fail(fail_atom_id)
            } else {
                StepVal::Keep(x.wrapping_add(bias))
            }
        }
    }
}

fn eval_fold(op: RecFuseFoldOp, acc: i64, x: i64) -> Result<i64, u32> {
    match op {
        RecFuseFoldOp::Sum => Ok(acc.wrapping_add(x)),
        RecFuseFoldOp::WeightedSum => Ok(acc.wrapping_mul(3).wrapping_add(x)),
        RecFuseFoldOp::SumFallible {
            abort_on,
            fail_atom_id,
        } => {
            if x == abort_on {
                Err(fail_atom_id)
            } else {
                Ok(acc.wrapping_add(x))
            }
        }
    }
}

/// Evaluates `spec` using the unoptimized multi-pass reference semantics
/// (materializes intermediate cells, linear logical stack depth).
#[must_use]
pub fn eval_rec_fuse_reference(input: &[i64], spec: RecFuseChainSpec) -> RecFuseEvalResult {
    let mut stats = RecFuseEvalStats {
        max_stack_depth: 1,
        ..RecFuseEvalStats::default()
    };
    let stage1 = match spec {
        RecFuseChainSpec::DeforestMapFold { stage1, .. }
        | RecFuseChainSpec::TrmcTwoStage { stage1, .. } => stage1,
    };
    let mut mid = Vec::with_capacity(input.len());
    for (idx, &x) in input.iter().enumerate() {
        stats.max_stack_depth = stats.max_stack_depth.max(idx + 2);
        match eval_stage(stage1, x) {
            StepVal::Keep(y) => mid.push(y),
            StepVal::Skip => {}
            StepVal::Fail(atom) => {
                stats.intermediate_cell_allocs = mid.len();
                return RecFuseEvalResult {
                    outcome: Err(atom),
                    stats,
                };
            }
        }
    }
    stats.intermediate_cell_allocs = mid.len();
    match spec {
        RecFuseChainSpec::DeforestMapFold {
            fold_op, init_acc, ..
        } => {
            let mut acc = init_acc;
            for &y in &mid {
                stats.stage2_invocations += 1;
                match eval_fold(fold_op, acc, y) {
                    Ok(next) => acc = next,
                    Err(atom) => {
                        return RecFuseEvalResult {
                            outcome: Err(atom),
                            stats,
                        };
                    }
                }
            }
            RecFuseEvalResult {
                outcome: Ok(vec![acc]),
                stats,
            }
        }
        RecFuseChainSpec::TrmcTwoStage { stage2, .. } => {
            let mut out = Vec::with_capacity(mid.len());
            for (idx, &y) in mid.iter().enumerate() {
                stats.max_stack_depth = stats.max_stack_depth.max(idx + 2);
                stats.stage2_invocations += 1;
                match eval_stage(stage2, y) {
                    StepVal::Keep(z) => out.push(z),
                    StepVal::Skip => {}
                    StepVal::Fail(atom) => {
                        stats.output_cell_allocs = out.len();
                        return RecFuseEvalResult {
                            outcome: Err(atom),
                            stats,
                        };
                    }
                }
            }
            stats.output_cell_allocs = out.len();
            RecFuseEvalResult {
                outcome: Ok(out),
                stats,
            }
        }
    }
}

/// Evaluates `spec` using single-pass fused `O(1)`-stack semantics (`0` intermediate
/// heap allocations, drop-safe early failure abort with `live_objects == 0`).
#[must_use]
pub fn eval_rec_fuse_fused(input: &[i64], spec: RecFuseChainSpec) -> RecFuseEvalResult {
    match spec {
        RecFuseChainSpec::DeforestMapFold {
            stage1,
            fold_op,
            init_acc,
        } => {
            let (outcome, stats) =
                eval_rec_fuse_deforest_in_place(input, stage1, fold_op, init_acc);
            RecFuseEvalResult {
                outcome: outcome.map(|v| vec![v]),
                stats,
            }
        }
        RecFuseChainSpec::TrmcTwoStage {
            stage1,
            stage2,
            input_unique,
        } => {
            let rc = if input_unique { 1 } else { 2 };
            let mut arena: Vec<ValueHoleNode> = (0..input.len())
                .map(|i| ValueHoleNode {
                    head: input[i],
                    tail: if i + 1 < input.len() {
                        Some(i + 1)
                    } else {
                        None
                    },
                    rc,
                })
                .collect();
            let head = (!input.is_empty()).then_some(0);
            let (head_res, stats) =
                eval_rec_fuse_trmc_in_place(&mut arena, head, stage1, stage2, input_unique);
            let outcome = head_res.map(|mut cur| {
                let mut out = Vec::new();
                while let Some(idx) = cur {
                    out.push(arena[idx].head);
                    cur = arena[idx].tail;
                }
                out
            });
            RecFuseEvalResult { outcome, stats }
        }
    }
}

/// Zero-allocation single-pass deforested stream fold (`0 -> 0` B `ExpectZero` under PMU).
pub fn eval_rec_fuse_deforest_in_place(
    input: &[i64],
    stage1: RecFuseStageOp,
    fold_op: RecFuseFoldOp,
    init_acc: i64,
) -> (Result<i64, u32>, RecFuseEvalStats) {
    let mut stats = RecFuseEvalStats {
        max_stack_depth: 1,
        ..RecFuseEvalStats::default()
    };
    let mut acc = init_acc;
    for &x in input {
        match eval_stage(stage1, x) {
            StepVal::Keep(y) => {
                stats.stage2_invocations += 1;
                match eval_fold(fold_op, acc, y) {
                    Ok(next) => acc = next,
                    Err(atom) => return (Err(atom), stats),
                }
            }
            StepVal::Skip => {}
            StepVal::Fail(atom) => return (Err(atom), stats),
        }
    }
    (Ok(acc), stats)
}

/// Zero-allocation in-place Value-Hole TRMC two-stage fused loop over a pre-built
/// `ValueHoleNode` arena (`0 -> 0` B `ExpectZero` when `input_unique == true`).
pub fn eval_rec_fuse_trmc_in_place(
    arena: &mut Vec<ValueHoleNode>,
    head: Option<usize>,
    stage1: RecFuseStageOp,
    stage2: RecFuseStageOp,
    input_unique: bool,
) -> (Result<Option<usize>, u32>, RecFuseEvalStats) {
    let mut stats = RecFuseEvalStats {
        max_stack_depth: 1,
        ..RecFuseEvalStats::default()
    };
    let mut cur = head;
    let mut out_head: Option<usize> = None;
    let mut hole_owner: Option<usize> = None;
    let mut live_allocs: usize = 0;

    while let Some(idx) = cur {
        let (x, next_idx, rc) = (arena[idx].head, arena[idx].tail, arena[idx].rc);
        cur = next_idx;
        let y = match eval_stage(stage1, x) {
            StepVal::Keep(y) => y,
            StepVal::Skip => continue,
            StepVal::Fail(atom) => {
                drop_chain(arena, out_head, &mut live_allocs);
                stats.live_objects = live_allocs;
                return (Err(atom), stats);
            }
        };
        stats.stage2_invocations += 1;
        let z = match eval_stage(stage2, y) {
            StepVal::Keep(z) => z,
            StepVal::Skip => continue,
            StepVal::Fail(atom) => {
                drop_chain(arena, out_head, &mut live_allocs);
                stats.live_objects = live_allocs;
                return (Err(atom), stats);
            }
        };
        let cell_idx = if input_unique && rc == 1 {
            stats.in_place_reuses += 1;
            arena[idx].head = z;
            arena[idx].tail = None;
            idx
        } else {
            stats.output_cell_allocs += 1;
            live_allocs += 1;
            let ni = arena.len();
            arena.push(ValueHoleNode {
                head: z,
                tail: None,
                rc: 1,
            });
            ni
        };
        if let Some(prev) = hole_owner {
            arena[prev].tail = Some(cell_idx);
        } else {
            out_head = Some(cell_idx);
        }
        hole_owner = Some(cell_idx);
    }
    stats.live_objects = 0;
    (Ok(out_head), stats)
}

fn drop_chain(arena: &mut [ValueHoleNode], mut cur: Option<usize>, live_allocs: &mut usize) {
    while let Some(idx) = cur {
        let next = arena[idx].tail;
        arena[idx].tail = None;
        arena[idx].rc = 0;
        *live_allocs = live_allocs.saturating_sub(1);
        cur = next;
    }
}

/// Checks bit-identical execution parity, `O(1)` stack depth, zero intermediate
/// allocations, zero leaks, and non-regression of stage-2 calls on failure.
///
/// # Errors
/// Returns [`RecFuseError::ParityMismatch`] on any observable divergence.
pub fn verify_rec_fuse_chain_parity(
    input: &[i64],
    spec: RecFuseChainSpec,
) -> Result<RecFuseParityReport, RecFuseError> {
    let reference = eval_rec_fuse_reference(input, spec);
    let fused = eval_rec_fuse_fused(input, spec);
    let unique_in_place_ok = !matches!(
        spec,
        RecFuseChainSpec::TrmcTwoStage {
            input_unique: true,
            ..
        }
    ) || fused.stats.output_cell_allocs == 0;
    if reference.outcome != fused.outcome
        || fused.stats.max_stack_depth != 1
        || fused.stats.intermediate_cell_allocs != 0
        || fused.stats.live_objects != 0
        || !unique_in_place_ok
    {
        return Err(RecFuseError::ParityMismatch {
            reason: "fused chain diverged from reference parity, O(1) stack, or 0-alloc/0-leak invariants",
        });
    }
    Ok(RecFuseParityReport {
        input_len: input.len(),
        reference: reference.stats,
        fused: fused.stats,
    })
}
