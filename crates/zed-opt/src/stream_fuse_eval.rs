//! Deterministic DBSP reference and fused evaluator for [`StreamPlan`]
//! (`R5-02a/stream-fuse`).
//!
//! Executes both unoptimized and fused plans over canonical signed-weight Z-set
//! wave batches (`i64` checked weights, zero-weight canonical normal form) to
//! verify bit-exact before-vs-after parity across normal values, signed
//! retractions, failure atoms, shared arrangements, one-sided joins, and static
//! `distinct` elision, while proving zero intermediate batch allocations on
//! fused `map -> where -> fold` pipelines (`eval_fused_push_pull_fold_zero_alloc`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};

use thiserror::Error;
use zed_zir::{
    FusedChainStep, FusedTerminalFold, STREAM_DEFAULT_OVERFLOW_ATOM, StreamEffect, StreamIrError,
    StreamPlan, StreamStageKind, validate_stream_plan,
};

use super::eval_ops::{
    FoldAcc, apply_map_row, eval_arrangement, eval_delay_ring, eval_differentiate,
    eval_distinct_trace, eval_flatmap_batch, eval_fold_batch, eval_fused_batch,
    eval_integrate_trace, eval_join_stage, eval_map_batch, eval_pred_row, eval_tumbling_window,
    eval_where_batch, expect_batch, failure_tag_of,
};

/// Default failure atom tag emitted on checked `i64` arithmetic overflow.
pub const DEFAULT_OVERFLOW_ATOM: u32 = STREAM_DEFAULT_OVERFLOW_ATOM;

/// One canonical signed-weight Z-set entry `(key, val, weight)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StreamRow {
    /// Entry key.
    pub key: i64,
    /// Entry value.
    pub val: i64,
    /// Non-zero signed 64-bit multiplicity (`i64`).
    pub weight: i64,
}

impl StreamRow {
    /// Constructs a [`StreamRow`].
    #[inline]
    #[must_use]
    pub const fn new(key: i64, val: i64, weight: i64) -> Self {
        Self { key, val, weight }
    }
}

/// Output value produced by one stream stage on a wave.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StreamValue {
    /// Canonical Z-set delta/snapshot batch sorted by `(key, val)` with non-zero weights.
    Batch(Vec<StreamRow>),
    /// Scalar result emitted by a `Fold` or fold-terminated `FusedPushPull` stage.
    Scalar(i64),
}

/// Deterministic wave evaluation outcome preserving exact first failure atoms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StreamEvalOutcome {
    /// Stage evaluated cleanly without surfacing a failure atom.
    Value(StreamValue),
    /// Stage short-circuited on the first deterministic failure atom tag.
    FailureAtom(u32),
}

/// Runtime instrumentation counters collected during [`StreamPlanExecutor::step_wave`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StreamEvalStats {
    /// Intermediate batch `Vec<StreamRow>` allocations performed by non-fused stages.
    pub intermediate_batches_allocated: usize,
    /// Indexed `Arrangement` stage evaluations executed.
    pub arrangements_built: usize,
    /// Explicit `Distinct` stage evaluations executed.
    pub distinct_ops_executed: usize,
    /// Zero-allocation fused `map`/`where`/`fold` executions performed.
    pub zero_alloc_fused_folds: usize,
}

/// Errors reported by [`StreamPlanExecutor`] and [`verify_stream_fuse_parity`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum StreamEvalError {
    /// Supplied [`StreamPlan`] failed structural validation.
    #[error("cannot evaluate invalid stream plan: {0}")]
    InvalidPlan(#[from] StreamIrError),
    /// Stage received a scalar where a Z-set batch was required.
    #[error("stage {stage} expected Z-set batch input but received scalar")]
    ExpectedBatchInput {
        /// Offending stage id.
        stage: u32,
    },
    /// Before and after plans diverged on wave `wave` at output slot `output_index`.
    #[error("stream parity mismatch at wave {wave}, output {output_index}")]
    ParityMismatch {
        /// Zero-based wave index.
        wave: usize,
        /// Zero-based output slot index.
        output_index: usize,
    },
}

/// Parity report returned by [`verify_stream_fuse_parity`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamParityReport {
    /// Number of waves checked with bit-exact parity.
    pub waves_verified: usize,
    /// Final wave output outcomes (identical between `before` and `after`).
    pub final_outputs: Vec<StreamEvalOutcome>,
    /// Execution counters on the unoptimized `before` plan.
    pub before_stats: StreamEvalStats,
    /// Execution counters on the optimized `after` plan.
    pub after_stats: StreamEvalStats,
}

pub(super) fn canonicalize_rows_in_place(
    out: &mut Vec<StreamRow>,
    overflow_atom: u32,
) -> Result<(), u32> {
    out.retain(|r| r.weight != 0);
    if out.len() <= 1 {
        return Ok(());
    }
    out.sort_unstable_by_key(|r| (r.key, r.val));
    let mut write = 0usize;
    let mut read = 0usize;
    while read < out.len() {
        let key = out[read].key;
        let val = out[read].val;
        let mut sum = i128::from(out[read].weight);
        read += 1;
        while read < out.len() && out[read].key == key && out[read].val == val {
            sum += i128::from(out[read].weight);
            read += 1;
        }
        let weight = i64::try_from(sum).map_err(|_| overflow_atom)?;
        if weight != 0 {
            out[write] = StreamRow::new(key, val, weight);
            write += 1;
        }
    }
    out.truncate(write);
    Ok(())
}

/// Consolidates arbitrary rows into canonical Z-set normal form sorted by `(key, val)`,
/// dropping zero-weight cancellations and reporting `overflow_atom` on `i64` overflow.
pub fn canonicalize_rows(rows: &[StreamRow], overflow_atom: u32) -> Result<Vec<StreamRow>, u32> {
    let mut out: Vec<StreamRow> = Vec::with_capacity(rows.len());
    for row in rows {
        if row.weight != 0 {
            out.push(*row);
        }
    }
    canonicalize_rows_in_place(&mut out, overflow_atom)?;
    Ok(out)
}

/// Executes a fused `FusedPushPull` chain with a terminal fold directly over
/// `input` with **zero heap allocations** (`0` intermediate batch bytes).
#[must_use]
pub fn eval_fused_push_pull_fold_zero_alloc(
    input: &[StreamRow],
    steps: &[FusedChainStep],
    fold: FusedTerminalFold,
) -> StreamEvalOutcome {
    let mut acc = FoldAcc::new(fold.op);
    'rows: for row in input {
        if row.weight == 0 {
            continue;
        }
        let mut cur = *row;
        for step in steps {
            match *step {
                FusedChainStep::Map { op, effect } => match apply_map_row(cur, op, effect) {
                    Ok(mapped) => cur = mapped,
                    Err(atom) => return StreamEvalOutcome::FailureAtom(atom),
                },
                FusedChainStep::Where { pred, effect } => match eval_pred_row(cur, pred, effect) {
                    Ok(true) => {}
                    Ok(false) => continue 'rows,
                    Err(atom) => return StreamEvalOutcome::FailureAtom(atom),
                },
            }
        }
        acc.push(cur);
    }
    match acc.finish(fold.effect) {
        Ok(val) => StreamEvalOutcome::Value(StreamValue::Scalar(val)),
        Err(atom) => StreamEvalOutcome::FailureAtom(atom),
    }
}

pub(super) fn empty_batch_outcome() -> StreamEvalOutcome {
    StreamEvalOutcome::Value(StreamValue::Batch(Vec::new()))
}

enum StageState {
    Stateless,
    Delay(VecDeque<StreamEvalOutcome>),
    Distinct(BTreeMap<(i64, i64), i64>),
    Integrate(BTreeMap<(i64, i64), i64>),
    Diff(Vec<StreamRow>),
    Window {
        max_time: Option<i64>,
        buckets: BTreeMap<i64, Vec<StreamRow>>,
    },
}

/// Stateful wave-by-wave DBSP executor for a validated [`StreamPlan`].
pub struct StreamPlanExecutor {
    plan: StreamPlan,
    states: Vec<StageState>,
    stats: StreamEvalStats,
}

impl StreamPlanExecutor {
    /// Validates `plan` and initializes bounded stateful operator traces.
    pub fn new(plan: StreamPlan) -> Result<Self, StreamEvalError> {
        validate_stream_plan(&plan)?;
        let states = plan
            .stages
            .iter()
            .map(|s| match s.kind {
                StreamStageKind::Delay { depth, .. } => {
                    let count = (depth as usize).max(1);
                    let mut ring = VecDeque::with_capacity(count);
                    for _ in 0..count {
                        ring.push_back(empty_batch_outcome());
                    }
                    StageState::Delay(ring)
                }
                StreamStageKind::NestedFixFeedback { step_inc, .. } => {
                    let count = (step_inc as usize).max(1);
                    let mut ring = VecDeque::with_capacity(count);
                    for _ in 0..count {
                        ring.push_back(empty_batch_outcome());
                    }
                    StageState::Delay(ring)
                }
                StreamStageKind::Distinct { .. } => StageState::Distinct(BTreeMap::new()),
                StreamStageKind::Integrate { .. } => StageState::Integrate(BTreeMap::new()),
                StreamStageKind::Differentiate { .. } => StageState::Diff(Vec::new()),
                StreamStageKind::TumblingWindow { .. } => StageState::Window {
                    max_time: None,
                    buckets: BTreeMap::new(),
                },
                _ => StageState::Stateless,
            })
            .collect();
        Ok(Self {
            plan,
            states,
            stats: StreamEvalStats::default(),
        })
    }

    /// Returns accumulated runtime evaluation statistics.
    #[inline]
    #[must_use]
    pub const fn stats(&self) -> StreamEvalStats {
        self.stats
    }

    /// Evaluates one wave of source batches, returning one [`StreamEvalOutcome`]
    /// per configured plan output in canonical order.
    pub fn step_wave(
        &mut self,
        sources: &BTreeMap<u32, Vec<StreamRow>>,
    ) -> Result<Vec<StreamEvalOutcome>, StreamEvalError> {
        let mut values: Vec<StreamEvalOutcome> = Vec::with_capacity(self.plan.stages.len());
        let mut deferred_feedback: Vec<(usize, usize, u32)> = Vec::new();
        for idx in 0..self.plan.stages.len() {
            let outcome = self.eval_stage(idx, sources, &values, &mut deferred_feedback)?;
            values.push(outcome);
        }
        for (stage_idx, inp_idx, sid) in deferred_feedback {
            let _ = expect_batch(&values, inp_idx, sid)?;
            if let StageState::Delay(ring) = &mut self.states[stage_idx] {
                ring.push_back(values[inp_idx].clone());
            }
        }
        Ok(self
            .plan
            .outputs
            .iter()
            .map(|o| values[o.index()].clone())
            .collect())
    }

    fn eval_stage(
        &mut self,
        idx: usize,
        sources: &BTreeMap<u32, Vec<StreamRow>>,
        values: &[StreamEvalOutcome],
        deferred_feedback: &mut Vec<(usize, usize, u32)>,
    ) -> Result<StreamEvalOutcome, StreamEvalError> {
        let stage = &self.plan.stages[idx];
        let effect = stage.effect;
        let sid = stage.id.0;
        match (&mut self.states[idx], &stage.kind) {
            (StageState::Distinct(trace), StreamStageKind::Distinct { input }) => {
                let Some(rows) = expect_batch(values, input.index(), sid)? else {
                    return Ok(values[input.index()].clone());
                };
                self.stats.distinct_ops_executed += 1;
                self.stats.intermediate_batches_allocated += 1;
                Ok(eval_distinct_trace(trace, rows, effect))
            }
            (
                StageState::Delay(ring),
                StreamStageKind::Delay { input, .. }
                | StreamStageKind::NestedFixFeedback { input, .. },
            ) => {
                if input.index() >= idx {
                    let popped = ring.pop_front().unwrap_or_else(empty_batch_outcome);
                    deferred_feedback.push((idx, input.index(), sid));
                    return Ok(popped);
                }
                let Some(rows) = expect_batch(values, input.index(), sid)? else {
                    return Ok(values[input.index()].clone());
                };
                Ok(eval_delay_ring(ring, rows))
            }
            (StageState::Integrate(trace), StreamStageKind::Integrate { input }) => {
                let Some(rows) = expect_batch(values, input.index(), sid)? else {
                    return Ok(values[input.index()].clone());
                };
                self.stats.intermediate_batches_allocated += 1;
                Ok(eval_integrate_trace(trace, rows, effect))
            }
            (StageState::Diff(prev), StreamStageKind::Differentiate { input }) => {
                let Some(rows) = expect_batch(values, input.index(), sid)? else {
                    return Ok(values[input.index()].clone());
                };
                self.stats.intermediate_batches_allocated += 1;
                Ok(eval_differentiate(prev, rows, effect))
            }
            (
                StageState::Window { max_time, buckets },
                StreamStageKind::TumblingWindow {
                    input,
                    width,
                    allowed_lateness,
                },
            ) => {
                let Some(rows) = expect_batch(values, input.index(), sid)? else {
                    return Ok(values[input.index()].clone());
                };
                Ok(eval_tumbling_window(
                    max_time,
                    buckets,
                    rows,
                    *width,
                    *allowed_lateness,
                    effect,
                ))
            }
            _ => eval_stateless_stage(&stage.kind, sid, effect, sources, values, &mut self.stats),
        }
    }
}

fn eval_fused_stage(
    rows: &[StreamRow],
    steps: &[FusedChainStep],
    terminal_fold: Option<FusedTerminalFold>,
    effect: StreamEffect,
    stats: &mut StreamEvalStats,
) -> Result<StreamEvalOutcome, StreamEvalError> {
    if let Some(fold) = terminal_fold {
        stats.zero_alloc_fused_folds += 1;
        Ok(eval_fused_push_pull_fold_zero_alloc(rows, steps, fold))
    } else {
        stats.intermediate_batches_allocated += 1;
        eval_fused_batch(rows, steps, effect)
    }
}

fn eval_stateless_stage(
    kind: &StreamStageKind,
    sid: u32,
    effect: StreamEffect,
    sources: &BTreeMap<u32, Vec<StreamRow>>,
    values: &[StreamEvalOutcome],
    stats: &mut StreamEvalStats,
) -> Result<StreamEvalOutcome, StreamEvalError> {
    match kind {
        StreamStageKind::Source { source_id, .. } => {
            let raw = sources.get(source_id).map_or(&[][..], Vec::as_slice);
            match canonicalize_rows(raw, failure_tag_of(effect)) {
                Ok(rows) => Ok(StreamEvalOutcome::Value(StreamValue::Batch(rows))),
                Err(atom) => Ok(StreamEvalOutcome::FailureAtom(atom)),
            }
        }
        StreamStageKind::Map { input, op, .. } => {
            let Some(rows) = expect_batch(values, input.index(), sid)? else {
                return Ok(values[input.index()].clone());
            };
            stats.intermediate_batches_allocated += 1;
            eval_map_batch(rows, *op, effect)
        }
        StreamStageKind::Where { input, pred } => {
            let Some(rows) = expect_batch(values, input.index(), sid)? else {
                return Ok(values[input.index()].clone());
            };
            stats.intermediate_batches_allocated += 1;
            eval_where_batch(rows, *pred, effect)
        }
        StreamStageKind::FlatMap {
            input,
            fanout_bound,
            op,
        } => {
            let Some(rows) = expect_batch(values, input.index(), sid)? else {
                return Ok(values[input.index()].clone());
            };
            stats.intermediate_batches_allocated += 1;
            eval_flatmap_batch(rows, fanout_bound.unwrap_or(2), *op, effect)
        }
        StreamStageKind::Arrangement {
            input,
            key_extractor,
            ..
        } => {
            let Some(rows) = expect_batch(values, input.index(), sid)? else {
                return Ok(values[input.index()].clone());
            };
            stats.arrangements_built += 1;
            eval_arrangement(rows, *key_extractor, effect)
        }
        StreamStageKind::StreamJoin { left, right, .. } => {
            eval_join_stage(values, left.index(), right.index(), sid, false, effect)
        }
        StreamStageKind::StreamSemijoin { left, right, .. } => {
            eval_join_stage(values, left.index(), right.index(), sid, true, effect)
        }
        StreamStageKind::Fold { input, op } => {
            let Some(rows) = expect_batch(values, input.index(), sid)? else {
                return Ok(values[input.index()].clone());
            };
            Ok(eval_fold_batch(rows, *op, effect))
        }
        StreamStageKind::FusedPushPull {
            input,
            steps,
            terminal_fold,
        } => {
            let Some(rows) = expect_batch(values, input.index(), sid)? else {
                return Ok(values[input.index()].clone());
            };
            eval_fused_stage(rows, steps, *terminal_fold, effect, stats)
        }
        StreamStageKind::EnterScope { input, .. } | StreamStageKind::LeaveScope { input } => {
            Ok(values[input.index()].clone())
        }
        _ => Ok(StreamEvalOutcome::Value(StreamValue::Batch(Vec::new()))),
    }
}

/// Runs `before` and `after` wave-by-wave over `waves` and asserts bit-exact output
/// parity at every single wave and output slot.
pub fn verify_stream_fuse_parity(
    before: &StreamPlan,
    after: &StreamPlan,
    waves: &[BTreeMap<u32, Vec<StreamRow>>],
) -> Result<StreamParityReport, StreamEvalError> {
    let mut exec_before = StreamPlanExecutor::new(before.clone())?;
    let mut exec_after = StreamPlanExecutor::new(after.clone())?;
    let mut final_outputs = Vec::new();
    for (wave_idx, wave) in waves.iter().enumerate() {
        let out_b = exec_before.step_wave(wave)?;
        let out_a = exec_after.step_wave(wave)?;
        if out_b.len() != out_a.len() {
            return Err(StreamEvalError::ParityMismatch {
                wave: wave_idx,
                output_index: 0,
            });
        }
        for (out_idx, (vb, va)) in out_b.iter().zip(out_a.iter()).enumerate() {
            if vb != va {
                return Err(StreamEvalError::ParityMismatch {
                    wave: wave_idx,
                    output_index: out_idx,
                });
            }
        }
        final_outputs = out_a;
    }
    Ok(StreamParityReport {
        waves_verified: waves.len(),
        final_outputs,
        before_stats: exec_before.stats(),
        after_stats: exec_after.stats(),
    })
}
