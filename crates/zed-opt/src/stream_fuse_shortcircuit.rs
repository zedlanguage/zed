//! Zero-allocation single-pass evaluator for multi-stage collection and text
//! pipelines combining `.where`, `.whereMap`, `.map`, `.takeWhile`, `.fold`,
//! `.any`, `.all`, and `.find` with exact short-circuit termination, order
//! preservation, and failure-atom fidelity (`R5-02a/stream-fuse`).

#![forbid(unsafe_code)]

use zed_zir::{FusedChainStep, FusedTerminalFold, StreamEffect, StreamMapOp, StreamPredOp};

use super::eval::StreamRow;
use super::eval_ops::{FoldAcc, apply_map_row, eval_pred_row};

/// One intermediate stage in a deforested single-pass collection/text pipeline.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FusedPipelineStep {
    /// Per-element transformation (`.map`).
    Map {
        /// Map operator.
        op: StreamMapOp,
        /// Stage effect (`Pure` or `MayFailPure`).
        effect: StreamEffect,
    },
    /// Per-element predicate filter (`.where`).
    Where {
        /// Filter predicate.
        pred: StreamPredOp,
        /// Stage effect (`Pure` or `MayFailPure`).
        effect: StreamEffect,
    },
    /// Fused filter-and-transform (`.whereMap`): transforms only rows satisfying `pred`.
    WhereMap {
        /// Filter predicate evaluated first.
        pred: StreamPredOp,
        /// Map operator evaluated only when `pred` holds.
        map: StreamMapOp,
        /// Effect of `pred`.
        pred_effect: StreamEffect,
        /// Effect of `map`.
        map_effect: StreamEffect,
    },
    /// Order-preserving prefix truncation (`.takeWhile`): terminates the entire
    /// pipeline immediately on the first row where `pred` returns `false`.
    TakeWhile {
        /// Continuation predicate.
        pred: StreamPredOp,
        /// Stage effect (`Pure` or `MayFailPure`).
        effect: StreamEffect,
    },
}

impl FusedPipelineStep {
    /// Lifts a verified [`FusedChainStep`] into a [`FusedPipelineStep`].
    #[inline]
    #[must_use]
    pub const fn from_chain_step(step: FusedChainStep) -> Self {
        match step {
            FusedChainStep::Map { op, effect } => Self::Map { op, effect },
            FusedChainStep::Where { pred, effect } => Self::Where { pred, effect },
        }
    }
}

/// Terminal consumer for a zero-allocation single-pass pipeline.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FusedShortCircuitTerminal {
    /// Exhaustive scalar reduction (`.fold`).
    Fold(FusedTerminalFold),
    /// Short-circuit existential predicate (`.any`): returns `true` on the first
    /// positive-weight surviving row matching `pred`.
    Any {
        /// Match predicate.
        pred: StreamPredOp,
        /// Effect of `pred`.
        effect: StreamEffect,
    },
    /// Short-circuit universal predicate (`.all`): returns `false` on the first
    /// positive-weight surviving row failing `pred`.
    All {
        /// Universal predicate.
        pred: StreamPredOp,
        /// Effect of `pred`.
        effect: StreamEffect,
    },
    /// Order-preserving short-circuit search (`.find`): returns the first
    /// positive-weight surviving row matching `pred`.
    Find {
        /// Match predicate.
        pred: StreamPredOp,
        /// Effect of `pred`.
        effect: StreamEffect,
    },
}

/// Deterministic outcome of [`eval_fused_pipeline_zero_alloc`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FusedShortCircuitOutcome {
    /// Scalar result emitted by [`FusedShortCircuitTerminal::Fold`].
    Scalar(i64),
    /// Boolean result emitted by `.any` or `.all`.
    Bool(bool),
    /// First matching row emitted by `.find` (`None` if no surviving row matched).
    Found(Option<StreamRow>),
    /// Exact first deterministic failure atom tag encountered before termination.
    FailureAtom(u32),
}

/// Execution telemetry proving exact short-circuit termination with zero allocations.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FusedShortCircuitStats {
    /// Number of non-zero-weight input rows inspected before stopping.
    pub rows_examined: usize,
    /// Number of rows that passed every intermediate stage into the terminal consumer.
    pub rows_reaching_terminal: usize,
    /// `true` iff `.takeWhile`, `.any`, `.all`, or `.find` terminated early.
    pub short_circuited: bool,
}

enum StepAction {
    Keep(StreamRow),
    Drop,
    StopPrefix,
    Fail(u32),
}

enum TerminalState {
    Fold(FoldAcc, StreamEffect),
    Any(StreamPredOp, StreamEffect),
    All(StreamPredOp, StreamEffect),
    Find(StreamPredOp, StreamEffect),
}

impl TerminalState {
    #[inline]
    const fn new(terminal: FusedShortCircuitTerminal) -> Self {
        match terminal {
            FusedShortCircuitTerminal::Fold(f) => Self::Fold(FoldAcc::new(f.op), f.effect),
            FusedShortCircuitTerminal::Any { pred, effect } => Self::Any(pred, effect),
            FusedShortCircuitTerminal::All { pred, effect } => Self::All(pred, effect),
            FusedShortCircuitTerminal::Find { pred, effect } => Self::Find(pred, effect),
        }
    }

    #[inline]
    fn step(
        &mut self,
        row: StreamRow,
        stats: &mut FusedShortCircuitStats,
    ) -> Option<FusedShortCircuitOutcome> {
        match self {
            Self::Fold(acc, _) => {
                acc.push(row);
                None
            }
            Self::Any(pred, effect) if row.weight > 0 => match eval_pred_row(row, *pred, *effect) {
                Ok(true) => {
                    stats.short_circuited = true;
                    Some(FusedShortCircuitOutcome::Bool(true))
                }
                Ok(false) => None,
                Err(atom) => Some(FusedShortCircuitOutcome::FailureAtom(atom)),
            },
            Self::All(pred, effect) if row.weight > 0 => match eval_pred_row(row, *pred, *effect) {
                Ok(true) => None,
                Ok(false) => {
                    stats.short_circuited = true;
                    Some(FusedShortCircuitOutcome::Bool(false))
                }
                Err(atom) => Some(FusedShortCircuitOutcome::FailureAtom(atom)),
            },
            Self::Find(pred, effect) if row.weight > 0 => {
                match eval_pred_row(row, *pred, *effect) {
                    Ok(true) => {
                        stats.short_circuited = true;
                        Some(FusedShortCircuitOutcome::Found(Some(row)))
                    }
                    Ok(false) => None,
                    Err(atom) => Some(FusedShortCircuitOutcome::FailureAtom(atom)),
                }
            }
            Self::Any(..) | Self::All(..) | Self::Find(..) => None,
        }
    }

    #[inline]
    fn finish(self) -> FusedShortCircuitOutcome {
        match self {
            Self::Fold(acc, effect) => match acc.finish(effect) {
                Ok(v) => FusedShortCircuitOutcome::Scalar(v),
                Err(atom) => FusedShortCircuitOutcome::FailureAtom(atom),
            },
            Self::Any(..) => FusedShortCircuitOutcome::Bool(false),
            Self::All(..) => FusedShortCircuitOutcome::Bool(true),
            Self::Find(..) => FusedShortCircuitOutcome::Found(None),
        }
    }
}

#[inline]
fn run_pipeline_steps(row: StreamRow, steps: &[FusedPipelineStep]) -> StepAction {
    let mut cur = row;
    for step in steps {
        match *step {
            FusedPipelineStep::Map { op, effect } => match apply_map_row(cur, op, effect) {
                Ok(mapped) => cur = mapped,
                Err(atom) => return StepAction::Fail(atom),
            },
            FusedPipelineStep::Where { pred, effect } => match eval_pred_row(cur, pred, effect) {
                Ok(true) => {}
                Ok(false) => return StepAction::Drop,
                Err(atom) => return StepAction::Fail(atom),
            },
            FusedPipelineStep::WhereMap {
                pred,
                map,
                pred_effect,
                map_effect,
            } => match eval_pred_row(cur, pred, pred_effect) {
                Ok(true) => match apply_map_row(cur, map, map_effect) {
                    Ok(mapped) => cur = mapped,
                    Err(atom) => return StepAction::Fail(atom),
                },
                Ok(false) => return StepAction::Drop,
                Err(atom) => return StepAction::Fail(atom),
            },
            FusedPipelineStep::TakeWhile { pred, effect } => {
                match eval_pred_row(cur, pred, effect) {
                    Ok(true) => {}
                    Ok(false) => return StepAction::StopPrefix,
                    Err(atom) => return StepAction::Fail(atom),
                }
            }
        }
    }
    StepAction::Keep(cur)
}

/// Executes a multi-stage `.where` / `.whereMap` / `.map` / `.takeWhile` pipeline
/// terminated by `.fold`, `.any`, `.all`, or `.find` in one flat loop with **zero
/// heap allocations** (`0` intermediate container bytes).
#[must_use]
pub fn eval_fused_pipeline_zero_alloc(
    input: &[StreamRow],
    steps: &[FusedPipelineStep],
    terminal: FusedShortCircuitTerminal,
) -> (FusedShortCircuitOutcome, FusedShortCircuitStats) {
    let mut stats = FusedShortCircuitStats::default();
    let mut state = TerminalState::new(terminal);

    for row in input {
        if row.weight == 0 {
            continue;
        }
        stats.rows_examined += 1;
        let cur = match run_pipeline_steps(*row, steps) {
            StepAction::Keep(r) => r,
            StepAction::Drop => continue,
            StepAction::StopPrefix => {
                stats.short_circuited = true;
                break;
            }
            StepAction::Fail(atom) => return (FusedShortCircuitOutcome::FailureAtom(atom), stats),
        };
        stats.rows_reaching_terminal += 1;
        if let Some(early) = state.step(cur, &mut stats) {
            return (early, stats);
        }
    }

    (state.finish(), stats)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stream_fuse::DEFAULT_OVERFLOW_ATOM;
    use zed_zir::StreamFoldOp;

    const PURE: StreamEffect = StreamEffect::Pure;

    #[test]
    fn shortcircuit_pipeline_covers_all_steps_terminals_and_failures() {
        let r = StreamRow::new;
        let mf = |tag| StreamEffect::MayFailPure { failure_tag: tag };
        let rows = [
            r(0, 10, 0),
            r(1, 5, 1),
            r(2, 10, 1),
            r(3, 20, 1),
            r(4, 60, 1),
        ];
        let steps = [
            FusedPipelineStep::TakeWhile {
                pred: StreamPredOp::ValueLt(50),
                effect: PURE,
            },
            FusedPipelineStep::WhereMap {
                pred: StreamPredOp::ValueGt(5),
                map: StreamMapOp::AddConst(2),
                pred_effect: PURE,
                map_effect: mf(99),
            },
            FusedPipelineStep::from_chain_step(FusedChainStep::Map {
                op: StreamMapOp::MulConst(2),
                effect: PURE,
            }),
            FusedPipelineStep::from_chain_step(FusedChainStep::Where {
                pred: StreamPredOp::ValueGt(20),
                effect: PURE,
            }),
        ];
        let fold = FusedShortCircuitTerminal::Fold(FusedTerminalFold {
            op: StreamFoldOp::SumWeighted,
            effect: PURE,
        });
        let (o, s) = eval_fused_pipeline_zero_alloc(&rows, &steps, fold);
        assert_eq!(o, FusedShortCircuitOutcome::Scalar(68));
        assert_eq!((s.rows_examined, s.short_circuited), (4, true));

        let any_hit = FusedShortCircuitTerminal::Any {
            pred: StreamPredOp::ValueGt(30),
            effect: PURE,
        };
        assert_eq!(
            eval_fused_pipeline_zero_alloc(&rows, &steps, any_hit).0,
            FusedShortCircuitOutcome::Bool(true)
        );
        let all_fail = FusedShortCircuitTerminal::All {
            pred: StreamPredOp::ValueLt(30),
            effect: PURE,
        };
        assert_eq!(
            eval_fused_pipeline_zero_alloc(&rows, &steps, all_fail).0,
            FusedShortCircuitOutcome::Bool(false)
        );
        let find_hit = FusedShortCircuitTerminal::Find {
            pred: StreamPredOp::ValueGt(30),
            effect: PURE,
        };
        assert_eq!(
            eval_fused_pipeline_zero_alloc(&rows, &steps, find_hit).0,
            FusedShortCircuitOutcome::Found(Some(r(3, 44, 1)))
        );

        let neg = [r(1, 10, -1)];
        let any_all = FusedShortCircuitTerminal::Any {
            pred: StreamPredOp::AlwaysTrue,
            effect: PURE,
        };
        let all_lt = FusedShortCircuitTerminal::All {
            pred: StreamPredOp::ValueLt(0),
            effect: PURE,
        };
        let find_all = FusedShortCircuitTerminal::Find {
            pred: StreamPredOp::AlwaysTrue,
            effect: PURE,
        };
        assert_eq!(
            eval_fused_pipeline_zero_alloc(&neg, &[], any_all).0,
            FusedShortCircuitOutcome::Bool(false)
        );
        assert_eq!(
            eval_fused_pipeline_zero_alloc(&neg, &[], all_lt).0,
            FusedShortCircuitOutcome::Bool(true)
        );
        assert_eq!(
            eval_fused_pipeline_zero_alloc(&neg, &[], find_all).0,
            FusedShortCircuitOutcome::Found(None)
        );

        let div0 = StreamPredOp::ValueModEq { modulus: 0, rem: 0 };
        let one = [r(1, i64::MAX, 1)];
        let err_steps = [
            (
                FusedPipelineStep::Map {
                    op: StreamMapOp::AddConst(1),
                    effect: mf(11),
                },
                11,
            ),
            (
                FusedPipelineStep::Where {
                    pred: div0,
                    effect: mf(12),
                },
                12,
            ),
            (
                FusedPipelineStep::WhereMap {
                    pred: div0,
                    map: StreamMapOp::AddConst(1),
                    pred_effect: mf(13),
                    map_effect: PURE,
                },
                13,
            ),
            (
                FusedPipelineStep::WhereMap {
                    pred: StreamPredOp::AlwaysTrue,
                    map: StreamMapOp::AddConst(1),
                    pred_effect: PURE,
                    map_effect: mf(14),
                },
                14,
            ),
            (
                FusedPipelineStep::TakeWhile {
                    pred: div0,
                    effect: mf(15),
                },
                15,
            ),
        ];
        for (step, tag) in err_steps {
            assert_eq!(
                eval_fused_pipeline_zero_alloc(&one, &[step], fold).0,
                FusedShortCircuitOutcome::FailureAtom(tag)
            );
        }
        assert_eq!(
            eval_fused_pipeline_zero_alloc(&[r(1, 5, 1)], &[steps[3]], fold).0,
            FusedShortCircuitOutcome::Scalar(0)
        );
        for (term, tag) in [
            (
                FusedShortCircuitTerminal::Any {
                    pred: div0,
                    effect: mf(21),
                },
                21,
            ),
            (
                FusedShortCircuitTerminal::All {
                    pred: div0,
                    effect: mf(22),
                },
                22,
            ),
            (
                FusedShortCircuitTerminal::Find {
                    pred: div0,
                    effect: mf(23),
                },
                23,
            ),
        ] {
            assert_eq!(
                eval_fused_pipeline_zero_alloc(&one, &[], term).0,
                FusedShortCircuitOutcome::FailureAtom(tag)
            );
        }
        assert_eq!(
            eval_fused_pipeline_zero_alloc(&[r(1, i64::MAX, 2)], &[], fold).0,
            FusedShortCircuitOutcome::FailureAtom(DEFAULT_OVERFLOW_ATOM)
        );
        use crate::stream_fuse::{
            StreamEvalOutcome as O, StreamValue as V, eval_fused_push_pull_fold_zero_alloc as pp,
        };
        use zed_zir::{FusedChainStep as S, FusedTerminalFold as F};
        let fp = |effect| F {
            op: StreamFoldOp::SumWeighted,
            effect,
        };
        let keep = S::Where {
            pred: StreamPredOp::ValueGt(0),
            effect: PURE,
        };
        let add1 = S::Map {
            op: StreamMapOp::AddConst(1),
            effect: mf(31),
        };
        let bad = S::Where {
            pred: div0,
            effect: mf(32),
        };
        assert_eq!(
            pp(&[r(1, 5, 0), r(2, -1, 1), r(3, 4, 2)], &[keep], fp(PURE)),
            O::Value(V::Scalar(8))
        );
        assert_eq!(pp(&one, &[add1], fp(PURE)), O::FailureAtom(31));
        assert_eq!(pp(&[r(1, 1, 1)], &[bad], fp(PURE)), O::FailureAtom(32));
        assert_eq!(
            pp(&[r(1, i64::MAX, 2)], &[], fp(mf(33))),
            O::FailureAtom(33)
        );
    }
}
