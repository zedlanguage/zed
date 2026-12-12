//! Strictly iterative reference evaluator for un-lowered [`ThetaLoopPlan`]
//! semantics (`design/03-04 §4.1–§4.4, §4.6`), verifying exact semantic parity
//! with RVSDG `Theta` lowering (`eval_lowered_theta_zir`).

use std::collections::VecDeque;

use zed_hash::FastHashSet;

use crate::facts::ZirType;
use crate::theta::{ThetaLoopPlan, ThetaRetentionSpec, ThetaStopKind};
use crate::theta_validate::{ThetaError, validate_theta_plan};

/// Compact concrete value produced during [`eval_theta_plan_ref`] and
/// [`crate::theta::eval_lowered_theta_zir`] parity verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ThetaVal {
    /// Unit `()`.
    Unit,
    /// Exact integer value.
    Int(i64),
    /// Boolean value.
    Bool(bool),
    /// Integer array (exercises `HeapRc` ownership through `Theta` and `Gamma`).
    IntArray(Vec<i64>),
    /// `#skippedByBreak` sentinel injected for step-locals outside `U_k`.
    SkippedByBreak,
    /// `#outOfBounds` sentinel returned for step-locals on zero-step `while` exits.
    OutOfBounds,
    /// Loose failure atom `#a` (e.g., from an atom-yielding guard).
    Atom(u32),
}

/// Deterministic break trigger specification for parity testing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ThetaBreakTrigger {
    /// Step index `t` at which the break fires.
    pub step: u64,
    /// 1-based checkpoint level `k` (`1..=max_level`).
    pub level: u32,
}

/// Complete deterministic input bundle for [`eval_theta_plan_ref`] and
/// [`crate::theta::eval_lowered_theta_zir`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThetaEvalInput {
    /// Initial frame `-1` sentinel values (`len == plan.gen_vars.len()`).
    pub init_gen_vars: Vec<ThetaVal>,
    /// Upper step bound `n` (`>= 0`).
    pub bound: i64,
    /// Optional `while` stop step `w` (`while` returns `false` when `t >= w`).
    pub while_limit: Option<u64>,
    /// Optional `until` stop step `u` (`until` returns `true` when `t >= u`).
    pub until_limit: Option<u64>,
    /// Deterministic break triggers (earliest level firing at step `t` wins).
    pub break_triggers: Vec<ThetaBreakTrigger>,
    /// Optional atom-yielding guard `(stop_kind, step, atom_code)` testing `§4.3` atom bubbling.
    pub guard_atom: Option<(ThetaStopKind, u64, u32)>,
    /// Hard safety step limit preventing non-terminating inputs in tests.
    pub max_steps: u64,
}

impl ThetaEvalInput {
    /// Creates a minimal valid input for `plan` with `bound` steps and default initial sentinels.
    #[must_use]
    pub fn for_plan(plan: &ThetaLoopPlan, bound: i64) -> Self {
        let init_gen_vars = plan
            .gen_vars
            .iter()
            .map(|gv| match &gv.ty {
                ZirType::Int => ThetaVal::Int(0),
                ZirType::Bool => ThetaVal::Bool(false),
                ZirType::Array(_) => ThetaVal::IntArray(Vec::new()),
                _ => ThetaVal::Unit,
            })
            .collect();
        Self {
            init_gen_vars,
            bound,
            while_limit: None,
            until_limit: None,
            break_triggers: Vec::new(),
            guard_atom: None,
            max_steps: 100_000,
        }
    }
}

/// Committed frame snapshot stored in the retention ring window.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThetaFrameSnapshot {
    /// Absolute step index `t`.
    pub step: u64,
    /// Committed generation variable values at frame `t`.
    pub gen_vars: Vec<ThetaVal>,
    /// Step-local values at frame `t` (carrying `#skippedByBreak` outside `U_k` on break).
    pub step_locals: Vec<ThetaVal>,
}

/// Observed termination cause of a [`ThetaLoopPlan`] execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ThetaExitReason {
    /// Terminated because pre-step `while` evaluated to `false` (or bound `0`).
    WhileFalse,
    /// Terminated after completing a step whose post-step `until` evaluated to `true`.
    UntilTrue,
    /// Terminated at checkpoint barrier `level` (`1..=k`) without committing primed updates.
    BreakLevel(u32),
    /// Terminated because a guard evaluated to loose failure atom `#atom`.
    GuardAtom(u32),
    /// Terminated upon reaching the loop's upper step bound `bound`.
    StepBound,
}

/// Complete observable result of executing a [`ThetaLoopPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThetaEvalResult {
    /// Number of executed frames (`::len`).
    pub steps_executed: u64,
    /// Final committed generation variable values (sentinels if `steps_executed == 0`).
    pub final_gen_vars: Vec<ThetaVal>,
    /// Final step-local values (`OutOfBounds` if `steps_executed == 0`, `SkippedByBreak` outside `U_k` on break).
    pub final_step_locals: Vec<ThetaVal>,
    /// Retained historical frames respecting per-variable retention / `demanded_bound`.
    pub retained_frames: Vec<ThetaFrameSnapshot>,
    /// Termination cause.
    pub exited_via: ThetaExitReason,
    /// Optional loose failure atom returned by the loop expression itself.
    pub bubbled_atom: Option<u32>,
    /// When `key_only_split.enabled`, per-step parallel `fam` outputs `(0..steps_executed)`.
    pub key_only_fam_outputs: Option<Vec<Vec<ThetaVal>>>,
}

/// Strictly iterative reference evaluator implementing `design/03-04 §4.1–§4.4`
/// directly on an un-lowered [`ThetaLoopPlan`].
pub fn eval_theta_plan_ref(
    plan: &ThetaLoopPlan,
    input: &ThetaEvalInput,
) -> Result<ThetaEvalResult, ThetaError> {
    validate_theta_plan(plan)?;
    if input.init_gen_vars.len() != plan.gen_vars.len() {
        return Err(ThetaError::Eval {
            reason: "init_gen_vars length does not match plan.gen_vars",
        });
    }
    let retention_cap = effective_retention_cap(plan);
    let mut break_set: FastHashSet<(u64, u32)> =
        FastHashSet::with_capacity_and_hasher(input.break_triggers.len(), Default::default());
    for tr in &input.break_triggers {
        break_set.insert((tr.step, tr.level));
    }
    let mut cur_gen = input.init_gen_vars.clone();
    let mut final_locals = vec![ThetaVal::OutOfBounds; plan.step_locals.len()];
    let init_cap = retention_cap
        .unwrap_or(0)
        .min(usize::try_from(input.max_steps).unwrap_or(0));
    let mut retained: VecDeque<ThetaFrameSnapshot> = VecDeque::with_capacity(init_cap);
    let mut t: u64 = 0;

    loop {
        if let Some((reason, atom)) = check_pre_step_stop(plan, input, t) {
            return Ok(finish_result(
                plan,
                t,
                cur_gen,
                final_locals,
                Vec::from(retained),
                reason,
                atom,
            ));
        }
        if t >= input.max_steps {
            return Err(ThetaError::Eval {
                reason: "max_steps exceeded during reference Theta evaluation",
            });
        }

        let (mut step_locals, broke_at) = run_checkpoint_barriers(plan, &break_set, t, &cur_gen);
        if let Some(level) = broke_at {
            push_retained(&mut retained, retention_cap, t, &cur_gen, &step_locals);
            return Ok(finish_result(
                plan,
                t + 1,
                cur_gen,
                step_locals,
                Vec::from(retained),
                ThetaExitReason::BreakLevel(level),
                None,
            ));
        }

        for (idx, sl) in plan.step_locals.iter().enumerate() {
            if sl.checkpoint_level.is_none() {
                step_locals[idx] = eval_step_local_ref(plan, idx, t, &cur_gen);
            }
        }
        cur_gen = eval_next_gen_vars_ref(plan, t, &cur_gen);
        final_locals = step_locals;
        push_retained(&mut retained, retention_cap, t, &cur_gen, &final_locals);

        if let Some((reason, atom)) = check_post_step_stop(plan, input, t) {
            return Ok(finish_result(
                plan,
                t + 1,
                cur_gen,
                final_locals,
                Vec::from(retained),
                reason,
                atom,
            ));
        }
        t += 1;
    }
}

fn check_pre_step_stop(
    plan: &ThetaLoopPlan,
    input: &ThetaEvalInput,
    t: u64,
) -> Option<(ThetaExitReason, Option<u32>)> {
    if let Some((ThetaStopKind::WhileBefore, atom_t, atom_id)) = input.guard_atom
        && plan.has_while_guards()
        && atom_t == t
    {
        return Some((ThetaExitReason::GuardAtom(atom_id), Some(atom_id)));
    }
    if plan.may_run_zero_steps() || t > 0 {
        let bound_u = u64::try_from(input.bound.max(0)).unwrap_or(0);
        if t >= bound_u {
            let reason = if plan.has_while_guards() {
                ThetaExitReason::WhileFalse
            } else {
                ThetaExitReason::StepBound
            };
            return Some((reason, None));
        }
        if plan.has_while_guards() && input.while_limit.is_some_and(|wl| t >= wl) {
            return Some((ThetaExitReason::WhileFalse, None));
        }
    }
    None
}

fn run_checkpoint_barriers(
    plan: &ThetaLoopPlan,
    break_set: &FastHashSet<(u64, u32)>,
    t: u64,
    cur_gen: &[ThetaVal],
) -> (Vec<ThetaVal>, Option<u32>) {
    let mut step_locals = vec![ThetaVal::SkippedByBreak; plan.step_locals.len()];
    for cp in &plan.checkpoints {
        for &slot in &cp.new_step_locals {
            let idx = slot as usize;
            step_locals[idx] = eval_step_local_ref(plan, idx, t, cur_gen);
        }
        if break_set.contains(&(t, cp.level)) {
            return (step_locals, Some(cp.level));
        }
    }
    (step_locals, None)
}

fn check_post_step_stop(
    plan: &ThetaLoopPlan,
    input: &ThetaEvalInput,
    t: u64,
) -> Option<(ThetaExitReason, Option<u32>)> {
    if let Some((ThetaStopKind::UntilAfter, atom_t, atom_id)) = input.guard_atom
        && plan.has_until_guards()
        && atom_t == t
    {
        return Some((ThetaExitReason::GuardAtom(atom_id), Some(atom_id)));
    }
    if plan.has_until_guards() && input.until_limit.is_some_and(|ul| t >= ul) {
        return Some((ThetaExitReason::UntilTrue, None));
    }
    None
}

fn eval_step_local_ref(
    plan: &ThetaLoopPlan,
    slot_idx: usize,
    t: u64,
    cur_gen: &[ThetaVal],
) -> ThetaVal {
    let t_i = i64::try_from(t).unwrap_or(i64::MAX);
    let base = t_i
        .wrapping_mul(10)
        .wrapping_add(i64::try_from(slot_idx).unwrap_or(0));
    let sl = &plan.step_locals[slot_idx];
    if !sl.key_only
        && let Some(ThetaVal::Int(g0)) = cur_gen.first()
    {
        ThetaVal::Int(base.wrapping_add(*g0))
    } else {
        ThetaVal::Int(base)
    }
}

fn eval_next_gen_vars_ref(plan: &ThetaLoopPlan, t: u64, cur_gen: &[ThetaVal]) -> Vec<ThetaVal> {
    let t_i = i64::try_from(t).unwrap_or(i64::MAX);
    plan.gen_vars
        .iter()
        .zip(cur_gen.iter())
        .map(|(gv, old_v)| match (&gv.ty, old_v) {
            (ZirType::Int, ThetaVal::Int(v)) => {
                if gv.carry_forward && (t_i % 2) == 1 {
                    ThetaVal::Int(*v)
                } else {
                    ThetaVal::Int(v.wrapping_add(t_i).wrapping_add(i64::from(gv.slot) + 1))
                }
            }
            (ZirType::Bool, ThetaVal::Bool(b)) => ThetaVal::Bool(!b),
            (ZirType::Array(inner), ThetaVal::IntArray(xs))
                if matches!(inner.as_ref(), ZirType::Int) =>
            {
                let mut next = xs.clone();
                next.push(t_i);
                ThetaVal::IntArray(next)
            }
            _ => old_v.clone(),
        })
        .collect()
}

fn effective_retention_cap(plan: &ThetaLoopPlan) -> Option<usize> {
    let mut cap: usize = usize::try_from(plan.demanded_bound.unwrap_or(0)).unwrap_or(0);
    for gv in &plan.gen_vars {
        match gv.retention {
            ThetaRetentionSpec::FullHistory => return None,
            ThetaRetentionSpec::InPlaceZero => {}
            ThetaRetentionSpec::FixedRing(k) | ThetaRetentionSpec::BoundedHistory(k) => {
                cap = cap.max(k as usize);
            }
        }
    }
    Some(cap)
}

fn push_retained(
    retained: &mut VecDeque<ThetaFrameSnapshot>,
    cap: Option<usize>,
    step: u64,
    gen_vars: &[ThetaVal],
    step_locals: &[ThetaVal],
) {
    if cap == Some(0) {
        return;
    }
    if let Some(limit) = cap
        && retained.len() >= limit
    {
        let _ = retained.pop_front();
    }
    retained.push_back(ThetaFrameSnapshot {
        step,
        gen_vars: gen_vars.to_vec(),
        step_locals: step_locals.to_vec(),
    });
}

fn finish_result(
    plan: &ThetaLoopPlan,
    steps_executed: u64,
    final_gen_vars: Vec<ThetaVal>,
    final_step_locals: Vec<ThetaVal>,
    retained_frames: Vec<ThetaFrameSnapshot>,
    exited_via: ThetaExitReason,
    bubbled_atom: Option<u32>,
) -> ThetaEvalResult {
    let key_only_fam_outputs = if plan.key_only_split.enabled {
        let mut rows = Vec::with_capacity(usize::try_from(steps_executed).unwrap_or(0));
        for step in 0..steps_executed {
            let t_i = i64::try_from(step).unwrap_or(i64::MAX);
            let row = plan
                .key_only_split
                .key_only_slots
                .iter()
                .map(|&slot| ThetaVal::Int(t_i.wrapping_mul(10).wrapping_add(i64::from(slot))))
                .collect();
            rows.push(row);
        }
        Some(rows)
    } else {
        None
    };
    ThetaEvalResult {
        steps_executed,
        final_gen_vars,
        final_step_locals,
        retained_frames,
        exited_via,
        bubbled_atom,
        key_only_fam_outputs,
    }
}
