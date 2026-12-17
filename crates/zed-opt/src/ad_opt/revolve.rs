//! Griewank–Walther binomial Revolve checkpointing planner and exact `O(T log T)`
//! schedule simulator (`Algorithm 799: Revolve`, `design/04-05 §9.3`).
//!
//! Uses a strictly iterative explicit frame stack (zero native recursion),
//! sparse `O(1)` slot/step maps in simulation (zero `O(T * max_slots)` scans),
//! and achieves the provably optimal forward recomputation count
//! `p(T, c) = r * T - beta(c + 1, r - 1)` for every `(T >= 1, c >= 1)`.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;

use super::{AdOptError, RevolveAction, RevolvePlan, RevolveSimReport, TapeStrategy};

/// Exact saturating binomial coefficient `beta(slots, reps) = C(slots + reps, reps)`,
/// giving the maximum loop length reversible with `slots` checkpoints and at most
/// `reps` forward recomputation passes per step.
#[must_use]
pub fn revolve_beta(slots: usize, reps: usize) -> usize {
    let n = slots.saturating_add(reps);
    let k = slots.min(reps);
    if k == 0 {
        return 1;
    }
    let mut acc: u128 = 1;
    for i in 1..=k {
        let num = (n - k + i) as u128;
        acc = match acc.checked_mul(num) {
            Some(v) => v / (i as u128),
            None => return usize::MAX,
        };
        if acc > usize::MAX as u128 {
            return usize::MAX;
        }
    }
    acc as usize
}

/// Maximum loop iteration count accepted by [`plan_revolve`] to prevent
/// compile-time schedule-allocation DoS from adversarial `steps:` literals.
pub const MAX_REVOLVE_STEPS: usize = 1_000_000;

/// Smallest recomputation tier `r >= 0` satisfying `revolve_beta(slots, r) >= steps`
/// in strictly `O(log steps)` time (exact `O(1)` fast path for `slots == 1`).
#[must_use]
pub fn revolve_min_reps(steps: usize, slots: usize) -> usize {
    if steps <= 1 {
        return 0;
    }
    if slots == 0 {
        return usize::MAX;
    }
    if slots == 1 {
        return steps - 1;
    }
    let mut lo = 0usize;
    let mut hi = 1usize;
    while revolve_beta(slots, hi) < steps {
        lo = hi;
        hi = hi.saturating_mul(2);
        if hi == usize::MAX {
            break;
        }
    }
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if revolve_beta(slots, mid) < steps {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// Theoretical minimum number of forward-only `Advance` steps required by
/// Griewank–Walther binomial checkpointing for `steps` iterations and `slots`
/// simultaneous checkpoints (`p(T, c) = r * T - beta(c + 1, r - 1)`).
#[must_use]
pub fn revolve_num_forward_steps(steps: usize, slots: usize) -> usize {
    if steps <= 1 || slots == 0 {
        return 0;
    }
    let r = revolve_min_reps(steps, slots);
    if r == 0 {
        return 0;
    }
    let r_times_t = r.saturating_mul(steps);
    let sub = revolve_beta(slots.saturating_add(1), r - 1);
    r_times_t.saturating_sub(sub)
}

/// Computes an optimal Griewank–Walther split step count `delta` (`1 <= delta < n`)
/// for segment length `n >= 2` and `slots >= 2` available slots.
fn revolve_split_delta(n: usize, slots: usize) -> usize {
    let r = revolve_min_reps(n, slots);
    let b_s_rm1 = revolve_beta(slots, r.saturating_sub(1));
    let b_sm1_r = revolve_beta(slots - 1, r);
    let b_sm1_rm1 = revolve_beta(slots - 1, r.saturating_sub(1));
    let b_s_rm2 = if r >= 2 {
        revolve_beta(slots, r - 2)
    } else {
        0
    };
    let lo = b_s_rm2.max(n.saturating_sub(b_sm1_r)).max(1);
    let hi = b_s_rm1.min(n.saturating_sub(b_sm1_rm1)).min(n - 1);
    if lo <= hi { hi } else { lo.min(n - 1).max(1) }
}

enum RevolveFrame {
    Solve {
        start: usize,
        end: usize,
        slot_base: usize,
        avail_slots: usize,
        start_saved: bool,
    },
    RestoreThenLeft {
        slot: usize,
        start: usize,
        mid: usize,
        slot_base: usize,
        avail_slots: usize,
    },
}

/// Builds an optimal strictly iterative Griewank–Walther binomial [`RevolvePlan`]
/// for `steps >= 1` iterations and `max_slots >= 1` simultaneous checkpoint slots.
pub fn plan_revolve(steps: usize, max_slots: usize) -> Result<RevolvePlan, AdOptError> {
    if steps == 0 || max_slots == 0 || steps > MAX_REVOLVE_STEPS {
        return Err(AdOptError::InvalidRevolveBudget { steps, max_slots });
    }
    let optimal_reps = revolve_min_reps(steps, max_slots);
    let total_forward_steps = revolve_num_forward_steps(steps, max_slots);
    let mut actions = Vec::with_capacity(steps.saturating_mul(3));
    let mut first_turn = true;
    let mut stack = vec![RevolveFrame::Solve {
        start: 0,
        end: steps,
        slot_base: 0,
        avail_slots: max_slots,
        start_saved: false,
    }];

    while let Some(frame) = stack.pop() {
        match frame {
            RevolveFrame::RestoreThenLeft {
                slot,
                start,
                mid,
                slot_base,
                avail_slots,
            } => {
                actions.push(RevolveAction::Restore { slot, step: start });
                stack.push(RevolveFrame::Solve {
                    start,
                    end: mid,
                    slot_base,
                    avail_slots,
                    start_saved: true,
                });
            }
            RevolveFrame::Solve {
                start,
                end,
                slot_base,
                avail_slots,
                start_saved,
            } => {
                step_revolve_solve(
                    start,
                    end,
                    slot_base,
                    avail_slots,
                    start_saved,
                    &mut first_turn,
                    &mut actions,
                    &mut stack,
                );
            }
        }
    }

    Ok(RevolvePlan {
        steps,
        max_slots,
        optimal_reps,
        total_forward_steps,
        actions,
    })
}

#[expect(clippy::too_many_arguments, reason = "iterative Revolve frame solver")]
fn step_revolve_solve(
    start: usize,
    end: usize,
    slot_base: usize,
    avail_slots: usize,
    start_saved: bool,
    first_turn: &mut bool,
    actions: &mut Vec<RevolveAction>,
    stack: &mut Vec<RevolveFrame>,
) {
    let n = end.saturating_sub(start);
    if n <= 1 {
        emit_turn(start, first_turn, actions);
        return;
    }
    if !start_saved {
        actions.push(RevolveAction::TakeCheckpoint {
            slot: slot_base,
            step: start,
        });
    }
    if avail_slots == 1 {
        for t in (start + 1..end).rev() {
            actions.push(RevolveAction::Advance { from: start, to: t });
            emit_turn(t, first_turn, actions);
            actions.push(RevolveAction::Restore {
                slot: slot_base,
                step: start,
            });
        }
        emit_turn(start, first_turn, actions);
        return;
    }
    let delta = revolve_split_delta(n, avail_slots);
    let mid = start + delta;
    actions.push(RevolveAction::Advance {
        from: start,
        to: mid,
    });
    stack.push(RevolveFrame::RestoreThenLeft {
        slot: slot_base,
        start,
        mid,
        slot_base,
        avail_slots,
    });
    stack.push(RevolveFrame::Solve {
        start: mid,
        end,
        slot_base: slot_base + 1,
        avail_slots: avail_slots - 1,
        start_saved: false,
    });
}

fn emit_turn(step: usize, first_turn: &mut bool, actions: &mut Vec<RevolveAction>) {
    if *first_turn {
        *first_turn = false;
        actions.push(RevolveAction::FirstTurn { step });
    } else {
        actions.push(RevolveAction::YouTurn { step });
    }
}

struct SimState {
    /// Sparse occupied-slot map (`slot -> step`) avoiding `O(max_slots)` allocs.
    slots: FastHashMap<usize, usize>,
    /// Inverse map (`step -> [slots holding step]`) for `O(1)` turn slot release.
    step_to_slots: FastHashMap<usize, Vec<usize>>,
    peak_live_slots: usize,
    cur_step: Option<usize>,
    expected_turn: usize,
    steps_differentiated: usize,
    forward_steps_executed: usize,
    exact_reverse_order: bool,
    saw_first_turn: bool,
}

/// Independently simulates a [`RevolvePlan`] in strictly `O(|actions|)` time,
/// proving that every `Advance`, `TakeCheckpoint`, `Restore`, `FirstTurn`, and
/// `YouTurn` obeys exact state continuity, respects `peak_live_slots <= plan.max_slots`,
/// and differentiates every step in exact reverse order `steps - 1` down to `0`.
pub fn simulate_revolve_plan(plan: &RevolvePlan) -> Result<RevolveSimReport, AdOptError> {
    if plan.steps == 0 || plan.max_slots == 0 {
        return Err(AdOptError::InvalidRevolveBudget {
            steps: plan.steps,
            max_slots: plan.max_slots,
        });
    }
    let mut sim = SimState {
        slots: FastHashMap::default(),
        step_to_slots: FastHashMap::default(),
        peak_live_slots: 0,
        cur_step: Some(0),
        expected_turn: plan.steps,
        steps_differentiated: 0,
        forward_steps_executed: 0,
        exact_reverse_order: true,
        saw_first_turn: false,
    };
    for &act in &plan.actions {
        step_sim_action(&mut sim, plan.steps, plan.max_slots, act)?;
    }
    if sim.steps_differentiated != plan.steps || !sim.exact_reverse_order {
        return Err(AdOptError::InvalidRevolveSchedule(
            "plan did not differentiate all steps in reverse order",
        ));
    }
    Ok(RevolveSimReport {
        steps_differentiated: sim.steps_differentiated,
        forward_steps_executed: sim.forward_steps_executed,
        peak_live_slots: sim.peak_live_slots,
        exact_reverse_order: sim.exact_reverse_order,
    })
}

fn step_sim_action(
    sim: &mut SimState,
    total_steps: usize,
    max_slots: usize,
    act: RevolveAction,
) -> Result<(), AdOptError> {
    match act {
        RevolveAction::TakeCheckpoint { slot, step } => {
            if slot >= max_slots {
                return Err(AdOptError::InvalidRevolveSchedule(
                    "checkpoint slot out of bounds",
                ));
            }
            if sim.cur_step != Some(step) {
                return Err(AdOptError::InvalidRevolveSchedule(
                    "TakeCheckpoint step mismatch",
                ));
            }
            if let Some(prev_step) = sim.slots.insert(slot, step)
                && let Some(vec) = sim.step_to_slots.get_mut(&prev_step)
            {
                vec.retain(|&s| s != slot);
            }
            sim.step_to_slots.entry(step).or_default().push(slot);
            sim.peak_live_slots = sim.peak_live_slots.max(sim.slots.len());
        }
        RevolveAction::Advance { from, to } => {
            if to <= from || to >= total_steps || sim.cur_step != Some(from) {
                return Err(AdOptError::InvalidRevolveSchedule(
                    "Advance state discontinuity",
                ));
            }
            sim.forward_steps_executed = sim.forward_steps_executed.saturating_add(to - from);
            sim.cur_step = Some(to);
        }
        RevolveAction::FirstTurn { step } | RevolveAction::YouTurn { step } => {
            let is_first = matches!(act, RevolveAction::FirstTurn { .. });
            if is_first == sim.saw_first_turn {
                return Err(AdOptError::InvalidRevolveSchedule(
                    "FirstTurn/YouTurn sequencing error",
                ));
            }
            sim.saw_first_turn = true;
            if sim.cur_step != Some(step) {
                return Err(AdOptError::InvalidRevolveSchedule(
                    "Turn executed at wrong primal step",
                ));
            }
            if sim.expected_turn == 0 || step != sim.expected_turn - 1 {
                sim.exact_reverse_order = false;
            } else {
                sim.expected_turn -= 1;
            }
            sim.steps_differentiated += 1;
            sim.cur_step = None;
            if let Some(held) = sim.step_to_slots.remove(&step) {
                for s in held {
                    if sim.slots.get(&s) == Some(&step) {
                        sim.slots.remove(&s);
                    }
                }
            }
        }
        RevolveAction::Restore { slot, step } => {
            if slot >= max_slots || sim.slots.get(&slot) != Some(&step) {
                return Err(AdOptError::InvalidRevolveSchedule(
                    "Restore slot missing expected step",
                ));
            }
            sim.cur_step = Some(step);
        }
    }
    Ok(())
}

/// Chooses between [`TapeStrategy::Linear`] (when `steps * bytes_per_step <= tape_budget_bytes`)
/// and [`TapeStrategy::Checkpointed`] (fitting within `tape_budget_bytes` and `max_slots_cap`).
pub fn plan_tape_strategy(
    steps: usize,
    bytes_per_step: usize,
    tape_budget_bytes: usize,
    max_slots_cap: usize,
) -> Result<TapeStrategy, AdOptError> {
    if steps == 0 {
        return Err(AdOptError::InvalidRevolveBudget {
            steps,
            max_slots: max_slots_cap,
        });
    }
    let estimated_bytes = steps.saturating_mul(bytes_per_step);
    if estimated_bytes <= tape_budget_bytes {
        return Ok(TapeStrategy::Linear { estimated_bytes });
    }
    if max_slots_cap == 0 {
        return Err(AdOptError::InvalidRevolveBudget {
            steps,
            max_slots: 0,
        });
    }
    let budget_slots = tape_budget_bytes
        .checked_div(bytes_per_step)
        .map_or(max_slots_cap, |q| q.max(1));
    let effective_slots = budget_slots.min(max_slots_cap).min(steps);
    let plan = plan_revolve(steps, effective_slots)?;
    Ok(TapeStrategy::Checkpointed(plan))
}
