//! Proof-witness matching for extracted ZIR `Theta` loops (`design/03-04`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_zir::ValueId;

use crate::linear::{FarkasStep, LinearIneq, LinearTerm};
use crate::termination::{
    LinearObligationWitness, LoopWitnessKind, NumericEdgeWitness, TerminationProofWitness,
    TerminationSccCert, TerminationVerifyError,
};
use crate::termination_zir_ineq::{
    AffineArena, FlatArg, ValModel, project_slot_guards, push_slot_arg_ineqs,
};
use crate::termination_zir_theta::{
    BoolPred, JoinDep, ThetaContPath, ThetaFrame, ThetaSlot, ThetaSlotUpdate, ZirThetaInfo,
    canonical_val,
};
use crate::termination_zir_walk::ZirMemberFacts;

/// Iteratively extracts linear guards and fixpoint stop assumptions from `pred`.
pub(crate) fn apply_pred_assumption(
    pred: &BoolPred,
    assumed_true: bool,
    guards: &mut Vec<LinearIneq>,
    fix_stops: &mut Vec<(ThetaSlot, ValueId)>,
) {
    let mut stack = vec![(pred, assumed_true)];
    while let Some((cur, is_true)) = stack.pop() {
        match cur {
            BoolPred::Not(inner) => stack.push((inner, !is_true)),
            BoolPred::And(parts) if is_true => stack.extend(parts.iter().map(|p| (p, true))),
            BoolPred::FixEq(slot, new_v) if !is_true => fix_stops.push((*slot, *new_v)),
            BoolPred::Cmp {
                true_ineq,
                false_ineq,
            } => guards.push(if is_true {
                true_ineq.clone()
            } else {
                false_ineq.clone()
            }),
            _ => {}
        }
    }
}

pub(crate) fn finalize_theta_leaf(
    frame: &ThetaFrame,
    arena: &AffineArena,
    results: &[ValueId],
    param_count: u32,
) -> Option<ThetaContPath> {
    let cont_vid = *results.first()?;
    let cont_pred = frame
        .bool_preds
        .get(&cont_vid)
        .cloned()
        .unwrap_or(BoolPred::Unknown);
    if matches!(cont_pred, BoolPred::Const(false)) {
        return None;
    }
    let (mut cont_guards, mut raw_fix_stops) = (frame.guards.clone(), frame.fix_stops.clone());
    apply_pred_assumption(&cont_pred, true, &mut cont_guards, &mut raw_fix_stops);
    let mut slot_updates: FastHashMap<ThetaSlot, ThetaSlotUpdate> = FastHashMap::default();
    let (mut inv_params, mut preserved_arr_params) =
        (FastHashSet::default(), FastHashSet::default());
    collect_theta_slot_updates(
        frame,
        arena,
        results,
        param_count,
        &mut inv_params,
        &mut preserved_arr_params,
        &mut slot_updates,
    );
    Some(ThetaContPath {
        cont_guards,
        cont_fix_stops: ground_fix_stops(frame, results, &raw_fix_stops),
        slot_updates,
        slot_var: frame.slot_var.clone(),
        inv_params,
        preserved_arr_params,
        outer_inv_vars: frame.outer_inv_vars.clone(),
    })
}

fn ground_fix_stops(
    frame: &ThetaFrame,
    results: &[ValueId],
    raw_fix_stops: &[(ThetaSlot, ValueId)],
) -> Vec<ThetaSlot> {
    let (mut seen, mut out) = (FastHashSet::default(), Vec::new());
    for &(slot, new_v) in raw_fix_stops {
        let matched = match slot {
            ThetaSlot::Param(j) => results
                .get(1 + j as usize)
                .is_some_and(|&rv| canonical_val(frame, rv) == new_v),
            ThetaSlot::ArraySlot { param, index } => results
                .get(1 + param as usize)
                .and_then(|&arr_v| frame.arr_writes.get(&(arr_v, index)))
                .is_some_and(|&wv| canonical_val(frame, wv) == new_v),
        };
        if matched && seen.insert(slot) {
            out.push(slot);
        }
    }
    out
}

fn collect_theta_slot_updates(
    frame: &ThetaFrame,
    arena: &AffineArena,
    results: &[ValueId],
    param_count: u32,
    inv_params: &mut FastHashSet<u32>,
    preserved_arr_params: &mut FastHashSet<u32>,
    slot_updates: &mut FastHashMap<ThetaSlot, ThetaSlotUpdate>,
) {
    for j in 0..param_count {
        let Some(&next_v) = results.get(1 + j as usize) else {
            continue;
        };
        if frame.arr_base.get(&next_v) == Some(&j) {
            preserved_arr_params.insert(j);
        }
        let slot = ThetaSlot::Param(j);
        if frame.slot_origin.get(&next_v) == Some(&slot)
            || matches!(frame.models.get(&next_v), Some(ValModel::Param(p)) if *p == j)
        {
            slot_updates.insert(slot, ThetaSlotUpdate::Invariant);
            inv_params.insert(j);
        } else {
            record_slot_update(frame, arena, slot, next_v, slot_updates);
        }
        for (&(arr_v, index), &val_v) in &frame.arr_writes {
            if arr_v == next_v {
                let aslot = ThetaSlot::ArraySlot { param: j, index };
                if frame.slot_origin.get(&val_v) == Some(&aslot) {
                    slot_updates.insert(aslot, ThetaSlotUpdate::Invariant);
                } else {
                    record_slot_update(frame, arena, aslot, val_v, slot_updates);
                }
            }
        }
    }
}

fn classify_join_dep(frame: &ThetaFrame, arena: &AffineArena, vid: ValueId) -> JoinDep {
    if !frame.local_vals.contains(&vid)
        || frame
            .models
            .get(&vid)
            .is_some_and(|&m| arena.as_const_int(m).is_some())
    {
        return JoinDep::OuterOrConst;
    }
    if let Some(&ThetaSlot::Param(p)) = frame.slot_origin.get(&vid) {
        return JoinDep::Param(p);
    }
    JoinDep::NonInvariant
}

fn record_slot_update(
    frame: &ThetaFrame,
    arena: &AffineArena,
    slot: ThetaSlot,
    val_v: ValueId,
    slot_updates: &mut FastHashMap<ThetaSlot, ThetaSlotUpdate>,
) {
    if let Some((ms, is_ow, deps)) = frame.monotone_vals.get(&val_v)
        && *ms == slot
    {
        let classified = deps
            .iter()
            .map(|&d| classify_join_dep(frame, arena, d))
            .collect();
        let upd = if *is_ow {
            ThetaSlotUpdate::DeterministicOverwrite(classified)
        } else {
            ThetaSlotUpdate::MonotoneJoin(classified)
        };
        slot_updates.insert(slot, upd);
    } else if let Some(&m) = frame.models.get(&val_v) {
        slot_updates.insert(slot, ThetaSlotUpdate::Expr(arena.materialize_arg(m)));
    } else {
        slot_updates.insert(slot, ThetaSlotUpdate::Unknown);
    }
}

fn compute_global_inv_params(th: &ZirThetaInfo) -> FastHashSet<u32> {
    let mut out = FastHashSet::default();
    for j in 0..th.param_count {
        if th.cont_paths.iter().all(|p| p.inv_params.contains(&j)) {
            out.insert(j);
        }
    }
    out
}

fn guard_bounds_counter(
    g: &LinearIneq,
    counter: u32,
    increasing: bool,
    global_inv: &FastHashSet<u32>,
    outer_inv: &FastHashSet<u32>,
) -> bool {
    let is_inv = |v: u32| global_inv.contains(&v) || outer_inv.contains(&v);
    let check = |c: &LinearTerm, o: &LinearTerm| {
        c.var == counter && (c.coeff > Int::zero()) == increasing && is_inv(o.var)
    };
    match g.terms.as_slice() {
        [t] if t.var == counter => (t.coeff > Int::zero()) == increasing,
        [a, b] => check(a, b) || check(b, a),
        _ => false,
    }
}

/// Verifies that every ZIR `Theta` loop across the SCC satisfies the proof
/// obligation claimed by `scc.proof`.
pub(crate) fn verify_proof_thetas(
    scc: &TerminationSccCert,
    facts: &[ZirMemberFacts],
    euler_call_count: usize,
) -> Result<(), TerminationVerifyError> {
    let all_thetas: Vec<&ZirThetaInfo> = facts.iter().flat_map(|f| f.thetas.iter()).collect();
    let total_combinators: usize = facts.iter().map(|f| usize::from(f.has_combinator_op)).sum();
    let has_open_range = facts.iter().any(|f| f.has_open_range);
    let mismatch = |detail| Err(TerminationVerifyError::ZirBindingMismatch { detail });
    match &scc.proof {
        TerminationProofWitness::Acyclic
        | TerminationProofWitness::StructuralDescent { .. }
        | TerminationProofWitness::NumericDescent { .. }
        | TerminationProofWitness::LexicographicRank { .. }
        | TerminationProofWitness::ExplicitMeasure { .. }
            if !all_thetas.is_empty() =>
        {
            return mismatch("non-loop proof witness disagrees with ZIR Theta loop");
        }
        TerminationProofWitness::BoundedLoop { loops } => {
            verify_bounded_loops_match(loops, &all_thetas, 0, has_open_range)?;
        }
        TerminationProofWitness::RecursiveWithLoops { embedded_loops, .. } => {
            verify_bounded_loops_match(
                embedded_loops,
                &all_thetas,
                euler_call_count,
                has_open_range,
            )?;
        }
        TerminationProofWitness::FiniteCombinator { .. } => {
            if has_open_range
                || (total_combinators == 0 && euler_call_count == 0 && all_thetas.is_empty())
            {
                return mismatch("FiniteCombinator disagrees with ZIR ops or open range");
            }
            if !all_thetas
                .iter()
                .all(|th| theta_matches_finite_for(th, false))
            {
                return mismatch("FiniteCombinator ZIR Theta loop lacks grounded finite bound");
            }
        }
        _ => {}
    }
    Ok(())
}

fn find_unused_theta(
    thetas: &[&ZirThetaInfo],
    used: &[bool],
    lw: &LoopWitnessKind,
    has_open_range: bool,
) -> Option<usize> {
    thetas
        .iter()
        .enumerate()
        .find(|(idx, th)| !used[*idx] && theta_matches_loop_witness(th, lw, has_open_range))
        .map(|(idx, _)| idx)
}

fn verify_bounded_loops_match(
    loops: &[LoopWitnessKind],
    thetas: &[&ZirThetaInfo],
    euler_calls: usize,
    has_open_range: bool,
) -> Result<(), TerminationVerifyError> {
    let err = |detail| Err(TerminationVerifyError::ZirBindingMismatch { detail });
    if loops.len() != thetas.len() + euler_calls {
        return err("BoundedLoop witness count disagrees with ZIR Theta loop count");
    }
    let mut used = vec![false; thetas.len()];
    let (mut rem_euler, mut deferred_for) = (euler_calls, 0usize);
    for lw in loops {
        if matches!(lw, LoopWitnessKind::FiniteFor { .. }) {
            if has_open_range {
                return err("BoundedLoop witness not grounded by ZIR Theta progress");
            }
            deferred_for += 1;
            continue;
        }
        let Some(idx) = find_unused_theta(thetas, &used, lw, has_open_range) else {
            return err("BoundedLoop witness not grounded by ZIR Theta progress");
        };
        used[idx] = true;
    }
    let ff = LoopWitnessKind::FiniteFor {
        domain_is_finite: true,
    };
    for _ in 0..deferred_for {
        if let Some(idx) = find_unused_theta(thetas, &used, &ff, false) {
            used[idx] = true;
        } else if rem_euler > 0 {
            rem_euler -= 1;
        } else {
            return err("BoundedLoop witness not grounded by ZIR Theta progress");
        }
    }
    Ok(())
}

fn theta_matches_loop_witness(
    th: &ZirThetaInfo,
    lw: &LoopWitnessKind,
    has_open_range: bool,
) -> bool {
    !th.path_overflow
        && match lw {
            LoopWitnessKind::FiniteFor { domain_is_finite } => {
                *domain_is_finite && theta_matches_finite_for(th, has_open_range)
            }
            LoopWitnessKind::NumericVariant { witness, .. } => {
                theta_matches_numeric_variant(th, witness)
            }
            LoopWitnessKind::FiniteFix { .. } => theta_matches_finite_fix(th),
        }
}

fn theta_matches_finite_for(th: &ZirThetaInfo, has_open_range: bool) -> bool {
    if th.path_overflow || has_open_range {
        return false;
    }
    if th.cont_paths.is_empty() {
        return true;
    }
    let global_inv = compute_global_inv_params(th);
    for counter in 0..th.param_count {
        for increasing in [true, false] {
            let all_ok = th.cont_paths.iter().all(|path| {
                let Some(ThetaSlotUpdate::Expr(FlatArg::Affine(map, delta))) =
                    path.slot_updates.get(&ThetaSlot::Param(counter))
                else {
                    return false;
                };
                map.len() == 1
                    && map.get(&counter) == Some(&Int::one())
                    && !delta.is_zero()
                    && ((*delta > Int::zero()) == increasing)
                    && path.cont_guards.iter().any(|g| {
                        guard_bounds_counter(
                            g,
                            counter,
                            increasing,
                            &global_inv,
                            &path.outer_inv_vars,
                        )
                    })
            });
            if all_ok {
                return true;
            }
        }
    }
    false
}

fn deps_invariant(deps: &[JoinDep], global_inv: &FastHashSet<u32>) -> bool {
    deps.iter().all(|d| match d {
        JoinDep::OuterOrConst => true,
        JoinDep::Param(p) => global_inv.contains(p),
        JoinDep::NonInvariant => false,
    })
}

fn slot_is_invariant(path: &ThetaContPath, slot: ThetaSlot) -> bool {
    match path.slot_updates.get(&slot) {
        Some(ThetaSlotUpdate::Invariant) => true,
        None => matches!(
            slot,
            ThetaSlot::ArraySlot { param, .. } if path.preserved_arr_params.contains(&param)
        ),
        _ => false,
    }
}

fn theta_matches_finite_fix(th: &ZirThetaInfo) -> bool {
    if th.path_overflow {
        return false;
    }
    if th.cont_paths.is_empty() {
        return true;
    }
    let global_inv = compute_global_inv_params(th);
    th.cont_paths.iter().enumerate().all(|(idx, path)| {
        path.cont_fix_stops
            .iter()
            .any(|&slot| match path.slot_updates.get(&slot) {
                Some(ThetaSlotUpdate::MonotoneJoin(deps)) if deps_invariant(deps, &global_inv) => {
                    th.cont_paths.iter().all(|other| {
                        slot_is_invariant(other, slot)
                            || matches!(
                                other.slot_updates.get(&slot),
                                Some(ThetaSlotUpdate::MonotoneJoin(d)) if deps_invariant(d, &global_inv)
                            )
                    })
                }
                Some(ThetaSlotUpdate::DeterministicOverwrite(deps))
                    if deps_invariant(deps, &global_inv) =>
                {
                    th.cont_paths
                        .iter()
                        .enumerate()
                        .all(|(j, other)| j == idx || slot_is_invariant(other, slot))
                }
                _ => false,
            })
    })
}

fn theta_matches_numeric_variant(th: &ZirThetaInfo, witness: &NumericEdgeWitness) -> bool {
    if th.path_overflow {
        return false;
    }
    if th.cont_paths.is_empty() {
        return true;
    }
    let (floor_w, step_w) = match witness {
        NumericEdgeWitness::LinearDecrease {
            floor, decrease, ..
        }
        | NumericEdgeWitness::ConstantHalving {
            floor, decrease, ..
        } => (floor, decrease),
        NumericEdgeWitness::WeakNonIncrease { .. } => return false,
    };
    let mut cand_slots: Vec<ThetaSlot> = th.cont_paths[0].slot_updates.keys().copied().collect();
    let mut seen_slots: FastHashSet<ThetaSlot> = cand_slots.iter().copied().collect();
    for j in 0..th.param_count {
        let s = ThetaSlot::Param(j);
        if seen_slots.insert(s) {
            cand_slots.push(s);
        }
    }
    cand_slots.into_iter().any(|slot| {
        th.cont_paths.iter().all(|path| {
            let Some(&var) = path.slot_var.get(&slot) else {
                return false;
            };
            let mut allowed = project_slot_guards(&path.cont_guards, var);
            if !premises_grounded(floor_w, &allowed) {
                return false;
            }
            let Some(ThetaSlotUpdate::Expr(upd)) = path.slot_updates.get(&slot) else {
                return false;
            };
            push_slot_arg_ineqs(var, upd, &mut allowed);
            premises_grounded(step_w, &allowed)
        })
    })
}

fn premises_grounded(witness: &LinearObligationWitness, allowed: &[LinearIneq]) -> bool {
    let mut best: FastHashMap<&[LinearTerm], &Int> =
        FastHashMap::with_capacity_and_hasher(allowed.len(), Default::default());
    for g in allowed {
        best.entry(g.terms.as_slice())
            .and_modify(|cur| {
                if g.bound < **cur {
                    *cur = &g.bound;
                }
            })
            .or_insert(&g.bound);
    }
    witness.cert.steps.iter().all(|step| match step {
        FarkasStep::Premise(id) => witness
            .problem
            .premises
            .get(*id as usize)
            .is_some_and(|p| best.get(p.terms.as_slice()).is_some_and(|b| **b <= p.bound)),
        _ => true,
    })
}
