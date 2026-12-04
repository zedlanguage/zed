//! Deterministic reference evaluator for dynamic RVSDG-keyed `PatchPlan` /
//! `SplicePlan` batches (`F-15`), providing bit-exact parity against
//! [`crate::patch_interp::eval_lowered_dynamic_patch_zir`].

use std::collections::BTreeMap;

use crate::patch::{PatchEditKind, PatchOpKind, PatchPlan, PatchTargetKind};
use crate::patch_dynamic::{DynamicDeltaEntry, DynamicPatchSpec};
use crate::patch_eval::{
    PATCH_EVAL_ATOM_OVERFLOW, PatchEvalAtoms, PatchEvalInput, PatchEvalResult, PatchEvalVal,
};
use crate::patch_validate::{PatchPlanError, validate_patch_plan};

/// Reference evaluator for dynamic RVSDG-keyed `PatchPlan` / `SplicePlan`
/// batches, providing exact bit-for-bit parity against lowered ZIR drivers.
pub fn eval_dynamic_patch_plan<F>(
    plan: &PatchPlan,
    input: &PatchEvalInput,
    delta: &[DynamicDeltaEntry],
    mut update_fn: F,
    atoms: PatchEvalAtoms,
) -> Result<PatchEvalResult, PatchPlanError>
where
    F: FnMut(i64, i64) -> PatchEvalVal,
{
    eval_dynamic_patch_plan_dyn(plan, input, delta, &mut update_fn, atoms)
}

fn eval_dynamic_patch_plan_dyn(
    plan: &PatchPlan,
    input: &PatchEvalInput,
    delta: &[DynamicDeltaEntry],
    update_fn: &mut dyn FnMut(i64, i64) -> PatchEvalVal,
    atoms: PatchEvalAtoms,
) -> Result<PatchEvalResult, PatchPlanError> {
    validate_patch_plan(plan)?;
    let Some(spec) = plan.dynamic_delta else {
        return Err(PatchPlanError::InvalidDynamicPatch {
            reason: "eval_dynamic_patch_plan requires dynamic_delta = Some(...)",
        });
    };
    if let Some(max) = spec.max_dynamic_edits
        && (delta.len() as u64) > max
    {
        return Err(PatchPlanError::InvalidDynamicPatch {
            reason: "runtime delta length exceeds declared max_dynamic_edits",
        });
    }
    match (plan.op_kind, plan.target_kind, input) {
        (PatchOpKind::Patch, PatchTargetKind::Map, PatchEvalInput::Map(m)) => Ok(
            PatchEvalResult::Map(eval_dyn_map(m, delta, plan, &spec, update_fn, atoms)),
        ),
        (op, PatchTargetKind::RankArray, PatchEvalInput::RankArray(xs)) => {
            Ok(eval_dyn_rank(xs, delta, op, plan, &spec, update_fn, atoms))
        }
        (op, PatchTargetKind::Seq, PatchEvalInput::Seq(seq)) => {
            Ok(eval_dyn_seq(seq, delta, op, plan, &spec, update_fn, atoms))
        }
        _ => Err(PatchPlanError::Eval {
            reason: "unsupported target kind or mismatched input for dynamic patch evaluation",
        }),
    }
}

fn eval_dyn_map(
    base: &BTreeMap<i64, PatchEvalVal>,
    delta: &[DynamicDeltaEntry],
    plan: &PatchPlan,
    spec: &DynamicPatchSpec,
    update_fn: &mut dyn FnMut(i64, i64) -> PatchEvalVal,
    atoms: PatchEvalAtoms,
) -> BTreeMap<i64, PatchEvalVal> {
    let mut cur = base.clone();
    for entry in delta {
        match entry.kind {
            PatchEditKind::Set => {
                cur.insert(entry.key, PatchEvalVal::Int(entry.value));
            }
            PatchEditKind::Insert if spec.may_contain_insert => {
                match cur.get(&entry.key).copied() {
                    None => {
                        cur.insert(entry.key, PatchEvalVal::Int(entry.value));
                    }
                    Some(PatchEvalVal::Atom(_)) => {}
                    Some(PatchEvalVal::Int(_)) if plan.domain_prune.may_emit_exists => {
                        cur.insert(entry.key, PatchEvalVal::Atom(atoms.exists));
                    }
                    Some(PatchEvalVal::Int(_)) => {}
                }
            }
            PatchEditKind::Delete if spec.may_contain_delete => {
                match cur.get(&entry.key).copied() {
                    Some(PatchEvalVal::Int(_)) => {
                        cur.remove(&entry.key);
                    }
                    Some(PatchEvalVal::Atom(_)) => {}
                    None if plan.domain_prune.may_emit_missing => {
                        cur.insert(entry.key, PatchEvalVal::Atom(atoms.missing));
                    }
                    None => {}
                }
            }
            PatchEditKind::Update if spec.may_contain_update => {
                match cur.get(&entry.key).copied() {
                    Some(PatchEvalVal::Int(old)) => {
                        cur.insert(
                            entry.key,
                            apply_dyn_update(spec, old, entry.value, update_fn),
                        );
                    }
                    Some(PatchEvalVal::Atom(_)) => {}
                    None if plan.domain_prune.may_emit_missing => {
                        cur.insert(entry.key, PatchEvalVal::Atom(atoms.missing));
                    }
                    None => {}
                }
            }
            _ => {}
        }
    }
    cur
}

fn eval_dyn_rank(
    base: &[PatchEvalVal],
    delta: &[DynamicDeltaEntry],
    op: PatchOpKind,
    plan: &PatchPlan,
    spec: &DynamicPatchSpec,
    update_fn: &mut dyn FnMut(i64, i64) -> PatchEvalVal,
    atoms: PatchEvalAtoms,
) -> PatchEvalResult {
    let mut cur = base.to_vec();
    for entry in delta {
        let len = cur.len() as i64;
        let in_bounds = if op == PatchOpKind::Splice && entry.kind == PatchEditKind::Insert {
            entry.key >= 0 && entry.key <= len
        } else {
            entry.key >= 0 && entry.key < len
        };
        if !in_bounds {
            if plan.domain_prune.may_emit_oob {
                return PatchEvalResult::OutOfBounds(atoms.out_of_bounds);
            }
            continue;
        }
        let idx = entry.key as usize;
        match entry.kind {
            PatchEditKind::Set => cur[idx] = PatchEvalVal::Int(entry.value),
            PatchEditKind::Insert if op == PatchOpKind::Splice && spec.may_contain_insert => {
                cur.insert(idx, PatchEvalVal::Int(entry.value));
            }
            PatchEditKind::Delete if op == PatchOpKind::Splice && spec.may_contain_delete => {
                if !matches!(cur[idx], PatchEvalVal::Atom(_)) {
                    cur.remove(idx);
                }
            }
            PatchEditKind::Update if spec.may_contain_update => {
                if let PatchEvalVal::Int(old) = cur[idx] {
                    cur[idx] = apply_dyn_update(spec, old, entry.value, update_fn);
                }
            }
            _ => {}
        }
    }
    PatchEvalResult::RankArray(cur)
}

fn eval_dyn_seq(
    base: &[(i64, PatchEvalVal)],
    delta: &[DynamicDeltaEntry],
    op: PatchOpKind,
    plan: &PatchPlan,
    spec: &DynamicPatchSpec,
    update_fn: &mut dyn FnMut(i64, i64) -> PatchEvalVal,
    atoms: PatchEvalAtoms,
) -> PatchEvalResult {
    let mut cur = base.to_vec();
    for entry in delta {
        let pos_opt = cur.iter().position(|&(k, _)| k == entry.key);
        match pos_opt {
            Some(pos) => match entry.kind {
                PatchEditKind::Set => cur[pos] = (entry.key, PatchEvalVal::Int(entry.value)),
                PatchEditKind::Insert if op == PatchOpKind::Splice && spec.may_contain_insert => {
                    cur.insert(pos, (entry.key, PatchEvalVal::Int(entry.value)));
                }
                PatchEditKind::Delete if spec.may_contain_delete => {
                    if !matches!(cur[pos].1, PatchEvalVal::Atom(_)) {
                        cur.remove(pos);
                    }
                }
                PatchEditKind::Update if spec.may_contain_update => {
                    if let PatchEvalVal::Int(old) = cur[pos].1 {
                        cur[pos].1 = apply_dyn_update(spec, old, entry.value, update_fn);
                    }
                }
                _ => {}
            },
            None => {
                if op == PatchOpKind::Splice {
                    if plan.domain_prune.may_emit_missing {
                        return PatchEvalResult::MissingOrigin(atoms.missing);
                    }
                    continue;
                }
                match entry.kind {
                    PatchEditKind::Set => cur.push((entry.key, PatchEvalVal::Int(entry.value))),
                    PatchEditKind::Delete
                        if spec.may_contain_delete && plan.domain_prune.may_emit_missing =>
                    {
                        cur.push((entry.key, PatchEvalVal::Atom(atoms.missing)));
                    }
                    PatchEditKind::Update
                        if spec.may_contain_update && plan.domain_prune.may_emit_missing =>
                    {
                        cur.push((entry.key, PatchEvalVal::Atom(atoms.missing)));
                    }
                    _ => {}
                }
            }
        }
    }
    PatchEvalResult::Seq(cur)
}

fn apply_dyn_update(
    spec: &DynamicPatchSpec,
    old: i64,
    payload: i64,
    update_fn: &mut dyn FnMut(i64, i64) -> PatchEvalVal,
) -> PatchEvalVal {
    if spec.update_lambda.is_some() {
        update_fn(old, payload)
    } else {
        old.checked_add(payload).map_or(
            PatchEvalVal::Atom(PATCH_EVAL_ATOM_OVERFLOW),
            PatchEvalVal::Int,
        )
    }
}
