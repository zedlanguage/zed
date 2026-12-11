//! Runtime-distinguishability validation and shared guard-plan construction
//! for `match` patterns (`R2-02`).
//!
//! Ensures what every `match` arm claims to cover and narrow matches what ZIR
//! and `KernelOracle` actually test at runtime: record, struct, tuple, and
//! range patterns never silently project missing fields or misclassify
//! undiscriminated union variants.

use zed_span::Span;
use zed_syntax::ast::{AstArena, Pat, PatField, PatId};
use zed_types::{
    Carrier, MatchTracker, PatArena, TypeId, TypeNode, is_subtype, narrow_union_type,
    project_atom_payload, project_tuple_elem,
};

use crate::atom_fields::AtomFieldSlotPlan;
use crate::diag::undiscriminated_pat_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::match_or::FlatAtomUnionIndex;
use crate::match_pat::LoweredArmPat;
use crate::match_sound_rec::{check_record_node, lowered_record_struct_ty, try_fast_record_arm};

/// Runtime guard and field-ordering plan attached to a pattern node during
/// checking and consumed identically by ZIR and `KernelOracle` lowering.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct PatGuardPlan {
    /// Guard with `!IsAnyAtom(scrut)` before testing or projecting this pattern.
    pub(crate) guard_not_atom: bool,
    /// Active (non-trivial) field indices in sound dependency order.
    pub(crate) active_field_order: Vec<usize>,
    /// Pattern requires a runtime shape/type test unavailable in ZIR/Kernel.
    pub(crate) undiscriminated: bool,
}

impl PatGuardPlan {
    fn not_atom() -> Self {
        Self {
            guard_not_atom: true,
            active_field_order: Vec::new(),
            undiscriminated: false,
        }
    }

    fn refused() -> Self {
        Self {
            guard_not_atom: false,
            active_field_order: Vec::new(),
            undiscriminated: true,
        }
    }
}

/// Validates that every record, struct, tuple, and range node inside `arm_pat`
/// can be soundly distinguished at runtime from the pre-arm residue in
/// `tracker`, recording [`PatGuardPlan`] entries on `env`.
pub(crate) fn check_arm_pat_soundness(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    tracker: &MatchTracker,
    pats: &PatArena,
    lowered: &LoweredArmPat,
    arm_pat: PatId,
) {
    if fast_scalar_pat_is_sound(inputs.ast, tracker, arm_pat) {
        return;
    }
    let mut work: Vec<(PatId, TypeId)> = Vec::new();
    let mut atom_index: Option<FlatAtomUnionIndex> = None;
    if !try_fast_record_arm(env, inputs, tracker, pats, lowered, arm_pat, &mut work) {
        let rem_ty = tracker.remaining_type(&mut env.arena);
        if matches!(inputs.ast.pat(arm_pat), Some(Pat::Or(_))) {
            atom_index = FlatAtomUnionIndex::try_build(&env.arena, rem_ty);
        }
        work.push((arm_pat, rem_ty));
    }
    while let Some((pid, cur_ty)) = work.pop() {
        if cur_ty != env.arena.never {
            check_pat_node(
                env,
                inputs,
                pats,
                lowered,
                atom_index.as_ref(),
                pid,
                cur_ty,
                &mut work,
            );
        }
    }
}

fn fast_scalar_pat_is_sound(ast: &AstArena, tracker: &MatchTracker, arm_pat: PatId) -> bool {
    let Some(carrier) = tracker.fast_scalar_carrier() else {
        return false;
    };
    match carrier {
        Carrier::Atom => is_bare_atom_or_wild(ast, arm_pat),
        Carrier::Int => matches!(
            ast.pat(arm_pat),
            Some(Pat::Int { .. } | Pat::Range { .. } | Pat::Wild | Pat::Name(_))
        ),
        Carrier::F64 | Carrier::F32 | Carrier::F16 | Carrier::Bf16 => matches!(
            ast.pat(arm_pat),
            Some(Pat::Float { .. } | Pat::Wild | Pat::Name(_))
        ),
        _ => false,
    }
}

fn is_bare_atom_or_wild(ast: &AstArena, root: PatId) -> bool {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        match ast.pat(pid) {
            Some(Pat::Wild | Pat::Name(_) | Pat::Error) => {}
            Some(Pat::Atom {
                fields, positional, ..
            }) if fields.is_empty() && positional.is_empty() => {}
            Some(Pat::Or(alts)) => stack.extend(alts.iter().copied()),
            _ => return false,
        }
    }
    true
}

#[expect(
    clippy::too_many_arguments,
    reason = "pattern soundness visitor threads env, AST inputs, lowered maps, optional atom index, and worklist"
)]
fn check_pat_node(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pats: &PatArena,
    lowered: &LoweredArmPat,
    atom_index: Option<&FlatAtomUnionIndex>,
    pid: PatId,
    cur_ty: TypeId,
    work: &mut Vec<(PatId, TypeId)>,
) {
    let Some(pat) = inputs.ast.pat(pid) else {
        return;
    };
    match pat {
        Pat::Wild | Pat::Name(_) | Pat::Error | Pat::Is { .. } | Pat::List { .. } => {}
        Pat::Or(alts) => {
            if crate::interval_set::extract_or_pat_spec(inputs.ast, inputs.interner, alts).is_some()
            {
                return;
            }
            for &alt in alts.iter().rev() {
                work.push((alt, cur_ty));
            }
        }
        Pat::Atom {
            name,
            positional,
            fields,
        } => check_atom_node(
            env,
            inputs,
            pats,
            lowered,
            atom_index,
            (pid, *name, cur_ty),
            (positional, fields),
            work,
        ),
        Pat::Range { .. } => check_range_node(env, inputs, pid, cur_ty),
        Pat::Tuple(items) if items.is_empty() => check_scalar_lit_guard(env, pid, pat, cur_ty),
        Pat::Tuple(items) => {
            check_tuple_node(env, inputs, pats, lowered, pid, items, cur_ty, work);
        }
        Pat::Record(fields) => {
            check_record_node(env, inputs, pats, lowered, pid, fields, None, cur_ty, work);
        }
        Pat::Ctor { fields, .. } => {
            let struct_ty = lowered_record_struct_ty(pats, lowered, pid);
            check_record_node(
                env, inputs, pats, lowered, pid, fields, struct_ty, cur_ty, work,
            );
        }
        lit => check_scalar_lit_guard(env, pid, lit, cur_ty),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "atom pattern soundness dispatcher threads env, inputs, lowered maps, atom index, and worklist"
)]
fn check_atom_node(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pats: &PatArena,
    lowered: &LoweredArmPat,
    atom_index: Option<&FlatAtomUnionIndex>,
    (pid, name, cur_ty): (PatId, zed_intern::SymId, TypeId),
    (positional, fields): (&[PatId], &[PatField]),
    work: &mut Vec<(PatId, TypeId)>,
) {
    let pay_ty = match atom_index {
        Some(idx) if idx.source_ty() == cur_ty => idx.project_payload(&mut env.arena, name),
        _ => project_atom_payload(&mut env.arena, cur_ty, name),
    };
    if pay_ty == env.arena.never {
        return;
    }
    if !fields.is_empty() {
        if let Some(plan) = env.atom_fields.pat_slot_plan(pid).cloned() {
            check_atom_field_slots(
                env,
                inputs,
                pats,
                lowered,
                pid,
                (fields, &plan, pay_ty),
                work,
            );
        } else {
            check_record_node(env, inputs, pats, lowered, pid, fields, None, pay_ty, work);
        }
    } else if positional.len() == 1 {
        work.push((positional[0], pay_ty));
    } else if positional.len() > 1 {
        if pay_ty == env.arena.any {
            for &sub in positional.iter().rev() {
                work.push((sub, pay_ty));
            }
        } else {
            check_tuple_node(env, inputs, pats, lowered, pid, positional, pay_ty, work);
        }
    }
}

fn check_range_node(env: &mut TypeEnv, inputs: &CheckInputs<'_>, pid: PatId, cur_ty: TypeId) {
    let carriers = env.arena.carriers(cur_ty);
    if !carriers.contains(Carrier::Int) {
        return;
    }
    let allowed = Carrier::Int.mask().union(Carrier::Atom.mask());
    if !carriers.diff(allowed).is_empty() {
        refuse_pat(
            env,
            inputs,
            pid,
            "integer range pattern cannot be distinguished from non-integer non-atom values",
            cur_ty,
        );
    } else if carriers.contains(Carrier::Atom) {
        env.pat_guard_plans.insert(pid, PatGuardPlan::not_atom());
    }
}

fn check_scalar_lit_guard(env: &mut TypeEnv, pid: PatId, pat: &Pat, cur_ty: TypeId) {
    let is_scalar = matches!(
        pat,
        Pat::Bool(_) | Pat::Int { .. } | Pat::Rat { .. } | Pat::String(_) | Pat::Float { .. }
    ) || matches!(pat, Pat::Tuple(items) if items.is_empty());
    if !is_scalar {
        return;
    }
    let carriers = env.arena.carriers(cur_ty);
    if carriers.contains(Carrier::Atom) {
        env.pat_guard_plans.insert(pid, PatGuardPlan::not_atom());
    }
}

fn validate_tuple_carrier_arity(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pid: PatId,
    arity: usize,
    cur_ty: TypeId,
) -> Option<TypeId> {
    let carriers = env.arena.carriers(cur_ty);
    if !carriers.contains(Carrier::Tuple) {
        return None;
    }
    if !carriers
        .diff(Carrier::Tuple.mask().union(Carrier::Atom.mask()))
        .is_empty()
    {
        refuse_pat(
            env,
            inputs,
            pid,
            "tuple pattern cannot be distinguished from non-tuple non-atom values",
            cur_ty,
        );
        return None;
    }
    let has_atom = carriers.contains(Carrier::Atom);
    let tup_ty = if has_atom {
        let not_atom = env.arena.neg(env.arena.any_atom);
        narrow_union_type(&mut env.arena, cur_ty, not_atom).unwrap_or(env.arena.never)
    } else {
        cur_ty
    };
    if tup_ty == env.arena.never {
        return None;
    }
    let shape = env.arena.tuple(vec![env.arena.any; arity]);
    if is_subtype(&env.arena, tup_ty, shape) != Ok(true) {
        refuse_pat(
            env,
            inputs,
            pid,
            "tuple pattern length cannot be distinguished dynamically across mixed tuple arities",
            tup_ty,
        );
        return None;
    }
    if has_atom {
        env.pat_guard_plans.insert(pid, PatGuardPlan::not_atom());
    }
    Some(tup_ty)
}

#[expect(
    clippy::too_many_arguments,
    reason = "tuple pattern soundness check validates carrier, arity, and progressive element narrowing"
)]
fn check_tuple_node(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pats: &PatArena,
    lowered: &LoweredArmPat,
    pid: PatId,
    items: &[PatId],
    cur_ty: TypeId,
    work: &mut Vec<(PatId, TypeId)>,
) {
    let Some(tup_ty) = validate_tuple_carrier_arity(env, inputs, pid, items.len(), cur_ty) else {
        return;
    };
    if let Some(TypeNode::Tuple(elems)) = env.arena.get(tup_ty).cloned() {
        for (&sub, &ety) in items.iter().zip(elems.iter()).rev() {
            work.push((sub, ety));
        }
        return;
    }
    let mut cur = tup_ty;
    for (idx, &sub) in items.iter().enumerate() {
        let ety = project_tuple_elem(&mut env.arena, cur, items.len(), idx);
        work.push((sub, ety));
        if is_active_subpat(inputs.ast, sub)
            && let Some(&sub_idx) = lowered.ast_to_pat.get(&sub)
        {
            let (acc, _) = pats.pat_types(&mut env.arena, sub_idx);
            let mut mask = vec![env.arena.any; items.len()];
            mask[idx] = acc;
            let filter = env.arena.tuple(mask);
            cur = narrow_union_type(&mut env.arena, cur, filter).unwrap_or(cur);
        }
    }
}

fn check_atom_field_slots(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pats: &PatArena,
    lowered: &LoweredArmPat,
    pid: PatId,
    (fields, plan, pay_ty): (&[PatField], &AtomFieldSlotPlan, TypeId),
    work: &mut Vec<(PatId, TypeId)>,
) {
    if plan.total_arity == 1 {
        if let Some(sub) = fields.first().and_then(|f| f.pat) {
            work.push((sub, pay_ty));
        }
        return;
    }
    if pay_ty == env.arena.any {
        for f in fields.iter().rev() {
            if let Some(sub) = f.pat {
                work.push((sub, pay_ty));
            }
        }
        return;
    }
    let Some(mut cur) = validate_tuple_carrier_arity(env, inputs, pid, plan.total_arity, pay_ty)
    else {
        return;
    };
    for (f, &slot) in fields.iter().zip(&plan.field_slots) {
        let Some(sub) = f.pat else {
            continue;
        };
        let ety = project_tuple_elem(&mut env.arena, cur, plan.total_arity, slot);
        work.push((sub, ety));
        if is_active_subpat(inputs.ast, sub)
            && let Some(&sub_idx) = lowered.ast_to_pat.get(&sub)
        {
            let (acc, _) = pats.pat_types(&mut env.arena, sub_idx);
            let mut mask = vec![env.arena.any; plan.total_arity];
            mask[slot] = acc;
            let filter = env.arena.tuple(mask);
            cur = narrow_union_type(&mut env.arena, cur, filter).unwrap_or(cur);
        }
    }
}

pub(crate) fn is_active_subpat(ast: &AstArena, pid: PatId) -> bool {
    !matches!(ast.pat(pid), Some(Pat::Wild | Pat::Name(_) | Pat::Error))
}

pub(crate) fn refuse_pat(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pid: PatId,
    reason: &str,
    rem_ty: TypeId,
) {
    let span = inputs.ast.pat_span(pid).unwrap_or(Span::synthetic());
    env.push_diag(undiscriminated_pat_diag(
        &env.arena,
        inputs.interner,
        span,
        reason,
        rem_ty,
    ));
    env.pat_guard_plans.insert(pid, PatGuardPlan::refused());
}
