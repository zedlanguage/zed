//! Record and struct field-ordering and identity validation helpers for
//! [`crate::match_sound`].

use zed_intern::SymId;
use zed_syntax::ast::{AstArena, Pat, PatField, PatId};
use zed_types::{
    Carrier, MatchTracker, PatArena, PatNode, TypeArena, TypeId, TypeNode, is_subtype,
    narrow_union_type, project_record_field,
};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::match_pat::LoweredArmPat;
use crate::match_sound::{PatGuardPlan, is_active_subpat, refuse_pat};

/// Fast-path `O(fields)` record validation when `tracker` is in discriminated
/// record mode (avoids materializing an `O(n)` remaining union on every arm).
pub(crate) fn try_fast_record_arm(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    tracker: &MatchTracker,
    pats: &PatArena,
    lowered: &LoweredArmPat,
    arm_pat: PatId,
    work: &mut Vec<(PatId, TypeId)>,
) -> bool {
    let Some((disc_field, variants)) = tracker.fast_record_variants() else {
        return false;
    };
    if matches!(inputs.ast.pat(arm_pat), Some(Pat::Wild | Pat::Name(_))) {
        return true;
    }
    let Some(Pat::Record(fields) | Pat::Ctor { fields, .. }) = inputs.ast.pat(arm_pat) else {
        return false;
    };
    let Some((disc_idx, tag)) = find_bare_disc_field(inputs.ast, fields, disc_field) else {
        if variants.len() == 1
            && let Some(&only_ty) = variants.values().next()
        {
            work.push((arm_pat, only_ty));
            return true;
        }
        return false;
    };
    let Some(&variant_ty) = variants.get(&tag) else {
        return true;
    };
    let struct_ty = lowered_record_struct_ty(pats, lowered, arm_pat);
    let mut ordered = vec![disc_idx];
    let cur = narrow_record_fields_iter(
        env,
        inputs,
        pats,
        lowered,
        fields,
        variant_ty,
        Some(disc_idx),
        &mut ordered,
        work,
    );
    verify_record_fields_and_struct(env, inputs, arm_pat, fields, struct_ty, cur, false, ordered);
    true
}

fn find_bare_disc_field(
    ast: &AstArena,
    fields: &[PatField],
    disc_field: SymId,
) -> Option<(usize, SymId)> {
    for (idx, f) in fields.iter().enumerate() {
        if f.name == disc_field
            && let Some(sub) = f.pat
            && let Some(Pat::Atom {
                name,
                fields: af,
                positional: ap,
            }) = ast.pat(sub)
            && af.is_empty()
            && ap.is_empty()
        {
            return Some((idx, *name));
        }
    }
    None
}

/// Validates a `Pat::Record`, `Pat::Ctor`, or named-field `Pat::Atom` against
/// `cur_ty`, checking carrier isolation, dependency-ordered field presence, and
/// struct identity.
#[expect(
    clippy::too_many_arguments,
    reason = "record/struct pattern soundness check isolates record carrier and delegates field ordering and verification"
)]
pub(crate) fn check_record_node(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pats: &PatArena,
    lowered: &LoweredArmPat,
    pid: PatId,
    fields: &[PatField],
    struct_ty: Option<TypeId>,
    cur_ty: TypeId,
    work: &mut Vec<(PatId, TypeId)>,
) {
    let rec_any = env.arena.any_struct;
    let rec_ty = narrow_union_type(&mut env.arena, cur_ty, rec_any).unwrap_or(env.arena.never);
    if rec_ty == env.arena.never {
        return;
    }
    let carriers = env.arena.carriers(cur_ty);
    if !carriers
        .diff(Carrier::Struct.mask().union(Carrier::Atom.mask()))
        .is_empty()
    {
        refuse_pat(
            env,
            inputs,
            pid,
            "record/struct pattern cannot be distinguished from non-record non-atom values",
            cur_ty,
        );
        return;
    }
    let guard_not_atom = carriers.contains(Carrier::Atom);
    let mut ordered = Vec::new();
    let cur = narrow_record_fields_iter(
        env,
        inputs,
        pats,
        lowered,
        fields,
        rec_ty,
        None,
        &mut ordered,
        work,
    );
    verify_record_fields_and_struct(
        env,
        inputs,
        pid,
        fields,
        struct_ty,
        cur,
        guard_not_atom,
        ordered,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "fixed-point field narrowing loop computes dependency order of guaranteed active fields"
)]
fn narrow_record_fields_iter(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pats: &PatArena,
    lowered: &LoweredArmPat,
    fields: &[PatField],
    mut cur: TypeId,
    seed_disc_idx: Option<usize>,
    ordered: &mut Vec<usize>,
    work: &mut Vec<(PatId, TypeId)>,
) -> TypeId {
    let mut tested = vec![false; fields.len()];
    if let Some(didx) = seed_disc_idx {
        tested[didx] = true;
    }
    loop {
        let mut progressed = false;
        for pass in 0..2 {
            for (idx, f) in fields.iter().enumerate() {
                if tested[idx] {
                    continue;
                }
                let Some(sub) = f.pat else {
                    continue;
                };
                if !is_active_subpat(inputs.ast, sub)
                    || (pass == 0) != is_discriminating_leaf(inputs.ast, sub)
                    || !field_guaranteed(&mut env.arena, cur, f.name)
                {
                    continue;
                }
                let fty = project_record_field(&mut env.arena, cur, f.name);
                work.push((sub, fty));
                if let Some(&sub_idx) = lowered.ast_to_pat.get(&sub) {
                    let (acc, _) = pats.pat_types(&mut env.arena, sub_idx);
                    let filt = env.arena.record([(f.name, acc)]);
                    cur = narrow_union_type(&mut env.arena, cur, filt).unwrap_or(cur);
                }
                tested[idx] = true;
                ordered.push(idx);
                progressed = true;
            }
        }
        if !progressed {
            break;
        }
    }
    cur
}

#[expect(
    clippy::too_many_arguments,
    reason = "post-narrowing verification checks field presence, struct identity, and records PatGuardPlan"
)]
fn verify_record_fields_and_struct(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pid: PatId,
    fields: &[PatField],
    struct_ty: Option<TypeId>,
    cur: TypeId,
    guard_not_atom: bool,
    ordered: Vec<usize>,
) {
    let known_struct_fields = struct_ty.and_then(|st| match env.arena.get(st) {
        Some(TypeNode::Record(fs)) => Some(fs.fields.clone()),
        _ => None,
    });
    for f in fields {
        if let Some(ref sfs) = known_struct_fields
            && sfs.binary_search_by_key(&f.name, |rf| rf.name).is_err()
        {
            continue;
        }
        if !field_guaranteed(&mut env.arena, cur, f.name) {
            let fname = inputs.interner.resolve(f.name).unwrap_or("?");
            refuse_pat(
                env,
                inputs,
                pid,
                &format!(
                    "field `{fname}` is not guaranteed present without a discriminating field test"
                ),
                cur,
            );
            return;
        }
    }
    if let Some(st) = struct_ty
        && is_subtype(&env.arena, cur, st) != Ok(true)
    {
        refuse_pat(
            env,
            inputs,
            pid,
            "tested fields do not prove the value matches this struct type",
            cur,
        );
        return;
    }
    if guard_not_atom || !ordered.is_empty() {
        env.pat_guard_plans.insert(
            pid,
            PatGuardPlan {
                guard_not_atom,
                active_field_order: ordered,
                undiscriminated: false,
            },
        );
    }
}

fn field_guaranteed(arena: &mut TypeArena, rec_ty: TypeId, name: SymId) -> bool {
    if let Some(TypeNode::Record(fs)) = arena.get(rec_ty) {
        return fs.fields.binary_search_by_key(&name, |rf| rf.name).is_ok();
    }
    let req = arena.record([(name, arena.any)]);
    is_subtype(arena, rec_ty, req) == Ok(true)
}

pub(crate) fn lowered_record_struct_ty(
    pats: &PatArena,
    lowered: &LoweredArmPat,
    pid: PatId,
) -> Option<TypeId> {
    let &pidx = lowered.ast_to_pat.get(&pid)?;
    match pats.get(pidx) {
        Some(PatNode::Record { struct_ty, .. }) => *struct_ty,
        _ => None,
    }
}

fn is_discriminating_leaf(ast: &AstArena, pid: PatId) -> bool {
    matches!(
        ast.pat(pid),
        Some(
            Pat::Bool(_)
                | Pat::Int { .. }
                | Pat::Float { .. }
                | Pat::Rat { .. }
                | Pat::String(_)
                | Pat::Range { .. }
                | Pat::Atom { .. }
        )
    )
}
