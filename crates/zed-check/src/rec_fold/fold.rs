//! Structural recursive `.fold(alg)` and mutual `.fold(Expr: fe, Stmt: fs)`
//! checking (`design/04-01 §5.3`).

use zed_diag::DiagDoc;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_types::{TypeId, extract_atoms, format_type, is_fold_eligible, is_subtype, without_atoms};

use crate::calls::{CallSite, ResolvedCallArg};
use crate::calls_match::{collect_arrow_arms, union_with_atoms};
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::index::{ReceiverTarget, decl_name};
use super::layer::compute_member_layer;
use super::{
    E_REC_FOLD_ALG_MISMATCH, E_REC_FOLD_INELIGIBLE, E_REC_FOLD_MISSING_MEMBER, RecFoldMemberAlg,
    RecFoldPlan, split_loose_atoms,
};

#[derive(Clone, Copy)]
struct MemberSlot {
    def_id: Option<DefId>,
    name: Option<SymId>,
}

struct ExtractedAlg {
    arg_idx: usize,
    param_ty: TypeId,
    ret_ty: TypeId,
    pure_ret_ty: TypeId,
    alg_atoms: TypeId,
    ret_atoms: TypeId,
}

/// Checks single or mutually recursive `.fold(...)` on a recursive receiver.
pub(crate) fn check_rec_fold(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    target: &ReceiverTarget,
    args: &[ResolvedCallArg],
    recv_atoms: TypeId,
    pure_recv: TypeId,
) -> TypeId {
    if let Err(reason) = verify_fold_eligibility(env, inputs, target, pure_recv) {
        push_constrained_diag(
            env,
            inputs.interner,
            DiagDoc::error(E_REC_FOLD_INELIGIBLE, site.span, reason),
        );
        return recv_atoms;
    }

    let members = collect_scc_members(env, inputs, target);
    let call_args = &args[1..];
    let Some(matched_arg_idxs) = match_member_algebras(env, inputs, site.span, &members, call_args)
    else {
        return recv_atoms;
    };

    let Some(extracted) = extract_all_algebras(env, inputs, &members, call_args, &matched_arg_idxs)
    else {
        return recv_atoms;
    };

    let target_slot = target
        .def_id
        .and_then(|d| members.iter().position(|m| m.def_id == Some(d)))
        .unwrap_or(0);

    let Some((member_algs, all_atoms, any_failure_atom)) = verify_member_layers(
        env, inputs, target, &members, &extracted, call_args, recv_atoms, pure_recv,
    ) else {
        return recv_atoms;
    };

    let target_ret = extracted[target_slot].ret_ty;
    let bubbled_atoms = env.arena.union(all_atoms);
    let final_ret = union_with_atoms(&mut env.arena, target_ret, bubbled_atoms);
    let scc_members = members.iter().filter_map(|m| m.def_id).collect();
    env.rec_fold.fold_plans.insert(
        site.call_id,
        RecFoldPlan {
            target_def: target.def_id,
            target_name: target.name,
            scc_members,
            member_algs,
            result_ty: final_ret,
            structurally_terminating: true,
            parallel_independent_children: !any_failure_atom,
            fused_from_map: target.from_map_expr,
            span: site.span,
        },
    );
    final_ret
}

#[expect(
    clippy::too_many_arguments,
    reason = "layer verification checks every SCC member against its extracted fold algebra"
)]
fn verify_member_layers(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    target: &ReceiverTarget,
    members: &[MemberSlot],
    extracted: &[ExtractedAlg],
    call_args: &[ResolvedCallArg],
    recv_atoms: TypeId,
    pure_recv: TypeId,
) -> Option<(Vec<RecFoldMemberAlg>, Vec<TypeId>, bool)> {
    let full_results: Vec<TypeId> = extracted.iter().map(|a| a.ret_ty).collect();
    let pure_results: Vec<TypeId> = extracted.iter().map(|a| a.pure_ret_ty).collect();
    let member_defs: Vec<Option<DefId>> = members.iter().map(|m| m.def_id).collect();
    let mut member_algs = Vec::with_capacity(members.len());
    let mut all_atoms = vec![recv_atoms];
    let mut member_ret_atoms: Vec<TypeId> = Vec::new();
    let mut any_failure_atom = recv_atoms != env.arena.never;
    let mut any_accepts_pure = false;

    for (idx, (&member, alg)) in members.iter().zip(extracted.iter()).enumerate() {
        let layer_full = compute_member_layer(
            env,
            inputs,
            target,
            &member_defs,
            idx,
            &full_results,
            pure_recv,
        );
        let layer_pure = compute_member_layer(
            env,
            inputs,
            target,
            &member_defs,
            idx,
            &pure_results,
            pure_recv,
        );
        let accepts_full = is_subtype(&env.arena, layer_full, alg.param_ty).unwrap_or(false);
        let accepts_pure =
            !accepts_full && is_subtype(&env.arena, layer_pure, alg.param_ty).unwrap_or(false);
        if !accepts_full && !accepts_pure {
            emit_alg_mismatch(
                env,
                inputs,
                member.name,
                layer_full,
                alg.param_ty,
                call_args[alg.arg_idx].span,
            );
            return None;
        }
        if accepts_pure {
            any_accepts_pure = true;
        }
        if alg.alg_atoms != env.arena.never {
            any_failure_atom = true;
            all_atoms.push(alg.alg_atoms);
        }
        if alg.ret_atoms != env.arena.never {
            any_failure_atom = true;
            member_ret_atoms.push(alg.ret_atoms);
        }
        let chosen_layer = if accepts_full { layer_full } else { layer_pure };
        member_algs.push(RecFoldMemberAlg {
            def_id: member.def_id,
            name: member.name,
            layer_ty: chosen_layer,
            alg_param_ty: alg.param_ty,
            result_ty: alg.ret_ty,
        });
    }
    if any_accepts_pure {
        all_atoms.extend(member_ret_atoms);
    }
    Some((member_algs, all_atoms, any_failure_atom))
}

fn verify_fold_eligibility(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    target: &ReceiverTarget,
    pure_recv: TypeId,
) -> Result<(), String> {
    if let Some(scc_idx) = target.scc_idx
        && let Some(scc) = env.rec.type_sccs.get(scc_idx)
    {
        if scc.fold_eligible {
            return Ok(());
        }
        let label = target
            .name
            .and_then(|s| inputs.interner.resolve(s))
            .unwrap_or("recursive type");
        if scc.has_negative_occurrence {
            return Err(format!(
                "`{label}` is not eligible for `.fold`: recursive type appears in a negative (contravariant) position"
            ));
        }
        return Err(format!(
            "`{label}` is not eligible for `.fold`: recursive occurrences must appear exclusively in value positions (never in keys, sets, function parameters, or complements)"
        ));
    }
    if env.arena.contains_mu(pure_recv) {
        if is_fold_eligible(&env.arena, pure_recv) {
            return Ok(());
        }
        return Err(
            "recursive type is not eligible for `.fold`: recursive occurrences must appear exclusively in value positions"
                .to_owned(),
        );
    }
    let ty_s = format_type(&env.arena, inputs.interner, pure_recv);
    Err(format!(
        "type `{ty_s}` is not a regular recursive type eligible for `.fold`"
    ))
}

fn collect_scc_members(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    target: &ReceiverTarget,
) -> Vec<MemberSlot> {
    if let Some(scc_idx) = target.scc_idx
        && let Some(scc) = env.rec.type_sccs.get(scc_idx)
    {
        return scc
            .members
            .iter()
            .map(|&def_id| {
                let name = env
                    .rec_fold
                    .index
                    .decl_by_def
                    .get(&def_id)
                    .and_then(|&d| decl_name(inputs.ast, d));
                MemberSlot {
                    def_id: Some(def_id),
                    name,
                }
            })
            .collect();
    }
    vec![MemberSlot {
        def_id: target.def_id,
        name: target.name,
    }]
}

fn match_member_algebras(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    span: Span,
    members: &[MemberSlot],
    call_args: &[ResolvedCallArg],
) -> Option<Vec<usize>> {
    if members.len() == 1 {
        return match_single_member_algebra(env, inputs, span, members[0], call_args);
    }
    let mut assigned: Vec<Option<usize>> = vec![None; members.len()];
    for (arg_idx, arg) in call_args.iter().enumerate() {
        let Some(lbl) = arg.label else {
            push_constrained_diag(
                env,
                inputs.interner,
                DiagDoc::error(
                    E_REC_FOLD_MISSING_MEMBER,
                    arg.span,
                    "mutually recursive `.fold` requires one named algebra per SCC member (e.g. `Expr: fe, Stmt: fs`)",
                ),
            );
            return None;
        };
        let Some(slot) = members.iter().position(|m| m.name == Some(lbl)) else {
            let lname = inputs.interner.resolve(lbl).unwrap_or("?");
            push_constrained_diag(
                env,
                inputs.interner,
                DiagDoc::error(
                    E_REC_FOLD_MISSING_MEMBER,
                    arg.span,
                    format!("unknown recursive group member `{lname}` in `.fold`"),
                ),
            );
            return None;
        };
        if assigned[slot].is_some() {
            let lname = inputs.interner.resolve(lbl).unwrap_or("?");
            push_constrained_diag(
                env,
                inputs.interner,
                DiagDoc::error(
                    E_REC_FOLD_MISSING_MEMBER,
                    arg.span,
                    format!("duplicate fold algebra supplied for recursive member `{lname}`"),
                ),
            );
            return None;
        }
        assigned[slot] = Some(arg_idx);
    }
    let missing: Vec<&str> = members
        .iter()
        .zip(assigned.iter())
        .filter(|(_, slot)| slot.is_none())
        .map(|(m, _)| {
            m.name
                .and_then(|s| inputs.interner.resolve(s))
                .unwrap_or("?")
        })
        .collect();
    if !missing.is_empty() {
        push_constrained_diag(
            env,
            inputs.interner,
            DiagDoc::error(
                E_REC_FOLD_MISSING_MEMBER,
                span,
                format!(
                    "mutually recursive `.fold` is missing algebra(s) for member(s): {}",
                    missing.join(", ")
                ),
            ),
        );
        return None;
    }
    Some(assigned.into_iter().map(|s| s.unwrap_or(0)).collect())
}

fn match_single_member_algebra(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    span: Span,
    member: MemberSlot,
    call_args: &[ResolvedCallArg],
) -> Option<Vec<usize>> {
    let mname = member
        .name
        .and_then(|s| inputs.interner.resolve(s))
        .unwrap_or("recursive type");
    if call_args.len() != 1 {
        push_constrained_diag(
            env,
            inputs.interner,
            DiagDoc::error(
                E_REC_FOLD_MISSING_MEMBER,
                span,
                format!(
                    "`.fold` on `{mname}` expects 1 algebra argument, found {}",
                    call_args.len()
                ),
            ),
        );
        return None;
    }
    if let Some(lbl) = call_args[0].label
        && member.name != Some(lbl)
    {
        let lname = inputs.interner.resolve(lbl).unwrap_or("?");
        push_constrained_diag(
            env,
            inputs.interner,
            DiagDoc::error(
                E_REC_FOLD_MISSING_MEMBER,
                call_args[0].span,
                format!("`.fold` algebra label `{lname}` does not match recursive type `{mname}`"),
            ),
        );
        return None;
    }
    Some(vec![0])
}

fn extract_all_algebras(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    members: &[MemberSlot],
    call_args: &[ResolvedCallArg],
    matched_arg_idxs: &[usize],
) -> Option<Vec<ExtractedAlg>> {
    let mut out = Vec::with_capacity(members.len());
    for (&member, &arg_idx) in members.iter().zip(matched_arg_idxs.iter()) {
        let arg = call_args[arg_idx];
        let alg_atoms = extract_atoms(&mut env.arena, arg.ty);
        let pure_alg = without_atoms(&mut env.arena, arg.ty);
        let arms = collect_arrow_arms(&env.arena, pure_alg);
        let unary: Vec<(TypeId, TypeId)> = arms
            .into_iter()
            .filter_map(|(params, ret)| (params.len() == 1).then_some((params[0], ret)))
            .collect();
        if unary.is_empty() {
            let mname = member
                .name
                .and_then(|s| inputs.interner.resolve(s))
                .unwrap_or("recursive type");
            let found_s = format_type(&env.arena, inputs.interner, pure_alg);
            push_constrained_diag(
                env,
                inputs.interner,
                DiagDoc::error(
                    E_REC_FOLD_ALG_MISMATCH,
                    arg.span,
                    format!(
                        "`.fold` algebra for `{mname}` must be a unary function `layer({mname}, R) -> R`, found `{found_s}`"
                    ),
                ),
            );
            return None;
        }
        let param_ty = env.arena.union(unary.iter().map(|&(p, _)| p));
        let ret_ty = env.arena.union(unary.iter().map(|&(_, r)| r));
        let (pure_ret_ty, ret_atoms) = split_loose_atoms(&mut env.arena, ret_ty);
        out.push(ExtractedAlg {
            arg_idx,
            param_ty,
            ret_ty,
            pure_ret_ty,
            alg_atoms,
            ret_atoms,
        });
    }
    Some(out)
}

fn emit_alg_mismatch(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    member_name: Option<SymId>,
    expected_layer: TypeId,
    found_param: TypeId,
    span: Span,
) {
    let mname = member_name
        .and_then(|s| inputs.interner.resolve(s))
        .unwrap_or("recursive type");
    let exp_s = format_type(&env.arena, inputs.interner, expected_layer);
    let found_s = format_type(&env.arena, inputs.interner, found_param);
    push_constrained_diag(
        env,
        inputs.interner,
        DiagDoc::error(
            E_REC_FOLD_ALG_MISMATCH,
            span,
            format!(
                "`.fold` algebra for `{mname}` expects layer `{exp_s}`, but algebra parameter accepts only `{found_s}`"
            ),
        ),
    );
}
