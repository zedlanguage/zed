//! Mutual-recursion function & binding SCC typing via Bourdoncle Weak
//! Topological Ordering (`zed_ds::bourdoncle_wto_all`) and deterministic
//! domain/type widening (`R4-02a/rec-scc`).
//!
//! Acyclic singletons stay on the exact zero-overhead single-pass fast path.
//! Cyclic SCCs with unannotated return/binding types run iterative WTO
//! fixpoint widening inside transactional [`crate::tx::TrialTx`] scopes so
//! intermediate iterations never leak spurious diagnostics, followed by a
//! clean final checking/narrowing pass.

use zed_ds::{DiGraph, WtoElem, bourdoncle_wto_all};
use zed_resolve::DefId;
use zed_syntax::ast::{Decl, DeclId};
use zed_types::{TypeId, is_subtype};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::infer_decl::check_top_decl;
use crate::infer_decl::order::{
    DeclScc, build_scc_digraph, collect_wto_head_indices, emit_value_cycle_diag,
    invalidate_overload_cache, is_value_bind_decl, order_top_decls_sccs,
};

use super::FnSccInfo;
use super::widen::widen_type;
use super::wto_bridge::solve_scc_types_via_wto;

/// Checks all top-level declarations in callee-first Tarjan SCC order.
pub(crate) fn check_ordered_decl_sccs(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
) {
    let sccs = order_top_decls_sccs(inputs.ast, top_decls, inputs.resolved);
    for scc in &sccs {
        if !scc.is_recursive {
            for &idx in &scc.decl_indices {
                check_top_decl(env, inputs, top_decls[idx]);
            }
            continue;
        }
        if scc
            .decl_indices
            .iter()
            .any(|&idx| is_value_bind_decl(inputs.ast, top_decls[idx]))
        {
            emit_value_cycle_diag(env, inputs, top_decls, scc);
            continue;
        }
        check_recursive_decl_scc(env, inputs, top_decls, scc);
    }
}

fn check_recursive_decl_scc(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
    scc: &DeclScc,
) {
    let members_meta = collect_scc_members(inputs, top_decls, &scc.decl_indices);
    let has_unannotated = members_meta.iter().any(|m| m.is_unannotated);
    let scc_graph = build_scc_digraph(scc.decl_indices.len(), &scc.local_edges);
    let wto = bourdoncle_wto_all(&scc_graph);
    let wto_heads: Vec<DefId> = collect_wto_head_indices(&wto)
        .into_iter()
        .filter_map(|idx| members_meta.get(idx).and_then(|m| m.def_id))
        .collect();

    if !has_unannotated {
        for &idx in &scc.decl_indices {
            check_top_decl(env, inputs, top_decls[idx]);
        }
        record_fn_scc_info(env, &members_meta, wto_heads, 1, false);
        return;
    }

    let _ = init_unannotated_bottoms(env, inputs, &members_meta);
    let mut outcome = solve_scc_types_via_wto(env, inputs, &scc_graph, &wto, &members_meta);
    run_final_narrowing_pass(
        env,
        inputs,
        &members_meta,
        &outcome.types,
        &mut outcome.widened,
    );
    record_fn_scc_info(
        env,
        &members_meta,
        wto_heads,
        outcome.iterations.max(1),
        outcome.widened,
    );
}

/// Infers converged post-fixpoint return types for a recursive callable SCC
/// (`scc_decls` aligned `1:1` with `scc_graph` and `wto`) via Bourdoncle WTO
/// inside transactional `TrialTx` scopes, installing the converged signatures
/// into `env` without emitting diagnostics.
pub fn infer_recursive_fn_scc_wto(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    scc_decls: &[DeclId],
    scc_graph: &DiGraph,
    wto: &[WtoElem],
) {
    let indices: Vec<usize> = (0..scc_decls.len()).collect();
    let members_meta = collect_scc_members(inputs, scc_decls, &indices);
    let wto_heads: Vec<DefId> = collect_wto_head_indices(wto)
        .into_iter()
        .filter_map(|idx| members_meta.get(idx).and_then(|m| m.def_id))
        .collect();
    if !members_meta.iter().any(|m| m.is_unannotated) {
        record_fn_scc_info(env, &members_meta, wto_heads, 1, false);
        return;
    }
    let _ = init_unannotated_bottoms(env, inputs, &members_meta);
    let outcome = solve_scc_types_via_wto(env, inputs, scc_graph, wto, &members_meta);
    for (i, &m) in members_meta.iter().enumerate() {
        if let Some(def_id) = m.def_id.filter(|_| m.is_unannotated)
            && let Some(&ty) = outcome.types.get(i)
        {
            install_member_type(env, inputs, m, def_id, ty);
        }
    }
    record_fn_scc_info(
        env,
        &members_meta,
        wto_heads,
        outcome.iterations.max(1),
        outcome.widened,
    );
}

#[derive(Clone, Copy)]
pub(super) struct SccMember {
    pub(super) decl_id: DeclId,
    pub(super) def_id: Option<DefId>,
    pub(super) is_callable: bool,
    pub(super) is_unannotated: bool,
}

fn collect_scc_members(
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
    decl_indices: &[usize],
) -> Vec<SccMember> {
    decl_indices
        .iter()
        .map(|&idx| {
            let raw_id = top_decls[idx];
            let mut inner = raw_id;
            while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(inner) {
                inner = *decl;
            }
            let (is_callable, is_unannotated) = match inputs.ast.decl(inner) {
                Some(Decl::Function { ret_ty, .. } | Decl::Method { ret_ty, .. }) => {
                    (true, ret_ty.is_none())
                }
                Some(Decl::Bind { ty, .. }) => (false, ty.is_none()),
                _ => (false, false),
            };
            SccMember {
                decl_id: raw_id,
                def_id: inputs.resolved.decl_def(inner),
                is_callable,
                is_unannotated,
            }
        })
        .collect()
}

fn init_unannotated_bottoms(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    members: &[SccMember],
) -> Vec<TypeId> {
    let mut cur = vec![env.arena.any; members.len()];
    for (i, &m) in members.iter().enumerate() {
        if let Some(def_id) = m.def_id.filter(|_| m.is_unannotated) {
            cur[i] = env.arena.never;
            install_member_type(env, inputs, m, def_id, env.arena.never);
        }
    }
    cur
}

pub(super) fn install_member_type(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    member: SccMember,
    def_id: DefId,
    new_ty: TypeId,
) {
    if member.is_callable
        && let Some(sig) = env.fn_sigs.get_mut(&def_id)
    {
        let changed = sig.ret_ty != new_ty;
        sig.ret_ty = new_ty;
        let ptys: Vec<TypeId> = sig.params.iter().map(|p| p.ty).collect();
        let fn_ty = env.arena.func(ptys, new_ty);
        env.set_def_type(def_id, fn_ty);
        if changed && !env.overload_set_tys.is_empty() {
            invalidate_overload_cache(env, inputs.resolved, def_id);
        }
    } else if !member.is_callable {
        env.set_def_type(def_id, new_ty);
    }
}

pub(super) fn read_member_ty(env: &TypeEnv, member: SccMember, def_id: DefId) -> Option<TypeId> {
    if member.is_callable {
        env.fn_sigs.get(&def_id).map(|s| s.ret_ty)
    } else {
        env.def_types.get(def_id).copied()
    }
}

/// Runs one clean checking pass at a verified post-fixpoint so diagnostics,
/// `expr_types`, `selected_calls`, and narrowed types are emitted once with
/// zero order-dependent drift, widening monotonically if any rechecked body
/// exceeds its candidate type (`rechecked_ty <: candidate`).
fn run_final_narrowing_pass(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    members: &[SccMember],
    stabilized: &[TypeId],
    widened: &mut bool,
) {
    let mut candidate: Vec<TypeId> = stabilized.to_vec();
    let mut step = 0usize;
    loop {
        let mark = env.begin_tx();
        let (narrowed_out, all_sound) = check_against_candidate(env, inputs, members, &candidate);
        if all_sound {
            env.commit_tx(mark);
            for (i, &m) in members.iter().enumerate() {
                if let Some(def_id) = m.def_id.filter(|_| m.is_unannotated) {
                    let publish_ty = if step == 0 {
                        narrowed_out[i].unwrap_or(candidate[i])
                    } else {
                        candidate[i]
                    };
                    install_member_type(env, inputs, m, def_id, publish_ty);
                }
            }
            return;
        }
        env.rollback_tx(mark);
        *widened = true;
        widen_unsound_candidates(env, inputs, members, &narrowed_out, &mut candidate, step);
        step += 1;
    }
}

fn check_against_candidate(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    members: &[SccMember],
    candidate: &[TypeId],
) -> (Vec<Option<TypeId>>, bool) {
    let mut narrowed_out: Vec<Option<TypeId>> = vec![None; members.len()];
    let mut all_sound = true;
    for (i, &m) in members.iter().enumerate() {
        check_top_decl(env, inputs, m.decl_id);
        if let Some(def_id) = m.def_id.filter(|_| m.is_unannotated) {
            let got = read_member_ty(env, m, def_id);
            if let Some(final_ty) = got
                && !is_subtype(&env.arena, final_ty, candidate[i]).unwrap_or(false)
            {
                all_sound = false;
            }
            narrowed_out[i] = got;
            install_member_type(env, inputs, m, def_id, candidate[i]);
        }
    }
    (narrowed_out, all_sound)
}

fn widen_unsound_candidates(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    members: &[SccMember],
    narrowed_out: &[Option<TypeId>],
    candidate: &mut [TypeId],
    step: usize,
) {
    let widen_round = step.saturating_sub(1);
    for (i, &m) in members.iter().enumerate() {
        let Some(def_id) = m.def_id.filter(|_| m.is_unannotated) else {
            continue;
        };
        if let Some(final_ty) = narrowed_out[i]
            && !is_subtype(&env.arena, final_ty, candidate[i]).unwrap_or(false)
        {
            let joined = env.arena.union([candidate[i], final_ty]);
            candidate[i] = if step == 0 {
                joined
            } else {
                widen_type(&mut env.arena, candidate[i], joined, widen_round)
            };
        }
        install_member_type(env, inputs, m, def_id, candidate[i]);
    }
}

fn record_fn_scc_info(
    env: &mut TypeEnv,
    members: &[SccMember],
    wto_heads: Vec<DefId>,
    wto_iterations: usize,
    widened: bool,
) {
    let mut def_ids: Vec<DefId> = members.iter().filter_map(|m| m.def_id).collect();
    def_ids.sort_unstable();
    def_ids.dedup();
    env.rec.fn_sccs.push(FnSccInfo {
        members: def_ids,
        is_recursive: true,
        wto_heads,
        wto_iterations,
        widened,
    });
}

#[cfg(test)]
#[path = "wto_tests.rs"]
mod tests;
