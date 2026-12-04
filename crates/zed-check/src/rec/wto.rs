//! Mutual-recursion function & binding SCC typing via Bourdoncle Weak
//! Topological Ordering (`zed_ds::bourdoncle_wto_all`) and deterministic
//! domain/type widening (`R4-02a/rec-scc`).
//!
//! Acyclic singletons stay on the exact zero-overhead single-pass fast path.
//! Cyclic SCCs with unannotated return/binding types run iterative WTO
//! fixpoint widening inside transactional [`crate::tx::TrialTx`] scopes so
//! intermediate iterations never leak spurious diagnostics, followed by a
//! clean final checking/narrowing pass.

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, WtoElem, bourdoncle_wto_all};
use zed_resolve::DefId;
use zed_syntax::ast::{Decl, DeclId};
use zed_types::{TypeId, is_subtype};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::infer_decl::check_top_decl;
use crate::infer_decl::order::{DeclScc, invalidate_overload_cache, order_top_decls_sccs};

use super::FnSccInfo;
use super::widen::widen_type;

/// Exact unrolling steps before deterministic widening engages at WTO heads.
const UNROLL_STEPS: usize = 2;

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
    let wto = build_scc_wto(scc.decl_indices.len(), &scc.local_edges);
    let wto_heads = collect_wto_head_defs(&wto, &members_meta);

    if !has_unannotated {
        for &idx in &scc.decl_indices {
            check_top_decl(env, inputs, top_decls[idx]);
        }
        record_fn_scc_info(env, &members_meta, wto_heads, 1, false);
        return;
    }

    let mut state = WtoState {
        cur_tys: init_unannotated_bottoms(env, inputs, &members_meta),
        head_rounds: vec![0usize; members_meta.len()],
        total_iters: 0,
        widened: false,
    };

    run_wto_fixpoint(env, inputs, &wto, &members_meta, &mut state);
    run_final_narrowing_pass(
        env,
        inputs,
        &members_meta,
        &state.cur_tys,
        &mut state.widened,
    );
    record_fn_scc_info(
        env,
        &members_meta,
        wto_heads,
        state.total_iters.max(1),
        state.widened,
    );
}

#[derive(Clone, Copy)]
struct SccMember {
    decl_id: DeclId,
    def_id: Option<DefId>,
    is_callable: bool,
    is_unannotated: bool,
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

/// Builds the intra-SCC dataflow graph (`callee -> caller` so updated callee
/// return types flow forward into callers) and computes its Bourdoncle WTO.
fn build_scc_wto(k: usize, local_edges: &[(usize, usize)]) -> Vec<WtoElem> {
    let mut gb = DiGraphBuilder::with_nodes(k);
    for &(caller, callee) in local_edges {
        if caller < k && callee < k {
            gb.add_edge(DsNodeId(callee as u32), DsNodeId(caller as u32));
        }
    }
    bourdoncle_wto_all(&gb.build())
}

fn collect_wto_head_defs(wto: &[WtoElem], members: &[SccMember]) -> Vec<DefId> {
    let mut heads = Vec::new();
    let mut stack: Vec<&WtoElem> = wto.iter().rev().collect();
    while let Some(elem) = stack.pop() {
        if let WtoElem::Component { head, body } = elem {
            if let Some(def_id) = members.get(head.index()).and_then(|m| m.def_id) {
                heads.push(def_id);
            }
            for child in body.iter().rev() {
                stack.push(child);
            }
        }
    }
    heads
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

fn install_member_type(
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

struct CompFrame<'a> {
    head: usize,
    body: &'a [WtoElem],
    next_child: usize,
    changed_in_round: bool,
    ever_changed: bool,
}

struct WtoState {
    cur_tys: Vec<TypeId>,
    head_rounds: Vec<usize>,
    total_iters: usize,
    widened: bool,
}

/// Strictly iterative Bourdoncle WTO fixpoint driver (zero native recursion).
fn run_wto_fixpoint(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    wto: &[WtoElem],
    members: &[SccMember],
    state: &mut WtoState,
) {
    let mut top_idx = 0usize;
    let mut stack: Vec<CompFrame<'_>> = Vec::new();

    loop {
        let next_elem = if let Some(frame) = stack.last_mut() {
            if frame.next_child < frame.body.len() {
                let elem = &frame.body[frame.next_child];
                frame.next_child += 1;
                Some((elem, true))
            } else {
                step_comp_end(env, inputs, members, &mut stack, state);
                continue;
            }
        } else if top_idx < wto.len() {
            let elem = &wto[top_idx];
            top_idx += 1;
            Some((elem, false))
        } else {
            break;
        };

        if let Some((elem, in_comp)) = next_elem {
            match elem {
                WtoElem::Vertex(v) => {
                    if !in_comp {
                        state.total_iters += 1;
                    }
                    let ch = eval_and_update_member(env, inputs, members, v.index(), false, state);
                    if ch && let Some(parent) = stack.last_mut() {
                        parent.changed_in_round = true;
                        parent.ever_changed = true;
                    }
                }
                WtoElem::Component { head, body } => {
                    let h = head.index();
                    state.total_iters += 1;
                    let ch = eval_and_update_member(env, inputs, members, h, true, state);
                    stack.push(CompFrame {
                        head: h,
                        body,
                        next_child: 0,
                        changed_in_round: ch,
                        ever_changed: ch,
                    });
                }
            }
        }
    }
}

fn step_comp_end(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    members: &[SccMember],
    stack: &mut Vec<CompFrame<'_>>,
    state: &mut WtoState,
) {
    if let Some(frame) = stack.last_mut() {
        let h = frame.head;
        if frame.changed_in_round {
            state.total_iters += 1;
            let ch = eval_and_update_member(env, inputs, members, h, true, state);
            frame.next_child = 0;
            frame.changed_in_round = ch;
            frame.ever_changed |= ch;
        } else {
            let any_ch = frame.ever_changed;
            stack.pop();
            if any_ch && let Some(parent) = stack.last_mut() {
                parent.changed_in_round = true;
                parent.ever_changed = true;
            }
        }
    }
}

fn read_member_ty(env: &TypeEnv, member: SccMember, def_id: DefId) -> Option<TypeId> {
    if member.is_callable {
        env.fn_sigs.get(&def_id).map(|s| s.ret_ty)
    } else {
        env.def_types.get(def_id).copied()
    }
}

fn eval_and_update_member(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    members: &[SccMember],
    idx: usize,
    is_head: bool,
    state: &mut WtoState,
) -> bool {
    let Some(&member) = members.get(idx) else {
        return false;
    };
    let Some(def_id) = member.def_id.filter(|_| member.is_unannotated) else {
        return false;
    };
    let prev = state.cur_tys[idx];
    let saved_ret = env.fn_sigs.get(&def_id).map(|s| s.ret_ty);
    let mark = env.begin_tx();
    check_top_decl(env, inputs, member.decl_id);
    let computed = read_member_ty(env, member, def_id).unwrap_or(env.arena.never);
    env.rollback_tx(mark);
    if let Some(orig) = saved_ret
        && let Some(sig) = env.fn_sigs.get_mut(&def_id)
    {
        sig.ret_ty = orig;
    }

    if is_subtype(&env.arena, computed, prev).unwrap_or(false) {
        return false;
    }

    let round = state.head_rounds[idx];
    let next = if prev == env.arena.never {
        computed
    } else if is_head && round >= UNROLL_STEPS {
        state.widened = true;
        widen_type(&mut env.arena, prev, computed, round - UNROLL_STEPS)
    } else {
        env.arena.union([prev, computed])
    };
    state.head_rounds[idx] = round + 1;
    if is_subtype(&env.arena, next, prev).unwrap_or(false) {
        return false;
    }
    state.cur_tys[idx] = next;
    install_member_type(env, inputs, member, def_id, next);
    true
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
                if m.is_unannotated
                    && let Some(def_id) = m.def_id
                {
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
        if m.is_unannotated
            && let Some(def_id) = m.def_id
        {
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
mod tests {
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_resolve::{DefId, resolve_unit};
    use zed_span::FileId;
    use zed_syntax::parse_module;
    use zed_types::is_subtype;

    use super::{collect_scc_members, init_unannotated_bottoms, run_final_narrowing_pass};
    use crate::{env::TypeEnv, infer::CheckInputs, standard_prelude_with_collections};

    #[test]
    fn final_narrowing_pass_widens_underapproximated_candidate() {
        let src = "cond: bool;\ngrow = if cond { 42 } else { grow + 1 };";
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let mut env = TypeEnv::new(&resolved, &mut interner);
        if let Some(c_def) = resolved.decl_def(parsed.top_decls[0]) {
            env.set_def_type(c_def, env.arena.bool_ty);
        }
        let inputs = CheckInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            source: Some(src),
        };
        let members = collect_scc_members(&inputs, &parsed.top_decls, &[1]);
        let bottoms = init_unannotated_bottoms(&mut env, &inputs, &members);
        let mut widened = false;
        run_final_narrowing_pass(&mut env, &inputs, &members, &bottoms, &mut widened);
        assert!(widened);
        let got = env
            .def_types
            .get(members[0].def_id.unwrap_or(DefId(0)))
            .copied();
        let i42 = env.arena.int_singleton(Int::from(42i64));
        assert!(is_subtype(&env.arena, i42, got.unwrap_or(env.arena.never)).unwrap_or(false));
    }
}
