//! Bridge connecting `zed-check`'s mutual-recursion SCC type inference to
//! [`zed_domains::wto_solver`] (`R1-02a/wto-solver`).
//!
//! Eliminates duplicated WTO worklist iteration in `zed-check` by implementing
//! [`zed_domains::WtoCtxLattice`] directly over `TypeId` handles inside
//! [`TypeEnv`], preserving `O(|V| + |E|)` iterative traversal and `O(1)`
//! incremental signature installation on state updates.

use zed_domains::{WtoConfig, WtoCtxLattice, solve_precomputed_wto_with_ctx};
use zed_ds::{DiGraph, NodeId, WtoElem};
use zed_num::Int;
use zed_types::{TypeId, is_subtype};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::infer_decl::check_top_decl;

use super::widen::widen_type;
use super::wto::{SccMember, install_member_type, read_member_ty};

/// Exact unrolling steps before deterministic widening engages at WTO heads.
const UNROLL_STEPS: usize = 2;

/// Lattice slot representing one recursive SCC member's inferred type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct RecTypeSlot(pub(super) TypeId);

/// Borrowed context threaded through [`solve_precomputed_wto_with_ctx`].
pub(super) struct RecWtoCtx<'a, 'b> {
    pub(super) env: &'a mut TypeEnv,
    pub(super) inputs: &'a CheckInputs<'b>,
    pub(super) members: &'a [SccMember],
}

impl WtoCtxLattice<RecWtoCtx<'_, '_>> for RecTypeSlot {
    fn bottom(ctx: &mut RecWtoCtx<'_, '_>) -> Self {
        Self(ctx.env.arena.never)
    }

    fn is_leq(&self, other: &Self, ctx: &mut RecWtoCtx<'_, '_>) -> bool {
        is_subtype(&ctx.env.arena, self.0, other.0).unwrap_or(false)
    }

    fn join(&self, other: &Self, ctx: &mut RecWtoCtx<'_, '_>) -> Self {
        if self.0 == ctx.env.arena.never {
            return *other;
        }
        if is_subtype(&ctx.env.arena, other.0, self.0).unwrap_or(false) {
            return *self;
        }
        Self(ctx.env.arena.union([self.0, other.0]))
    }

    fn widen_with(
        &self,
        next: &Self,
        _landmarks: &[Int],
        widen_round: usize,
        ctx: &mut RecWtoCtx<'_, '_>,
    ) -> Self {
        Self(widen_type(&mut ctx.env.arena, self.0, next.0, widen_round))
    }

    fn on_update(node: NodeId, val: &Self, ctx: &mut RecWtoCtx<'_, '_>) {
        if let Some(&member) = ctx.members.get(node.index())
            && let Some(def_id) = member.def_id.filter(|_| member.is_unannotated)
        {
            install_member_type(ctx.env, ctx.inputs, member, def_id, val.0);
        }
    }
}

/// Converged result returned by [`solve_scc_types_via_wto`].
pub(super) struct RecWtoOutcome {
    pub(super) types: Vec<TypeId>,
    pub(super) iterations: usize,
    pub(super) widened: bool,
}

/// Solves a recursive declaration SCC's return/binding types using
/// [`zed_domains::solve_precomputed_wto_with_ctx`] over `scc_graph` and `wto`.
pub(super) fn solve_scc_types_via_wto(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    scc_graph: &DiGraph,
    wto: &[WtoElem],
    members: &[SccMember],
) -> RecWtoOutcome {
    let config = WtoConfig::new()
        .with_widen_delay(UNROLL_STEPS)
        .with_narrowing(false);
    let mut ctx = RecWtoCtx {
        env,
        inputs,
        members,
    };
    let report = solve_precomputed_wto_with_ctx::<RecTypeSlot, _, _>(
        scc_graph,
        wto,
        &mut ctx,
        &config,
        |node, _preds, states, c| eval_member_transfer(c, node.index(), states[node.index()]),
    );
    let types = report.states.into_iter().map(|slot| slot.0).collect();
    RecWtoOutcome {
        types,
        iterations: (report.evaluations as usize).max(1),
        widened: report.widenings > 0,
    }
}

fn eval_member_transfer(ctx: &mut RecWtoCtx<'_, '_>, idx: usize, prev: RecTypeSlot) -> RecTypeSlot {
    let (member, def_id) = match ctx.members.get(idx).copied() {
        Some(
            m @ SccMember {
                is_unannotated: true,
                def_id: Some(d),
                ..
            },
        ) => (m, d),
        _ => return RecTypeSlot(ctx.env.arena.any),
    };
    let saved_ret = ctx.env.fn_sigs.get(&def_id).map(|s| s.ret_ty);
    let mark = ctx.env.begin_tx();
    check_top_decl(ctx.env, ctx.inputs, member.decl_id);
    let computed = read_member_ty(ctx.env, member, def_id).unwrap_or(ctx.env.arena.never);
    ctx.env.rollback_tx(mark);
    if let Some(orig) = saved_ret
        && let Some(sig) = ctx.env.fn_sigs.get_mut(&def_id)
    {
        sig.ret_ty = orig;
    }

    if prev.0 == ctx.env.arena.never {
        return RecTypeSlot(computed);
    }
    if is_subtype(&ctx.env.arena, computed, prev.0).unwrap_or(false) {
        return prev;
    }
    RecTypeSlot(ctx.env.arena.union([prev.0, computed]))
}
