//! Lazy one-by-one `while`/`until` guard chain stepping, barrier `Gamma`
//! descriptors, and packed array state helpers backing [`crate::elab::lower_gen_loop_ops`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::block_elab::stdio_push::{ensure_and_collect_ports, seed_region_ports};
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, pop_val};
use crate::elab::lower_gen::unpacked::{init_unpacked_theta_body, open_unpacked_outer_gamma};
use crate::elab::lower_gen::{GenFrameKind, GenLowerFrame, GenLowerState};
use crate::elab::lower_gen_body::{LoopAdvance, LoopLowerState, LoopStage, advance_loop_theta};
use crate::elab::lower_gen_loop_ops::push_pre_while_step;
use crate::elab::lower_gen_parse::bind_loop_scope_vars;

pub(crate) struct CheckpointGammaOpen {
    pub(crate) parent: RegionId,
    pub(crate) pred: ValueId,
    pub(crate) fwd: Vec<ValueId>,
    pub(crate) br_zero: RegionId,
    pub(crate) br_run: RegionId,
    pub(crate) run_params: Vec<ValueId>,
}

pub(crate) struct BarrierGammaFrame {
    pub(crate) parent: RegionId,
    pub(crate) brk_pred: ValueId,
    pub(crate) fwd: Vec<ValueId>,
    pub(crate) cont_br: RegionId,
    pub(crate) brk_br: RegionId,
}

pub(crate) struct GuardChainState {
    pub(crate) entry_reg: RegionId,
    pub(crate) conds: Vec<ExprId>,
    pub(crate) idx: usize,
    pub(crate) is_until: bool,
    pub(crate) gammas: Vec<(RegionId, ValueId, RegionId, RegionId)>,
    pub(crate) final_keep: ValueId,
}

impl GuardChainState {
    pub(crate) const fn new(entry_reg: RegionId, conds: Vec<ExprId>, is_until: bool) -> Self {
        Self {
            entry_reg,
            conds,
            idx: 0,
            is_until,
            gammas: Vec::new(),
            final_keep: ValueId(0),
        }
    }

    pub(crate) fn finish(mut self, ctx: &mut ZirLowerer<'_>, span: Span) -> (ValueId, ValueId) {
        let mut keep = self.final_keep;
        let mut fail = ctx.emit_const(ctx.cur_region, ConstVal::Unit, EdgeFact::unknown(), span);
        let pair_facts = [EdgeFact::typed(ZirType::Bool), EdgeFact::unknown()];
        while let Some((parent, pred, false_br, true_br)) = self.gammas.pop() {
            let open_br = if ctx.cur_region == false_br {
                false_br
            } else {
                true_br
            };
            ctx.set_region_results(open_br, &[keep, fail]);
            ctx.cur_region = parent;
            let res =
                ctx.builder
                    .emit_gamma(parent, pred, &[], &[false_br, true_br], &pair_facts, span);
            let outs = ctx.try_zir(res, (zed_zir::NodeId(0), Vec::new())).1;
            keep = outs.first().copied().unwrap_or(keep);
            fail = outs.get(1).copied().unwrap_or(fail);
        }
        ctx.cur_region = self.entry_reg;
        (keep, fail)
    }
}

pub(crate) fn after_loop_pre_while(
    ctx: &mut ZirLowerer<'_>,
    mut st: LoopLowerState,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_state: &mut GenLowerState,
) {
    let g_val = pop_val(vals);
    let Some(mut chain) = st.guard_chain.take() else {
        return;
    };
    if let Some(next_cond) = step_guard_chain(ctx, &mut chain, g_val, st.span) {
        st.guard_chain = Some(chain);
        push_pre_while_step(ctx, st, next_cond, work, gen_state);
        return;
    }
    let (enter_pred, pre_fail_atom) = chain.finish(ctx, st.span);
    if let Some(mark) = st.pre_while_mark.take() {
        ctx.rollback_scope(mark);
    }
    let parent = st.parent;
    ctx.cur_region = parent;
    if st.unpacked_gen_state {
        open_unpacked_outer_gamma(ctx, &mut st, enter_pred, pre_fail_atom);
        start_loop_theta_body(ctx, st, work, gen_state);
        return;
    }
    let t_f = st.step_t_fact.clone();
    let fail_f = st.carried_facts[7].clone();
    let t0 = ctx.emit_const(parent, ConstVal::Int(Int::from(0)), t_f.clone(), st.span);
    let steps0 = ctx.emit_const(parent, ConstVal::Int(Int::from(0)), t_f, st.span);
    let broke0 = ctx.emit_const(
        parent,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        st.span,
    );
    let unit_atom = ctx.emit_const(parent, ConstVal::Unit, fail_f, st.span);
    let init_fail = if st.any_guard_fallible {
        pre_fail_atom
    } else {
        unit_atom
    };
    let mut fwd = vec![
        t0,
        steps0,
        st.init_gen_state,
        st.oob_locals_state,
        st.init_frames_map,
        st.init_hist_state,
        broke0,
        init_fail,
    ];
    ensure_and_collect_ports(ctx, parent, &st.parsed.port_syms, st.span, &mut fwd);
    let fwd_specs: Vec<ParamSpec> = st
        .carried_facts
        .iter()
        .cloned()
        .map(ParamSpec::new)
        .collect();
    let (br_zero, pz) = ctx.create_region(RegionKind::GammaBranch, &fwd_specs);
    let mut zres = vec![pz[1], pz[2], pz[3], pz[4], pz[6], pz[7]];
    zres.extend_from_slice(&pz[8..]);
    ctx.set_region_results(br_zero, &zres);
    let (br_run, mut pr) = ctx.create_region(RegionKind::GammaBranch, &fwd_specs);
    pr[7] = unit_atom;
    st.outer_gamma = Some(CheckpointGammaOpen {
        parent,
        pred: enter_pred,
        fwd,
        br_zero,
        br_run,
        run_params: pr,
    });
    ctx.cur_region = br_run;
    start_loop_theta_body(ctx, st, work, gen_state);
}

pub(crate) fn start_loop_theta_body(
    ctx: &mut ZirLowerer<'_>,
    mut st: LoopLowerState,
    work: &mut Vec<LowerStep>,
    gen_state: &mut GenLowerState,
) {
    if st.unpacked_gen_state {
        init_unpacked_theta_body(ctx, &mut st);
        advance_loop_theta(ctx, st, work, &mut Vec::new(), gen_state);
        return;
    }
    let specs: Vec<ParamSpec> = st
        .carried_facts
        .iter()
        .cloned()
        .map(ParamSpec::new)
        .collect();
    let (theta_body, p) = ctx.create_region(RegionKind::ThetaBody, &specs);
    st.theta_body = theta_body;
    st.cur_reg = theta_body;
    st.cur_t = p[0];
    st.cur_gen_state = p[2];
    st.cur_frames_map = p[4];
    st.cur_hist_state = p[5];
    seed_region_ports(ctx, theta_body, &st.parsed.port_syms, &p, 8);
    ctx.cur_region = theta_body;
    st.theta_scope_mark = Some(ctx.mark_scope());
    st.cur_locals_buf = emit_filled_locals_buf(ctx, theta_body, &st, st.skipped_atom);
    let fail_f = st.carried_facts[7].clone();
    st.step_fail_atom = ctx.emit_const(theta_body, ConstVal::Unit, fail_f, st.span);
    advance_loop_theta(ctx, st, work, &mut Vec::new(), gen_state);
}

pub(crate) fn step_guard_chain(
    ctx: &mut ZirLowerer<'_>,
    chain: &mut GuardChainState,
    g_val: ValueId,
    span: Span,
) -> Option<ExprId> {
    let cond_expr = chain.conds[chain.idx];
    let bool_f = EdgeFact::typed(ZirType::Bool);
    if ctx.expr_fact(cond_expr).ty != ZirType::Bool {
        let parent = ctx.cur_region;
        let is_atom = ctx.emit_prim(parent, PrimOp::IsAnyAtom, &[g_val], bool_f.clone(), span);
        let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let (br_err, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let fv = ctx.emit_const(br_err, ConstVal::Bool(false), bool_f.clone(), span);
        ctx.set_region_results(br_err, &[fv, g_val]);
        chain.gammas.push((parent, is_atom, br_ok, br_err));
        ctx.cur_region = br_ok;
    }
    let keep = if chain.is_until {
        ctx.emit_prim(ctx.cur_region, PrimOp::Not, &[g_val], bool_f.clone(), span)
    } else {
        g_val
    };
    chain.idx += 1;
    if let Some(&next_expr) = chain.conds.get(chain.idx) {
        let parent = ctx.cur_region;
        let (br_stop, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let fv = ctx.emit_const(br_stop, ConstVal::Bool(false), bool_f, span);
        let uv = ctx.emit_const(br_stop, ConstVal::Unit, EdgeFact::unknown(), span);
        ctx.set_region_results(br_stop, &[fv, uv]);
        let (br_next, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        chain.gammas.push((parent, keep, br_stop, br_next));
        ctx.cur_region = br_next;
        Some(next_expr)
    } else {
        chain.final_keep = keep;
        None
    }
}

pub(crate) fn schedule_next_while_or_finish(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
) -> LoopAdvance {
    if st.parsed.while_conds.is_empty() {
        return LoopAdvance::Finished(st.after_until);
    }
    st.stage = LoopStage::AfterNextWhileGuards;
    if !st.parsed.until_conds.is_empty() {
        let parent = st.cur_reg;
        let (br_stop, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let fv = ctx.emit_const(
            br_stop,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            st.span,
        );
        ctx.set_region_results(br_stop, &[fv, st.step_fail_atom]);
        let (br_check, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.cur_region = br_check;
        let mark = ctx.mark_scope();
        st.cur_t = st.next_t;
        st.cur_frames_map = st.next_frames_map;
        st.cur_hist_state = st.next_hist_state;
        bind_loop_scope_vars(ctx, st, st.next_t, &st.next_gen_vals);
        st.next_while_gamma = Some((parent, br_stop, br_check, mark));
    } else {
        st.cur_t = st.next_t;
        st.cur_frames_map = st.next_frames_map;
        st.cur_hist_state = st.next_hist_state;
        bind_loop_scope_vars(ctx, st, st.next_t, &st.next_gen_vals);
    }
    let first = st.parsed.while_conds[0];
    st.guard_chain = Some(GuardChainState::new(
        ctx.cur_region,
        st.parsed.while_conds.clone(),
        false,
    ));
    LoopAdvance::PushExprs(vec![first])
}

pub(crate) fn step_after_next_while(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    vals: &mut Vec<ValueId>,
) -> LoopAdvance {
    let g_val = pop_val(vals);
    let Some(mut chain) = st.guard_chain.take() else {
        return LoopAdvance::Finished(st.after_until);
    };
    if let Some(next_cond) = step_guard_chain(ctx, &mut chain, g_val, st.span) {
        st.guard_chain = Some(chain);
        return LoopAdvance::PushExprs(vec![next_cond]);
    }
    let (next_while, w_fail) = chain.finish(ctx, st.span);
    if let Some((parent, br_stop, br_check, mark)) = st.next_while_gamma.take() {
        ctx.set_region_results(br_check, &[next_while, w_fail]);
        ctx.rollback_scope(mark);
        ctx.cur_region = parent;
        st.cur_reg = parent;
        let pair_facts = [EdgeFact::typed(ZirType::Bool), EdgeFact::unknown()];
        let res = ctx.builder.emit_gamma(
            parent,
            st.after_until,
            &[],
            &[br_stop, br_check],
            &pair_facts,
            st.span,
        );
        let outs = ctx.try_zir(res, (zed_zir::NodeId(0), Vec::new())).1;
        st.step_fail_atom = outs.get(1).copied().unwrap_or(w_fail);
        LoopAdvance::Finished(outs.first().copied().unwrap_or(next_while))
    } else {
        st.cur_reg = ctx.cur_region;
        st.step_fail_atom = w_fail;
        LoopAdvance::Finished(next_while)
    }
}

pub(crate) fn push_loop_exprs(
    ctx: &mut ZirLowerer<'_>,
    st: LoopLowerState,
    exprs: &[ExprId],
    work: &mut Vec<LowerStep>,
    gen_frames: &mut Vec<GenLowerFrame>,
) {
    let resume_at = work.len();
    gen_frames.push(GenLowerFrame {
        resume_at,
        kind: GenFrameKind::AdvanceLoopTheta(Box::new(st)),
    });
    for &e in exprs.iter().rev() {
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        work.push(LowerStep::EnterExpr(e));
    }
}

pub(crate) fn emit_array_pack_or_unit(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    items: &[ValueId],
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    if items.is_empty() {
        ctx.emit_const(reg, ConstVal::Unit, fact.clone(), span)
    } else {
        ctx.emit_prim(reg, PrimOp::ArrayMake, items, fact.clone(), span)
    }
}

pub(crate) fn emit_filled_locals_buf(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    st: &LoopLowerState,
    atom: SymId,
) -> ValueId {
    let need_local_slots = st.has_barriers || st.plan.step_locals.iter().any(|sl| !sl.local);
    let local_slots = if need_local_slots {
        st.local_facts.len()
    } else {
        0
    };
    let primed_extra = if st.primed_buf_base.is_some() {
        st.gen_facts.len()
    } else {
        0
    };
    let slot_count = local_slots + usize::from(st.bare_slot.is_some()) + primed_extra;
    if slot_count == 0 {
        return ctx.emit_const(reg, ConstVal::Unit, st.locals_state_fact.clone(), st.span);
    }
    let atom_v = ctx.emit_const(
        reg,
        ConstVal::Atom(atom),
        EdgeFact::typed(ZirType::Atom(Some(atom))),
        st.span,
    );
    let elems = vec![atom_v; slot_count];
    ctx.emit_prim(
        reg,
        PrimOp::ArrayMake,
        &elems,
        st.locals_state_fact.clone(),
        st.span,
    )
}

pub(crate) fn emit_array_get(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    arr: ValueId,
    idx: usize,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let idx_v = ctx.emit_const(
        reg,
        ConstVal::Int(Int::from(i64::try_from(idx).unwrap_or(0))),
        EdgeFact::typed(ZirType::Int),
        span,
    );
    ctx.emit_prim(reg, PrimOp::ArrayGet, &[arr, idx_v], fact.clone(), span)
}

pub(crate) fn emit_array_set(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    arr: ValueId,
    idx: usize,
    val: ValueId,
    arr_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let idx_v = ctx.emit_const(
        reg,
        ConstVal::Int(Int::from(i64::try_from(idx).unwrap_or(0))),
        EdgeFact::typed(ZirType::Int),
        span,
    );
    ctx.emit_prim(
        reg,
        PrimOp::ArraySet,
        &[arr, idx_v, val],
        arr_fact.clone(),
        span,
    )
}

/// Returns `true` when no value of type `ty` can hold a copy-on-write container.
const fn is_container_free(ty: &ZirType) -> bool {
    matches!(
        ty,
        ZirType::Unit | ZirType::Bool | ZirType::Int | ZirType::Rat | ZirType::F64 | ZirType::F32
    )
}

/// Packs `next_gen_vals` into the next generation-state array. A loop whose
/// state is only numbers and booleans updates `cur_gen_state` in place (no
/// allocation per step). Any other loop packs a fresh `ArrayMake`, so
/// `cur_gen_state` dies right after body unpack and loop-carried containers
/// reach refcount 1 for Perceus in-place mutation.
pub(crate) fn pack_next_gen_state(ctx: &mut ZirLowerer<'_>, st: &LoopLowerState) -> ValueId {
    let updated = |idx: usize, nv: ValueId| st.old_gen_vals.get(idx).copied() != Some(nv);
    if !(st.next_gen_vals.iter().enumerate()).any(|(idx, &nv)| updated(idx, nv)) {
        return st.cur_gen_state;
    }
    if !st.gen_facts.iter().all(|f| is_container_free(&f.ty)) {
        let (vals, fact) = (&st.next_gen_vals, st.gen_state_fact.clone());
        return ctx.emit_prim(st.cur_reg, PrimOp::ArrayMake, vals, fact, st.span);
    }
    let mut cur = st.cur_gen_state;
    for (idx, &nv) in st.next_gen_vals.iter().enumerate() {
        if updated(idx, nv) {
            cur = emit_array_set(ctx, st.cur_reg, cur, idx, nv, &st.gen_state_fact, st.span);
        }
    }
    cur
}

#[expect(
    clippy::too_many_arguments,
    reason = "frame-map insertion helper threads ctx, region, bound, map fact, span, map, key, and frame value"
)]
pub(crate) fn insert_and_trim_frame_map_raw(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    frame_bound: Option<u64>,
    frames_state_fact: &EdgeFact,
    span: Span,
    frames_map: ValueId,
    step_key: ValueId,
    frame_rec: ValueId,
) -> ValueId {
    let inserted = ctx.emit_prim(
        reg,
        PrimOp::MapSet,
        &[frames_map, step_key, frame_rec],
        frames_state_fact.clone(),
        span,
    );
    let Some(bound) = frame_bound else {
        return inserted;
    };
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let b_val = ctx.emit_const(
        reg,
        ConstVal::Int(Int::from(i64::try_from(bound).unwrap_or(i64::MAX))),
        int_f.clone(),
        span,
    );
    let need_evict = ctx.emit_prim(reg, PrimOp::Ge, &[step_key, b_val], bool_f, span);
    let specs = [
        ParamSpec::new(frames_state_fact.clone()),
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(int_f.clone()),
    ];
    let (br_keep, pk) = ctx.create_region(RegionKind::GammaBranch, &specs);
    ctx.set_region_results(br_keep, &[pk[0]]);
    let (br_evict, pe) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let drop_k = ctx.emit_prim(br_evict, PrimOp::Sub, &[pe[1], pe[2]], int_f, span);
    let trimmed = ctx.emit_prim(
        br_evict,
        PrimOp::MapRemove,
        &[pe[0], drop_k],
        frames_state_fact.clone(),
        span,
    );
    ctx.set_region_results(br_evict, &[trimmed]);
    ctx.emit_gamma(
        reg,
        need_evict,
        &[inserted, step_key, b_val],
        &[br_keep, br_evict],
        frames_state_fact,
        span,
    )
}

pub(crate) use crate::elab::lower_gen::for_theta::maybe_append_broken_post_theta_frame;
