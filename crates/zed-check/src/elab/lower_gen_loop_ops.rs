//! Loop entry initialization (unkeyed + negative point/range boundaries),
//! per-loop bounded frame tracking, and per-variable ring buffer setup.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionId, ValueId, ZirType};

use crate::elab::block_elab::LoopBodyMode;
use crate::elab::block_elab::stdio_push::with_port_facts;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, pop_val};
use crate::elab::lower_gen::finish_ops::BareEvalSite;
pub(crate) use crate::elab::lower_gen::loop_guards::{
    after_loop_pre_while, emit_array_get, emit_array_pack_or_unit, emit_array_set,
    emit_filled_locals_buf, push_loop_exprs, schedule_next_while_or_finish, start_loop_theta_body,
    step_after_next_while, step_guard_chain,
};
use crate::elab::lower_gen::loop_init_helpers::{
    build_ring_offsets, index_loop_names, record_evaluated_init, resolve_frame_tracking,
};
use crate::elab::lower_gen::unpacked::{
    build_loop_carried_facts_packed, build_loop_carried_facts_unpacked, build_loop_step_t_fact,
    can_use_unpacked_gen_state,
};
use crate::elab::lower_gen::{GenFrameKind, GenLowerFrame, GenLowerState};
use crate::elab::lower_gen_body::{GuardChainState, LoopLowerState, LoopStage};
use crate::elab::lower_gen_break::ExternalFramesDemand;
use crate::elab::lower_gen_parse::{ParsedLoopBody, bind_loop_scope_vars};
use crate::elab::lower_gen_tree::build_loop_state_facts;
use crate::gen_check::GenLoopPlan;

pub(crate) fn new_loop_lower_state(
    ctx: &mut ZirLowerer<'_>,
    plan: GenLoopPlan,
    parsed: ParsedLoopBody,
    body_mode: LoopBodyMode,
    ext_demand: ExternalFramesDemand,
    out_fact: EdgeFact,
    span: Span,
) -> LoopLowerState {
    let skipped_atom = ctx.interner.get("skippedByBreak").unwrap_or(SymId(0));
    let oob_atom = ctx.interner.get("outOfBounds").unwrap_or(SymId(0));
    let (gen_var_idx, step_local_idx) = index_loop_names(&plan);
    let has_barriers = !plan.checkpoints.checkpoints.is_empty();
    let sl_len = plan.step_locals.len();
    let need_local_slots = has_barriers || plan.step_locals.iter().any(|sl| !sl.local);
    let sl_buf_len = if need_local_slots { sl_len } else { 0 };
    let (bare_fact, bare_slot) = match body_mode {
        LoopBodyMode::BareExpr { expr, site } => (
            ctx.expr_fact(expr),
            matches!(
                site,
                BareEvalSite::PerStepInStep | BareEvalSite::PerStepStateOnly
            )
            .then_some(sl_buf_len),
        ),
        LoopBodyMode::Record | LoopBodyMode::Empty => (EdgeFact::typed(ZirType::Unit), None),
    };
    let any_primed_in_cp = plan
        .checkpoints
        .checkpoints
        .iter()
        .any(|cp| cp.new_bindings.iter().any(|&b| (b as usize) >= sl_len));
    let primed_buf_base = any_primed_in_cp.then_some(sl_buf_len + usize::from(bare_slot.is_some()));
    let (gen_facts, local_facts, gen_state_fact, locals_state_fact) = build_loop_state_facts(
        ctx,
        &plan,
        skipped_atom,
        oob_atom,
        need_local_slots,
        bare_slot.map(|_| &bare_fact),
        primed_buf_base.is_some(),
    );
    let (track_frames, frame_bound) =
        resolve_frame_tracking(&plan, parsed.unbounded_self_frames, ext_demand);
    let frames_state_fact = if track_frames {
        EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Unknown),
        ))
    } else {
        EdgeFact::typed(ZirType::Unit)
    };
    let (ring_offset_by_gv, hist_state_fact) = build_ring_offsets(&parsed, &gen_facts);
    let (carried_facts, theta_res_facts, unpacked_gen_state, step_t_fact, any_guard_fallible) =
        compute_loop_carried_facts(
            ctx,
            &plan,
            &parsed,
            (
                track_frames,
                has_barriers,
                &gen_facts,
                &gen_state_fact,
                &locals_state_fact,
                &frames_state_fact,
                &hist_state_fact,
            ),
        );
    init_empty_loop_state(LoopStateSeed {
        parent: ctx.cur_region,
        plan,
        parsed,
        body_mode,
        bare_fact,
        bare_slot,
        primed_buf_base,
        gen_var_idx,
        step_local_idx,
        out_fact,
        span,
        skipped_atom,
        oob_atom,
        track_frames,
        frame_bound,
        has_barriers,
        any_guard_fallible,
        gen_facts,
        local_facts,
        step_t_fact,
        unpacked_gen_state,
        gen_state_fact,
        locals_state_fact,
        frames_state_fact,
        ring_offset_by_gv,
        hist_state_fact,
        carried_facts,
        theta_res_facts,
    })
}

struct LoopStateSeed {
    parent: RegionId,
    plan: GenLoopPlan,
    parsed: ParsedLoopBody,
    body_mode: LoopBodyMode,
    bare_fact: EdgeFact,
    bare_slot: Option<usize>,
    primed_buf_base: Option<usize>,
    gen_var_idx: FastHashMap<SymId, usize>,
    step_local_idx: FastHashMap<SymId, usize>,
    out_fact: EdgeFact,
    span: Span,
    skipped_atom: SymId,
    oob_atom: SymId,
    track_frames: bool,
    frame_bound: Option<u64>,
    has_barriers: bool,
    any_guard_fallible: bool,
    gen_facts: Vec<EdgeFact>,
    local_facts: Vec<EdgeFact>,
    step_t_fact: EdgeFact,
    unpacked_gen_state: bool,
    gen_state_fact: EdgeFact,
    locals_state_fact: EdgeFact,
    frames_state_fact: EdgeFact,
    ring_offset_by_gv: Vec<Option<u32>>,
    hist_state_fact: EdgeFact,
    carried_facts: Vec<EdgeFact>,
    theta_res_facts: Vec<EdgeFact>,
}

fn init_empty_loop_state(s: LoopStateSeed) -> LoopLowerState {
    let stage = if s.has_barriers {
        LoopStage::StartLevel(1)
    } else {
        LoopStage::StartPostCheckpoint
    };
    let sl_len = s.plan.step_locals.len();
    let gv_len = s.plan.gen_vars.len();
    LoopLowerState {
        parent: s.parent,
        plan: s.plan,
        parsed: s.parsed,
        body_mode: s.body_mode,
        bare_fact: s.bare_fact,
        bare_slot: s.bare_slot,
        primed_buf_base: s.primed_buf_base,
        bare_scope_mark: None,
        step_bare_val: None,
        effect_idx: 0,
        gen_var_idx: s.gen_var_idx,
        step_local_idx: s.step_local_idx,
        out_fact: s.out_fact,
        span: s.span,
        skipped_atom: s.skipped_atom,
        oob_atom: s.oob_atom,
        gen_facts: s.gen_facts,
        local_facts: s.local_facts,
        step_t_fact: s.step_t_fact,
        unpacked_gen_state: s.unpacked_gen_state,
        gen_state_fact: s.gen_state_fact,
        locals_state_fact: s.locals_state_fact,
        frames_state_fact: s.frames_state_fact,
        ring_offset_by_gv: s.ring_offset_by_gv,
        hist_state_fact: s.hist_state_fact,
        carried_facts: s.carried_facts,
        theta_res_facts: s.theta_res_facts,
        track_frames: s.track_frames,
        frame_bound: s.frame_bound,
        has_barriers: s.has_barriers,
        any_guard_fallible: s.any_guard_fallible,
        init_idx: 0,
        init_bound_mark: None,
        unkeyed_inits: FastHashMap::default(),
        neg_inits: FastHashMap::default(),
        neg_bounds_bufs: Vec::new(),
        init_gen_vals: Vec::new(),
        init_gen_state: ValueId(0),
        oob_locals_state: ValueId(0),
        init_frames_map: ValueId(0),
        init_hist_state: ValueId(0),
        pre_while_mark: None,
        guard_chain: None,
        outer_gamma: None,
        theta_body: RegionId(0),
        theta_scope_mark: None,
        cur_reg: RegionId(0),
        cur_t: ValueId(0),
        cur_gen_vals: Vec::new(),
        cur_gen_state: ValueId(0),
        cur_locals_buf: ValueId(0),
        cur_frames_map: ValueId(0),
        cur_hist_state: ValueId(0),
        computed_locals: vec![false; sl_len],
        computed_primed: vec![false; gv_len],
        shared_rhs_cache: FastHashMap::default(),
        old_gen_vals: Vec::new(),
        next_gen_vals: Vec::new(),
        next_gen_state: ValueId(0),
        next_frames_map: ValueId(0),
        next_hist_state: ValueId(0),
        next_t: ValueId(0),
        after_until: ValueId(0),
        step_fail_atom: ValueId(0),
        next_while_gamma: None,
        pending_items: Vec::new(),
        in_level: None,
        level_breaks: Vec::new(),
        level_break_idx: 0,
        level_break_vals: Vec::new(),
        active_tree: None,
        barriers: Vec::new(),
        stage,
    }
}

fn compute_loop_carried_facts(
    ctx: &mut ZirLowerer<'_>,
    plan: &GenLoopPlan,
    parsed: &ParsedLoopBody,
    cfg: (
        bool,
        bool,
        &[EdgeFact],
        &EdgeFact,
        &EdgeFact,
        &EdgeFact,
        &EdgeFact,
    ),
) -> (Vec<EdgeFact>, Vec<EdgeFact>, bool, EdgeFact, bool) {
    let (
        track_frames,
        has_barriers,
        gen_facts,
        gen_state_fact,
        locals_state_fact,
        frames_state_fact,
        hist_state_fact,
    ) = cfg;
    let step_t_fact =
        build_loop_step_t_fact(ctx.ast, ctx.interner, ctx.typed, plan, &parsed.while_conds);
    let any_guard_fallible = parsed
        .while_conds
        .iter()
        .chain(parsed.until_conds.iter())
        .any(|&c| ctx.expr_fact(c).ty != ZirType::Bool);
    let unpacked =
        can_use_unpacked_gen_state(plan, parsed, track_frames, has_barriers, hist_state_fact);
    let (carried_base, theta_base) = if unpacked {
        build_loop_carried_facts_unpacked(
            &step_t_fact,
            gen_facts,
            locals_state_fact,
            any_guard_fallible,
        )
    } else {
        build_loop_carried_facts_packed(
            &step_t_fact,
            gen_state_fact,
            locals_state_fact,
            frames_state_fact,
            hist_state_fact,
            any_guard_fallible,
        )
    };
    (
        with_port_facts(&carried_base, &parsed.port_syms),
        with_port_facts(&theta_base, &parsed.port_syms),
        unpacked,
        step_t_fact,
        any_guard_fallible,
    )
}

pub(crate) fn step_loop_init_eval(
    ctx: &mut ZirLowerer<'_>,
    mut st: LoopLowerState,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_state: &mut GenLowerState,
) {
    if st.init_idx > 0 {
        if let Some(mark) = st.init_bound_mark.take() {
            ctx.rollback_scope(mark);
        }
        let val = pop_val(vals);
        let prev_idx = st.init_idx - 1;
        record_evaluated_init(ctx, &mut st, prev_idx, val);
    }
    if let Some(spec) = st.parsed.init_specs.get(st.init_idx).cloned() {
        st.init_idx += 1;
        if let Some((sym, bspan, neg_step)) = spec.bound_var {
            let mark = ctx.mark_scope();
            let iv = ctx.emit_const(
                ctx.cur_region,
                ConstVal::Int(Int::from(neg_step)),
                EdgeFact::typed(ZirType::Int),
                bspan,
            );
            if let Some(&def_id) = ctx.binder_defs.get(&(sym, bspan)) {
                ctx.bind_local(def_id, Some(sym), iv);
            }
            st.init_bound_mark = Some(mark);
        }
        let resume_at = work.len();
        gen_state.frames.push(GenLowerFrame {
            resume_at,
            kind: GenFrameKind::StepLoopInit(Box::new(st)),
        });
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        work.push(LowerStep::EnterExpr(spec.value));
        return;
    }
    finalize_loop_initials(ctx, st, work, gen_state);
}

fn finalize_loop_initials(
    ctx: &mut ZirLowerer<'_>,
    mut st: LoopLowerState,
    work: &mut Vec<LowerStep>,
    gen_state: &mut GenLowerState,
) {
    let mut init_gen_vals = Vec::with_capacity(st.plan.gen_vars.len());
    for (idx, gv) in st.plan.gen_vars.iter().enumerate() {
        let found = st
            .unkeyed_inits
            .get(&gv.name)
            .copied()
            .or_else(|| st.neg_inits.get(&(idx, -1)).copied());
        let v = if let Some(v) = found {
            v
        } else {
            ctx.emit_const(
                ctx.cur_region,
                ConstVal::Unit,
                st.gen_facts[idx].clone(),
                st.span,
            )
        };
        init_gen_vals.push(v);
    }
    build_neg_and_ring_buffers(ctx, &mut st, &init_gen_vals);
    if !st.unpacked_gen_state {
        st.init_gen_state = emit_array_pack_or_unit(
            ctx,
            ctx.cur_region,
            &init_gen_vals,
            &st.gen_state_fact,
            st.span,
        );
    }
    st.oob_locals_state = emit_filled_locals_buf(ctx, ctx.cur_region, &st, st.oob_atom);
    st.init_frames_map = if st.track_frames {
        ctx.emit_prim(
            ctx.cur_region,
            PrimOp::MapMake,
            &[],
            st.frames_state_fact.clone(),
            st.span,
        )
    } else {
        ctx.emit_const(
            ctx.cur_region,
            ConstVal::Unit,
            st.frames_state_fact.clone(),
            st.span,
        )
    };
    st.init_gen_vals = init_gen_vals;
    gen_state.push_active_loop(&st);

    if !st.parsed.while_conds.is_empty() {
        let t0 = ctx.emit_const(
            ctx.cur_region,
            ConstVal::Int(Int::from(0)),
            st.step_t_fact.clone(),
            st.span,
        );
        st.cur_t = t0;
        st.cur_frames_map = st.init_frames_map;
        st.cur_hist_state = st.init_hist_state;
        gen_state.sync_active_loop(&st);
        st.pre_while_mark = Some(ctx.mark_scope());
        bind_loop_scope_vars(ctx, &st, t0, &st.init_gen_vals);
        let first_cond = st.parsed.while_conds[0];
        st.guard_chain = Some(GuardChainState::new(
            ctx.cur_region,
            st.parsed.while_conds.clone(),
            false,
        ));
        push_pre_while_step(ctx, st, first_cond, work, gen_state);
    } else {
        start_loop_theta_body(ctx, st, work, gen_state);
    }
}

fn build_neg_and_ring_buffers(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    init_gen_vals: &[ValueId],
) {
    let reg = ctx.cur_region;
    let mut neg_bufs = vec![None; st.gen_facts.len()];
    let mut ring_elems = Vec::new();
    for (gv_idx, fact) in st.gen_facts.iter().enumerate() {
        let neg_d = st.parsed.neg_depths.get(gv_idx).copied().unwrap_or(0);
        if neg_d > 0 {
            let mut elems = Vec::with_capacity(neg_d as usize);
            let lo = -i64::from(neg_d);
            for g in lo..=-1 {
                let v = st
                    .neg_inits
                    .get(&(gv_idx, g))
                    .copied()
                    .unwrap_or(init_gen_vals[gv_idx]);
                elems.push(v);
            }
            let arr_f = EdgeFact::typed(ZirType::Array(Box::new(fact.ty.clone())));
            neg_bufs[gv_idx] = Some(ctx.emit_prim(reg, PrimOp::ArrayMake, &elems, arr_f, st.span));
        }
        if st
            .ring_offset_by_gv
            .get(gv_idx)
            .copied()
            .flatten()
            .is_some()
        {
            let ring_d = st.parsed.ring_depths[gv_idx] as usize;
            ring_elems.extend(std::iter::repeat_n(init_gen_vals[gv_idx], ring_d));
        }
    }
    st.neg_bounds_bufs = neg_bufs;
    st.init_hist_state =
        emit_array_pack_or_unit(ctx, reg, &ring_elems, &st.hist_state_fact, st.span);
}

pub(crate) use crate::elab::lower_gen_plan::push_pre_while_step;
