//! Loop entry initialization, pre-`while` guard setup, `LoopLowerState`
//! construction, bounded frame tracking resolution, lazy next-step `while`
//! `Gamma` lowering, and `O(1)`-type-size array buffer helpers backing
//! [`crate::elab::lower_gen`] and [`crate::elab::lower_gen_body`].

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{ExprId, InitTarget};
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals};
use crate::elab::lower_gen::{GenFrameKind, GenLowerFrame, GenLowerState};
use crate::elab::lower_gen_body::{
    CheckpointGammaOpen, LoopAdvance, LoopLowerState, LoopStage, advance_loop_theta,
};
use crate::elab::lower_gen_break::{FramesDemandMode, conjoin_bools};
use crate::elab::lower_gen_parse::{ParsedLoopBody, bind_loop_scope_vars};
use crate::elab::lower_gen_tree::{build_loop_carried_facts, build_loop_state_facts};
use crate::gen_check::GenLoopPlan;

pub(crate) fn new_loop_lower_state(
    ctx: &ZirLowerer<'_>,
    plan: GenLoopPlan,
    parsed: ParsedLoopBody,
    frames_mode: FramesDemandMode,
    out_fact: EdgeFact,
    span: Span,
) -> LoopLowerState {
    let skipped_atom = ctx.interner.get("skippedByBreak").unwrap_or(SymId(0));
    let oob_atom = ctx.interner.get("outOfBounds").unwrap_or(SymId(0));
    let (gen_var_idx, step_local_idx) = index_loop_names(&plan);
    let (gen_facts, local_facts, gen_state_fact, locals_state_fact) =
        build_loop_state_facts(ctx, &plan, skipped_atom, oob_atom);
    let frames_state_fact = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)));
    let (carried_facts, theta_res_facts) =
        build_loop_carried_facts(&gen_state_fact, &locals_state_fact, &frames_state_fact);
    let (track_frames, frame_bound) = resolve_frame_tracking(&plan, frames_mode);
    let has_barriers = !plan.checkpoints.checkpoints.is_empty();
    let stage = if has_barriers {
        LoopStage::StartLevel(1)
    } else {
        LoopStage::StartPostCheckpoint
    };
    let sl_len = plan.step_locals.len();
    LoopLowerState {
        parent: ctx.cur_region,
        plan,
        parsed,
        gen_var_idx,
        step_local_idx,
        out_fact,
        span,
        skipped_atom,
        oob_atom,
        gen_facts,
        local_facts,
        gen_state_fact,
        locals_state_fact,
        frames_state_fact,
        carried_facts,
        theta_res_facts,
        track_frames,
        frame_bound,
        has_barriers,
        init_gen_vals: Vec::new(),
        init_gen_state: ValueId(0),
        oob_locals_state: ValueId(0),
        init_frames_buf: ValueId(0),
        pre_while_mark: None,
        outer_gamma: None,
        theta_body: RegionId(0),
        theta_scope_mark: None,
        cur_reg: RegionId(0),
        cur_t: ValueId(0),
        cur_gen_state: ValueId(0),
        cur_locals_buf: ValueId(0),
        cur_frames_buf: ValueId(0),
        computed_locals: vec![false; sl_len],
        old_gen_vals: Vec::new(),
        next_gen_vals: Vec::new(),
        next_gen_state: ValueId(0),
        next_frames_buf: ValueId(0),
        next_t: ValueId(0),
        after_until: ValueId(0),
        next_while_gamma: None,
        pending_slots: Vec::new(),
        pending_count: 0,
        pending_upd_idx: 0,
        level_breaks: Vec::new(),
        level_break_idx: 0,
        level_break_vals: Vec::new(),
        active_tree: None,
        barriers: Vec::new(),
        stage,
    }
}

fn resolve_frame_tracking(
    plan: &GenLoopPlan,
    frames_mode: FramesDemandMode,
) -> (bool, Option<u64>) {
    let max_ret = plan
        .gen_vars
        .iter()
        .map(|g| g.retention.frames())
        .max()
        .unwrap_or(0);
    match frames_mode {
        FramesDemandMode::Unbounded => (true, None),
        FramesDemandMode::None | FramesDemandMode::BoundedOnly => {
            if plan.demanded_bound == Some(0) && max_ret == 0 {
                (false, None)
            } else if plan.demanded_bound.is_some()
                || max_ret > 0
                || frames_mode == FramesDemandMode::BoundedOnly
            {
                let bound = plan
                    .demanded_bound
                    .map(|b| b.max(max_ret))
                    .filter(|&b| b > 0);
                (true, bound)
            } else {
                (false, None)
            }
        }
    }
}

fn index_loop_names(plan: &GenLoopPlan) -> (FastHashMap<SymId, usize>, FastHashMap<SymId, usize>) {
    let gv = plan
        .gen_vars
        .iter()
        .enumerate()
        .map(|(i, g)| (g.name, i))
        .collect();
    let sl = plan
        .step_locals
        .iter()
        .enumerate()
        .map(|(i, s)| (s.name, i))
        .collect();
    (gv, sl)
}

pub(crate) fn after_loop_initials(
    ctx: &mut ZirLowerer<'_>,
    mut st: LoopLowerState,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_state: &mut GenLowerState,
) {
    let init_vals = drain_vals(vals, st.parsed.init_stmts.len());
    let by_sym = collect_initial_bindings(ctx, &st, init_vals);
    let mut init_gen_vals = Vec::with_capacity(st.plan.gen_vars.len());
    for (idx, gv) in st.plan.gen_vars.iter().enumerate() {
        let v = if let Some(&bound) = by_sym.get(&gv.name) {
            bound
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

    st.init_gen_state = emit_array_pack_or_unit(
        ctx,
        ctx.cur_region,
        &init_gen_vals,
        &st.gen_state_fact,
        st.span,
    );
    st.oob_locals_state = emit_filled_locals_buf(ctx, ctx.cur_region, &st, st.oob_atom);
    st.init_frames_buf = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::ArrayMake,
        &[],
        st.frames_state_fact.clone(),
        st.span,
    );
    st.init_gen_vals = init_gen_vals;

    if !st.parsed.while_conds.is_empty() {
        let t0 = ctx.emit_const(
            ctx.cur_region,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            st.span,
        );
        st.pre_while_mark = Some(ctx.mark_scope());
        bind_loop_scope_vars(ctx, &st, t0, &st.init_gen_vals);
        let conds = st.parsed.while_conds.clone();
        let resume_at = work.len();
        gen_state.frames.push(GenLowerFrame {
            resume_at,
            kind: GenFrameKind::AfterLoopPreWhile(Box::new(st)),
        });
        for c in conds.into_iter().rev() {
            work.push(LowerStep::PopNonTail);
            ctx.non_tail_depth += 1;
            work.push(LowerStep::EnterExpr(c));
        }
    } else {
        start_loop_theta_body(ctx, st, work, gen_state);
    }
}

fn collect_initial_bindings(
    ctx: &mut ZirLowerer<'_>,
    st: &LoopLowerState,
    init_vals: Vec<ValueId>,
) -> FastHashMap<SymId, ValueId> {
    let mut by_sym: FastHashMap<SymId, ValueId> = FastHashMap::default();
    for (spec, val) in st.parsed.init_stmts.iter().zip(init_vals) {
        match &spec.target {
            InitTarget::Typed { name: sym, .. } => {
                by_sym.insert(*sym, val);
            }
            InitTarget::Names(names) if names.len() == 1 => {
                by_sym.insert(names[0], val);
            }
            InitTarget::Names(names) => {
                for (i, &sym) in names.iter().enumerate() {
                    let f = st.gen_var_fact_by_name(sym);
                    let elem = ctx.emit_prim(
                        ctx.cur_region,
                        PrimOp::TupleGet(u32::try_from(i).unwrap_or(0)),
                        &[val],
                        f,
                        st.span,
                    );
                    by_sym.insert(sym, elem);
                }
            }
            InitTarget::Indexed { .. } | InitTarget::FrameBoundary { .. } => {}
        }
    }
    by_sym
}

pub(crate) fn after_loop_pre_while(
    ctx: &mut ZirLowerer<'_>,
    mut st: LoopLowerState,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
    gen_state: &mut GenLowerState,
) {
    let cond_vals = drain_vals(vals, st.parsed.while_conds.len());
    let enter_pred = conjoin_bools(ctx, ctx.cur_region, &cond_vals, st.span);
    if let Some(mark) = st.pre_while_mark.take() {
        ctx.rollback_scope(mark);
    }
    let parent = st.parent;
    let int_f = EdgeFact::typed(ZirType::Int);
    let t0 = ctx.emit_const(parent, ConstVal::Int(Int::from(0)), int_f.clone(), st.span);
    let steps0 = ctx.emit_const(parent, ConstVal::Int(Int::from(0)), int_f, st.span);
    let broke0 = ctx.emit_const(
        parent,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        st.span,
    );
    let fwd = [
        t0,
        steps0,
        st.init_gen_state,
        st.oob_locals_state,
        st.init_frames_buf,
        broke0,
    ];
    let fwd_specs: Vec<ParamSpec> = st
        .carried_facts
        .iter()
        .cloned()
        .map(ParamSpec::new)
        .collect();
    let (br_zero, pz) = ctx.create_region(RegionKind::GammaBranch, &fwd_specs);
    ctx.set_region_results(br_zero, &[pz[1], pz[2], pz[3], pz[4], pz[5]]);
    let (br_run, pr) = ctx.create_region(RegionKind::GammaBranch, &fwd_specs);
    st.outer_gamma = Some(CheckpointGammaOpen {
        parent,
        pred: enter_pred,
        fwd: fwd.to_vec(),
        br_zero,
        br_run,
        run_params: pr,
    });
    ctx.cur_region = br_run;
    start_loop_theta_body(ctx, st, work, gen_state);
}

fn start_loop_theta_body(
    ctx: &mut ZirLowerer<'_>,
    mut st: LoopLowerState,
    work: &mut Vec<LowerStep>,
    gen_state: &mut GenLowerState,
) {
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
    st.cur_frames_buf = p[4];
    ctx.cur_region = theta_body;
    st.theta_scope_mark = Some(ctx.mark_scope());
    st.cur_locals_buf = emit_filled_locals_buf(ctx, theta_body, &st, st.skipped_atom);
    advance_loop_theta(ctx, st, work, &mut Vec::new(), gen_state);
}

pub(crate) fn schedule_next_while_or_finish(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
) -> LoopAdvance {
    if st.parsed.while_conds.is_empty() {
        return LoopAdvance::Finished(st.after_until);
    }
    let conds = st.parsed.while_conds.clone();
    st.pending_count = conds.len();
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
        ctx.set_region_results(br_stop, &[fv]);
        let (br_check, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.cur_region = br_check;
        let mark = ctx.mark_scope();
        bind_loop_scope_vars(ctx, st, st.next_t, &st.next_gen_vals);
        st.next_while_gamma = Some((parent, br_stop, br_check, mark));
    } else {
        bind_loop_scope_vars(ctx, st, st.next_t, &st.next_gen_vals);
    }
    LoopAdvance::PushExprs(conds)
}

pub(crate) fn step_after_next_while(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    vals: &mut Vec<ValueId>,
) -> LoopAdvance {
    let w_vals = drain_vals(vals, st.pending_count);
    let cont = if let Some((parent, br_stop, br_check, mark)) = st.next_while_gamma.take() {
        let next_while = conjoin_bools(ctx, br_check, &w_vals, st.span);
        ctx.set_region_results(br_check, &[next_while]);
        ctx.rollback_scope(mark);
        ctx.cur_region = parent;
        ctx.emit_gamma(
            parent,
            st.after_until,
            &[],
            &[br_stop, br_check],
            &EdgeFact::typed(ZirType::Bool),
            st.span,
        )
    } else {
        conjoin_bools(ctx, st.cur_reg, &w_vals, st.span)
    };
    LoopAdvance::Finished(cont)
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
    if st.local_facts.is_empty() {
        return ctx.emit_const(reg, ConstVal::Unit, st.locals_state_fact.clone(), st.span);
    }
    let atom_v = ctx.emit_const(
        reg,
        ConstVal::Atom(atom),
        EdgeFact::typed(ZirType::Atom(Some(atom))),
        st.span,
    );
    let elems = vec![atom_v; st.local_facts.len()];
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
