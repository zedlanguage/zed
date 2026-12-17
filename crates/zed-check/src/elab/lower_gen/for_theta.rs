//! `Theta` closing, outer `Gamma` guard synthesis, and body-splitting helpers
//! backing [`crate::elab::lower_gen_for_ops`].

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{ExprId, ForGen};
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::block_elab::stdio_push::{
    collect_region_ports, collect_stdio_push_ports, extend_port_facts, store_region_ports,
};
use crate::elab::block_elab::{for_body_has_fallible_discard, split_for_body_uniform};
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_gen::finish_ops::PostThetaBareFrame;
use crate::elab::lower_gen::loop_guards::insert_and_trim_frame_map_raw;
use crate::elab::lower_gen_body::{LoopAdvance, LoopLowerState, LoopStage};
use crate::elab::lower_gen_branch::{GenTreeState, TreeStep, start_gen_tree};
use crate::elab::lower_gen_break::collect_expr_ident_syms;
use crate::elab::lower_gen_for::{ForLowerState, ForStage};
use crate::elab::lower_gen_for_ops::{
    ForBodyItem, classify_for_iter_fact, close_for_iter_atom_guard, strip_union_atoms,
};
use crate::elab::lower_gen_parse::PrimedUpdateKind;
use crate::elab::lower_gen_plan::StepItem;
use crate::elab::lower_gen_tree::commit_primed_val;
use crate::elab::lower_mut_method::gen_wire::PrimedTreeTarget;

pub(crate) fn finish_for_theta(
    ctx: &mut ZirLowerer<'_>,
    mut st: ForLowerState,
    cont: ValueId,
    vals: &mut Vec<ValueId>,
) {
    let int_f = EdgeFact::typed(ZirType::Int);
    let one = ctx.emit_const(
        st.cur_reg,
        ConstVal::Int(Int::from(1)),
        int_f.clone(),
        st.span,
    );
    let next_i = ctx.emit_prim(
        st.cur_reg,
        PrimOp::Add,
        &[st.cur_params[0], one],
        int_f,
        st.span,
    );
    let mut cur_res = vec![
        cont,
        next_i,
        st.cur_params[1],
        st.cur_params[2],
        st.next_acc,
        st.next_stopped,
        st.next_err,
    ];
    collect_region_ports(ctx, st.cur_reg, &st.port_syms, &mut cur_res);
    ctx.set_region_results(st.cur_reg, &cur_res);
    let res_facts = crate::elab::lower_gen_break::for_theta_res_facts(&st);
    while let Some(fr) = st.gammas.pop() {
        let g = ctx.builder.emit_gamma(
            fr.parent,
            fr.pred,
            &fr.fwd,
            &[fr.false_br, fr.true_br],
            &res_facts,
            st.span,
        );
        let outs = ctx.try_zir(g, (zed_zir::NodeId(0), Vec::new())).1;
        ctx.set_region_results(fr.parent, &outs);
    }
    ctx.rollback_scope(st.scope_mark);
    emit_for_outer_theta_gamma(ctx, &mut st, vals);
}

fn emit_for_outer_theta_gamma(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ForLowerState,
    vals: &mut Vec<ValueId>,
) {
    let carried_facts = for_carried_facts(st);
    let br_run_params = ctx
        .builder
        .module()
        .regions
        .get(st.br_run)
        .map(|r| r.params.clone())
        .unwrap_or_default();
    let th_res = ctx.builder.emit_theta(
        st.br_run,
        st.theta_body,
        &br_run_params,
        &carried_facts,
        st.span,
    );
    let touts = ctx.try_zir(th_res, (zed_zir::NodeId(0), Vec::new())).1;
    let mut run_res = vec![touts[3], touts[4], touts[5]];
    run_res.extend_from_slice(&touts[6..]);
    ctx.set_region_results(st.br_run, &run_res);

    ctx.cur_region = st.parent;
    let acc_f = for_acc_fact(st);
    let mut outer_facts = vec![
        acc_f.clone(),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::unknown(),
    ];
    extend_port_facts(&mut outer_facts, &st.port_syms);
    let g_res = ctx.builder.emit_gamma(
        st.parent,
        st.enter_pred,
        &st.outer_fwd,
        &[st.br_zero, st.br_run],
        &outer_facts,
        st.span,
    );
    let outs = ctx.try_zir(g_res, (zed_zir::NodeId(0), Vec::new())).1;
    store_region_ports(ctx, st.parent, &st.port_syms, &outs, 3);
    let out = finalize_for_outer_val(ctx, st, acc_f, &outs);
    vals.push(out);
    close_for_iter_atom_guard(ctx, st, vals);
}

fn finalize_for_outer_val(
    ctx: &mut ZirLowerer<'_>,
    st: &ForLowerState,
    acc_f: EdgeFact,
    outs: &[ValueId],
) -> ValueId {
    if st.inherited_acc.is_some() {
        let tup_f = EdgeFact::typed(ZirType::Tuple(vec![
            acc_f.ty,
            ZirType::Bool,
            ZirType::Unknown,
        ]));
        ctx.emit_prim(
            st.parent,
            PrimOp::TupleMake,
            &[outs[0], outs[1], outs[2]],
            tup_f,
            st.span,
        )
    } else if st.any_guard_fallible {
        let is_err = ctx.emit_prim(
            st.parent,
            PrimOp::IsAnyAtom,
            &[outs[2]],
            EdgeFact::typed(ZirType::Bool),
            st.span,
        );
        let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.set_region_results(br_ok, &[outs[0]]);
        let (br_err, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.set_region_results(br_err, &[outs[2]]);
        ctx.emit_gamma(
            st.parent,
            is_err,
            &[],
            &[br_ok, br_err],
            &st.out_fact,
            st.span,
        )
    } else {
        outs[0]
    }
}

pub(crate) fn emit_for_step_lt(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    idx: ValueId,
    len: ValueId,
    span: Span,
) -> ValueId {
    let one = ctx.emit_const(
        reg,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        span,
    );
    let next_i = ctx.emit_prim(
        reg,
        PrimOp::Add,
        &[idx, one],
        EdgeFact::typed(ZirType::Int),
        span,
    );
    ctx.emit_prim(
        reg,
        PrimOp::Lt,
        &[next_i, len],
        EdgeFact::typed(ZirType::Bool),
        span,
    )
}

#[derive(Default)]
pub(crate) struct SplitForBody {
    pub(crate) while_conds: Vec<ExprId>,
    pub(crate) body_items: Vec<ForBodyItem>,
    pub(crate) post_items: Vec<ForBodyItem>,
    pub(crate) until_conds: Vec<ExprId>,
    pub(crate) body_tail: Option<ExprId>,
    pub(crate) post_effect: Option<ExprId>,
}

pub(crate) fn split_for_body(ctx: &ZirLowerer<'_>, body: ExprId) -> SplitForBody {
    let sp = split_for_body_uniform(ctx.ast, ctx.resolved, ctx.typed, ctx.interner, body);
    SplitForBody {
        while_conds: sp.while_conds,
        body_items: sp.body_items,
        post_items: sp.post_items,
        until_conds: sp.until_conds,
        body_tail: sp.body_tail,
        post_effect: sp.post_effect,
    }
}

/// Initializes a [`ForLowerState`] for `enter_for_zir`.
pub(crate) fn init_for_lower_state(
    ctx: &mut ZirLowerer<'_>,
    mut gens: Vec<ForGen>,
    guard: Option<ExprId>,
    body: ExprId,
    inherited_acc: Option<ValueId>,
    out_fact: EdgeFact,
    span: Span,
) -> (ExprId, ForLowerState) {
    let gen_clause = gens.remove(0);
    let iter_expr = gen_clause.iter;
    let raw_iter_fact = ctx.expr_fact(iter_expr);
    let (iter_kind, key_fact, elem_fact, iter_src_fact, iter_can_atom) =
        classify_for_iter_fact(&raw_iter_fact);
    let parts = if gens.is_empty() {
        split_for_body(ctx, body)
    } else {
        SplitForBody::default()
    };
    let is_empty_body = ctx.typed.blocks.is_empty_form(body);
    let any_guard_fallible = for_has_fallible_guard(ctx, &gens, guard, &parts);
    let port_syms = collect_for_port_syms(ctx, &gens, guard, body);
    let st = ForLowerState {
        parent: ctx.cur_region,
        iter_guard: None,
        gen_clause,
        remaining_gens: gens,
        guard,
        body_expr: body,
        inherited_acc,
        while_conds: parts.while_conds,
        guard_idx: 0,
        body_items: parts.body_items,
        post_items: parts.post_items,
        item_idx: 0,
        in_post_items: false,
        until_conds: parts.until_conds,
        body_tail: parts.body_tail,
        post_effect: parts.post_effect,
        active_post_eff: None,
        saved_body_val: None,
        pending_discard: None,
        mut_wave: None,
        is_empty_body,
        iter_kind,
        iter_can_atom,
        any_guard_fallible,
        key_fact,
        elem_fact,
        iter_src_fact,
        out_fact,
        span,
        br_zero: RegionId(0),
        br_run: RegionId(0),
        enter_pred: ValueId(0),
        theta_body: RegionId(0),
        cur_reg: RegionId(0),
        cur_params: [ValueId(0); 6],
        outer_fwd: Vec::new(),
        port_syms,
        next_acc: ValueId(0),
        next_stopped: ValueId(0),
        next_err: ValueId(0),
        scope_mark: ctx.mark_scope(),
        active_tree: None,
        gammas: Vec::new(),
        stage: ForStage::Iter,
    };
    (iter_expr, st)
}

fn for_has_fallible_guard(
    ctx: &mut ZirLowerer<'_>,
    gens: &[ForGen],
    guard: Option<ExprId>,
    parts: &SplitForBody,
) -> bool {
    !gens.is_empty()
        || guard
            .iter()
            .chain(parts.while_conds.iter())
            .chain(parts.until_conds.iter())
            .any(|&c| ctx.expr_fact(c).ty != ZirType::Bool)
        || for_body_has_fallible_discard(
            ctx.ast,
            ctx.typed,
            &parts.body_items,
            &parts.post_items,
            parts.post_effect,
        )
}

fn collect_for_port_syms(
    ctx: &ZirLowerer<'_>,
    gens: &[ForGen],
    guard: Option<ExprId>,
    body: ExprId,
) -> Vec<zed_intern::SymId> {
    let mut roots = vec![body];
    if let Some(g) = guard {
        roots.push(g);
    }
    roots.extend(gens.iter().map(|g| g.iter));
    collect_stdio_push_ports(ctx, &roots)
}

pub(crate) fn for_acc_fact(st: &ForLowerState) -> EdgeFact {
    if st.mut_wave.is_some() {
        return st.out_fact.clone();
    }
    if st.is_empty_body {
        return EdgeFact::typed(ZirType::Unit);
    }
    let (pure_out, _) = strip_union_atoms(&st.out_fact.ty);
    if matches!(pure_out, ZirType::Array(_)) {
        EdgeFact::typed(pure_out)
    } else {
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)))
    }
}

pub(crate) fn for_carried_facts(st: &ForLowerState) -> Vec<EdgeFact> {
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut facts = vec![
        int_f.clone(),
        int_f,
        st.iter_src_fact.clone(),
        for_acc_fact(st),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::unknown(),
    ];
    extend_port_facts(&mut facts, &st.port_syms);
    facts
}

pub(crate) fn maybe_append_broken_post_theta_frame(
    ctx: &mut ZirLowerer<'_>,
    frame: &PostThetaBareFrame,
    bare_val: ValueId,
) -> ValueId {
    if !frame.track_frames || !frame.has_barriers {
        return frame.frames_map;
    }
    let int_f = EdgeFact::typed(ZirType::Int);
    let specs = [
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(frame.frames_state_fact.clone()),
        ParamSpec::new(frame.bare_fact.clone()),
    ];
    let (br_false, pf) = ctx.create_region(RegionKind::GammaBranch, &specs);
    ctx.set_region_results(br_false, &[pf[1]]);
    let (br_true, pt) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let one = ctx.emit_const(
        br_true,
        ConstVal::Int(Int::from(1)),
        int_f.clone(),
        frame.span,
    );
    let brk_key = ctx.emit_prim(br_true, PrimOp::Sub, &[pt[0], one], int_f, frame.span);
    let updated = insert_and_trim_frame_map_raw(
        ctx,
        br_true,
        frame.frame_bound,
        &frame.frames_state_fact,
        frame.span,
        pt[1],
        brk_key,
        pt[2],
    );
    ctx.set_region_results(br_true, &[updated]);
    ctx.emit_gamma(
        frame.eval_reg,
        frame.broke,
        &[frame.steps, frame.frames_map, bare_val],
        &[br_false, br_true],
        &frame.frames_state_fact,
        frame.span,
    )
}

pub(crate) fn start_cond_tree_batch(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    first_upd_idx: usize,
    root: ExprId,
) -> Option<LoopAdvance> {
    let first = st.parsed.primed_updates.get(first_upd_idx)?;
    let &first_carry = st.next_gen_vals.get(first.gv_idx)?;
    let span = first.span;
    let mut rvalue_syms = Vec::new();
    let mut rvalue_seen = FastHashSet::default();
    collect_expr_ident_syms(ctx.ast, &[root], &mut rvalue_syms, &mut rvalue_seen);
    let fact_of = |gv_idx: usize| {
        st.gen_facts
            .get(gv_idx)
            .cloned()
            .unwrap_or_else(EdgeFact::unknown)
    };
    let mut targets = vec![PrimedTreeTarget {
        base_sym: first.base_sym,
        primed_sym: first.primed_sym,
        fact: fact_of(first.gv_idx),
    }];
    let mut carry_in = vec![first_carry];
    let mut batch_idxs = vec![first_upd_idx];
    let mut seen_gvs = FastHashSet::default();
    seen_gvs.insert(first.gv_idx);
    if !first.primed_sym.is_some_and(|ps| rvalue_seen.contains(&ps)) {
        while let Some(&StepItem::Primed(next_idx)) = st.pending_items.last() {
            let Some(next_upd) = st.parsed.primed_updates.get(next_idx) else {
                break;
            };
            if !matches!(next_upd.kind, PrimedUpdateKind::CondTree(r2) if r2 == root)
                || seen_gvs.contains(&next_upd.gv_idx)
                || next_upd
                    .primed_sym
                    .is_some_and(|ps| rvalue_seen.contains(&ps))
            {
                break;
            }
            let Some(&next_carry) = st.next_gen_vals.get(next_upd.gv_idx) else {
                break;
            };
            st.pending_items.pop();
            seen_gvs.insert(next_upd.gv_idx);
            batch_idxs.push(next_idx);
            carry_in.push(next_carry);
            targets.push(PrimedTreeTarget {
                base_sym: next_upd.base_sym,
                primed_sym: next_upd.primed_sym,
                fact: fact_of(next_upd.gv_idx),
            });
        }
    }
    let mut tree = GenTreeState::new_primed_batch(targets, carry_in, batch_idxs, span);
    let step = start_gen_tree(ctx, &mut tree, root, &st.parsed.break_stmt_levels);
    dispatch_primed_tree_step(ctx, st, tree, step)
}

pub(crate) fn dispatch_primed_tree_step(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    tree: GenTreeState,
    step: TreeStep,
) -> Option<LoopAdvance> {
    match step {
        TreeStep::EvalExpr(e) => {
            st.active_tree = Some(tree);
            st.stage = LoopStage::EvalPrimedVal;
            Some(LoopAdvance::PushExprs(vec![e]))
        }
        TreeStep::ExecStmt(sid) => {
            st.active_tree = Some(tree);
            st.stage = LoopStage::EvalPrimedStmt;
            Some(LoopAdvance::ExecStmt(sid))
        }
        TreeStep::EvalMutUpdate { call_eid, mode } => {
            st.active_tree = Some(tree);
            st.stage = LoopStage::EvalPrimedVal;
            Some(LoopAdvance::MutMethod { call_eid, mode })
        }
        TreeStep::Done(final_vals) => {
            for (&u_idx, final_val) in tree.batch_upd_idxs.iter().zip(final_vals) {
                if let Some(upd) = st.parsed.primed_updates.get(u_idx) {
                    commit_primed_val(ctx, st, upd.gv_idx, upd.primed_sym, upd.span, final_val);
                }
            }
            None
        }
    }
}
