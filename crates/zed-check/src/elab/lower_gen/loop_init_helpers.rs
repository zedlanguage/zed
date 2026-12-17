//! Shared loop parsing, ring/frame setup, post-`Theta` fallback, and guard
//! continuation helpers backing [`crate::elab::lower_gen_parse`],
//! [`crate::elab::lower_gen_loop_ops`], [`super::finish_ops`], and
//! [`crate::elab::lower_gen_body`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId, IndexKey, StmtId};
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use super::finish_ops::PostThetaBareFrame;
use super::for_theta::dispatch_primed_tree_step;
use super::unpacked::int_const_fact;
use crate::elab::lower_expr_step::{ZirLowerer, pop_val};
use crate::elab::lower_gen_body::{LoopAdvance, LoopLowerState, LoopStage};
use crate::elab::lower_gen_branch::{resume_gen_tree_stmt, resume_gen_tree_val};
use crate::elab::lower_gen_break::{ExternalFramesDemand, dispatch_loop_break_tree_step};
use crate::elab::lower_gen_loop_ops::{
    emit_array_get, schedule_next_while_or_finish, step_guard_chain,
};
use crate::elab::lower_gen_parse::{
    InitEvalSpec, InitTargetKind, ParsedLoopBody, dedup_array_fact,
};
use crate::gen_check::GenLoopPlan;
use crate::gen_check::boundary_expr::extract_index_key_const_interval;

pub(crate) enum PreOrderItem {
    Expr(ExprId),
    Stmt(StmtId),
}

pub(crate) fn expand_neg_boundary(
    ast: &AstArena,
    interner: &Interner,
    var_sym: SymId,
    keys: &[IndexKey],
    value: ExprId,
    gv_idx_map: &FastHashMap<SymId, usize>,
    out: &mut ParsedLoopBody,
) {
    let (Some(&gv_idx), [key]) = (gv_idx_map.get(&var_sym), keys) else {
        return;
    };
    let Some((lo, hi)) = extract_index_key_const_interval(ast, interner, *key)
        .filter(|&(lo, hi)| lo <= hi && hi < 0)
    else {
        return;
    };
    let need = u32::try_from(lo.unsigned_abs()).unwrap_or(u32::MAX);
    out.neg_depths[gv_idx] = out.neg_depths[gv_idx].max(need);
    match *key {
        IndexKey::Expr { .. } => out.init_specs.push(InitEvalSpec {
            kind: InitTargetKind::NegPoint {
                gv_idx,
                neg_step: lo,
            },
            bound_var: None,
            value,
        }),
        IndexKey::Bound {
            name, span: bspan, ..
        } => {
            for neg_step in lo..=hi {
                out.init_specs.push(InitEvalSpec {
                    kind: InitTargetKind::NegPoint { gv_idx, neg_step },
                    bound_var: Some((name, bspan, neg_step)),
                    value,
                });
            }
        }
    }
}

pub(crate) fn push_preorder_expr_children(
    ast: &AstArena,
    cur: ExprId,
    stack: &mut Vec<PreOrderItem>,
) {
    match ast.expr(cur) {
        Some(Expr::Annotated { expr, .. }) => stack.push(PreOrderItem::Expr(*expr)),
        Some(Expr::Block { stmts, tail }) => {
            if let Some(t) = tail {
                stack.push(PreOrderItem::Expr(*t));
            }
            for &sid in stmts.iter().rev() {
                stack.push(PreOrderItem::Stmt(sid));
            }
        }
        Some(Expr::If {
            then_branch,
            else_branch,
            ..
        }) => {
            if let Some(eb) = else_branch {
                stack.push(PreOrderItem::Expr(*eb));
            }
            stack.push(PreOrderItem::Expr(*then_branch));
        }
        Some(Expr::Match { arms, .. }) => {
            for arm in arms.iter().rev() {
                stack.push(PreOrderItem::Expr(arm.body));
            }
        }
        _ => {}
    }
}

pub(crate) fn build_ring_offsets(
    parsed: &ParsedLoopBody,
    gen_facts: &[EdgeFact],
) -> (Vec<Option<u32>>, EdgeFact) {
    let mut offset_by_gv = vec![None; gen_facts.len()];
    let mut elem_tys = Vec::new();
    let mut cur_off = 0u32;
    for (gv_idx, &depth) in parsed.ring_depths.iter().enumerate() {
        if depth > 0 && !parsed.unbounded_self_frames {
            offset_by_gv[gv_idx] = Some(cur_off);
            cur_off = cur_off.saturating_add(depth);
            let elem_ty = gen_facts
                .get(gv_idx)
                .map_or(ZirType::Unknown, |f| f.ty.clone());
            elem_tys.push(elem_ty);
        }
    }
    let hist_fact = dedup_array_fact(elem_tys.into_iter());
    (offset_by_gv, hist_fact)
}

pub(crate) fn resolve_frame_tracking(
    plan: &GenLoopPlan,
    unbounded_self_frames: bool,
    ext_demand: ExternalFramesDemand,
) -> (bool, Option<u64>) {
    if unbounded_self_frames {
        return (true, None);
    }
    match ext_demand {
        ExternalFramesDemand::None => (false, None),
        ExternalFramesDemand::Unbounded => match plan.demanded_bound {
            Some(0) => (false, None),
            bound => (true, bound),
        },
        ExternalFramesDemand::Bounded(k) => {
            let bound = plan.demanded_bound.map_or(k, |b| b.max(k));
            if bound == 0 {
                (false, None)
            } else {
                (true, Some(bound))
            }
        }
    }
}

pub(crate) fn index_loop_names(
    plan: &GenLoopPlan,
) -> (FastHashMap<SymId, usize>, FastHashMap<SymId, usize>) {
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

pub(crate) fn emit_per_step_fallback(
    ctx: &mut ZirLowerer<'_>,
    frame: &PostThetaBareFrame,
    locals_buf: ValueId,
    bare_slot: usize,
    post_val: ValueId,
) -> ValueId {
    let zero = ctx.emit_const(
        frame.eval_reg,
        ConstVal::Int(zed_num::Int::from(0)),
        int_const_fact(0),
        frame.span,
    );
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let is_zero = ctx.emit_prim(
        frame.eval_reg,
        PrimOp::Eq,
        &[frame.steps, zero],
        bool_f.clone(),
        frame.span,
    );
    let use_fb = ctx.emit_prim(
        frame.eval_reg,
        PrimOp::Or,
        &[is_zero, frame.broke],
        bool_f,
        frame.span,
    );
    let (br_step, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let step_v = emit_array_get(
        ctx,
        br_step,
        locals_buf,
        bare_slot,
        &frame.bare_fact,
        frame.span,
    );
    ctx.set_region_results(br_step, &[step_v]);
    let (br_fb, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_fb, &[post_val]);
    ctx.emit_gamma(
        frame.eval_reg,
        use_fb,
        &[],
        &[br_step, br_fb],
        &frame.bare_fact,
        frame.span,
    )
}

pub(crate) fn materialize_fresh_facet_val(
    ctx: &mut ZirLowerer<'_>,
    parent: RegionId,
    val: ValueId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let pred = ctx.emit_const(
        parent,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let spec = [ParamSpec::new(fact.clone())];
    let (br_f, pf) = ctx.create_region(RegionKind::GammaBranch, &spec);
    ctx.set_region_results(br_f, &[pf[0]]);
    let (br_t, pt) = ctx.create_region(RegionKind::GammaBranch, &spec);
    ctx.set_region_results(br_t, &[pt[0]]);
    ctx.emit_gamma(parent, pred, &[val], &[br_f, br_t], fact, span)
}

pub(crate) fn step_resume_break_tree(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    level: u32,
    val: Option<ValueId>,
) -> Option<LoopAdvance> {
    if let Some(mut tree) = st.active_tree.take() {
        let step = match val {
            Some(v) => resume_gen_tree_val(ctx, &mut tree, v, &st.parsed.break_stmt_levels),
            None => resume_gen_tree_stmt(ctx, &mut tree, &st.parsed.break_stmt_levels),
        };
        if let Some(adv) = dispatch_loop_break_tree_step(st, level, tree, step) {
            return Some(adv);
        }
    }
    None
}

pub(crate) fn step_resume_primed_tree(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    val: Option<ValueId>,
) -> LoopAdvance {
    if let Some(mut tree) = st.active_tree.take() {
        let step = match val {
            Some(v) => resume_gen_tree_val(ctx, &mut tree, v, &st.parsed.break_stmt_levels),
            None => resume_gen_tree_stmt(ctx, &mut tree, &st.parsed.break_stmt_levels),
        };
        if let Some(adv) = dispatch_primed_tree_step(ctx, st, tree, step) {
            return adv;
        }
    }
    st.stage = LoopStage::NextItem;
    LoopAdvance::Continue
}

pub(crate) fn record_evaluated_init(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    spec_idx: usize,
    val: ValueId,
) {
    let Some(spec) = st.parsed.init_specs.get(spec_idx).cloned() else {
        return;
    };
    match spec.kind {
        InitTargetKind::UnkeyedNames(names) if names.len() == 1 => {
            st.unkeyed_inits.insert(names[0], val);
        }
        InitTargetKind::UnkeyedNames(names) => {
            for (i, sym) in names.into_iter().enumerate() {
                let f = st.gen_var_fact_by_name(sym);
                let elem = ctx.emit_prim(
                    ctx.cur_region,
                    PrimOp::TupleGet(u32::try_from(i).unwrap_or(0)),
                    &[val],
                    f,
                    st.span,
                );
                st.unkeyed_inits.insert(sym, elem);
            }
        }
        InitTargetKind::NegPoint { gv_idx, neg_step } => {
            st.neg_inits.insert((gv_idx, neg_step), val);
        }
    }
}

pub(crate) fn step_after_until(
    ctx: &mut ZirLowerer<'_>,
    st: &mut LoopLowerState,
    vals: &mut Vec<ValueId>,
) -> LoopAdvance {
    let u_val = pop_val(vals);
    let Some(mut chain) = st.guard_chain.take() else {
        return schedule_next_while_or_finish(ctx, st);
    };
    if let Some(next_cond) = step_guard_chain(ctx, &mut chain, u_val, st.span) {
        st.guard_chain = Some(chain);
        return LoopAdvance::PushExprs(vec![next_cond]);
    }
    let (after_until, u_fail) = chain.finish(ctx, st.span);
    st.cur_reg = ctx.cur_region;
    st.after_until = after_until;
    st.step_fail_atom = u_fail;
    schedule_next_while_or_finish(ctx, st)
}

#[cfg(test)]
mod tests {
    use crate::elab::lower_unit_to_kernel;
    use crate::elaborate_module_source;
    use zed_intern::Interner;
    use zed_span::FileId;

    #[test]
    fn loop_fallible_guard_frames_per_step_state_only_and_for_atom_union() {
        let src = r#"
may_ok(c: bool, i: int) -> bool | #bad = if c then i < 3 else #bad;
may_arr(c: bool) -> [int] | #noArr = if c then [1, 2, 3] else #noArr;
fallible_per_step_with_frames(c: bool) -> int = {
    lp = loop i {
        initial acc = 4;
        while may_ok(c, i);
        acc' = @pure (acc + 1);
        acc
    };
    _fs = lp::frames with bound(4);
    lp else #bad -> -1
};
fallible_per_step_no_frames(c: bool) -> int = {
    lp = loop i {
        initial acc = 4;
        while may_ok(c, i);
        acc' = acc + 1;
        acc
    };
    lp else #bad -> -1
};
for_atom_union(c: bool) -> [int] | #noArr = {
    s[-1] = 0;
    for x in may_arr(c) {
        s = s[-1] + x;
        s
    }
};
"#;
        let mut interner = Interner::new();
        let (p, r, t, _) = elaborate_module_source(FileId(0), src, &mut interner).expect("elab");
        assert!(lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner).is_ok());
    }

    #[test]
    fn packed_ten_gen_vars_until_loop() {
        let src = r#"
packed_ten() -> int = loop i {
    initial a0 = 0; initial a1 = 1; initial a2 = 2; initial a3 = 3; initial a4 = 4;
    initial a5 = 5; initial a6 = 6; initial a7 = 7; initial a8 = 8; initial a9 = 9;
    a0' = a0 + 1; a1' = a1 + 1; a2' = a2 + 1; a3' = a3 + 1; a4' = a4 + 1;
    a5' = a5 + 1; a6' = a6 + 1; a7' = a7 + 1; a8' = a8 + 1; a9' = a9 + 1;
    until i >= 2;
    a0' + a9'
};
"#;
        let mut interner = Interner::new();
        let (p, r, t, _) = elaborate_module_source(FileId(0), src, &mut interner).expect("elab");
        assert!(lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner).is_ok());
    }
}
