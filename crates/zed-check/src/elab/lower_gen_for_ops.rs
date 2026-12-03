//! Key-value element binding, `Theta` entry setup, nested stop-flag
//! propagation, guard `Gamma` emission, `Theta` closing, and source-ordered
//! body-splitting helpers backing [`crate::elab::lower_gen_for`].

use zed_hash::FastHashMap;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Expr, ExprId, Stmt, StmtId};
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::lower_expr_step::{ZirLowerer, pop_val};
use crate::elab::lower_gen_break::subtree_has_break;
use crate::elab::lower_gen_for::{ForGuardGamma, ForLowerState};

#[derive(Clone, Copy, Debug)]
pub(crate) enum ForBodyItem {
    Stmt(StmtId),
    BareBreak,
    BreakExpr(ExprId),
}

pub(crate) fn setup_for_theta_entry(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ForLowerState,
    iter_val: ValueId,
) {
    let parent = st.parent;
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let len_op = if st.is_range {
        PrimOp::RangeLen
    } else {
        PrimOp::ArrayLen
    };
    let len_val = ctx.emit_prim(parent, len_op, &[iter_val], int_f.clone(), st.span);
    let zero = ctx.emit_const(parent, ConstVal::Int(Int::from(0)), int_f, st.span);
    let init_acc = st.inherited_acc.unwrap_or_else(|| {
        ctx.emit_prim(parent, PrimOp::ArrayMake, &[], st.out_fact.clone(), st.span)
    });
    let init_stopped = ctx.emit_const(parent, ConstVal::Bool(false), bool_f.clone(), st.span);
    st.enter_pred = ctx.emit_prim(parent, PrimOp::Lt, &[zero, len_val], bool_f, st.span);
    st.outer_fwd = [zero, len_val, iter_val, init_acc, init_stopped];
    let specs = for_carried_specs(st);
    let (br_zero, pz) = ctx.create_region(RegionKind::GammaBranch, &specs);
    ctx.set_region_results(br_zero, &[pz[3], pz[4]]);
    let (br_run, _) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let (theta_body, tp) = ctx.create_region(RegionKind::ThetaBody, &specs);
    st.br_zero = br_zero;
    st.br_run = br_run;
    st.theta_body = theta_body;
    st.cur_reg = theta_body;
    st.cur_params = [tp[0], tp[1], tp[2], tp[3], tp[4]];

    ctx.cur_region = theta_body;
    st.scope_mark = ctx.mark_scope();
    bind_for_elem(ctx, st);
}

pub(crate) fn handle_after_nested_gen(
    ctx: &mut ZirLowerer<'_>,
    mut st: ForLowerState,
    vals: &mut Vec<ValueId>,
) {
    let pair = pop_val(vals);
    st.next_acc = ctx.emit_prim(
        st.cur_reg,
        PrimOp::TupleGet(0),
        &[pair],
        st.out_fact.clone(),
        st.span,
    );
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let inner_stopped = ctx.emit_prim(
        st.cur_reg,
        PrimOp::TupleGet(1),
        &[pair],
        bool_f.clone(),
        st.span,
    );
    st.next_stopped = inner_stopped;
    let not_stopped = ctx.emit_prim(
        st.cur_reg,
        PrimOp::Not,
        &[inner_stopped],
        bool_f.clone(),
        st.span,
    );
    let in_len = emit_for_step_lt(ctx, st.cur_reg, st.cur_params[0], st.cur_params[1], st.span);
    let cont = ctx.emit_prim(
        st.cur_reg,
        PrimOp::And,
        &[not_stopped, in_len],
        bool_f,
        st.span,
    );
    finish_for_theta(ctx, st, cont, vals);
}

/// Binds `for` generator variables: for `for i -> v in xs` binds `i` to the
/// integer key/index and `v` to the indexed element; for `for x in xs` binds
/// `x` to the indexed element.
pub(crate) fn bind_for_elem(ctx: &mut ZirLowerer<'_>, st: &ForLowerState) {
    let get_op = if st.is_range {
        PrimOp::RangeGet
    } else {
        PrimOp::ArrayGet
    };
    let elem = ctx.emit_prim(
        st.cur_reg,
        get_op,
        &[st.cur_params[2], st.cur_params[0]],
        st.elem_fact.clone(),
        st.span,
    );
    match st.gen_clause.binders.as_slice() {
        [key_b, val_b, ..] => {
            if let BindTarget::Name(sym) = *key_b
                && let Some(&def_id) = ctx.binder_defs.get(&(sym, st.gen_clause.span))
            {
                ctx.bind_local(def_id, Some(sym), st.cur_params[0]);
            }
            if let BindTarget::Name(sym) = *val_b
                && let Some(&def_id) = ctx.binder_defs.get(&(sym, st.gen_clause.span))
            {
                ctx.bind_local(def_id, Some(sym), elem);
            }
        }
        [val_b] => {
            if let BindTarget::Name(sym) = *val_b
                && let Some(&def_id) = ctx.binder_defs.get(&(sym, st.gen_clause.span))
            {
                ctx.bind_local(def_id, Some(sym), elem);
            }
        }
        [] => {}
    }
}

pub(crate) fn open_for_gamma(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ForLowerState,
    pred: ValueId,
    continue_on_skip: bool,
    skip_is_true_branch: bool,
) {
    let specs = for_carried_specs(st);
    let (skip_br, ps) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let one = ctx.emit_const(skip_br, ConstVal::Int(Int::from(1)), int_f.clone(), st.span);
    let next_i = ctx.emit_prim(skip_br, PrimOp::Add, &[ps[0], one], int_f, st.span);
    let (cont, stopped) = if continue_on_skip {
        let c = ctx.emit_prim(
            skip_br,
            PrimOp::Lt,
            &[next_i, ps[1]],
            bool_f.clone(),
            st.span,
        );
        let s = ctx.emit_const(skip_br, ConstVal::Bool(false), bool_f, st.span);
        (c, s)
    } else {
        let c = ctx.emit_const(skip_br, ConstVal::Bool(false), bool_f.clone(), st.span);
        let s = ctx.emit_const(skip_br, ConstVal::Bool(true), bool_f, st.span);
        (c, s)
    };
    ctx.set_region_results(skip_br, &[cont, next_i, ps[1], ps[2], ps[3], stopped]);

    let (run_br, pr) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let (false_br, true_br) = if skip_is_true_branch {
        (run_br, skip_br)
    } else {
        (skip_br, run_br)
    };
    st.gammas.push(ForGuardGamma {
        parent: st.cur_reg,
        pred,
        fwd: st.cur_params,
        false_br,
        true_br,
    });
    st.cur_reg = run_br;
    ctx.cur_region = run_br;
    st.cur_params = [pr[0], pr[1], pr[2], pr[3], pr[4]];
}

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
    ctx.set_region_results(
        st.cur_reg,
        &[
            cont,
            next_i,
            st.cur_params[1],
            st.cur_params[2],
            st.next_acc,
            st.next_stopped,
        ],
    );
    let res_facts = for_theta_res_facts(&st);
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
    emit_for_outer_theta_gamma(ctx, &st, vals);
}

fn emit_for_outer_theta_gamma(
    ctx: &mut ZirLowerer<'_>,
    st: &ForLowerState,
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
    ctx.set_region_results(st.br_run, &[touts[3], touts[4]]);

    ctx.cur_region = st.parent;
    let outer_facts = [st.out_fact.clone(), EdgeFact::typed(ZirType::Bool)];
    let g_res = ctx.builder.emit_gamma(
        st.parent,
        st.enter_pred,
        &st.outer_fwd,
        &[st.br_zero, st.br_run],
        &outer_facts,
        st.span,
    );
    let outs = ctx.try_zir(g_res, (zed_zir::NodeId(0), Vec::new())).1;
    let out = if st.inherited_acc.is_some() {
        let pair_fact =
            EdgeFact::typed(ZirType::Tuple(vec![st.out_fact.ty.clone(), ZirType::Bool]));
        ctx.emit_prim(
            st.parent,
            PrimOp::TupleMake,
            &[outs[0], outs[1]],
            pair_fact,
            st.span,
        )
    } else {
        outs[0]
    };
    vals.push(out);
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

pub(crate) struct SplitForBody {
    pub(crate) while_conds: Vec<ExprId>,
    pub(crate) body_items: Vec<ForBodyItem>,
    pub(crate) until_conds: Vec<ExprId>,
    pub(crate) body_tail: Option<ExprId>,
}

pub(crate) fn split_for_body(ctx: &ZirLowerer<'_>, body: ExprId) -> SplitForBody {
    let Some(Expr::Block { stmts, tail }) = ctx.ast.expr(body) else {
        return SplitForBody {
            while_conds: Vec::new(),
            body_items: Vec::new(),
            until_conds: Vec::new(),
            body_tail: Some(body),
        };
    };
    let mut whiles = Vec::new();
    let mut items = Vec::new();
    let mut untils = Vec::new();
    let empty_levels: FastHashMap<StmtId, u32> = FastHashMap::default();
    for &sid in stmts {
        match ctx.ast.stmt(sid) {
            Some(Stmt::While(c)) => whiles.push(*c),
            Some(Stmt::Until(c)) => untils.push(*c),
            Some(Stmt::Break) => items.push(ForBodyItem::BareBreak),
            Some(Stmt::Expr(e)) => {
                if subtree_has_break(ctx.ast, *e, None, &empty_levels) {
                    items.push(ForBodyItem::BreakExpr(*e));
                } else {
                    items.push(ForBodyItem::Stmt(sid));
                }
            }
            _ => items.push(ForBodyItem::Stmt(sid)),
        }
    }
    SplitForBody {
        while_conds: whiles,
        body_items: items,
        until_conds: untils,
        body_tail: *tail,
    }
}

pub(crate) fn for_carried_facts(st: &ForLowerState) -> [EdgeFact; 5] {
    let int_f = EdgeFact::typed(ZirType::Int);
    [
        int_f.clone(),
        int_f,
        st.iter_fact.clone(),
        st.out_fact.clone(),
        EdgeFact::typed(ZirType::Bool),
    ]
}

pub(crate) fn for_carried_specs(st: &ForLowerState) -> [ParamSpec; 5] {
    let f = for_carried_facts(st);
    [
        ParamSpec::new(f[0].clone()),
        ParamSpec::new(f[1].clone()),
        ParamSpec::new(f[2].clone()),
        ParamSpec::new(f[3].clone()),
        ParamSpec::new(f[4].clone()),
    ]
}

fn for_theta_res_facts(st: &ForLowerState) -> [EdgeFact; 6] {
    let f = for_carried_facts(st);
    [
        EdgeFact::typed(ZirType::Bool),
        f[0].clone(),
        f[1].clone(),
        f[2].clone(),
        f[3].clone(),
        f[4].clone(),
    ]
}
