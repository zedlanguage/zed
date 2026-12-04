//! `Theta` closing, outer `Gamma` guard synthesis, and body-splitting helpers
//! backing [`crate::elab::lower_gen_for_ops`].

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId, Stmt};
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_gen_break::subtree_has_break;
use crate::elab::lower_gen_for::ForLowerState;
use crate::elab::lower_gen_for_ops::{ForBodyItem, close_for_iter_atom_guard, strip_union_atoms};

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
            st.next_err,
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
    ctx.set_region_results(st.br_run, &[touts[3], touts[4], touts[5]]);

    ctx.cur_region = st.parent;
    let acc_f = for_acc_fact(st);
    let outer_facts = [
        acc_f.clone(),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::unknown(),
    ];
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
    };
    vals.push(out);
    close_for_iter_atom_guard(ctx, st, vals);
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
    for &sid in stmts {
        match ctx.ast.stmt(sid) {
            Some(Stmt::While(c)) => whiles.push(*c),
            Some(Stmt::Until(c)) => untils.push(*c),
            Some(Stmt::Break) => items.push(ForBodyItem::BareBreak),
            Some(Stmt::Expr(e)) => {
                if subtree_has_break(ctx.ast, *e) {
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

pub(crate) fn for_acc_fact(st: &ForLowerState) -> EdgeFact {
    let (pure_out, _) = strip_union_atoms(&st.out_fact.ty);
    if matches!(pure_out, ZirType::Array(_)) {
        EdgeFact::typed(pure_out)
    } else {
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)))
    }
}

pub(crate) fn for_carried_facts(st: &ForLowerState) -> [EdgeFact; 6] {
    let int_f = EdgeFact::typed(ZirType::Int);
    [
        int_f.clone(),
        int_f,
        st.iter_src_fact.clone(),
        for_acc_fact(st),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::unknown(),
    ]
}

pub(crate) fn for_carried_specs(st: &ForLowerState) -> [ParamSpec; 6] {
    let f = for_carried_facts(st);
    [
        ParamSpec::new(f[0].clone()),
        ParamSpec::new(f[1].clone()),
        ParamSpec::new(f[2].clone()),
        ParamSpec::new(f[3].clone()),
        ParamSpec::new(f[4].clone()),
        ParamSpec::new(f[5].clone()),
    ]
}

fn for_theta_res_facts(st: &ForLowerState) -> [EdgeFact; 7] {
    let f = for_carried_facts(st);
    [
        EdgeFact::typed(ZirType::Bool),
        f[0].clone(),
        f[1].clone(),
        f[2].clone(),
        f[3].clone(),
        f[4].clone(),
        f[5].clone(),
    ]
}
