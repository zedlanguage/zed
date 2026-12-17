//! Statement, block, loop/for, record, display, and interpolation scheduling helpers
//! for `zed-check::inexact`.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    Annot, BindTarget, Decl, DeclId, DisplayExpr, ExprId, FieldUpdate, ForGen, IndexKey,
    InitTarget, RecordField, Stmt, StmtId, StringPart, TypeId as AstTypeId,
};

use crate::infer_step::PunSite;

use super::ast_parse::precision_from_annots;
use super::eval::{EvalState, FlowStep};
use super::eval_finish::record_expr_val;
use super::transfer::{TransferCtx, ValInfo};
use super::{DeadBranchOracle, PrecisionTable};

pub(super) fn eval_record_sched(st: &mut EvalState, eid: ExprId, fields: &[RecordField]) {
    st.stack.push(FlowStep::FinishJoin(eid, fields.len()));
    for (idx, f) in fields.iter().enumerate().rev() {
        match f.value {
            Some(v) => st.stack.push(FlowStep::Eval(v)),
            None => st.stack.push(FlowStep::EvalPun {
                sym: Some(f.name),
                site: PunSite::RecordField(eid, u32::try_from(idx).unwrap_or(u32::MAX)),
                span: f.span,
            }),
        }
    }
}

pub(super) fn eval_with_sched(
    st: &mut EvalState,
    eid: ExprId,
    base: ExprId,
    updates: &[FieldUpdate],
) {
    st.stack.push(FlowStep::FinishJoin(eid, 1 + updates.len()));
    for u in updates.iter().rev() {
        st.stack.push(FlowStep::Eval(u.value));
    }
    st.stack.push(FlowStep::Eval(base));
}

pub(super) fn eval_par_bool_sched<D: DeadBranchOracle>(
    dead: &D,
    st: &mut EvalState,
    eid: ExprId,
    operands: &[ExprId],
) {
    let live: Vec<ExprId> = operands
        .iter()
        .copied()
        .filter(|e| !dead.is_dead(*e))
        .collect();
    st.stack.push(FlowStep::FinishParBool(eid, live.len()));
    for e in live.into_iter().rev() {
        st.stack.push(FlowStep::Eval(e));
    }
}

pub(super) fn eval_for_sched(
    st: &mut EvalState,
    eid: ExprId,
    gens: &[ForGen],
    guard: Option<ExprId>,
    body: ExprId,
) {
    st.stack.push(FlowStep::FinishBlock(eid, st.undo.len()));
    st.stack.push(FlowStep::Eval(body));
    if let Some(g) = guard {
        st.stack.push(FlowStep::Discard);
        st.stack.push(FlowStep::Eval(g));
    }
    for gen_clause in gens.iter().rev() {
        let syms: Vec<SymId> = gen_clause
            .binders
            .iter()
            .filter_map(|b| match b {
                BindTarget::Name(s) => Some(*s),
                BindTarget::Wild => None,
            })
            .collect();
        st.stack.push(FlowStep::BindMulti(syms));
        st.stack.push(FlowStep::Eval(gen_clause.iter));
    }
}

pub(super) fn eval_loop_sched(
    st: &mut EvalState,
    eid: ExprId,
    step_var: Option<SymId>,
    body: ExprId,
) {
    st.stack.push(FlowStep::FinishBlock(eid, st.undo.len()));
    st.stack.push(FlowStep::Eval(body));
    if let Some(sv) = step_var {
        st.stack
            .push(FlowStep::BindConst(sv, ValInfo::exact(false)));
    }
}

pub(super) fn eval_interp_sched(st: &mut EvalState, eid: ExprId, parts: &[StringPart]) {
    let holes: Vec<ExprId> = parts
        .iter()
        .filter_map(|p| match p {
            StringPart::Hole(h) => Some(*h),
            StringPart::Literal(_) => None,
        })
        .collect();
    st.stack.push(FlowStep::FinishParBool(eid, holes.len()));
    for h in holes.into_iter().rev() {
        st.stack.push(FlowStep::Eval(h));
    }
}

pub(super) fn eval_display_sched(
    table: &mut PrecisionTable,
    st: &mut EvalState,
    eid: ExprId,
    disp: &DisplayExpr,
) {
    match disp {
        DisplayExpr::Empty => record_expr_val(table, eid, ValInfo::exact(false), &mut st.vals),
        DisplayExpr::Set(xs) => {
            st.stack.push(FlowStep::FinishDisplayKeys {
                expr_id: eid,
                count: xs.len(),
                is_map: false,
            });
            for &x in xs.iter().rev() {
                st.stack.push(FlowStep::Eval(x));
            }
        }
        DisplayExpr::Map(pairs) | DisplayExpr::BiMap(pairs) => {
            st.stack.push(FlowStep::FinishDisplayKeys {
                expr_id: eid,
                count: pairs.len(),
                is_map: true,
            });
            for &(k, v) in pairs.iter().rev() {
                st.stack.push(FlowStep::Eval(v));
                st.stack.push(FlowStep::Eval(k));
            }
        }
    }
}

pub(super) fn eval_block_sched(
    ctx: &TransferCtx<'_>,
    st: &mut EvalState,
    eid: ExprId,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    span: Span,
) {
    st.stack.push(FlowStep::FinishBlock(eid, st.undo.len()));
    if let Some(t) = tail {
        st.stack.push(FlowStep::Eval(t));
    } else {
        st.stack.push(FlowStep::PushExact);
    }
    for &sid in stmts.iter().rev() {
        sched_stmt(ctx, st, sid, span);
    }
}

fn sched_stmt(ctx: &TransferCtx<'_>, st: &mut EvalState, sid: StmtId, fallback_span: Span) {
    let s_span = ctx.ast.stmt_span(sid).unwrap_or(fallback_span);
    match ctx.ast.stmt(sid) {
        Some(Stmt::Bind {
            targets, ty, value, ..
        }) => {
            sched_bind_stmt(st, targets, *ty, *value, None, s_span);
        }
        Some(Stmt::Decl(raw_did)) => {
            sched_decl_stmt(ctx, st, *raw_did, s_span);
        }
        Some(Stmt::Return(exprs)) => {
            st.stack.push(FlowStep::RecordReturn(exprs.len()));
            for &e in exprs.iter().rev() {
                st.stack.push(FlowStep::Eval(e));
            }
        }
        Some(Stmt::Expr(e) | Stmt::While(e) | Stmt::Until(e)) => {
            st.stack.push(FlowStep::Discard);
            st.stack.push(FlowStep::Eval(*e));
        }
        Some(Stmt::Push { target, value }) => {
            st.stack.push(FlowStep::Discard);
            st.stack.push(FlowStep::Eval(*value));
            for &k in target.keys.iter().rev() {
                st.stack.push(FlowStep::Discard);
                st.stack.push(FlowStep::Eval(k));
            }
        }
        Some(stmt) => sched_loop_stmt(st, stmt, s_span),
        None => {}
    }
}

fn sched_loop_stmt(st: &mut EvalState, stmt: &Stmt, s_span: Span) {
    match stmt {
        Stmt::Initial { target, value, .. } => match target {
            InitTarget::Typed { name, ty } => {
                st.stack.push(FlowStep::BindLocal {
                    sym: *name,
                    ty_id: Some(*ty),
                    def_id: None,
                    span: s_span,
                });
                st.stack.push(FlowStep::Eval(*value));
            }
            InitTarget::Names(syms) => {
                st.stack.push(FlowStep::BindMulti(syms.clone()));
                st.stack.push(FlowStep::Eval(*value));
            }
            InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => {
                st.stack.push(FlowStep::Discard);
                st.stack.push(FlowStep::Eval(*value));
                push_index_key_evals(st, keys);
            }
        },
        Stmt::IndexedDef {
            name,
            keys,
            value,
            boundaries,
        } => {
            st.stack.push(FlowStep::BindLocal {
                sym: *name,
                ty_id: None,
                def_id: None,
                span: s_span,
            });
            st.stack.push(FlowStep::Eval(*value));
            push_index_key_evals(st, keys);
            for b in boundaries.iter().rev() {
                st.stack.push(FlowStep::Discard);
                st.stack.push(FlowStep::Eval(b.value));
                push_index_key_evals(st, &b.keys);
            }
        }
        _ => {}
    }
}

fn sched_bind_stmt(
    st: &mut EvalState,
    targets: &[BindTarget],
    ty_id: Option<AstTypeId>,
    value: ExprId,
    def_id: Option<zed_resolve::DefId>,
    span: Span,
) {
    sched_bind_with_annots(st, targets, ty_id, value, def_id, span, None);
}

fn sched_decl_stmt(ctx: &TransferCtx<'_>, st: &mut EvalState, raw_did: DeclId, fallback: Span) {
    let mut did = raw_did;
    let mut annots: Vec<Annot> = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = ctx.ast.decl(did) {
        annots.extend(a.iter().cloned());
        did = *decl;
    }
    let span = ctx.ast.decl_span(did).unwrap_or(fallback);
    let parsed_annots = (!annots.is_empty())
        .then(|| {
            let p = precision_from_annots(ctx.ast, ctx.interner, &annots);
            (p.level.is_some() || !p.invalid_bounds.is_empty()).then_some(p)
        })
        .flatten();
    match ctx.ast.decl(did) {
        Some(Decl::Bind {
            targets, ty, value, ..
        }) => {
            sched_bind_with_annots(
                st,
                targets,
                *ty,
                *value,
                ctx.resolved.decl_def(did),
                span,
                parsed_annots,
            );
        }
        Some(Decl::Push { target, value }) => {
            st.stack.push(FlowStep::Discard);
            st.stack.push(FlowStep::Eval(*value));
            for &k in target.keys.iter().rev() {
                st.stack.push(FlowStep::Discard);
                st.stack.push(FlowStep::Eval(k));
            }
        }
        Some(Decl::Expr(e)) => {
            st.stack.push(FlowStep::Discard);
            if let Some(parsed) = parsed_annots {
                st.stack.push(FlowStep::ApplyLocalAnnots { span, parsed });
            }
            st.stack.push(FlowStep::Eval(*e));
        }
        Some(Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        }) => {
            st.stack.push(FlowStep::BindLocal {
                sym: *name,
                ty_id: None,
                def_id: ctx.resolved.decl_def(did),
                span,
            });
            if let Some(parsed) = parsed_annots {
                st.stack.push(FlowStep::ApplyLocalAnnots { span, parsed });
            }
            st.stack.push(FlowStep::Eval(*value));
            push_index_key_evals(st, keys);
            for b in boundaries.iter().rev() {
                st.stack.push(FlowStep::Discard);
                st.stack.push(FlowStep::Eval(b.value));
                push_index_key_evals(st, &b.keys);
            }
        }
        _ => {}
    }
}

fn sched_bind_with_annots(
    st: &mut EvalState,
    targets: &[BindTarget],
    ty_id: Option<AstTypeId>,
    value: ExprId,
    def_id: Option<zed_resolve::DefId>,
    span: Span,
    parsed_annots: Option<super::ast_parse::ParsedPrecisionAnnot>,
) {
    if let [BindTarget::Name(sym)] = targets {
        st.stack.push(FlowStep::BindLocal {
            sym: *sym,
            ty_id,
            def_id,
            span,
        });
    } else {
        let syms: Vec<SymId> = targets
            .iter()
            .filter_map(|t| match t {
                BindTarget::Name(s) => Some(*s),
                BindTarget::Wild => None,
            })
            .collect();
        st.stack.push(FlowStep::BindMulti(syms));
    }
    if let Some(parsed) = parsed_annots {
        st.stack.push(FlowStep::ApplyLocalAnnots { span, parsed });
    }
    st.stack.push(FlowStep::Eval(value));
}

fn push_index_key_evals(st: &mut EvalState, keys: &[IndexKey]) {
    for k in keys.iter().rev() {
        let e = match k {
            IndexKey::Bound { iter, .. } => *iter,
            IndexKey::Expr { expr, .. } => *expr,
        };
        st.stack.push(FlowStep::Discard);
        st.stack.push(FlowStep::Eval(e));
    }
}
