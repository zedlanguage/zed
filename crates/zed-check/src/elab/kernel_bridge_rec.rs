//! Call-graph collection and call-by-value Z-combinator lowering for self and
//! mutually recursive functions in [`KernelLowerer`].

use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId, Stmt, StmtId};

use crate::elab::ElabError;
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::env::TypedUnit;

pub(crate) fn emit_mutual_scc(
    ctx: &mut KernelLowerer<'_>,
    defs: &[DefId],
) -> Result<(), ElabError> {
    let rec_fn_sym = ctx.fresh_sym();
    let mut lam_terms = Vec::with_capacity(defs.len());
    for &def_id in defs {
        if let Some(item) = lower_mutual_member(ctx, def_id, defs, rec_fn_sym)? {
            lam_terms.push(item);
        }
    }
    let span = Span::synthetic();
    let tup = ctx
        .arena
        .alloc_spanned(Term::Tuple(lam_terms.iter().map(|x| x.2).collect()), span);
    let pack = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: vec![rec_fn_sym],
            body: tup,
        },
        span,
    );
    let fixed_tup = apply_thunk_z(ctx, pack, span);
    let scc_sym = ctx.fresh_sym();
    ctx.preamble.push((scc_sym, fixed_tup));

    for (slot, (def_id, name, _, fspan)) in lam_terms.into_iter().enumerate() {
        let scc_ref = ctx.arena.alloc_spanned(Term::Var(scc_sym), fspan);
        let idx = ctx
            .arena
            .alloc_spanned(Term::Lit(Value::Int(Int::from(slot as i64))), fspan);
        let proj = ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::TupleGet,
                args: vec![scc_ref, idx],
            },
            fspan,
        );
        let fn_sym = def_sym(def_id);
        ctx.preamble.push((fn_sym, proj));
        let _ = ctx.def_terms.insert(def_id, proj);
        ctx.functions.push((name, def_id, fn_sym));
    }
    Ok(())
}

fn lower_mutual_member(
    ctx: &mut KernelLowerer<'_>,
    def_id: DefId,
    defs: &[DefId],
    rec_fn_sym: SymId,
) -> Result<Option<(DefId, SymId, TermId, Span)>, ElabError> {
    let (name, params, is_method, body_expr, span) = {
        let Some(info) = ctx.func_infos.get(&def_id) else {
            return Ok(None);
        };
        (
            info.name,
            info.params.clone(),
            info.is_method,
            info.body,
            info.span,
        )
    };
    let mark = ctx.sym_undo.len();
    let param_syms = ctx.bind_func_params(&params, is_method);
    let mut body_term = ctx.lower_expr_iter(body_expr)?;
    ctx.rollback_scope(mark);

    let tup_sym = ctx.fresh_sym();
    for (slot, &peer_def) in defs.iter().enumerate().rev() {
        let tup_ref = ctx.arena.alloc_spanned(Term::Var(tup_sym), span);
        let idx = ctx
            .arena
            .alloc_spanned(Term::Lit(Value::Int(Int::from(slot as i64))), span);
        let get = ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::TupleGet,
                args: vec![tup_ref, idx],
            },
            span,
        );
        body_term = ctx.arena.alloc_spanned(
            Term::Let {
                name: def_sym(peer_def),
                value: get,
                body: body_term,
            },
            span,
        );
    }
    let rec_var = ctx.arena.alloc_spanned(Term::Var(rec_fn_sym), span);
    let call_rec = ctx.arena.alloc_spanned(
        Term::App {
            callee: rec_var,
            args: Vec::new(),
        },
        span,
    );
    let wrapped_body = ctx.arena.alloc_spanned(
        Term::Let {
            name: tup_sym,
            value: call_rec,
            body: body_term,
        },
        span,
    );
    let lam = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: param_syms,
            body: wrapped_body,
        },
        span,
    );
    Ok(Some((def_id, name, lam, span)))
}

pub(crate) fn wrap_z_combinator(
    ctx: &mut KernelLowerer<'_>,
    fn_sym: SymId,
    inner_lam: TermId,
    arity: usize,
    span: Span,
) -> TermId {
    let gen_f = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: vec![fn_sym],
            body: inner_lam,
        },
        span,
    );
    let f_sym = ctx.fresh_sym();
    let h1 = z_half(ctx, f_sym, arity, span);
    let h2 = z_half(ctx, f_sym, arity, span);
    let app_z = ctx.arena.alloc_spanned(
        Term::App {
            callee: h1,
            args: vec![h2],
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Let {
            name: f_sym,
            value: gen_f,
            body: app_z,
        },
        span,
    )
}

fn z_half(ctx: &mut KernelLowerer<'_>, f_sym: SymId, arity: usize, span: Span) -> TermId {
    let x_sym = ctx.fresh_sym();
    let arg_syms: Vec<SymId> = (0..arity).map(|_| ctx.fresh_sym()).collect();
    let x1 = ctx.arena.alloc_spanned(Term::Var(x_sym), span);
    let x2 = ctx.arena.alloc_spanned(Term::Var(x_sym), span);
    let xx = ctx.arena.alloc_spanned(
        Term::App {
            callee: x1,
            args: vec![x2],
        },
        span,
    );
    let fwd_args: Vec<TermId> = arg_syms
        .iter()
        .map(|&s| ctx.arena.alloc_spanned(Term::Var(s), span))
        .collect();
    let eta_body = ctx.arena.alloc_spanned(
        Term::App {
            callee: xx,
            args: fwd_args,
        },
        span,
    );
    let eta = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: arg_syms,
            body: eta_body,
        },
        span,
    );
    let f_ref = ctx.arena.alloc_spanned(Term::Var(f_sym), span);
    let call_f = ctx.arena.alloc_spanned(
        Term::App {
            callee: f_ref,
            args: vec![eta],
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Lambda {
            params: vec![x_sym],
            body: call_f,
        },
        span,
    )
}

fn apply_thunk_z(ctx: &mut KernelLowerer<'_>, pack: TermId, span: Span) -> TermId {
    let p_sym = ctx.fresh_sym();
    let h1 = thunk_z_half(ctx, p_sym, span);
    let h2 = thunk_z_half(ctx, p_sym, span);
    let app = ctx.arena.alloc_spanned(
        Term::App {
            callee: h1,
            args: vec![h2],
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Let {
            name: p_sym,
            value: pack,
            body: app,
        },
        span,
    )
}

fn thunk_z_half(ctx: &mut KernelLowerer<'_>, p_sym: SymId, span: Span) -> TermId {
    let x_sym = ctx.fresh_sym();
    let x1 = ctx.arena.alloc_spanned(Term::Var(x_sym), span);
    let x2 = ctx.arena.alloc_spanned(Term::Var(x_sym), span);
    let xx = ctx.arena.alloc_spanned(
        Term::App {
            callee: x1,
            args: vec![x2],
        },
        span,
    );
    let thunk = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: Vec::new(),
            body: xx,
        },
        span,
    );
    let p_ref = ctx.arena.alloc_spanned(Term::Var(p_sym), span);
    let call_p = ctx.arena.alloc_spanned(
        Term::App {
            callee: p_ref,
            args: vec![thunk],
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Lambda {
            params: vec![x_sym],
            body: call_p,
        },
        span,
    )
}

pub(crate) fn collect_direct_callees(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    root: ExprId,
    out: &mut Vec<DefId>,
) {
    let mut expr_work = vec![root];
    let mut stmt_work: Vec<StmtId> = Vec::new();
    while !expr_work.is_empty() || !stmt_work.is_empty() {
        while let Some(sid) = stmt_work.pop() {
            match ast.stmt(sid) {
                Some(Stmt::Bind { value, .. } | Stmt::Expr(value) | Stmt::Push { value, .. }) => {
                    expr_work.push(*value);
                }
                Some(Stmt::Return(es)) => expr_work.extend(es.iter().copied()),
                _ => {}
            }
        }
        if let Some(eid) = expr_work.pop() {
            if let Some(def_id) = typed.selected_call(eid) {
                out.push(def_id);
            }
            if let Some(Resolution::Single(def_id)) = resolved.expr_resolution(eid) {
                out.push(*def_id);
            }
            push_expr_children(ast, eid, &mut expr_work, &mut stmt_work);
        }
    }
}

fn push_expr_children(
    ast: &AstArena,
    eid: ExprId,
    exprs: &mut Vec<ExprId>,
    stmts: &mut Vec<StmtId>,
) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Unary { operand, .. }
        | Expr::Is { expr: operand, .. }
        | Expr::Field {
            receiver: operand, ..
        } => exprs.push(*operand),
        Expr::Binary { lhs, rhs, .. }
        | Expr::InfixCall { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            exprs.push(*lhs);
            exprs.push(*rhs);
        }
        Expr::Range { start, end, .. } => {
            exprs.push(*start);
            if let Some(e) = end {
                exprs.push(*e);
            }
        }
        Expr::Tuple(items) | Expr::Array(items) => exprs.extend(items.iter().copied()),
        _ => push_ctrl_children(expr, exprs, stmts),
    }
}

fn push_ctrl_children(expr: &Expr, exprs: &mut Vec<ExprId>, stmts: &mut Vec<StmtId>) {
    match expr {
        Expr::Call { callee, args } => {
            exprs.push(*callee);
            for a in args {
                if let Some(v) = a.value {
                    exprs.push(v);
                }
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            exprs.push(*receiver);
            for a in args {
                if let Some(v) = a.value {
                    exprs.push(v);
                }
            }
        }
        Expr::Block {
            stmts: bstmts,
            tail,
        } => {
            stmts.extend(bstmts.iter().copied());
            if let Some(t) = tail {
                exprs.push(*t);
            }
        }
        Expr::Lambda { body, .. } => exprs.push(*body),
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            exprs.push(*cond);
            exprs.push(*then_branch);
            if let Some(eb) = else_branch {
                exprs.push(*eb);
            }
        }
        Expr::Else { expr: base, arms } => {
            exprs.push(*base);
            for a in arms {
                exprs.push(a.body);
            }
        }
        Expr::Match { scrutinee, arms } => {
            exprs.push(*scrutinee);
            for a in arms {
                exprs.push(a.body);
            }
        }
        _ => {}
    }
}
