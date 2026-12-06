//! Strictly iterative AST lowering for `@approx(...)` declarations
//! (`R6-03/fptaylor-bounds`) with lexical block-scope restoration, fail-closed
//! literal parsing, and resolution-checked builtin verification.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Rat;
use zed_resolve::{DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BinOp, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, Param, Stmt, StmtId,
    UnaryOp,
};
use zed_types::{TypeId, TypeNode};

use crate::env::TypedUnit;
use crate::lit::{parse_int_lexeme, parse_rat_lit};

use super::annot::{
    collect_approx_annots, extract_param_bounds, infer_fn_carrier, parse_approx_annot,
};
use super::lower_util::{
    compact_output_last, finish_binary_op, finish_call_op, finish_unary_op, parse_decimal_rat,
};
use super::plan::check_lowered_dag;
use super::{
    CheckedApproxSite, ErrorBoundRefusal, ErrorBoundReport, LoweredNode, LoweredNumericDag,
    LoweredOp, NumericCarrier, refusal_to_diag, validate_approx_budget,
};

/// Audits all top-level `@approx(...)` declarations in `top_decls` using
/// `zed-domains` parameter intervals and symbolic Taylor verification.
#[must_use]
pub fn check_ast_approx_bounds(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> ErrorBoundReport {
    let mut report = ErrorBoundReport::default();
    for &raw_did in top_decls {
        let (approx_annots, inner_did) = collect_approx_annots(ast, interner, raw_did);
        if approx_annots.is_empty() {
            continue;
        }
        let Some(Decl::Function {
            name, params, body, ..
        }) = ast.decl(inner_did)
        else {
            continue;
        };
        let fn_name = interner.resolve(*name).unwrap_or("anon").to_owned();
        let def_id = resolved.decl_def(inner_did);
        let (param_tys, ret_ty) = def_id
            .and_then(|d| typed.def_type(d))
            .and_then(|tid| match typed.arena.get(tid) {
                Some(TypeNode::Fn { params, ret }) => Some((params.as_ref(), Some(*ret))),
                _ => None,
            })
            .unwrap_or((&[], None));
        for annot in approx_annots {
            match check_single_approx_fn(
                ast, interner, resolved, typed, &fn_name, params, *body, param_tys, ret_ty, annot,
            ) {
                Ok(site) => report.verified.push(site),
                Err(refusal) => {
                    report.diagnostics.push(refusal_to_diag(&refusal));
                    report.refusals.push(refusal);
                }
            }
        }
    }
    report
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks one annotated function against AST, interner, ResolvedUnit, TypedUnit, signature types, and annotation"
)]
fn check_single_approx_fn(
    ast: &AstArena,
    interner: &Interner,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    fn_name: &str,
    params: &[Param],
    body: ExprId,
    param_tys: &[TypeId],
    ret_ty: Option<TypeId>,
    annot: &Annot,
) -> Result<CheckedApproxSite, ErrorBoundRefusal> {
    let spec = parse_approx_annot(ast, interner, annot)?;
    let carrier = infer_fn_carrier(typed, ret_ty, spec.span)?;
    validate_approx_budget(carrier, &spec)?;
    let dag = lower_fn_body(
        ast, interner, resolved, typed, fn_name, params, body, param_tys, carrier, spec.span,
    )?;
    check_lowered_dag(dag, carrier, spec)
}

enum LowerStep {
    Eval(ExprId),
    BindLocal(SymId),
    ExitScope(usize),
    FinishUnary(UnaryOp),
    FinishBinary(BinOp),
    FinishCall(String, usize),
}

struct LowerCtx<'a> {
    ast: &'a AstArena,
    interner: &'a Interner,
    resolved: &'a ResolvedUnit,
    carrier: NumericCarrier,
    env_map: FastHashMap<SymId, u32>,
    undo_log: Vec<(SymId, Option<u32>)>,
    nodes: Vec<LoweredNode>,
    stack: Vec<LowerStep>,
    val_stack: Vec<u32>,
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative lowerer converts AST body and typed parameter bounds into a portable LoweredNumericDag"
)]
fn lower_fn_body(
    ast: &AstArena,
    interner: &Interner,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    fn_name: &str,
    params: &[Param],
    body: ExprId,
    param_tys: &[TypeId],
    carrier: NumericCarrier,
    span: Span,
) -> Result<LoweredNumericDag, ErrorBoundRefusal> {
    let (nodes, env_map) = seed_param_nodes(interner, typed, params, param_tys, carrier, span)?;
    let mut ctx = LowerCtx {
        ast,
        interner,
        resolved,
        carrier,
        env_map,
        undo_log: Vec::new(),
        nodes,
        stack: vec![LowerStep::Eval(body)],
        val_stack: Vec::new(),
    };
    while let Some(step) = ctx.stack.pop() {
        match step {
            LowerStep::Eval(eid) => lower_eval_step(&mut ctx, eid)?,
            LowerStep::BindLocal(sym) => {
                let vid = ctx.val_stack.pop().unwrap_or(0);
                let prev = ctx.env_map.insert(sym, vid);
                ctx.undo_log.push((sym, prev));
            }
            LowerStep::ExitScope(mark) => {
                while ctx.undo_log.len() > mark {
                    let Some((sym, prev)) = ctx.undo_log.pop() else {
                        break;
                    };
                    match prev {
                        Some(old) => {
                            ctx.env_map.insert(sym, old);
                        }
                        None => {
                            ctx.env_map.remove(&sym);
                        }
                    }
                }
            }
            LowerStep::FinishUnary(op) => {
                let lop = finish_unary_op(op, &mut ctx.val_stack, span)?;
                let id = push_node(&mut ctx.nodes, lop, carrier);
                ctx.val_stack.push(id);
            }
            LowerStep::FinishBinary(op) => {
                let lop = finish_binary_op(op, &mut ctx.val_stack, span)?;
                let id = push_node(&mut ctx.nodes, lop, carrier);
                ctx.val_stack.push(id);
            }
            LowerStep::FinishCall(cname, arity) => {
                let lop = finish_call_op(&cname, arity, &mut ctx.val_stack, span)?;
                let id = push_node(&mut ctx.nodes, lop, carrier);
                ctx.val_stack.push(id);
            }
        }
    }
    let out_id = ctx.val_stack.pop().unwrap_or(0);
    let nodes = if out_id as usize + 1 != ctx.nodes.len() {
        compact_output_last(&ctx.nodes, out_id)
    } else {
        ctx.nodes
    };
    Ok(LoweredNumericDag {
        name: fn_name.to_owned(),
        span,
        nodes,
    })
}

fn seed_param_nodes(
    interner: &Interner,
    typed: &TypedUnit,
    params: &[Param],
    param_tys: &[TypeId],
    carrier: NumericCarrier,
    span: Span,
) -> Result<(Vec<LoweredNode>, FastHashMap<SymId, u32>), ErrorBoundRefusal> {
    let mut nodes = Vec::with_capacity(params.len());
    let mut env_map = FastHashMap::default();
    for (i, p) in params.iter().enumerate() {
        let pname = interner.resolve(p.name).unwrap_or("arg");
        let Some(&pty) = param_tys.get(i) else {
            return Err(ErrorBoundRefusal::UnboundedInput {
                span,
                param: pname.to_owned(),
            });
        };
        let domain = extract_param_bounds(typed, pty, pname, span)?;
        let id = push_node(
            &mut nodes,
            LoweredOp::Input {
                index: u32::try_from(i).unwrap_or(u32::MAX),
                name: pname.to_owned(),
                domain,
            },
            carrier,
        );
        env_map.insert(p.name, id);
    }
    Ok((nodes, env_map))
}

fn lower_eval_step(ctx: &mut LowerCtx<'_>, eid: ExprId) -> Result<(), ErrorBoundRefusal> {
    let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    let Some(expr) = ctx.ast.expr(eid) else {
        return Err(fail_unsup(span, "missing AST expr".to_owned()));
    };
    match expr {
        Expr::Int(sym) | Expr::Rat(sym) | Expr::Float(sym) => {
            let raw = ctx.interner.resolve(*sym).unwrap_or("");
            let rv = match expr {
                Expr::Int(_) => parse_int_lexeme(raw, false).map(Rat::from_int),
                Expr::Rat(_) => parse_rat_lit(raw),
                _ => parse_decimal_rat(raw),
            };
            let Some(rv) = rv else {
                return Err(fail_unsup(
                    span,
                    format!("unparseable or overflowing literal `{raw}`"),
                ));
            };
            let id = push_node(&mut ctx.nodes, LoweredOp::Const(rv), ctx.carrier);
            ctx.val_stack.push(id);
        }
        Expr::Name(sym) => {
            let Some(&vid) = ctx.env_map.get(sym) else {
                let name = ctx.interner.resolve(*sym).unwrap_or("?");
                return Err(ErrorBoundRefusal::UnboundedInput {
                    span,
                    param: name.to_owned(),
                });
            };
            ctx.val_stack.push(vid);
        }
        Expr::Unary { op, operand } => {
            ctx.stack.push(LowerStep::FinishUnary(*op));
            ctx.stack.push(LowerStep::Eval(*operand));
        }
        Expr::Binary { op, lhs, rhs } => {
            ctx.stack.push(LowerStep::FinishBinary(*op));
            ctx.stack.push(LowerStep::Eval(*rhs));
            ctx.stack.push(LowerStep::Eval(*lhs));
        }
        Expr::Call { callee, args } => lower_call(ctx, *callee, args, span)?,
        Expr::Block { stmts, tail } => lower_block(ctx, stmts, *tail, span)?,
        _ => {
            return Err(ErrorBoundRefusal::UnsupportedExpr {
                span,
                detail: "unsupported expression form inside `@approx`".to_owned(),
            });
        }
    }
    Ok(())
}

fn lower_call(
    ctx: &mut LowerCtx<'_>,
    callee: ExprId,
    args: &[CallArg],
    span: Span,
) -> Result<(), ErrorBoundRefusal> {
    let cname = match ctx.ast.expr(callee) {
        Some(Expr::Name(s)) => ctx.interner.resolve(*s).unwrap_or("").to_owned(),
        _ => {
            return Err(ErrorBoundRefusal::UnsupportedExpr {
                span,
                detail: "indirect call unsupported inside `@approx`".to_owned(),
            });
        }
    };
    if is_shadowed_by_user_def(ctx.resolved, callee) {
        return Err(ErrorBoundRefusal::UnsupportedExpr {
            span,
            detail: format!(
                "user-defined `{cname}` shadows builtin and cannot be verified inside `@approx`"
            ),
        });
    }
    ctx.stack.push(LowerStep::FinishCall(cname, args.len()));
    for arg in args.iter().rev() {
        let Some(v) = arg.value else {
            return Err(ErrorBoundRefusal::UnsupportedExpr {
                span: arg.span,
                detail: "missing call argument inside `@approx`".to_owned(),
            });
        };
        ctx.stack.push(LowerStep::Eval(v));
    }
    Ok(())
}

fn is_shadowed_by_user_def(resolved: &ResolvedUnit, callee: ExprId) -> bool {
    match resolved.expr_resolution(callee) {
        Some(Resolution::Single(def_id)) => !matches!(
            resolved.def(*def_id).map(|d| d.kind),
            Some(DefKind::Prelude { is_func: true })
        ),
        Some(Resolution::Overload(set_id)) => {
            resolved.overload_candidates(*set_id).iter().any(|&did| {
                !matches!(
                    resolved.def(did).map(|d| d.kind),
                    Some(DefKind::Prelude { is_func: true })
                )
            })
        }
        Some(Resolution::Error) | None => false,
        Some(Resolution::Ufcs { .. } | Resolution::UnitQual(_)) => true,
    }
}

fn fail_unsup(span: Span, detail: String) -> ErrorBoundRefusal {
    ErrorBoundRefusal::UnsupportedExpr { span, detail }
}

fn lower_block(
    ctx: &mut LowerCtx<'_>,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    span: Span,
) -> Result<(), ErrorBoundRefusal> {
    let Some(tail_e) = tail else {
        return Err(ErrorBoundRefusal::UnsupportedExpr {
            span,
            detail: "`@approx` block must end in a numeric expression".to_owned(),
        });
    };
    ctx.stack.push(LowerStep::ExitScope(ctx.undo_log.len()));
    ctx.stack.push(LowerStep::Eval(tail_e));
    for &sid in stmts.iter().rev() {
        if let Some(Stmt::Bind { targets, value, .. }) = ctx.ast.stmt(sid)
            && let [BindTarget::Name(sym)] = targets.as_slice()
        {
            ctx.stack.push(LowerStep::BindLocal(*sym));
            ctx.stack.push(LowerStep::Eval(*value));
        } else {
            return Err(ErrorBoundRefusal::UnsupportedExpr {
                span,
                detail: "only simple local bindings are supported in `@approx` blocks".to_owned(),
            });
        }
    }
    Ok(())
}

fn push_node(nodes: &mut Vec<LoweredNode>, op: LoweredOp, carrier: NumericCarrier) -> u32 {
    let id = u32::try_from(nodes.len()).unwrap_or(u32::MAX);
    nodes.push(LoweredNode { op, carrier });
    id
}
