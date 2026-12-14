//! Strictly iterative proposition well-formedness validator (`design/04-06 §1.1(1),(5)`):
//! exact `bool` body, unhandled failure atoms (with variable-exact nonzero `div`/`mod`
//! guard tracking under short-circuiting `implies` / `&&` / `if`), and forbidding
//! residual `.refine(...)` inside `@ensure`.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, Pat, PatId, UnaryOp};

use super::surface_poly::parse_int_sym;
use super::surface_wf_walk::push_wf_children;

/// Structural well-formedness violation inside a law/contract proposition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum PropIssue {
    NonBoolBody { span: Span, detail: String },
    UnhandledFailureAtom { span: Span, atom: String },
    EnsureContainsRefine { span: Span },
}

#[derive(Clone)]
pub(super) struct WfFrame {
    pub(super) id: ExprId,
    pub(super) handled_atoms: FastHashSet<String>,
    pub(super) nonzero_vars: FastHashSet<SymId>,
    pub(super) catch_all: bool,
    pub(super) dead_guard: bool,
}

/// Checks §1.1(1) exact `bool` body, §1.1(1) unhandled failure atoms, and
/// §1.1(5) forbidding residual `.refine(...)` inside `@ensure`.
pub(super) fn check_prop_well_formed(
    ast: &AstArena,
    root: ExprId,
    interner: &Interner,
    is_ensure: bool,
) -> Vec<PropIssue> {
    let mut issues = Vec::new();
    let root_span = ast.expr_span(root).unwrap_or_else(Span::synthetic);
    if is_definitely_non_bool(ast, root) {
        issues.push(PropIssue::NonBoolBody {
            span: root_span,
            detail: "proposition body must have exact static type `bool`".to_owned(),
        });
    }

    let mut ctx = WfCtx {
        ast,
        interner,
        is_ensure,
        stack: vec![WfFrame {
            id: root,
            handled_atoms: FastHashSet::default(),
            nonzero_vars: FastHashSet::default(),
            catch_all: false,
            dead_guard: false,
        }],
        issues,
    };
    while let Some(frame) = ctx.stack.pop() {
        step_wf(&mut ctx, frame);
    }
    ctx.issues
}

struct WfCtx<'a> {
    ast: &'a AstArena,
    interner: &'a Interner,
    is_ensure: bool,
    stack: Vec<WfFrame>,
    issues: Vec<PropIssue>,
}

fn step_wf(ctx: &mut WfCtx<'_>, frame: WfFrame) {
    let Some(expr) = ctx.ast.expr(frame.id) else {
        return;
    };
    let span = ctx.ast.expr_span(frame.id).unwrap_or_else(Span::synthetic);
    match expr {
        Expr::Atom(sym) => {
            let name = sym_name(ctx.interner, *sym);
            if !frame.dead_guard && !frame.catch_all && !frame.handled_atoms.contains(name) {
                ctx.issues.push(PropIssue::UnhandledFailureAtom {
                    span,
                    atom: format!("#{name}"),
                });
            }
        }
        Expr::Else { expr: inner, arms } => {
            push_wf_else(ctx.ast, ctx.interner, &frame, *inner, arms, &mut ctx.stack);
        }
        Expr::Match { scrutinee, arms } => {
            push_wf_match(
                ctx.ast,
                ctx.interner,
                &frame,
                *scrutinee,
                arms,
                &mut ctx.stack,
            );
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        }
        | Expr::MutMethodCall {
            receiver,
            method,
            args,
        } => step_wf_method(ctx, &frame, *receiver, *method, args, span),
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::IntDiv | BinOp::Mod | BinOp::Div)
                && !divisor_is_guarded(ctx.ast, *rhs, &frame, ctx.interner)
            {
                ctx.issues.push(PropIssue::UnhandledFailureAtom {
                    span,
                    atom: "#divByZero".to_owned(),
                });
            }
            let mut rhs_f = with_id(&frame, *rhs);
            if matches!(op, BinOp::And) {
                apply_guard_facts(ctx.ast, *lhs, ctx.interner, &mut rhs_f);
            }
            ctx.stack.push(rhs_f);
            ctx.stack.push(with_id(&frame, *lhs));
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(el) = else_branch {
                ctx.stack.push(with_id(&frame, *el));
            }
            let mut then_f = with_id(&frame, *then_branch);
            apply_guard_facts(ctx.ast, *cond, ctx.interner, &mut then_f);
            ctx.stack.push(then_f);
            ctx.stack.push(with_id(&frame, *cond));
        }
        _ => push_wf_children(ctx.ast, expr, &frame, &mut ctx.stack),
    }
}

fn step_wf_method(
    ctx: &mut WfCtx<'_>,
    frame: &WfFrame,
    receiver: ExprId,
    method: SymId,
    args: &[zed_syntax::ast::CallArg],
    span: Span,
) {
    let mname = sym_name(ctx.interner, method);
    if ctx.is_ensure && mname == "refine" {
        ctx.issues.push(PropIssue::EnsureContainsRefine { span });
    }
    if mname == "implies"
        && args.len() == 1
        && let Some(rhs) = args[0].value
    {
        let mut rhs_f = with_id(frame, rhs);
        apply_guard_facts(ctx.ast, receiver, ctx.interner, &mut rhs_f);
        ctx.stack.push(rhs_f);
        ctx.stack.push(with_id(frame, receiver));
        return;
    }
    for a in args {
        if let Some(v) = a.value {
            ctx.stack.push(with_id(frame, v));
        }
    }
    ctx.stack.push(with_id(frame, receiver));
}

fn push_wf_else(
    ast: &AstArena,
    interner: &Interner,
    frame: &WfFrame,
    inner: ExprId,
    arms: &[zed_syntax::ast::ElseArm],
    stack: &mut Vec<WfFrame>,
) {
    let mut inner_f = with_id(frame, inner);
    for arm in arms {
        if arm.pat.is_none_or(|pid| {
            collect_handled_pat_atoms(ast, pid, interner, &mut inner_f.handled_atoms)
        }) {
            inner_f.catch_all = true;
        }
        stack.push(with_id(frame, arm.body));
    }
    stack.push(inner_f);
}

fn push_wf_match(
    ast: &AstArena,
    interner: &Interner,
    frame: &WfFrame,
    scrutinee: ExprId,
    arms: &[zed_syntax::ast::MatchArm],
    stack: &mut Vec<WfFrame>,
) {
    let mut scrut_f = with_id(frame, scrutinee);
    for arm in arms {
        if arm.guard.is_none() {
            let _ = collect_handled_pat_atoms(ast, arm.pat, interner, &mut scrut_f.handled_atoms);
        }
        if let Some(g) = arm.guard {
            stack.push(with_id(frame, g));
        }
        stack.push(with_id(frame, arm.body));
    }
    stack.push(scrut_f);
}

pub(super) fn with_id(frame: &WfFrame, id: ExprId) -> WfFrame {
    let mut next = frame.clone();
    next.id = id;
    next
}

fn divisor_is_guarded(ast: &AstArena, rhs: ExprId, frame: &WfFrame, interner: &Interner) -> bool {
    if frame.dead_guard || frame.catch_all || frame.handled_atoms.contains("divByZero") {
        return true;
    }
    match ast.expr(rhs) {
        Some(Expr::Int(sym)) => parse_int_sym(*sym, interner).is_some_and(|n| !n.is_zero()),
        Some(Expr::Name(sym)) => frame.nonzero_vars.contains(sym),
        _ => false,
    }
}

/// Extracts exact variable-specific nonzero facts (`v != 0`, `v > 0`, `v < 0`,
/// `v >= 1`, `v <= -1`) or `false` dead-branch guard from `cond` iteratively.
fn apply_guard_facts(ast: &AstArena, cond: ExprId, interner: &Interner, target: &mut WfFrame) {
    let mut stack = vec![cond];
    while let Some(id) = stack.pop() {
        match ast.expr(id) {
            Some(Expr::Bool(false)) => target.dead_guard = true,
            Some(Expr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            }) => {
                stack.push(*lhs);
                stack.push(*rhs);
            }
            Some(Expr::Binary { op, lhs, rhs }) => {
                if let Some(v) = extract_nonzero_var(ast, *op, *lhs, *rhs, interner) {
                    target.nonzero_vars.insert(v);
                }
            }
            _ => {}
        }
    }
}

fn extract_nonzero_var(
    ast: &AstArena,
    op: BinOp,
    lhs: ExprId,
    rhs: ExprId,
    interner: &Interner,
) -> Option<SymId> {
    let l_name = match ast.expr(lhs) {
        Some(Expr::Name(s)) => Some(*s),
        _ => None,
    };
    let r_name = match ast.expr(rhs) {
        Some(Expr::Name(s)) => Some(*s),
        _ => None,
    };
    let l_int = match ast.expr(lhs) {
        Some(Expr::Int(s)) => parse_int_sym(*s, interner),
        _ => None,
    };
    let r_int = match ast.expr(rhs) {
        Some(Expr::Int(s)) => parse_int_sym(*s, interner),
        _ => None,
    };
    match (op, l_name, r_int, l_int, r_name) {
        (BinOp::Ne | BinOp::Gt | BinOp::Lt, Some(v), Some(n), _, _) if n.is_zero() => Some(v),
        (BinOp::Ne | BinOp::Gt | BinOp::Lt, _, _, Some(n), Some(v)) if n.is_zero() => Some(v),
        (BinOp::Ge, Some(v), Some(n), _, _) if n >= Int::one() => Some(v),
        (BinOp::Le, _, _, Some(n), Some(v)) if n >= Int::one() => Some(v),
        _ => None,
    }
}

fn is_definitely_non_bool(ast: &AstArena, root: ExprId) -> bool {
    let mut cur = root;
    while let Some(next) = match ast.expr(cur) {
        Some(Expr::Annotated { expr, .. }) => Some(*expr),
        Some(Expr::Block {
            stmts,
            tail: Some(expr),
        }) if stmts.is_empty() => Some(*expr),
        _ => None,
    } {
        cur = next;
    }
    matches!(
        ast.expr(cur),
        Some(
            Expr::Int(_)
                | Expr::Rat(_)
                | Expr::Float(_)
                | Expr::String(_)
                | Expr::StringInterp { .. }
                | Expr::Array(_)
                | Expr::Tuple(_)
                | Expr::Record(_)
                | Expr::Display(_)
                | Expr::Unary {
                    op: UnaryOp::Neg,
                    ..
                }
                | Expr::Binary {
                    op: BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::Div
                        | BinOp::IntDiv
                        | BinOp::Mod
                        | BinOp::Pow
                        | BinOp::Concat,
                    ..
                }
        )
    )
}

fn collect_handled_pat_atoms(
    ast: &AstArena,
    pat_id: PatId,
    interner: &Interner,
    out: &mut FastHashSet<String>,
) -> bool {
    let mut catch_all = false;
    let mut stack = vec![pat_id];
    while let Some(pid) = stack.pop() {
        match ast.pat(pid) {
            Some(Pat::Wild) => catch_all = true,
            Some(Pat::Is { binder: None, ty })
                if matches!(ast.ty(*ty), Some(zed_syntax::ast::Type::AnyAtom)) =>
            {
                catch_all = true;
            }
            Some(Pat::Atom { name, .. }) => {
                out.insert(sym_name(interner, *name).to_owned());
            }
            Some(Pat::Or(items)) => stack.extend(items.iter().copied()),
            _ => {}
        }
    }
    catch_all
}

fn sym_name(interner: &Interner, sym: SymId) -> &str {
    interner.resolve(sym).unwrap_or("_")
}
