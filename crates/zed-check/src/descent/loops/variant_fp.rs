//! Strictly iterative canonical AST and pattern fingerprinting for
//! synchronized branch conditions (`CondKey`) and loop-invariant atoms (`F-10`).

use zed_intern::Interner;
use zed_syntax::ast::{AstArena, Expr, ExprId, Pat, PatId, UnaryOp};

/// Strictly iterative canonical AST fingerprint for matching identical branch
/// conditions (`xs[mid] < target`) and loop-invariant atoms (`xs::len`).
pub(super) fn cond_fingerprint(ast: &AstArena, interner: &Interner, root: ExprId) -> String {
    let mut out = String::new();
    let mut stack: Vec<Result<ExprId, &'static str>> = vec![Ok(root)];
    while let Some(item) = stack.pop() {
        match item {
            Err(tok) => out.push_str(tok),
            Ok(eid) => push_fingerprint_node(ast, interner, eid, &mut out, &mut stack),
        }
    }
    out
}

fn push_fingerprint_node(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    out: &mut String,
    stack: &mut Vec<Result<ExprId, &'static str>>,
) {
    match ast.expr(eid) {
        Some(Expr::Int(s)) => {
            out.push('I');
            out.push_str(interner.resolve(*s).unwrap_or(""));
            out.push(';');
        }
        Some(Expr::Bool(b)) => out.push_str(if *b { "B1;" } else { "B0;" }),
        Some(Expr::Name(s)) => {
            out.push('N');
            out.push_str(interner.resolve(*s).unwrap_or(""));
            out.push(';');
        }
        Some(Expr::Atom(s)) => {
            out.push('#');
            out.push_str(interner.resolve(*s).unwrap_or(""));
            out.push(';');
        }
        Some(Expr::Unary { op, operand }) => {
            out.push_str(match op {
                UnaryOp::Neg => "U-:",
                UnaryOp::Not => "U!:",
            });
            stack.push(Ok(*operand));
        }
        Some(Expr::Binary { op, lhs, rhs }) => {
            out.push('(');
            out.push_str(op.as_str());
            out.push(':');
            stack.push(Err(")"));
            stack.push(Ok(*rhs));
            stack.push(Err(","));
            stack.push(Ok(*lhs));
        }
        Some(Expr::Index { receiver, index }) => {
            out.push_str("IX(");
            stack.push(Err(")"));
            stack.push(Ok(*index));
            stack.push(Err(","));
            stack.push(Ok(*receiver));
        }
        Some(Expr::Field { receiver, field }) => {
            out.push_str("FD(");
            out.push_str(interner.resolve(*field).unwrap_or(""));
            out.push(':');
            stack.push(Err(")"));
            stack.push(Ok(*receiver));
        }
        Some(Expr::SafeField { receiver, field }) => {
            out.push_str("SF(");
            out.push_str(interner.resolve(*field).unwrap_or(""));
            out.push(':');
            stack.push(Err(")"));
            stack.push(Ok(*receiver));
        }
        _ => push_fingerprint_compound(ast, interner, eid, out, stack),
    }
}

fn push_fingerprint_compound(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    out: &mut String,
    stack: &mut Vec<Result<ExprId, &'static str>>,
) {
    match ast.expr(eid) {
        Some(Expr::ReadFacet { receiver, facet }) => {
            out.push_str("RF(");
            out.push_str(interner.resolve(*facet).unwrap_or(""));
            out.push(':');
            stack.push(Err(")"));
            stack.push(Ok(*receiver));
        }
        Some(Expr::MethodCall {
            receiver,
            method,
            args,
        }) => {
            out.push_str("MC(");
            out.push_str(interner.resolve(*method).unwrap_or(""));
            out.push(':');
            stack.push(Err(")"));
            for a in args.iter().rev() {
                if let Some(v) = a.value {
                    stack.push(Ok(v));
                    stack.push(Err(","));
                }
            }
            stack.push(Ok(*receiver));
        }
        Some(Expr::Else { expr: inner, arms }) => {
            out.push_str("EL(");
            for arm in arms {
                if let Some(pid) = arm.pat {
                    push_pat_fingerprint(ast, interner, pid, out);
                } else {
                    out.push('*');
                }
                out.push(',');
            }
            out.push('|');
            stack.push(Err(")"));
            for arm in arms.iter().rev() {
                stack.push(Ok(arm.body));
                stack.push(Err("->"));
            }
            stack.push(Ok(*inner));
        }
        Some(Expr::Block {
            stmts,
            tail: Some(t),
        }) if stmts.is_empty() => stack.push(Ok(*t)),
        _ => out.push_str(&format!("E{};", eid.0)),
    }
}

fn push_pat_fingerprint(ast: &AstArena, interner: &Interner, root: PatId, out: &mut String) {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        match ast.pat(pid) {
            Some(Pat::Wild) => out.push('_'),
            Some(Pat::Name(s)) => {
                out.push('V');
                out.push_str(interner.resolve(*s).unwrap_or(""));
            }
            Some(Pat::Atom {
                name,
                fields,
                positional,
            }) => {
                out.push('#');
                out.push_str(interner.resolve(*name).unwrap_or(""));
                out.push('(');
                for f in fields.iter().rev() {
                    out.push_str(interner.resolve(f.name).unwrap_or(""));
                    out.push(':');
                    if let Some(p) = f.pat {
                        stack.push(p);
                    }
                }
                stack.extend(positional.iter().rev().copied());
            }
            Some(Pat::Or(alts)) => {
                out.push('|');
                stack.extend(alts.iter().rev().copied());
            }
            _ => out.push_str(&format!("P{}", pid.0)),
        }
    }
}
