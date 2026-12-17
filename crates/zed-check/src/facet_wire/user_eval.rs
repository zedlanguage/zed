//! Checker-side evaluation of a user facet's `holds`, `transfer`, `evalUnary`,
//! and `evalBinary` lambdas (`design/04-04 §2.2`).
//!
//! The checker reads each lambda as data and evaluates it over a closed
//! fragment: integer, bool, and atom literals, tuples, names bound by the
//! lambda, by `match` patterns, or by block bindings, `if`/`else`, `match`,
//! comparisons, `&&`, `||`, `!`, unary `-`, and integer `+ - * div mod`. The
//! fragment has no calls and no loops, so evaluation ends on every input. An
//! expression outside the fragment means the declaration cannot reach a
//! definite verdict, and the caller rejects it.

#![forbid(unsafe_code)]

use std::fmt;

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BinOp, BindTarget, Expr, ExprId, MatchArm, Pat, PatId, Stmt, StmtId, UnaryOp,
};

/// Maximum expression or pattern nesting depth evaluated by the checker.
const MAX_EVAL_DEPTH: usize = 256;

/// A value of the fragment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Val<'a> {
    Int(i64),
    Bool(bool),
    Atom(&'a str),
    Tuple(Vec<Val<'a>>),
}

impl fmt::Display for Val<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int(i) => write!(f, "{i}"),
            Self::Bool(b) => write!(f, "{b}"),
            Self::Atom(a) => write!(f, "#{a}"),
            Self::Tuple(xs) => {
                write!(f, "(")?;
                for (i, x) in xs.iter().enumerate() {
                    write!(f, "{}{x}", if i == 0 { "" } else { ", " })?;
                }
                write!(f, "{})", if xs.len() == 1 { "," } else { "" })
            }
        }
    }
}

/// Why evaluation stopped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct EvalErr {
    pub(super) span: Span,
    pub(super) msg: String,
    /// The operation is in the fragment but has no value on these inputs
    /// (overflow, `div` by zero, `mod` by a non-positive modulus).
    pub(super) no_value: bool,
}

/// Evaluator over the fragment; `env` holds the bindings in scope.
pub(super) struct Eval<'a> {
    ast: &'a AstArena,
    interner: &'a Interner,
    env: Vec<(SymId, Val<'a>)>,
}

impl<'a> Eval<'a> {
    pub(super) fn new(ast: &'a AstArena, interner: &'a Interner) -> Self {
        Self {
            ast,
            interner,
            env: Vec::new(),
        }
    }

    /// Applies the lambda `lam` to `args`.
    pub(super) fn apply(&mut self, lam: ExprId, args: Vec<Val<'a>>) -> Result<Val<'a>, EvalErr> {
        let Some(Expr::Lambda { params, body }) = self.ast.expr(lam) else {
            return Err(self.outside(lam, "this field must be a lambda `(a, ...) -> ...`"));
        };
        if params.len() != args.len() {
            let msg = format!("this lambda must take {} parameters", args.len());
            return Err(self.outside(lam, &msg));
        }
        let base = self.env.len();
        self.env.extend(params.iter().map(|p| p.name).zip(args));
        let out = self.eval(*body, 0);
        self.env.truncate(base);
        out
    }

    fn eval(&mut self, e: ExprId, depth: usize) -> Result<Val<'a>, EvalErr> {
        if depth >= MAX_EVAL_DEPTH {
            return Err(self.outside(
                e,
                "expression nesting exceeds checker evaluation depth limit",
            ));
        }
        let next = depth + 1;
        match self.ast.expr(e) {
            Some(Expr::Int(text)) => self.int(e, *text, false).map(Val::Int),
            Some(Expr::Bool(b)) => Ok(Val::Bool(*b)),
            Some(Expr::Atom(s)) => Ok(Val::Atom(self.name(*s))),
            Some(Expr::Name(s)) => self
                .env
                .iter()
                .rev()
                .find(|(n, _)| n == s)
                .map(|(_, v)| v.clone())
                .ok_or_else(|| {
                    self.outside(
                        e,
                        &format!("`{}` is not bound inside this lambda", self.name(*s)),
                    )
                }),
            Some(Expr::Tuple(xs)) => xs
                .iter()
                .map(|&x| self.eval(x, next))
                .collect::<Result<_, _>>()
                .map(Val::Tuple),
            Some(Expr::Unary { op, operand }) => match (op, self.eval(*operand, next)?) {
                (UnaryOp::Neg, Val::Int(i)) => i
                    .checked_neg()
                    .map(Val::Int)
                    .ok_or_else(|| self.no_value(e)),
                (UnaryOp::Not, Val::Bool(b)) => Ok(Val::Bool(!b)),
                _ => Err(self.outside(e, "this operand has the wrong kind of value")),
            },
            Some(Expr::Binary { op, lhs, rhs }) => self.binary(e, *op, *lhs, *rhs, next),
            Some(Expr::If {
                cond,
                then_branch,
                else_branch,
            }) => {
                let Some(else_branch) = else_branch else {
                    return Err(self.outside(e, "an `if` here needs an `else`"));
                };
                match self.eval(*cond, next)? {
                    Val::Bool(true) => self.eval(*then_branch, next),
                    Val::Bool(false) => self.eval(*else_branch, next),
                    _ => Err(self.outside(*cond, "an `if` condition must be a bool")),
                }
            }
            Some(Expr::Match { scrutinee, arms }) => self.eval_match(e, *scrutinee, arms, next),
            Some(Expr::Block {
                stmts,
                tail: Some(tail),
            }) => self.block(stmts, *tail, next),
            _ => Err(self.outside(e, "this expression is outside what the checker evaluates")),
        }
    }

    fn eval_match(
        &mut self,
        e: ExprId,
        scrutinee: ExprId,
        arms: &[MatchArm],
        depth: usize,
    ) -> Result<Val<'a>, EvalErr> {
        let v = self.eval(scrutinee, depth)?;
        for arm in arms {
            let base = self.env.len();
            let take = match self.bind(arm.pat, &v, depth) {
                Ok(true) => match arm.guard.map(|g| self.eval(g, depth)).transpose() {
                    Ok(None | Some(Val::Bool(true))) => true,
                    Ok(Some(Val::Bool(false))) => false,
                    Ok(Some(_)) => {
                        self.env.truncate(base);
                        return Err(self.outside(e, "a `match` guard must be a bool"));
                    }
                    Err(err) => {
                        self.env.truncate(base);
                        return Err(err);
                    }
                },
                Ok(false) => false,
                Err(err) => {
                    self.env.truncate(base);
                    return Err(err);
                }
            };
            let out = take.then(|| self.eval(arm.body, depth));
            self.env.truncate(base);
            if let Some(out) = out {
                return out;
            }
        }
        Err(self.outside(e, &format!("no arm of this `match` accepts `{v}`")))
    }

    fn block(&mut self, stmts: &[StmtId], tail: ExprId, depth: usize) -> Result<Val<'a>, EvalErr> {
        let base = self.env.len();
        for &s in stmts {
            let (Some(Stmt::Bind { targets, value, .. }), Some(span)) =
                (self.ast.stmt(s), self.ast.stmt_span(s))
            else {
                self.env.truncate(base);
                let span = self.ast.stmt_span(s).unwrap_or_else(Span::synthetic);
                return Err(err(
                    span,
                    "only `name = value` statements are evaluated here",
                    false,
                ));
            };
            let [BindTarget::Name(n)] = targets.as_slice() else {
                self.env.truncate(base);
                return Err(err(
                    span,
                    "only `name = value` statements are evaluated here",
                    false,
                ));
            };
            match self.eval(*value, depth) {
                Ok(v) => self.env.push((*n, v)),
                Err(x) => {
                    self.env.truncate(base);
                    return Err(x);
                }
            }
        }
        let out = self.eval(tail, depth);
        self.env.truncate(base);
        out
    }

    fn binary(
        &mut self,
        e: ExprId,
        op: BinOp,
        lhs: ExprId,
        rhs: ExprId,
        depth: usize,
    ) -> Result<Val<'a>, EvalErr> {
        let l = self.eval(lhs, depth)?;
        match (op, &l) {
            (BinOp::And, Val::Bool(false)) => return Ok(Val::Bool(false)),
            (BinOp::Or, Val::Bool(true)) => return Ok(Val::Bool(true)),
            _ => {}
        }
        let r = self.eval(rhs, depth)?;
        let v = match (op, l, r) {
            (BinOp::Eq, l, r) => Some(Val::Bool(l == r)),
            (BinOp::Ne, l, r) => Some(Val::Bool(l != r)),
            (BinOp::And | BinOp::Or, Val::Bool(_), Val::Bool(b)) => Some(Val::Bool(b)),
            (BinOp::Lt, Val::Int(a), Val::Int(b)) => Some(Val::Bool(a < b)),
            (BinOp::Le, Val::Int(a), Val::Int(b)) => Some(Val::Bool(a <= b)),
            (BinOp::Gt, Val::Int(a), Val::Int(b)) => Some(Val::Bool(a > b)),
            (BinOp::Ge, Val::Int(a), Val::Int(b)) => Some(Val::Bool(a >= b)),
            (BinOp::Add, Val::Int(a), Val::Int(b)) => a.checked_add(b).map(Val::Int),
            (BinOp::Sub, Val::Int(a), Val::Int(b)) => a.checked_sub(b).map(Val::Int),
            (BinOp::Mul, Val::Int(a), Val::Int(b)) => a.checked_mul(b).map(Val::Int),
            (BinOp::IntDiv, Val::Int(a), Val::Int(b)) => a.checked_div_euclid(b).map(Val::Int),
            // `mod` needs a strictly positive modulus (`design/03-01`, `rem_positive`).
            (BinOp::Mod, Val::Int(a), Val::Int(b)) => {
                (b > 0).then(|| a.rem_euclid(b)).map(Val::Int)
            }
            _ => {
                return Err(self.outside(
                    e,
                    "this operator or its operands are outside what the checker evaluates",
                ));
            }
        };
        v.ok_or_else(|| self.no_value(e))
    }

    /// Matches `v` against `pat`, pushing its binders; `Ok(false)` on no match.
    fn bind(&mut self, pat: PatId, v: &Val<'a>, depth: usize) -> Result<bool, EvalErr> {
        if depth >= MAX_EVAL_DEPTH {
            let span = self.ast.pat_span(pat).unwrap_or_else(Span::synthetic);
            return Err(err(
                span,
                "pattern nesting exceeds checker evaluation depth limit",
                false,
            ));
        }
        let next = depth + 1;
        match (self.ast.pat(pat), v) {
            (Some(Pat::Wild), _) => Ok(true),
            (Some(Pat::Name(s)), v) => {
                self.env.push((*s, v.clone()));
                Ok(true)
            }
            (Some(Pat::Bool(b)), Val::Bool(x)) => Ok(b == x),
            (Some(Pat::Int { neg, text }), Val::Int(x)) => {
                let span = self.ast.pat_span(pat).unwrap_or_else(Span::synthetic);
                Ok(self.int_at(span, *text, *neg)? == *x)
            }
            (
                Some(Pat::Atom {
                    name,
                    fields,
                    positional,
                }),
                v,
            ) if fields.is_empty() && positional.is_empty() => {
                Ok(*v == Val::Atom(self.name(*name)))
            }
            (Some(Pat::Tuple(ps)), Val::Tuple(xs)) => {
                if ps.len() != xs.len() {
                    return Ok(false);
                }
                let base = self.env.len();
                for (&p, x) in ps.iter().zip(xs) {
                    match self.bind(p, x, next) {
                        Ok(true) => {}
                        Ok(false) => {
                            self.env.truncate(base);
                            return Ok(false);
                        }
                        Err(e) => {
                            self.env.truncate(base);
                            return Err(e);
                        }
                    }
                }
                Ok(true)
            }
            (Some(Pat::Or(ps)), v) => {
                for &p in ps {
                    let base = self.env.len();
                    match self.bind(p, v, next) {
                        Ok(true) => return Ok(true),
                        Ok(false) => self.env.truncate(base),
                        Err(e) => {
                            self.env.truncate(base);
                            return Err(e);
                        }
                    }
                }
                Ok(false)
            }
            (Some(Pat::Bool(_) | Pat::Int { .. } | Pat::Tuple(_)), _) => Ok(false),
            _ => {
                let span = self.ast.pat_span(pat).unwrap_or_else(Span::synthetic);
                Err(err(
                    span,
                    "this pattern is outside what the checker evaluates",
                    false,
                ))
            }
        }
    }

    fn int(&self, e: ExprId, text: SymId, neg: bool) -> Result<i64, EvalErr> {
        self.int_at(self.span(e), text, neg)
    }

    fn int_at(&self, span: Span, text: SymId, neg: bool) -> Result<i64, EvalErr> {
        let digits: String = self.name(text).chars().filter(|&c| c != '_').collect();
        let sign = if neg { "-" } else { "" };
        format!("{sign}{digits}").parse().map_err(|_| {
            err(
                span,
                "this integer literal is outside what the checker evaluates",
                false,
            )
        })
    }

    fn name(&self, s: SymId) -> &'a str {
        self.interner.resolve(s).unwrap_or_default()
    }

    fn span(&self, e: ExprId) -> Span {
        self.ast.expr_span(e).unwrap_or_else(Span::synthetic)
    }

    fn outside(&self, e: ExprId, msg: &str) -> EvalErr {
        err(self.span(e), msg, false)
    }

    fn no_value(&self, e: ExprId) -> EvalErr {
        let msg = "this operation has no value here (overflow, `div` by zero, or `mod` by a non-positive modulus)";
        err(self.span(e), msg, true)
    }
}

fn err(span: Span, msg: &str, no_value: bool) -> EvalErr {
    EvalErr {
        span,
        msg: msg.to_owned(),
        no_value,
    }
}
