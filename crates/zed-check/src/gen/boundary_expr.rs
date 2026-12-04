//! Iterative AST constant-integer, range-interval, and relative-offset
//! classifiers backing [`super::boundary`] and generation checkers.

use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BinOp, Decl, Expr, ExprId, IndexKey, RangeKind, Stmt, StmtId, UnaryOp,
};

use crate::lit::parse_int_lexeme;

/// Classification of an index expression relative to a loop/family index variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelativeOffset {
    /// Constant negative lookback `idx - k` (`k >= 1`), demanding `[-k, -1]`.
    NegativeLookback(i64),
    /// Same-step or zero-offset self-read `idx`.
    ZeroOffset,
    /// Forbidden forward self-read `idx + k` (`k >= 1`).
    ForwardRead(i64),
    /// Constant absolute index (e.g. `0`, `-1`).
    Constant(i64),
    /// Unbounded data-dependent offset (e.g. `idx - k[idx]`).
    UnboundedLookback,
    /// Unrelated expression not mentioning the index variable.
    Unrelated,
}

/// Extracts a compile-time constant `i64` from an integer literal, unary
/// negation, or constant `+`/`-` expression iteratively with zero recursion.
#[must_use]
pub fn extract_const_i64(arena: &AstArena, interner: &Interner, root: ExprId) -> Option<i64> {
    enum EvalOp {
        Eval(ExprId),
        Neg,
        Add,
        Sub,
    }
    let mut ops = vec![EvalOp::Eval(root)];
    let mut vals: Vec<i64> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            EvalOp::Eval(id) => match arena.expr(id)? {
                Expr::Int(sym) => {
                    let s = interner.resolve(*sym)?;
                    let v = parse_int_lexeme(s, false)?;
                    vals.push(v.to_i64()?);
                }
                Expr::Unary {
                    op: UnaryOp::Neg,
                    operand,
                } => {
                    ops.push(EvalOp::Neg);
                    ops.push(EvalOp::Eval(*operand));
                }
                Expr::Binary {
                    op: op_kind @ (BinOp::Add | BinOp::Sub),
                    lhs,
                    rhs,
                } => {
                    ops.push(if *op_kind == BinOp::Add {
                        EvalOp::Add
                    } else {
                        EvalOp::Sub
                    });
                    ops.push(EvalOp::Eval(*rhs));
                    ops.push(EvalOp::Eval(*lhs));
                }
                _ => return None,
            },
            EvalOp::Neg => {
                let v = vals.pop().unwrap_or(0);
                vals.push(v.checked_neg()?);
            }
            EvalOp::Add => {
                let rhs = vals.pop().unwrap_or(0);
                let lhs = vals.pop().unwrap_or(0);
                vals.push(lhs.checked_add(rhs)?);
            }
            EvalOp::Sub => {
                let rhs = vals.pop().unwrap_or(0);
                let lhs = vals.pop().unwrap_or(0);
                vals.push(lhs.checked_sub(rhs)?);
            }
        }
    }
    vals.pop()
}

/// Extracts a constant inclusive 1D interval `(lo, hi)` from an [`IndexKey`].
#[must_use]
pub fn extract_index_key_const_interval(
    arena: &AstArena,
    interner: &Interner,
    key: IndexKey,
) -> Option<(i64, i64)> {
    match key {
        IndexKey::Expr { expr, .. } => {
            let pt = extract_const_i64(arena, interner, expr)?;
            Some((pt, pt))
        }
        IndexKey::Bound { iter, .. } => extract_const_range_interval(arena, interner, iter),
    }
}

/// Extracts a constant inclusive integer interval `(lo, hi)` from a `Range` expression.
#[must_use]
pub fn extract_const_range_interval(
    arena: &AstArena,
    interner: &Interner,
    expr: ExprId,
) -> Option<(i64, i64)> {
    let Expr::Range { start, kind, end } = arena.expr(expr)? else {
        return None;
    };
    let lo = extract_const_i64(arena, interner, *start)?;
    let end_expr = (*end)?;
    let raw_hi = extract_const_i64(arena, interner, end_expr)?;
    let hi = match kind {
        RangeKind::Below => raw_hi.checked_sub(1)?,
        RangeKind::Through => raw_hi,
        RangeKind::Open => return None,
    };
    Some((lo, hi))
}

/// Classifies an index expression relative to induction index `idx_var`
/// (`idx - k`, `idx + k`, `idx - k[idx]`, constant, or unrelated).
#[must_use]
pub fn classify_relative_offset(
    arena: &AstArena,
    interner: &Interner,
    expr: ExprId,
    idx_var: Option<SymId>,
) -> RelativeOffset {
    if let Some(c) = extract_const_i64(arena, interner, expr) {
        return RelativeOffset::Constant(c);
    }
    let Some(iv) = idx_var else {
        return RelativeOffset::UnboundedLookback;
    };
    match arena.expr(expr) {
        Some(Expr::Name(sym)) if *sym == iv => RelativeOffset::ZeroOffset,
        Some(Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        }) if matches!(arena.expr(*lhs), Some(Expr::Name(s)) if *s == iv) => {
            match extract_const_i64(arena, interner, *rhs) {
                Some(k) if k > 0 => RelativeOffset::NegativeLookback(k),
                Some(0) => RelativeOffset::ZeroOffset,
                Some(k) => RelativeOffset::ForwardRead(k.saturating_neg()),
                None => RelativeOffset::UnboundedLookback,
            }
        }
        Some(Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        }) => classify_add_offset(arena, interner, *lhs, *rhs, iv),
        _ if expr_mentions_sym(arena, expr, iv) => RelativeOffset::UnboundedLookback,
        _ => RelativeOffset::Unrelated,
    }
}

fn classify_add_offset(
    arena: &AstArena,
    interner: &Interner,
    lhs: ExprId,
    rhs: ExprId,
    iv: SymId,
) -> RelativeOffset {
    let offset = if matches!(arena.expr(lhs), Some(Expr::Name(s)) if *s == iv) {
        extract_const_i64(arena, interner, rhs)
    } else if matches!(arena.expr(rhs), Some(Expr::Name(s)) if *s == iv) {
        extract_const_i64(arena, interner, lhs)
    } else {
        return RelativeOffset::UnboundedLookback;
    };
    match offset {
        Some(k) if k > 0 => RelativeOffset::ForwardRead(k),
        Some(0) => RelativeOffset::ZeroOffset,
        Some(k) => RelativeOffset::NegativeLookback(k.saturating_neg()),
        None => RelativeOffset::UnboundedLookback,
    }
}

/// Extracts a constant starting integer bound `lo` from an [`IndexKey`] even
/// when the upper bound of a range is symbolic (e.g. `1..<n` -> `Some(1)`).
#[must_use]
pub fn extract_index_key_start_const(
    arena: &AstArena,
    interner: &Interner,
    key: IndexKey,
) -> Option<i64> {
    match key {
        IndexKey::Expr { expr, .. } => extract_const_i64(arena, interner, expr),
        IndexKey::Bound { iter, .. } => match arena.expr(iter)? {
            Expr::Range { start, .. } => extract_const_i64(arena, interner, *start),
            _ => None,
        },
    }
}

/// Pushes direct child expressions of `expr` (including statements inside
/// `Expr::Block`, excluding nested `Loop`/`Lambda` scopes so callers control
/// scope boundaries explicitly) onto `stack`.
pub(crate) fn push_expr_children(arena: &AstArena, expr: &Expr, stack: &mut Vec<ExprId>) {
    match expr {
        Expr::Unary { operand, .. }
        | Expr::Field {
            receiver: operand, ..
        }
        | Expr::SafeField {
            receiver: operand, ..
        }
        | Expr::ReadFacet {
            receiver: operand, ..
        }
        | Expr::Is { expr: operand, .. } => stack.push(*operand),
        Expr::Binary { lhs, rhs, .. }
        | Expr::InfixCall { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => stack.extend([*lhs, *rhs]),
        Expr::Range { start, end, .. } => {
            stack.push(*start);
            stack.extend(*end);
        }
        Expr::Call { callee: r, args }
        | Expr::MethodCall {
            receiver: r, args, ..
        }
        | Expr::MutMethodCall {
            receiver: r, args, ..
        }
        | Expr::WithFacet { base: r, args, .. } => {
            stack.push(*r);
            stack.extend(args.iter().filter_map(|a| a.value));
        }
        Expr::Tuple(xs) | Expr::Array(xs) => stack.extend(xs.iter().copied()),
        Expr::Record(fs) => stack.extend(fs.iter().filter_map(|f| f.value)),
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            stack.extend([*cond, *then_branch]);
            stack.extend(*else_branch);
        }
        Expr::Match { scrutinee, arms } => {
            stack.push(*scrutinee);
            for arm in arms {
                stack.extend(arm.guard);
                stack.push(arm.body);
            }
        }
        Expr::Else { expr: base, arms } => {
            stack.push(*base);
            stack.extend(arms.iter().map(|a| a.body));
        }
        Expr::With { base, updates } => {
            stack.push(*base);
            stack.extend(updates.iter().map(|u| u.value));
        }
        Expr::For { gens, guard, body } => {
            stack.extend(gens.iter().map(|g| g.iter));
            stack.extend(*guard);
            stack.push(*body);
        }
        Expr::Block { stmts, tail } => {
            stack.extend(*tail);
            for &sid in stmts {
                push_stmt_exprs(arena, sid, stack);
            }
        }
        Expr::StringInterp { parts, .. } => stack.extend(parts.iter().filter_map(|p| match *p {
            zed_syntax::ast::StringPart::Hole(h) => Some(h),
            _ => None,
        })),
        _ => {}
    }
}

fn push_stmt_exprs(arena: &AstArena, sid: StmtId, stack: &mut Vec<ExprId>) {
    match arena.stmt(sid) {
        Some(
            Stmt::Bind { value, .. }
            | Stmt::While(value)
            | Stmt::Until(value)
            | Stmt::Expr(value)
            | Stmt::Initial { value, .. },
        ) => stack.push(*value),
        Some(Stmt::Push { target, value }) => {
            stack.push(*value);
            stack.extend(target.keys.iter().copied());
        }
        Some(Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => {
            push_key_exprs(keys, stack);
            stack.push(*value);
            for b in boundaries {
                push_key_exprs(&b.keys, stack);
                stack.push(b.value);
            }
        }
        Some(Stmt::Return(es)) => stack.extend(es.iter().copied()),
        Some(Stmt::Decl(did)) => {
            let mut cur = *did;
            while let Some(Decl::Annotated { decl, .. }) = arena.decl(cur) {
                cur = *decl;
            }
            match arena.decl(cur) {
                Some(Decl::Bind { value, .. } | Decl::Expr(value) | Decl::Push { value, .. }) => {
                    stack.push(*value);
                }
                Some(Decl::IndexedDef {
                    keys,
                    value,
                    boundaries,
                    ..
                }) => {
                    push_key_exprs(keys, stack);
                    stack.push(*value);
                    for b in boundaries {
                        push_key_exprs(&b.keys, stack);
                        stack.push(b.value);
                    }
                }
                _ => {}
            }
        }
        _ => {}
    }
}

fn push_key_exprs(keys: &[IndexKey], stack: &mut Vec<ExprId>) {
    for k in keys {
        match *k {
            IndexKey::Bound { iter, .. } => stack.push(iter),
            IndexKey::Expr { expr, .. } => stack.push(expr),
        }
    }
}

/// Symbolic or constant integer endpoint `sym + off` (`sym == None` denotes
/// exact constant `off`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SymEndpoint {
    /// Optional base symbol `n` (`None` for a pure integer constant).
    pub sym: Option<SymId>,
    /// Exact signed additive offset in `i128`.
    pub off: i128,
}

impl SymEndpoint {
    /// Creates a pure constant endpoint.
    #[must_use]
    pub const fn constant(off: i128) -> Self {
        Self { sym: None, off }
    }

    /// Shifts this endpoint by `delta`.
    #[must_use]
    pub const fn shifted(self, delta: i128) -> Self {
        Self {
            sym: self.sym,
            off: self.off.saturating_add(delta),
        }
    }
}

/// Inclusive 1D symbolic or constant interval `[lo, hi]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymAxisInterval {
    /// Inclusive lower endpoint.
    pub lo: SymEndpoint,
    /// Inclusive upper endpoint.
    pub hi: SymEndpoint,
}

impl SymAxisInterval {
    /// Returns `true` when `lo` and `hi` share the same symbol (or both `None`)
    /// and `lo.off > hi.off` (statically empty for all symbol assignments).
    #[must_use]
    pub fn is_statically_empty(self) -> bool {
        self.lo.sym == self.hi.sym && self.lo.off > self.hi.off
    }
}

pub use crate::gen_check::boundary::boundary_sym::{
    extract_index_key_sym_interval, extract_sym_endpoint,
};

/// Iteratively checks whether `expr` mentions identifier `target` anywhere inside it.
#[must_use]
pub fn expr_mentions_sym(arena: &AstArena, root: ExprId, target: SymId) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(e) = arena.expr(eid) else {
            continue;
        };
        if matches!(e, Expr::Name(s) if *s == target) {
            return true;
        }
        push_expr_children(arena, e, &mut stack);
    }
    false
}
