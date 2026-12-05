//! Structural lattice-order pre-pass for `F-09` (`design/03-04 §4.6`).
//!
//! Computes each generation variable's lattice order (`Asc`, `Desc`, `BitAsc`,
//! `BitDesc`, `Definedness`, `Invariant`, or fail-closed `Unknown`) before
//! cross-variable polarity evaluation so dual-order (`min` / `&&` / `bitAnd`),
//! bitwise (`bitOr` / `bitAnd`), and flat `Definedness` carriers never conflate.

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::ResolvedUnit;
use zed_syntax::ast::{
    AstArena, BinOp, Expr, ExprId, GenVarUpdate, GenVarUpdateKind, LoopSyntaxSummary, Stmt,
};

use super::guards::{is_map_type, parse_membership_guard, unwrap_single_expr_block};
use super::monotone::{is_prelude_builtin_call_raw, is_user_selected_method_raw};
use crate::env::TypeEnv;

/// Specific lattice carrier recognized for a `Fix(Lattice)` variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LatticeKind {
    SetUnion,
    BoolOr,
    BoolAnd,
    IntMax,
    IntMin,
    BitOr,
    BitAnd,
}

impl LatticeKind {
    pub(super) const fn disallows_arith_shift(self) -> bool {
        matches!(
            self,
            Self::IntMax | Self::IntMin | Self::BitOr | Self::BitAnd
        )
    }

    pub(super) const fn var_order(self) -> VarOrder {
        match self {
            Self::SetUnion | Self::BoolOr | Self::IntMax => VarOrder::Asc,
            Self::BoolAnd | Self::IntMin => VarOrder::Desc,
            Self::BitOr => VarOrder::BitAsc,
            Self::BitAnd => VarOrder::BitDesc,
        }
    }

    pub(super) const fn requires_bounded_int_acc(self) -> bool {
        matches!(
            self,
            Self::IntMax | Self::IntMin | Self::BitOr | Self::BitAnd
        )
    }
}

/// Classification of one generation variable's updates across a loop body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum VarDomainClass {
    Lattice(LatticeKind),
    Definedness,
    Identity,
}

/// Lattice progression direction of a single generation variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum VarOrder {
    /// Never modified (identity/constant across steps).
    Invariant,
    /// Ascending natural order (`Set::union`, `bool ||`, `max`).
    Asc,
    /// Descending dual order (`bool &&`, `min`).
    Desc,
    /// Ascending bitwise order (`bitOr`: `a <=_bit b` iff `(a & b) == a`).
    BitAsc,
    /// Descending bitwise order (`bitAnd`: `a >=_bit b` iff `(a | b) == a`).
    BitDesc,
    /// Partial-map definedness order (`insertIfAbsent`, `mergeNew`, keyed push).
    Definedness,
    /// Conflicting or unrecognized update shape (fail-closed).
    Unknown,
}

fn combine_order(prev: Option<VarOrder>, next: VarOrder) -> VarOrder {
    match (prev, next) {
        (None, o) | (Some(VarOrder::Invariant), o) => o,
        (Some(o), VarOrder::Invariant) => o,
        (Some(a), b) if a == b => a,
        _ => VarOrder::Unknown,
    }
}

/// Pre-classifies each generation variable's structural [`VarOrder`] in `O(U)`.
#[must_use]
pub(super) fn preclassify_var_orders(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    summary: &LoopSyntaxSummary,
) -> FastHashMap<SymId, VarOrder> {
    let mut orders: FastHashMap<SymId, VarOrder> = FastHashMap::default();
    for upd in &summary.gen_updates {
        let Some(base) = upd.base_sym else {
            continue;
        };
        let next = peek_update_order(env, ast, resolved, interner, upd, base);
        let merged = combine_order(orders.get(&base).copied(), next);
        orders.insert(base, merged);
    }
    for &gv in &summary.gen_vars {
        orders.entry(gv).or_insert(VarOrder::Invariant);
    }
    orders
}

fn peek_update_order(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    upd: &GenVarUpdate,
    base: SymId,
) -> VarOrder {
    match upd.kind {
        GenVarUpdateKind::PrimedKeyedPush => VarOrder::Definedness,
        GenVarUpdateKind::PrimedPush => VarOrder::Unknown,
        GenVarUpdateKind::MutMethodCall => {
            let Some(eid) = upd.expr else {
                return VarOrder::Unknown;
            };
            let Some(Expr::MutMethodCall {
                receiver,
                method,
                args,
            }) = ast.expr(eid)
            else {
                return VarOrder::Unknown;
            };
            // Defense-in-depth guard (backed by `updates.rs`): never infer a
            // lattice order for a user-defined mutating method overload.
            if is_user_selected_method_raw(&env.selected_calls, resolved, eid) {
                return VarOrder::Unknown;
            }
            peek_method_order(env, interner, *receiver, *method, args.len(), false)
        }
        GenVarUpdateKind::PrimedBind => {
            let Some(Stmt::Bind { value, .. }) = upd.stmt.and_then(|s| ast.stmt(s)) else {
                return VarOrder::Unknown;
            };
            peek_bind_order(env, ast, resolved, interner, base, *value)
        }
    }
}

fn peek_bind_order(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    base: SymId,
    rhs: ExprId,
) -> VarOrder {
    let mut stack = vec![rhs];
    let mut acc: Option<VarOrder> = None;
    while let Some(cur) = stack.pop() {
        let Some(inner) = unwrap_single_expr_block(ast, cur) else {
            return VarOrder::Unknown;
        };
        let Some(expr) = ast.expr(inner) else {
            return VarOrder::Unknown;
        };
        match expr {
            Expr::If {
                cond,
                then_branch,
                else_branch: Some(eb),
            } => {
                if parse_membership_guard(ast, &env.selected_calls, resolved, interner, base, *cond)
                    .is_some()
                {
                    acc = Some(combine_order(acc, VarOrder::Definedness));
                } else {
                    stack.push(*eb);
                    stack.push(*then_branch);
                }
            }
            Expr::Match { arms, .. } if !arms.is_empty() => {
                for arm in arms {
                    stack.push(arm.body);
                }
            }
            _ => {
                let leaf = peek_leaf_order(env, ast, resolved, interner, base, inner, expr);
                acc = Some(combine_order(acc, leaf));
            }
        }
    }
    acc.unwrap_or(VarOrder::Unknown)
}

fn peek_leaf_order(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    base: SymId,
    call_id: ExprId,
    expr: &Expr,
) -> VarOrder {
    match expr {
        Expr::Name(s) if *s == base => VarOrder::Invariant,
        Expr::Binary { op: BinOp::Or, .. } => VarOrder::Asc,
        Expr::Binary { op: BinOp::And, .. } => VarOrder::Desc,
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            // Defense-in-depth guard (backed by `updates.rs`): reject user-selected
            // UFCS/method overloads before matching builtin lattice method names.
            if is_user_selected_method_raw(&env.selected_calls, resolved, call_id) {
                return VarOrder::Unknown;
            }
            peek_method_order(env, interner, *receiver, *method, args.len(), true)
        }
        Expr::Call { callee, args } if args.len() == 2 => {
            // Defense-in-depth guard (backed by `updates.rs`/`monotone.rs`): only
            // prelude builtins map to lattice orders in the pre-pass.
            if !is_prelude_builtin_call_raw(&env.selected_calls, resolved, call_id, *callee) {
                return VarOrder::Unknown;
            }
            match ast.expr(*callee) {
                Some(Expr::Name(s)) => match interner.resolve(*s).unwrap_or("") {
                    "max" => VarOrder::Asc,
                    "min" => VarOrder::Desc,
                    "bitOr" => VarOrder::BitAsc,
                    "bitAnd" => VarOrder::BitDesc,
                    _ => VarOrder::Unknown,
                },
                _ => VarOrder::Unknown,
            }
        }
        _ => VarOrder::Unknown,
    }
}

fn peek_method_order(
    env: &TypeEnv,
    interner: &Interner,
    receiver: ExprId,
    method: SymId,
    argc: usize,
    allow_minmax: bool,
) -> VarOrder {
    match interner.resolve(method).unwrap_or("") {
        "union" | "insert" if argc == 1 && !is_map_type(env, receiver) => VarOrder::Asc,
        "max" if allow_minmax && argc == 1 => VarOrder::Asc,
        "min" if allow_minmax && argc == 1 => VarOrder::Desc,
        "insertIfAbsent" | "mergeNew" => VarOrder::Definedness,
        _ => VarOrder::Unknown,
    }
}
