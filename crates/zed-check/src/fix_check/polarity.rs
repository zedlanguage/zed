//! Fail-closed whitelist polarity analyzer for `fix` vs `gen` classification
//! (`design/03-04 §4.6`, `R5-03/ddg-static-gen-b`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{AstArena, BinOp, DisplayExpr, Expr, ExprId, StringPart, UnaryOp};

use super::orders::VarOrder;

/// Monotonicity polarity of an expression with respect to the product lattice
/// order of a loop's generation variables (`design/03-01` `T-Fix`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Polarity {
    Invariant,
    Monotone,
    AntiMonotone,
    BitMonotone,
    BitAntiMonotone,
    DefMonotone,
    Unknown,
}

impl Polarity {
    #[must_use]
    pub(super) const fn flip(self) -> Self {
        match self {
            Self::Invariant => Self::Invariant,
            Self::Monotone => Self::AntiMonotone,
            Self::AntiMonotone => Self::Monotone,
            Self::BitMonotone | Self::BitAntiMonotone | Self::DefMonotone | Self::Unknown => {
                Self::Unknown
            }
        }
    }

    #[must_use]
    pub(super) const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Invariant, x) | (x, Self::Invariant) => x,
            (a, b) if a as u8 == b as u8 && !matches!(a, Self::Unknown) => a,
            _ => Self::Unknown,
        }
    }

    #[must_use]
    pub(super) const fn is_monotone_or_inv(self) -> bool {
        matches!(self, Self::Invariant | Self::Monotone)
    }

    #[must_use]
    pub(super) const fn is_natural_ordered(self) -> bool {
        matches!(self, Self::Invariant | Self::Monotone | Self::AntiMonotone)
    }

    #[must_use]
    pub(super) const fn is_bit_ordered(self) -> bool {
        matches!(
            self,
            Self::Invariant | Self::BitMonotone | Self::BitAntiMonotone
        )
    }

    #[must_use]
    pub(super) const fn matches_order(self, order: VarOrder) -> bool {
        matches!(
            (self, order),
            (Self::Invariant, _)
                | (Self::Monotone, VarOrder::Asc)
                | (Self::AntiMonotone, VarOrder::Desc)
                | (Self::BitMonotone, VarOrder::BitAsc)
                | (Self::BitAntiMonotone, VarOrder::BitDesc)
                | (Self::DefMonotone, VarOrder::Definedness)
        )
    }
}

/// Shared context for iterative whitelist polarity checking inside one loop.
pub(super) struct PolarityCtx<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) gen_vars: &'a FastHashSet<SymId>,
    pub(super) var_orders: &'a FastHashMap<SymId, VarOrder>,
    pub(super) step_locals: &'a FastHashSet<SymId>,
    pub(super) monotone_fns: &'a FastHashSet<SymId>,
    pub(super) disallow_arith_shift: bool,
}

impl PolarityCtx<'_> {
    fn var_polarity(&self, sym: &SymId) -> Polarity {
        if !self.gen_vars.contains(sym) {
            return if self.step_locals.contains(sym) {
                Polarity::Unknown
            } else {
                Polarity::Invariant
            };
        }
        match self.var_orders.get(sym).copied() {
            Some(VarOrder::Invariant) => Polarity::Invariant,
            Some(VarOrder::Asc) | None => Polarity::Monotone,
            Some(VarOrder::Desc) => Polarity::AntiMonotone,
            Some(VarOrder::BitAsc) => Polarity::BitMonotone,
            Some(VarOrder::BitDesc) => Polarity::BitAntiMonotone,
            Some(VarOrder::Definedness) => Polarity::DefMonotone,
            Some(VarOrder::Unknown) => Polarity::Unknown,
        }
    }
}

enum PolStep {
    Eval(ExprId),
    Unary(UnaryOp),
    Binary(BinOp),
    RequireAllInv(usize),
    MethodCall { method: SymId, arg_count: usize },
    NamedCall { callee: SymId, arg_count: usize },
    IfElse,
}

/// Iteratively evaluates the fail-closed whitelist [`Polarity`] of `root` in
/// `O(|expr|)` time with zero native recursion.
#[must_use]
pub(super) fn eval_expr_polarity(ctx: &PolarityCtx<'_>, root: ExprId) -> Polarity {
    let mut work = vec![PolStep::Eval(root)];
    let mut vals: Vec<Polarity> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            PolStep::Eval(eid) => push_eval_step(ctx, eid, &mut work, &mut vals),
            PolStep::Unary(op) => {
                let p = vals.pop().unwrap_or(Polarity::Unknown);
                vals.push(eval_unary_pol(op, p, ctx.disallow_arith_shift));
            }
            PolStep::Binary(op) => {
                let rp = vals.pop().unwrap_or(Polarity::Unknown);
                let lp = vals.pop().unwrap_or(Polarity::Unknown);
                vals.push(eval_binary_pol(op, lp, rp, ctx.disallow_arith_shift));
            }
            PolStep::RequireAllInv(n) => {
                let start = vals.len().saturating_sub(n);
                let ok = vals.drain(start..).all(|p| p == Polarity::Invariant);
                vals.push(if ok {
                    Polarity::Invariant
                } else {
                    Polarity::Unknown
                });
            }
            PolStep::MethodCall { method, arg_count } => {
                let start = vals.len().saturating_sub(arg_count);
                let args: Vec<Polarity> = vals.drain(start..).collect();
                let recv = vals.pop().unwrap_or(Polarity::Unknown);
                vals.push(eval_method_pol(ctx, method, recv, &args));
            }
            PolStep::NamedCall { callee, arg_count } => {
                let start = vals.len().saturating_sub(arg_count);
                let args: Vec<Polarity> = vals.drain(start..).collect();
                vals.push(eval_call_pol(ctx, callee, &args));
            }
            PolStep::IfElse => {
                let ep = vals.pop().unwrap_or(Polarity::Unknown);
                let tp = vals.pop().unwrap_or(Polarity::Unknown);
                let cp = vals.pop().unwrap_or(Polarity::Unknown);
                vals.push(if cp == Polarity::Invariant {
                    tp.join(ep)
                } else {
                    Polarity::Unknown
                });
            }
        }
    }
    vals.pop().unwrap_or(Polarity::Unknown)
}

fn push_eval_step(
    ctx: &PolarityCtx<'_>,
    eid: ExprId,
    work: &mut Vec<PolStep>,
    vals: &mut Vec<Polarity>,
) {
    let Some(expr) = ctx.ast.expr(eid) else {
        vals.push(Polarity::Unknown);
        return;
    };
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Float(_)
        | Expr::String(_)
        | Expr::Bool(_)
        | Expr::Atom(_)
        | Expr::This
        | Expr::OpFunc(_)
        | Expr::Display(DisplayExpr::Empty) => vals.push(Polarity::Invariant),
        Expr::Name(sym) => vals.push(ctx.var_polarity(sym)),
        Expr::Unary { op, operand } => {
            work.push(PolStep::Unary(*op));
            work.push(PolStep::Eval(*operand));
        }
        Expr::Binary { op, lhs, rhs } => {
            work.push(PolStep::Binary(*op));
            work.push(PolStep::Eval(*rhs));
            work.push(PolStep::Eval(*lhs));
        }
        Expr::Tuple(items) | Expr::Array(items) | Expr::Display(DisplayExpr::Set(items)) => {
            work.push(PolStep::RequireAllInv(items.len()));
            for &it in items.iter().rev() {
                work.push(PolStep::Eval(it));
            }
        }
        Expr::Display(DisplayExpr::Map(pairs)) => {
            work.push(PolStep::RequireAllInv(pairs.len() * 2));
            for &(k, v) in pairs.iter().rev() {
                work.push(PolStep::Eval(v));
                work.push(PolStep::Eval(k));
            }
        }
        Expr::Block { stmts, tail } => match (stmts.is_empty(), tail) {
            (true, Some(t)) => work.push(PolStep::Eval(*t)),
            _ => vals.push(Polarity::Unknown),
        },
        Expr::Field { receiver, field } => {
            if is_frames_prev_field(ctx.ast, ctx.interner, *receiver) {
                vals.push(if ctx.gen_vars.contains(field) {
                    ctx.var_polarity(field)
                } else {
                    Polarity::Invariant
                });
            } else {
                work.push(PolStep::RequireAllInv(1));
                work.push(PolStep::Eval(*receiver));
            }
        }
        Expr::Index { receiver, index } => {
            work.push(PolStep::RequireAllInv(2));
            work.push(PolStep::Eval(*index));
            work.push(PolStep::Eval(*receiver));
        }
        _ => push_eval_compound_step(ctx, expr, work, vals),
    }
}

fn push_eval_compound_step(
    ctx: &PolarityCtx<'_>,
    expr: &Expr,
    work: &mut Vec<PolStep>,
    vals: &mut Vec<Polarity>,
) {
    match expr {
        Expr::Range { start, end, .. } => {
            work.push(PolStep::RequireAllInv(1 + usize::from(end.is_some())));
            if let Some(e) = end {
                work.push(PolStep::Eval(*e));
            }
            work.push(PolStep::Eval(*start));
        }
        Expr::Record(fields) => {
            if fields.iter().any(|f| f.value.is_none()) {
                vals.push(Polarity::Unknown);
                return;
            }
            work.push(PolStep::RequireAllInv(fields.len()));
            for f in fields.iter().rev() {
                if let Some(v) = f.value {
                    work.push(PolStep::Eval(v));
                }
            }
        }
        Expr::StringInterp { parts, .. } => {
            let holes: Vec<ExprId> = parts
                .iter()
                .filter_map(|p| match p {
                    StringPart::Hole(h) => Some(*h),
                    StringPart::Literal(_) => None,
                })
                .collect();
            work.push(PolStep::RequireAllInv(holes.len()));
            for h in holes.into_iter().rev() {
                work.push(PolStep::Eval(h));
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch: Some(eb),
        } => {
            work.push(PolStep::IfElse);
            work.push(PolStep::Eval(*eb));
            work.push(PolStep::Eval(*then_branch));
            work.push(PolStep::Eval(*cond));
        }
        Expr::Else { expr: inner, arms } => {
            work.push(PolStep::RequireAllInv(1 + arms.len()));
            for arm in arms.iter().rev() {
                work.push(PolStep::Eval(arm.body));
            }
            work.push(PolStep::Eval(*inner));
        }
        _ => push_eval_call_step(ctx, expr, work, vals),
    }
}

fn push_eval_call_step(
    ctx: &PolarityCtx<'_>,
    expr: &Expr,
    work: &mut Vec<PolStep>,
    vals: &mut Vec<Polarity>,
) {
    match expr {
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            if args.iter().any(|a| a.value.is_none()) {
                vals.push(Polarity::Unknown);
                return;
            }
            work.push(PolStep::MethodCall {
                method: *method,
                arg_count: args.len(),
            });
            for a in args.iter().rev() {
                if let Some(v) = a.value {
                    work.push(PolStep::Eval(v));
                }
            }
            work.push(PolStep::Eval(*receiver));
        }
        Expr::Call { callee, args } => {
            if args.iter().any(|a| a.value.is_none()) {
                vals.push(Polarity::Unknown);
                return;
            }
            let step = match ctx.ast.expr(*callee) {
                Some(Expr::Name(sym)) => PolStep::NamedCall {
                    callee: *sym,
                    arg_count: args.len(),
                },
                Some(Expr::Atom(_)) => PolStep::RequireAllInv(args.len()),
                _ => {
                    vals.push(Polarity::Unknown);
                    return;
                }
            };
            work.push(step);
            for a in args.iter().rev() {
                if let Some(v) = a.value {
                    work.push(PolStep::Eval(v));
                }
            }
        }
        _ => vals.push(Polarity::Unknown),
    }
}

pub(super) fn is_frames_prev_field(ast: &AstArena, interner: &Interner, receiver: ExprId) -> bool {
    let Some(Expr::Index { receiver: r2, .. }) = ast.expr(receiver) else {
        return false;
    };
    matches!(
        ast.expr(*r2),
        Some(Expr::ReadFacet { facet, .. }) if interner.resolve(*facet) == Some("frames")
    )
}

fn eval_unary_pol(op: UnaryOp, p: Polarity, disallow_arith_shift: bool) -> Polarity {
    match op {
        UnaryOp::Not if p.is_natural_ordered() => p.flip(),
        UnaryOp::Neg if p == Polarity::Invariant => Polarity::Invariant,
        UnaryOp::Neg if !disallow_arith_shift && p.is_natural_ordered() => p.flip(),
        _ => Polarity::Unknown,
    }
}

fn eval_binary_pol(op: BinOp, lp: Polarity, rp: Polarity, disallow_arith_shift: bool) -> Polarity {
    match op {
        BinOp::And | BinOp::Or if lp.is_natural_ordered() && rp.is_natural_ordered() => lp.join(rp),
        BinOp::Add if lp == Polarity::Invariant && rp == Polarity::Invariant => Polarity::Invariant,
        BinOp::Add
            if !disallow_arith_shift && lp.is_natural_ordered() && rp.is_natural_ordered() =>
        {
            lp.join(rp)
        }
        BinOp::Sub if lp == Polarity::Invariant && rp == Polarity::Invariant => Polarity::Invariant,
        BinOp::Sub
            if !disallow_arith_shift && lp.is_natural_ordered() && rp.is_natural_ordered() =>
        {
            lp.join(rp.flip())
        }
        BinOp::In => eval_in_pol(lp, rp),
        BinOp::NotIn => eval_in_pol(lp, rp).flip(),
        BinOp::Gt | BinOp::Ge => eval_ge_pol(lp, rp),
        BinOp::Lt | BinOp::Le => eval_ge_pol(lp, rp).flip(),
        BinOp::Mul
        | BinOp::Div
        | BinOp::IntDiv
        | BinOp::Mod
        | BinOp::Pow
        | BinOp::Concat
        | BinOp::Eq
        | BinOp::Ne
            if lp == Polarity::Invariant && rp == Polarity::Invariant =>
        {
            Polarity::Invariant
        }
        _ => Polarity::Unknown,
    }
}

pub(super) const fn eval_in_pol(key_p: Polarity, coll_p: Polarity) -> Polarity {
    match (key_p, coll_p) {
        (Polarity::Invariant, Polarity::Invariant) => Polarity::Invariant,
        (Polarity::Invariant, Polarity::Monotone | Polarity::DefMonotone) => Polarity::Monotone,
        (Polarity::Invariant, Polarity::AntiMonotone) => Polarity::AntiMonotone,
        _ => Polarity::Unknown,
    }
}

const fn eval_ge_pol(lp: Polarity, rp: Polarity) -> Polarity {
    match (lp, rp) {
        (Polarity::Invariant, Polarity::Invariant) => Polarity::Invariant,
        (Polarity::Monotone, Polarity::Invariant)
        | (Polarity::Invariant, Polarity::AntiMonotone)
        | (Polarity::Monotone, Polarity::AntiMonotone) => Polarity::Monotone,
        (Polarity::AntiMonotone, Polarity::Invariant)
        | (Polarity::Invariant, Polarity::Monotone)
        | (Polarity::AntiMonotone, Polarity::Monotone) => Polarity::AntiMonotone,
        _ => Polarity::Unknown,
    }
}

fn eval_method_pol(
    ctx: &PolarityCtx<'_>,
    method: SymId,
    recv: Polarity,
    args: &[Polarity],
) -> Polarity {
    if recv == Polarity::Invariant && args.iter().all(|&a| a == Polarity::Invariant) {
        return Polarity::Invariant;
    }
    match ctx.interner.resolve(method).unwrap_or("") {
        "union" if args.len() == 1 && recv.is_monotone_or_inv() && args[0].is_monotone_or_inv() => {
            recv.join(args[0])
        }
        "insert"
            if args.len() == 1 && recv.is_monotone_or_inv() && args[0] == Polarity::Invariant =>
        {
            recv
        }
        "max" | "min"
            if args.len() == 1 && recv.is_natural_ordered() && args[0].is_natural_ordered() =>
        {
            recv.join(args[0])
        }
        "contains" if args.len() == 1 => eval_in_pol(args[0], recv),
        _ if ctx.monotone_fns.contains(&method) => fold_monotone_operands(recv, args),
        _ => Polarity::Unknown,
    }
}

fn eval_call_pol(ctx: &PolarityCtx<'_>, callee: SymId, args: &[Polarity]) -> Polarity {
    if args.iter().all(|&a| a == Polarity::Invariant) {
        return Polarity::Invariant;
    }
    match ctx.interner.resolve(callee).unwrap_or("") {
        "max" | "min"
            if args.len() == 2 && args[0].is_natural_ordered() && args[1].is_natural_ordered() =>
        {
            args[0].join(args[1])
        }
        "bitOr" | "bitAnd"
            if args.len() == 2 && args[0].is_bit_ordered() && args[1].is_bit_ordered() =>
        {
            args[0].join(args[1])
        }
        _ if ctx.monotone_fns.contains(&callee) => {
            fold_monotone_operands(Polarity::Invariant, args)
        }
        _ => Polarity::Unknown,
    }
}

fn fold_monotone_operands(init: Polarity, args: &[Polarity]) -> Polarity {
    let mut acc = init;
    for &p in args {
        if !p.is_monotone_or_inv() {
            return Polarity::Unknown;
        }
        acc = acc.join(p);
    }
    acc
}
