//! Exact integer linear expressions (`c_0 + sum c_i * v_i`), floor-division
//! step terms, and canonical AST fingerprinting for [`super::variant`]
//! (`R5-03/ddg-static-gen-b`, `F-10`).

use std::collections::BTreeMap;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, UnaryOp, is_primed_name};

use super::expr_is_loop_invariant;
pub(super) use super::variant_fp::cond_fingerprint;
use crate::descent::annots::parse_int_lexeme;

/// Canonical variable or loop-invariant expression atom in a [`LinearExpr`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum VarKey {
    Sym(SymId),
    InvAtom(String),
}

/// Exact integer linear combination `const_term + sum (coeff * var)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct LinearExpr {
    pub(super) const_term: Int,
    pub(super) terms: BTreeMap<VarKey, Int>,
}

impl LinearExpr {
    pub(super) fn constant(c: Int) -> Self {
        Self {
            const_term: c,
            terms: BTreeMap::new(),
        }
    }

    pub(super) fn var(key: VarKey) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(key, Int::one());
        Self {
            const_term: Int::zero(),
            terms,
        }
    }

    pub(super) fn scale(&self, factor: &Int) -> Self {
        if factor.is_zero() {
            return Self::constant(Int::zero());
        }
        let mut terms = BTreeMap::new();
        for (k, c) in &self.terms {
            let nc = c.mul(factor);
            if !nc.is_zero() {
                terms.insert(k.clone(), nc);
            }
        }
        Self {
            const_term: self.const_term.mul(factor),
            terms,
        }
    }

    pub(super) fn add_scaled(&mut self, other: &Self, factor: &Int) {
        if factor.is_zero() {
            return;
        }
        self.const_term = self.const_term.add(&other.const_term.mul(factor));
        for (k, c) in &other.terms {
            let delta = c.mul(factor);
            let next = match self.terms.get(k) {
                Some(prev) => prev.add(&delta),
                None => delta,
            };
            if next.is_zero() {
                self.terms.remove(k);
            } else {
                self.terms.insert(k.clone(), next);
            }
        }
    }

    pub(super) fn add(&self, other: &Self) -> Self {
        let mut out = self.clone();
        out.add_scaled(other, &Int::one());
        out
    }

    pub(super) fn sub(&self, other: &Self) -> Self {
        let mut out = self.clone();
        out.add_scaled(other, &Int::from(-1));
        out
    }

    pub(super) fn neg(&self) -> Self {
        self.scale(&Int::from(-1))
    }

    pub(super) fn as_const(&self) -> Option<&Int> {
        self.terms.is_empty().then_some(&self.const_term)
    }

    pub(super) fn gen_vars_in(&self, gen_set: &FastHashSet<SymId>) -> Vec<SymId> {
        let mut out = Vec::new();
        for k in self.terms.keys() {
            if let VarKey::Sym(sym) = k
                && gen_set.contains(sym)
            {
                out.push(*sym);
            }
        }
        out
    }
}

/// Symbol sets distinguishing all loop-variant names from loop-body bound locals.
#[derive(Clone, Copy)]
pub(super) struct ParseSyms<'a> {
    pub(super) variant_syms: &'a FastHashSet<SymId>,
    pub(super) bound_locals: &'a FastHashSet<SymId>,
}

/// Step-next value of a variable: exact linear or `floor(num / denom) + offset`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum StepVal {
    Linear(LinearExpr),
    FloorDiv {
        num: LinearExpr,
        denom: i64,
        offset: LinearExpr,
    },
}

pub(super) fn parse_linear(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
    syms: ParseSyms<'_>,
    step_env: &FastHashMap<SymId, StepVal>,
) -> Option<LinearExpr> {
    match parse_step_val_impl(ast, interner, root, syms, step_env, false)? {
        StepVal::Linear(l) => Some(l),
        StepVal::FloorDiv { .. } => None,
    }
}

/// Parses an `until` comparison operand pair `(lhs, rhs)`, permitting primed
/// post-step names ONLY when no loop-variant or primed variable also appears unprimed.
pub(super) fn parse_until_linear_pair(
    ast: &AstArena,
    interner: &Interner,
    lhs: ExprId,
    rhs: ExprId,
    syms: ParseSyms<'_>,
    step_env: &FastHashMap<SymId, StepVal>,
) -> Option<(LinearExpr, LinearExpr)> {
    let (mut primed, mut unprimed) = (FastHashSet::default(), FastHashSet::default());
    let mut stack = vec![lhs, rhs];
    while let Some(eid) = stack.pop() {
        match ast.expr(eid) {
            Some(Expr::Name(s)) => {
                if let Some(base) = is_primed_name(interner, *s) {
                    primed.insert(base);
                } else {
                    unprimed.insert(*s);
                }
            }
            Some(Expr::Unary { operand, .. }) => stack.push(*operand),
            Some(Expr::Binary { lhs: l, rhs: r, .. }) => {
                stack.push(*l);
                stack.push(*r);
            }
            Some(Expr::Block {
                stmts,
                tail: Some(t),
            }) if stmts.is_empty() => stack.push(*t),
            _ => {}
        }
    }
    if !primed.is_empty()
        && unprimed
            .iter()
            .any(|u| syms.variant_syms.contains(u) || primed.contains(u))
    {
        return None;
    }
    let allow_primed = !primed.is_empty();
    let la = match parse_step_val_impl(ast, interner, lhs, syms, step_env, allow_primed)? {
        StepVal::Linear(l) => l,
        StepVal::FloorDiv { .. } => return None,
    };
    let ra = match parse_step_val_impl(ast, interner, rhs, syms, step_env, allow_primed)? {
        StepVal::Linear(l) => l,
        StepVal::FloorDiv { .. } => return None,
    };
    Some((la, ra))
}

enum BinKind {
    Add,
    Sub,
    Mul,
    IntDiv,
}

enum ParseStep {
    Eval(ExprId),
    Neg,
    Bin(BinKind),
}

pub(super) fn parse_step_val(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
    syms: ParseSyms<'_>,
    step_env: &FastHashMap<SymId, StepVal>,
) -> Option<StepVal> {
    parse_step_val_impl(ast, interner, root, syms, step_env, false)
}

fn parse_step_val_impl(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
    syms: ParseSyms<'_>,
    step_env: &FastHashMap<SymId, StepVal>,
    allow_primed: bool,
) -> Option<StepVal> {
    let mut stack = vec![ParseStep::Eval(root)];
    let mut vals: Vec<StepVal> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            ParseStep::Eval(eid) => {
                push_parse_step(
                    ast,
                    interner,
                    eid,
                    syms,
                    step_env,
                    allow_primed,
                    &mut stack,
                    &mut vals,
                )?;
            }
            ParseStep::Neg => {
                let v = vals.pop()?;
                vals.push(neg_step_val(v)?);
            }
            ParseStep::Bin(op) => {
                let (Some(r), Some(l)) = (vals.pop(), vals.pop()) else {
                    return None;
                };
                let res = match op {
                    BinKind::Add => add_step_vals(l, r)?,
                    BinKind::Sub => add_step_vals(l, neg_step_val(r)?)?,
                    BinKind::Mul => mul_step_vals(l, r)?,
                    BinKind::IntDiv => div_step_vals(l, r)?,
                };
                vals.push(res);
            }
        }
    }
    (vals.len() == 1).then(|| vals.pop()).flatten()
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative step-val parser threads AST, interner, expr id, symbol sets, env, primed flag"
)]
fn push_parse_step(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    syms: ParseSyms<'_>,
    step_env: &FastHashMap<SymId, StepVal>,
    allow_primed: bool,
    stack: &mut Vec<ParseStep>,
    vals: &mut Vec<StepVal>,
) -> Option<()> {
    match ast.expr(eid)? {
        Expr::Int(sym) => {
            let c = parse_int_lexeme(interner.resolve(*sym)?)?;
            vals.push(StepVal::Linear(LinearExpr::constant(c)));
        }
        Expr::Name(sym) => {
            let base = if let Some(b) = is_primed_name(interner, *sym) {
                if !allow_primed {
                    return None;
                }
                b
            } else {
                *sym
            };
            if let Some(sv) = step_env.get(&base) {
                vals.push(sv.clone());
            } else if syms.bound_locals.contains(&base) {
                return None;
            } else {
                vals.push(StepVal::Linear(LinearExpr::var(VarKey::Sym(base))));
            }
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => {
            stack.push(ParseStep::Neg);
            stack.push(ParseStep::Eval(*operand));
        }
        Expr::Binary { op, lhs, rhs } => {
            let k = match op {
                BinOp::Add => BinKind::Add,
                BinOp::Sub => BinKind::Sub,
                BinOp::Mul => BinKind::Mul,
                BinOp::IntDiv => BinKind::IntDiv,
                _ => return None,
            };
            stack.push(ParseStep::Bin(k));
            stack.push(ParseStep::Eval(*rhs));
            stack.push(ParseStep::Eval(*lhs));
        }
        Expr::Block { stmts, tail } if stmts.is_empty() => {
            stack.push(ParseStep::Eval((*tail)?));
        }
        _ if expr_is_loop_invariant(ast, interner, eid, syms.variant_syms) => {
            let key = VarKey::InvAtom(cond_fingerprint(ast, interner, eid));
            vals.push(StepVal::Linear(LinearExpr::var(key)));
        }
        _ => return None,
    }
    Some(())
}

fn neg_step_val(v: StepVal) -> Option<StepVal> {
    match v {
        StepVal::Linear(l) => Some(StepVal::Linear(l.neg())),
        StepVal::FloorDiv { .. } => None,
    }
}

fn add_step_vals(l: StepVal, r: StepVal) -> Option<StepVal> {
    match (l, r) {
        (StepVal::Linear(a), StepVal::Linear(b)) => Some(StepVal::Linear(a.add(&b))),
        (StepVal::FloorDiv { num, denom, offset }, StepVal::Linear(b))
        | (StepVal::Linear(b), StepVal::FloorDiv { num, denom, offset }) => {
            Some(StepVal::FloorDiv {
                num,
                denom,
                offset: offset.add(&b),
            })
        }
        _ => None,
    }
}

fn mul_step_vals(l: StepVal, r: StepVal) -> Option<StepVal> {
    let (StepVal::Linear(a), StepVal::Linear(b)) = (l, r) else {
        return None;
    };
    if let Some(c) = a.as_const() {
        Some(StepVal::Linear(b.scale(c)))
    } else {
        b.as_const().map(|c| StepVal::Linear(a.scale(c)))
    }
}

fn div_step_vals(l: StepVal, r: StepVal) -> Option<StepVal> {
    let (StepVal::Linear(num), StepVal::Linear(den)) = (l, r) else {
        return None;
    };
    let d_int = den.as_const()?;
    if let Some(c) = num.as_const() {
        return Some(StepVal::Linear(LinearExpr::constant(
            c.div_floor(d_int).ok()?,
        )));
    }
    let d = d_int.to_i64()?;
    (d >= 2).then(|| StepVal::FloorDiv {
        num,
        denom: d,
        offset: LinearExpr::constant(Int::zero()),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_span::{FileId, Span};
    use zed_syntax::{ast::Decl, parse_module};

    #[test]
    fn variant_linear_floor_div_block_and_error_edges() {
        let mut i = Interner::new();
        let src = "f(k: int, d: int, b: bool, r: int, xs: [int]) = (k - 1, (k div 2) + (k div 2), -(k div \
            2), (k div 2) * 2, k * k, k div d, k div 0, (k div 2) div 2, k > 0, k div 2, g(k) + \
            xs[0] + r.x + !b + \"s\" + #ok + (xs[0] else #outOfBounds -> 0) + true, (k div 2) + 1, \
            1 + (k div 2), (k div 2) - 1, 1 - (k div 2), 2 * k, k * 2, [1], r.x);";
        let mut p = parse_module(FileId(0), src, &mut i);
        let vs: FastHashSet<SymId> = [i.intern("k"), i.intern("d")].into_iter().collect();
        let bl: FastHashSet<SymId> = FastHashSet::default();
        let syms = ParseSyms {
            variant_syms: &vs,
            bound_locals: &bl,
        };
        let bl_d: FastHashSet<SymId> = [i.intern("d")].into_iter().collect();
        let syms_bound = ParseSyms {
            variant_syms: &vs,
            bound_locals: &bl_d,
        };
        let env: FastHashMap<SymId, StepVal> = FastHashMap::default();
        let xs = p
            .arena
            .decl(p.top_decls[0])
            .and_then(|d| match d {
                Decl::Function { body, .. } => Some(*body),
                _ => None,
            })
            .and_then(|b| match p.arena.expr(b) {
                Some(Expr::Tuple(xs)) => Some(xs.clone()),
                _ => None,
            })
            .unwrap_or_default();
        let blk_step = p.arena.alloc_expr(
            Expr::Block {
                stmts: Vec::new(),
                tail: Some(xs[0]),
            },
            Span::synthetic(),
        );
        let blk_cond = p.arena.alloc_expr(
            Expr::Block {
                stmts: Vec::new(),
                tail: Some(xs[8]),
            },
            Span::synthetic(),
        );
        let mut lin = LinearExpr::var(VarKey::Sym(i.intern("k")));
        let lin_copy = lin.clone();
        lin.add_scaled(&lin_copy, &Int::zero());
        lin.add_scaled(&lin_copy, &Int::from(-1));
        let ok = p.errors.is_empty()
            && xs.len() == 19
            && parse_step_val(&p.arena, &i, blk_step, syms, &env).is_some()
            && xs[1..8]
                .iter()
                .all(|&e| parse_step_val(&p.arena, &i, e, syms, &env).is_none())
            && parse_step_val(&p.arena, &i, xs[5], syms_bound, &env).is_none()
            && parse_linear(&p.arena, &i, xs[9], syms, &env).is_none()
            && [11, 12, 13, 15, 16, 18]
                .iter()
                .all(|&j| parse_step_val(&p.arena, &i, xs[j], syms, &env).is_some())
            && [14, 17]
                .iter()
                .all(|&j| parse_step_val(&p.arena, &i, xs[j], syms, &env).is_none())
            && !expr_is_loop_invariant(&p.arena, &i, blk_step, &vs)
            && cond_fingerprint(&p.arena, &i, blk_cond).contains(">:")
            && cond_fingerprint(&p.arena, &i, xs[10]).contains("->")
            && cond_fingerprint(&p.arena, &i, xs[17]).starts_with('E')
            && lin_copy.sub(&lin_copy).terms.is_empty()
            && lin_copy.scale(&Int::zero()).terms.is_empty()
            && lin.terms.is_empty();
        assert!(ok);
        let c = |n: i64| StepVal::Linear(LinearExpr::constant(Int::from(n)));
        let lin_x = LinearExpr::var(VarKey::Sym(SymId(1)));
        let lx = StepVal::Linear(lin_x.clone());
        let fd = StepVal::FloorDiv {
            num: lin_x.clone(),
            denom: 2,
            offset: lin_x.scale(&Int::zero()),
        };
        assert!(
            neg_step_val(fd.clone()).is_none() && add_step_vals(fd.clone(), fd.clone()).is_none()
        );
        assert!(
            add_step_vals(lx.clone(), fd.clone()).is_some() && div_step_vals(c(10), c(0)).is_none()
        );
        assert!(
            mul_step_vals(fd.clone(), c(2)).is_none() && mul_step_vals(lx.clone(), lx).is_none()
        );
        assert!(div_step_vals(fd, c(2)).is_none());
        let p2 = parse_module(
            FileId(0),
            "g(x: int, n: int) = ((x div 2), (x'), (x + n));",
            &mut i,
        );
        let vs2 = FastHashSet::from_iter([i.intern("x")]);
        let syms2 = ParseSyms {
            bound_locals: &bl,
            variant_syms: &vs2,
        };
        if let Some(Decl::Function { body, .. }) = p2.arena.decl(p2.top_decls[0])
            && let Some(Expr::Tuple(es)) = p2.arena.expr(*body)
        {
            assert!(parse_until_linear_pair(&p2.arena, &i, es[0], es[2], syms2, &env).is_none());
            assert!(parse_until_linear_pair(&p2.arena, &i, es[2], es[0], syms2, &env).is_none());
            assert!(parse_step_val(&p2.arena, &i, es[1], syms2, &env).is_none());
            assert!(parse_step_val(&p2.arena, &i, es[2], syms2, &env).is_some());
        }
    }
}
