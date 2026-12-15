//! Strictly iterative affine/UTVPI expression & guard extraction (`O(|expr|)`
//! with zero native AST recursion) feeding [`super::numeric`].

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, UnaryOp};

use crate::descent::annots::const_eval_int;

/// One symbolic numeric guard active along the current control-flow path.
#[derive(Clone, Debug)]
pub(crate) enum NumericGuard {
    /// `var >= bound`.
    Lower { var: SymId, bound: Int },
    /// `var <= bound`.
    Upper { var: SymId, bound: Int },
    /// `var != val` (tightens `Lower` / `Upper` when equal to a boundary).
    NeConst { var: SymId, val: Int },
    /// `lhs - rhs <= bound`.
    Diff { lhs: SymId, rhs: SymId, bound: Int },
    /// `lhs + rhs <= bound`.
    SumUpper { lhs: SymId, rhs: SymId, bound: Int },
    /// `-(lhs + rhs) <= bound` (`lhs + rhs >= -bound`).
    SumLower { lhs: SymId, rhs: SymId, bound: Int },
}

/// Linear or division-derived expression over integer variables.
#[derive(Clone, Debug)]
pub(crate) enum AffineExpr {
    /// Constant integer `c`.
    Const(Int),
    /// `var + offset`.
    VarOffset { var: SymId, offset: Int },
    /// `offset - var` (for ascending variants such as `100 - i`).
    NegVarOffset { var: SymId, offset: Int },
    /// `lhs - rhs + offset` (for UTVPI measures such as `hi - lo`).
    DiffVars { lhs: SymId, rhs: SymId, offset: Int },
    /// `lhs + rhs + offset` (for UTVPI measures such as `m + n`).
    SumVars { lhs: SymId, rhs: SymId, offset: Int },
    /// Integer division `var div divisor` (`divisor >= 2`).
    IntDiv { var: SymId, divisor: i64 },
}

enum AffineStep {
    Eval(ExprId),
    Neg,
    Add,
    Sub,
}

/// Iteratively parses `root` into a tractable [`AffineExpr`] (zero native recursion).
pub(crate) fn extract_affine_expr(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
) -> Option<AffineExpr> {
    let mut stack = vec![AffineStep::Eval(root)];
    let mut vals: Vec<AffineExpr> = Vec::new();

    while let Some(step) = stack.pop() {
        match step {
            AffineStep::Eval(eid) => {
                step_eval_affine(ast, interner, eid, &mut stack, &mut vals)?;
            }
            AffineStep::Neg => {
                let v = vals.pop()?;
                vals.push(negate_affine(v)?);
            }
            AffineStep::Add => {
                let (l, r) = pop_affine_pair(&mut vals)?;
                vals.push(combine_affine_add(l, r)?);
            }
            AffineStep::Sub => {
                let (l, r) = pop_affine_pair(&mut vals)?;
                vals.push(combine_affine_sub(l, r)?);
            }
        }
    }
    (vals.len() == 1).then(|| vals.pop()).flatten()
}

fn pop_affine_pair(vals: &mut Vec<AffineExpr>) -> Option<(AffineExpr, AffineExpr)> {
    let r = vals.pop()?;
    let l = vals.pop()?;
    Some((l, r))
}

fn step_eval_affine(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    stack: &mut Vec<AffineStep>,
    vals: &mut Vec<AffineExpr>,
) -> Option<()> {
    match ast.expr(eid)? {
        Expr::Int(sym) => {
            let c = crate::descent::annots::parse_int_lexeme(interner.resolve(*sym)?)?;
            vals.push(AffineExpr::Const(c));
        }
        Expr::Name(sym) => vals.push(AffineExpr::VarOffset {
            var: *sym,
            offset: Int::zero(),
        }),
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => {
            stack.push(AffineStep::Neg);
            stack.push(AffineStep::Eval(*operand));
        }
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            stack.push(AffineStep::Add);
            stack.push(AffineStep::Eval(*rhs));
            stack.push(AffineStep::Eval(*lhs));
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            stack.push(AffineStep::Sub);
            stack.push(AffineStep::Eval(*rhs));
            stack.push(AffineStep::Eval(*lhs));
        }
        Expr::Binary { op: BinOp::Mul, .. } => {
            vals.push(AffineExpr::Const(const_eval_int(ast, interner, eid)?));
        }
        Expr::Binary {
            op: BinOp::IntDiv,
            lhs,
            rhs,
        } => {
            let d_int = const_eval_int(ast, interner, *rhs)?;
            if let Some(Expr::Name(var)) = ast.expr(*lhs) {
                let d = d_int.to_i64()?;
                if d < 2 {
                    return None;
                }
                vals.push(AffineExpr::IntDiv {
                    var: *var,
                    divisor: d,
                });
            } else {
                let l_int = const_eval_int(ast, interner, *lhs)?;
                vals.push(AffineExpr::Const(l_int.div_euclid(&d_int).ok()?));
            }
        }
        _ => return None,
    }
    Some(())
}

fn negate_affine(e: AffineExpr) -> Option<AffineExpr> {
    match e {
        AffineExpr::Const(c) => Some(AffineExpr::Const(c.neg())),
        AffineExpr::VarOffset { var, offset } => Some(AffineExpr::NegVarOffset {
            var,
            offset: offset.neg(),
        }),
        AffineExpr::NegVarOffset { var, offset } => Some(AffineExpr::VarOffset {
            var,
            offset: offset.neg(),
        }),
        AffineExpr::DiffVars { lhs, rhs, offset } => Some(AffineExpr::DiffVars {
            lhs: rhs,
            rhs: lhs,
            offset: offset.neg(),
        }),
        _ => None,
    }
}

pub(crate) fn combine_affine_add(la: AffineExpr, ra: AffineExpr) -> Option<AffineExpr> {
    match (la, ra) {
        (AffineExpr::Const(a), b) | (b, AffineExpr::Const(a)) => add_const_to_affine(b, &a),
        (
            AffineExpr::VarOffset {
                var: lv,
                offset: lo,
            },
            AffineExpr::VarOffset {
                var: rv,
                offset: ro,
            },
        ) => Some(AffineExpr::SumVars {
            lhs: lv,
            rhs: rv,
            offset: lo.add(&ro),
        }),
        (
            AffineExpr::VarOffset {
                var: lv,
                offset: lo,
            },
            AffineExpr::NegVarOffset {
                var: rv,
                offset: ro,
            },
        )
        | (
            AffineExpr::NegVarOffset {
                var: rv,
                offset: ro,
            },
            AffineExpr::VarOffset {
                var: lv,
                offset: lo,
            },
        ) => {
            let sum = lo.add(&ro);
            if lv == rv {
                Some(AffineExpr::Const(sum))
            } else {
                Some(AffineExpr::DiffVars {
                    lhs: lv,
                    rhs: rv,
                    offset: sum,
                })
            }
        }
        _ => None,
    }
}

fn add_const_to_affine(e: AffineExpr, c: &Int) -> Option<AffineExpr> {
    if c.is_zero() {
        return Some(e);
    }
    match e {
        AffineExpr::Const(a) => Some(AffineExpr::Const(a.add(c))),
        AffineExpr::VarOffset { var, offset } => Some(AffineExpr::VarOffset {
            var,
            offset: offset.add(c),
        }),
        AffineExpr::NegVarOffset { var, offset } => Some(AffineExpr::NegVarOffset {
            var,
            offset: offset.add(c),
        }),
        AffineExpr::DiffVars { lhs, rhs, offset } => Some(AffineExpr::DiffVars {
            lhs,
            rhs,
            offset: offset.add(c),
        }),
        AffineExpr::SumVars { lhs, rhs, offset } => Some(AffineExpr::SumVars {
            lhs,
            rhs,
            offset: offset.add(c),
        }),
        AffineExpr::IntDiv { .. } => None,
    }
}

pub(crate) fn combine_affine_sub(la: AffineExpr, ra: AffineExpr) -> Option<AffineExpr> {
    combine_affine_add(la, negate_affine(ra)?)
}

/// Substitutes formal parameter names in `measure` with concrete call-argument
/// [`AffineExpr`]s to construct `measure_after` for `@measure(e)` checking.
pub(crate) fn substitute_affine(
    measure: &AffineExpr,
    param_map: &FastHashMap<SymId, AffineExpr>,
) -> Option<AffineExpr> {
    match measure {
        AffineExpr::Const(c) => Some(AffineExpr::Const(c.clone())),
        AffineExpr::VarOffset { var, offset } => {
            let sub = param_map.get(var)?.clone();
            combine_affine_add(sub, AffineExpr::Const(offset.clone()))
        }
        AffineExpr::NegVarOffset { var, offset } => {
            let sub = param_map.get(var)?.clone();
            combine_affine_sub(AffineExpr::Const(offset.clone()), sub)
        }
        AffineExpr::DiffVars { lhs, rhs, offset } => {
            let (l, r) = param_map.get(lhs).zip(param_map.get(rhs))?;
            combine_affine_add(
                combine_affine_sub(l.clone(), r.clone())?,
                AffineExpr::Const(offset.clone()),
            )
        }
        AffineExpr::SumVars { lhs, rhs, offset } => {
            let (l, r) = param_map.get(lhs).zip(param_map.get(rhs))?;
            combine_affine_add(
                combine_affine_add(l.clone(), r.clone())?,
                AffineExpr::Const(offset.clone()),
            )
        }
        AffineExpr::IntDiv { .. } => None,
    }
}

/// Extracts conjunctive [`NumericGuard`]s implied by `cond` (when `positive == true`)
/// or `!cond` (when `positive == false`) iteratively.
pub(crate) fn extract_numeric_guards(
    ast: &AstArena,
    interner: &Interner,
    cond: ExprId,
    positive: bool,
    out: &mut Vec<NumericGuard>,
) {
    let mut stack = vec![(cond, positive)];
    while let Some((eid, pos)) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Unary {
                op: UnaryOp::Not,
                operand,
            } => stack.push((*operand, !pos)),
            Expr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } if pos => {
                stack.push((*rhs, true));
                stack.push((*lhs, true));
            }
            Expr::Binary {
                op: BinOp::Or,
                lhs,
                rhs,
            } if !pos => {
                stack.push((*rhs, false));
                stack.push((*lhs, false));
            }
            Expr::Binary { op, lhs, rhs } => {
                if let Some(cmp) = CmpOp::from_bin(*op) {
                    let eff = if pos { cmp } else { cmp.negate() };
                    push_cmp_guard(ast, interner, eff, *lhs, *rhs, out);
                }
            }
            _ => {}
        }
    }
}

#[derive(Clone, Copy)]
enum CmpOp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

impl CmpOp {
    fn from_bin(op: BinOp) -> Option<Self> {
        Some(match op {
            BinOp::Lt => Self::Lt,
            BinOp::Le => Self::Le,
            BinOp::Gt => Self::Gt,
            BinOp::Ge => Self::Ge,
            BinOp::Eq => Self::Eq,
            BinOp::Ne => Self::Ne,
            _ => return None,
        })
    }

    fn negate(self) -> Self {
        match self {
            Self::Lt => Self::Ge,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
            Self::Ge => Self::Lt,
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
        }
    }

    fn flip(self) -> Self {
        match self {
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
            Self::Eq | Self::Ne => self,
        }
    }
}

fn push_cmp_guard(
    ast: &AstArena,
    interner: &Interner,
    op: CmpOp,
    lhs: ExprId,
    rhs: ExprId,
    out: &mut Vec<NumericGuard>,
) {
    let (Some(la), Some(ra)) = (
        extract_affine_expr(ast, interner, lhs),
        extract_affine_expr(ast, interner, rhs),
    ) else {
        return;
    };
    match (la, ra) {
        (AffineExpr::VarOffset { var, offset }, AffineExpr::Const(c)) => {
            push_var_const_guard(var, op, c.sub(&offset), out);
        }
        (AffineExpr::Const(c), AffineExpr::VarOffset { var, offset }) => {
            push_var_const_guard(var, op.flip(), c.sub(&offset), out);
        }
        (
            AffineExpr::VarOffset {
                var: lv,
                offset: lo,
            },
            AffineExpr::VarOffset {
                var: rv,
                offset: ro,
            },
        ) => push_var_var_guard(lv, rv, op, ro.sub(&lo), out),
        (AffineExpr::SumVars { lhs, rhs, offset }, AffineExpr::Const(c)) => {
            push_sum_const_guard(lhs, rhs, op, c.sub(&offset), out);
        }
        _ => {}
    }
}

fn push_sum_const_guard(lhs: SymId, rhs: SymId, op: CmpOp, c: Int, out: &mut Vec<NumericGuard>) {
    match op {
        CmpOp::Le => out.push(NumericGuard::SumUpper { lhs, rhs, bound: c }),
        CmpOp::Lt => out.push(NumericGuard::SumUpper {
            lhs,
            rhs,
            bound: c.sub(&Int::one()),
        }),
        CmpOp::Ge => out.push(NumericGuard::SumLower {
            lhs,
            rhs,
            bound: c.neg(),
        }),
        CmpOp::Gt => out.push(NumericGuard::SumLower {
            lhs,
            rhs,
            bound: c.add(&Int::one()).neg(),
        }),
        CmpOp::Eq | CmpOp::Ne => {}
    }
}

fn push_var_const_guard(var: SymId, op: CmpOp, c: Int, out: &mut Vec<NumericGuard>) {
    match op {
        CmpOp::Ge => out.push(NumericGuard::Lower { var, bound: c }),
        CmpOp::Gt => out.push(NumericGuard::Lower {
            var,
            bound: c.add(&Int::one()),
        }),
        CmpOp::Le => out.push(NumericGuard::Upper { var, bound: c }),
        CmpOp::Lt => out.push(NumericGuard::Upper {
            var,
            bound: c.sub(&Int::one()),
        }),
        CmpOp::Eq => {
            out.push(NumericGuard::Lower {
                var,
                bound: c.clone(),
            });
            out.push(NumericGuard::Upper { var, bound: c });
        }
        CmpOp::Ne => out.push(NumericGuard::NeConst { var, val: c }),
    }
}

fn push_var_var_guard(lhs: SymId, rhs: SymId, op: CmpOp, d: Int, out: &mut Vec<NumericGuard>) {
    let diff = |l, r, b| NumericGuard::Diff {
        lhs: l,
        rhs: r,
        bound: b,
    };
    match op {
        CmpOp::Le => out.push(diff(lhs, rhs, d)),
        CmpOp::Lt => out.push(diff(lhs, rhs, d.sub(&Int::one()))),
        CmpOp::Ge => out.push(diff(rhs, lhs, d.neg())),
        CmpOp::Gt => out.push(diff(rhs, lhs, d.neg().sub(&Int::one()))),
        CmpOp::Eq => {
            out.push(diff(lhs, rhs, d.clone()));
            out.push(diff(rhs, lhs, d.neg()));
        }
        CmpOp::Ne => {}
    }
}
