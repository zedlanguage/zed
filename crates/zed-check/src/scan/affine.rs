//! Iterative AST analysis for scalar direct monoids and exact semiring-affine
//! recurrences (`AddMul`, `MaxAdd`, `MinAdd`, `MaxMin`, `OrAnd`, `R3-02b2`).

use zed_num::Int;
use zed_syntax::ast::{BinOp, Expr, ExprId, UnaryOp};
use zed_zir::{ScanMonoidOp, ScanScalarCarrier, ScanSemiring, is_valid_monoid_pair};

use crate::infer::CheckInputs;
use crate::scan::ast_util::{
    AccRef, LocalSubst, expr_mentions_acc, extract_extremum_pair, is_acc_ref, literal_int,
    resolve_alias,
};
use crate::scan::synth::ScanRefusalReason;

/// Matched direct binary monoid recurrence `acc op g(x)`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct DirectMonoidMatch {
    pub(crate) op: ScanMonoidOp,
    pub(crate) rhs_expr: Option<ExprId>,
    pub(crate) negated_rhs: bool,
}

/// Matched exact semiring-affine recurrence `s_i = a(x) otimes s_{i-1} oplus b(x)`.
#[derive(Clone, Debug)]
pub(crate) struct AffineMatch {
    pub(crate) semiring: ScanSemiring,
    pub(crate) const_a: Option<Int>,
    pub(crate) b_expr: Option<ExprId>,
}

/// Splits an unordered pair `(a, b)` into `(acc_side, pure_side)` when exactly
/// one side mentions `acc` (optionally requiring that side to be bare `acc`).
fn split_acc_pure_pair(
    inputs: &CheckInputs<'_>,
    a: ExprId,
    b: ExprId,
    acc: AccRef,
    subst: &LocalSubst,
    require_bare: bool,
) -> Option<(ExprId, ExprId)> {
    let a_is = if require_bare {
        is_acc_ref(inputs, a, acc)
    } else {
        expr_mentions_acc(inputs, a, acc, subst)
    };
    let b_is = if require_bare {
        is_acc_ref(inputs, b, acc)
    } else {
        expr_mentions_acc(inputs, b, acc, subst)
    };
    if a_is && !expr_mentions_acc(inputs, b, acc, subst) {
        Some((a, b))
    } else if b_is && !expr_mentions_acc(inputs, a, acc, subst) {
        Some((b, a))
    } else {
        None
    }
}

/// Attempts to recognize a direct binary monoid step `acc op g(x)` (or `g(x) op acc`
/// for commutative operators, or `acc - g(x)` on exact `Int`/`Rat`).
#[must_use]
pub(crate) fn recognize_direct_monoid(
    inputs: &CheckInputs<'_>,
    body: ExprId,
    acc: AccRef,
    carrier: ScanScalarCarrier,
    subst: &LocalSubst,
) -> Option<DirectMonoidMatch> {
    let e = resolve_alias(inputs, body, subst);
    if let Some((op, a0, a1)) = extract_extremum_pair(inputs, e, subst, carrier.is_exact())
        && is_valid_monoid_pair(op, carrier)
        && let Some((_, pure_other)) = split_acc_pure_pair(inputs, a0, a1, acc, subst, true)
    {
        return Some(DirectMonoidMatch {
            op,
            rhs_expr: Some(pure_other),
            negated_rhs: false,
        });
    }
    let Expr::Binary { op, lhs, rhs } = inputs.ast.expr(e)? else {
        return None;
    };
    recognize_binary_monoid(inputs, *op, *lhs, *rhs, acc, carrier, subst)
}

fn recognize_binary_monoid(
    inputs: &CheckInputs<'_>,
    op: BinOp,
    lhs: ExprId,
    rhs: ExprId,
    acc: AccRef,
    carrier: ScanScalarCarrier,
    subst: &LocalSubst,
) -> Option<DirectMonoidMatch> {
    let l = resolve_alias(inputs, lhs, subst);
    let r = resolve_alias(inputs, rhs, subst);
    if op == BinOp::Sub
        && is_acc_ref(inputs, l, acc)
        && !expr_mentions_acc(inputs, r, acc, subst)
        && matches!(carrier, ScanScalarCarrier::Int | ScanScalarCarrier::Rat)
    {
        return Some(DirectMonoidMatch {
            op: ScanMonoidOp::Add,
            rhs_expr: Some(r),
            negated_rhs: true,
        });
    }
    let monoid_op = match op {
        BinOp::Add => ScanMonoidOp::Add,
        BinOp::Mul => ScanMonoidOp::Mul,
        BinOp::And => ScanMonoidOp::And,
        BinOp::Or => ScanMonoidOp::Or,
        BinOp::Ne if carrier == ScanScalarCarrier::Bool => ScanMonoidOp::Xor,
        BinOp::Concat => ScanMonoidOp::Concat,
        _ => return None,
    };
    if !is_valid_monoid_pair(monoid_op, carrier) {
        return None;
    }
    if monoid_op == ScanMonoidOp::Concat {
        return (is_acc_ref(inputs, l, acc) && !expr_mentions_acc(inputs, r, acc, subst))
            .then_some(DirectMonoidMatch {
                op: monoid_op,
                rhs_expr: Some(r),
                negated_rhs: false,
            });
    }
    let (_, pure_other) = split_acc_pure_pair(inputs, l, r, acc, subst, true)?;
    Some(DirectMonoidMatch {
        op: monoid_op,
        rhs_expr: Some(pure_other),
        negated_rhs: false,
    })
}

/// Analyzes `body` as an exact semiring-affine recurrence over one of the 5
/// exact semirings (`AddMul`, `MaxAdd`, `MinAdd`, `MaxMin`, `OrAnd`).
pub(crate) fn analyze_semiring_affine(
    inputs: &CheckInputs<'_>,
    body: ExprId,
    acc: AccRef,
    carrier: ScanScalarCarrier,
    subst: &LocalSubst,
) -> Result<Option<AffineMatch>, ScanRefusalReason> {
    if !carrier.is_exact() {
        return Err(ScanRefusalReason::FloatNonAssociative);
    }
    let e = resolve_alias(inputs, body, subst);
    if carrier == ScanScalarCarrier::Bool {
        return Ok(recognize_or_and_affine(inputs, e, acc, subst));
    }
    if !matches!(carrier, ScanScalarCarrier::Int | ScanScalarCarrier::Rat) {
        return Ok(None);
    }
    if let Some(m) = recognize_tropical_or_bottleneck(inputs, e, acc, subst) {
        return Ok(Some(m));
    }
    analyze_add_mul_linear(inputs, e, acc, subst)
}

#[derive(Clone, Debug)]
struct LinEval {
    has_acc: bool,
    has_offset: bool,
    const_coeff: Option<Int>,
    const_val: Option<Int>,
    b_expr: Option<ExprId>,
}

enum LinStep {
    Visit(ExprId),
    Neg,
    Binary(BinOp),
    IfMerge,
}

fn analyze_add_mul_linear(
    inputs: &CheckInputs<'_>,
    root: ExprId,
    acc: AccRef,
    subst: &LocalSubst,
) -> Result<Option<AffineMatch>, ScanRefusalReason> {
    let mut work = vec![LinStep::Visit(root)];
    let mut vals: Vec<LinEval> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            LinStep::Neg => {
                let v = vals.pop().ok_or(ScanRefusalReason::OpaqueAccTransform)?;
                vals.push(LinEval {
                    has_acc: v.has_acc,
                    has_offset: v.has_offset,
                    const_coeff: v.const_coeff.map(|c| c.neg()),
                    const_val: None,
                    b_expr: None,
                });
            }
            LinStep::Binary(op) => {
                let r = vals.pop().ok_or(ScanRefusalReason::OpaqueAccTransform)?;
                let l = vals.pop().ok_or(ScanRefusalReason::OpaqueAccTransform)?;
                vals.push(combine_linear_binary(op, l, r)?);
            }
            LinStep::IfMerge => {
                let el = vals.pop().ok_or(ScanRefusalReason::OpaqueAccTransform)?;
                let th = vals.pop().ok_or(ScanRefusalReason::OpaqueAccTransform)?;
                vals.push(LinEval {
                    has_acc: th.has_acc || el.has_acc,
                    has_offset: true,
                    const_coeff: None,
                    const_val: None,
                    b_expr: None,
                });
            }
            LinStep::Visit(raw) => {
                visit_linear_expr(inputs, raw, acc, subst, &mut work, &mut vals)?
            }
        }
    }
    let res = vals.pop().ok_or(ScanRefusalReason::OpaqueAccTransform)?;
    Ok(Some(AffineMatch {
        semiring: ScanSemiring::AddMul,
        const_a: if res.has_acc {
            res.const_coeff
        } else {
            Some(Int::zero())
        },
        b_expr: res.b_expr,
    }))
}

fn visit_linear_expr(
    inputs: &CheckInputs<'_>,
    raw: ExprId,
    acc: AccRef,
    subst: &LocalSubst,
    work: &mut Vec<LinStep>,
    vals: &mut Vec<LinEval>,
) -> Result<(), ScanRefusalReason> {
    let eid = resolve_alias(inputs, raw, subst);
    if is_acc_ref(inputs, eid, acc) {
        vals.push(LinEval {
            has_acc: true,
            has_offset: false,
            const_coeff: Some(Int::one()),
            const_val: None,
            b_expr: None,
        });
        return Ok(());
    }
    if !expr_mentions_acc(inputs, eid, acc, subst) {
        vals.push(LinEval {
            has_acc: false,
            has_offset: true,
            const_coeff: Some(Int::zero()),
            const_val: literal_int(inputs, eid),
            b_expr: Some(eid),
        });
        return Ok(());
    }
    match inputs.ast.expr(eid) {
        Some(Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        }) => {
            work.push(LinStep::Neg);
            work.push(LinStep::Visit(*operand));
            Ok(())
        }
        Some(Expr::Binary { op, lhs, rhs }) => {
            work.push(LinStep::Binary(*op));
            work.push(LinStep::Visit(*rhs));
            work.push(LinStep::Visit(*lhs));
            Ok(())
        }
        Some(Expr::If {
            cond,
            then_branch,
            else_branch: Some(else_br),
        }) if !expr_mentions_acc(inputs, *cond, acc, subst) => {
            work.push(LinStep::IfMerge);
            work.push(LinStep::Visit(*else_br));
            work.push(LinStep::Visit(*then_branch));
            Ok(())
        }
        _ => Err(ScanRefusalReason::OpaqueAccTransform),
    }
}

fn combine_linear_binary(op: BinOp, l: LinEval, r: LinEval) -> Result<LinEval, ScanRefusalReason> {
    match op {
        BinOp::Add => Ok(LinEval {
            has_acc: l.has_acc || r.has_acc,
            has_offset: l.has_offset || r.has_offset,
            const_coeff: l
                .const_coeff
                .as_ref()
                .zip(r.const_coeff.as_ref())
                .map(|(a, b)| a.add(b)),
            const_val: None,
            b_expr: if l.has_acc && !r.has_acc && !l.has_offset {
                r.b_expr
            } else if r.has_acc && !l.has_acc && !r.has_offset {
                l.b_expr
            } else {
                None
            },
        }),
        BinOp::Sub => Ok(LinEval {
            has_acc: l.has_acc || r.has_acc,
            has_offset: l.has_offset || r.has_offset,
            const_coeff: l
                .const_coeff
                .as_ref()
                .zip(r.const_coeff.as_ref())
                .map(|(a, b)| a.sub(b)),
            const_val: None,
            b_expr: if !l.has_acc && r.has_acc && !r.has_offset {
                l.b_expr
            } else {
                None
            },
        }),
        BinOp::Mul => {
            if l.has_acc && r.has_acc {
                return Err(ScanRefusalReason::NonLinearRecurrence);
            }
            let (acc_v, pure_v) = if l.has_acc { (l, r) } else { (r, l) };
            let coeff = acc_v
                .const_coeff
                .as_ref()
                .zip(pure_v.const_val.as_ref())
                .map(|(a, b)| a.mul(b));
            Ok(LinEval {
                has_acc: true,
                has_offset: acc_v.has_offset,
                const_coeff: coeff,
                const_val: None,
                b_expr: None,
            })
        }
        BinOp::Pow => {
            if r.has_acc || (l.has_acc && r.const_val != Some(Int::one())) {
                return Err(ScanRefusalReason::NonLinearRecurrence);
            }
            Ok(l)
        }
        BinOp::Div | BinOp::IntDiv | BinOp::Mod => Err(ScanRefusalReason::NonAssociativeOp),
        _ => Err(ScanRefusalReason::OpaqueAccTransform),
    }
}

fn recognize_tropical_or_bottleneck(
    inputs: &CheckInputs<'_>,
    eid: ExprId,
    acc: AccRef,
    subst: &LocalSubst,
) -> Option<AffineMatch> {
    let (outer_op, a0, a1) = extract_extremum_pair(inputs, eid, subst, true)?;
    let (acc_side, other_side) = split_acc_pure_pair(inputs, a0, a1, acc, subst, false)?;
    let acc_side = resolve_alias(inputs, acc_side, subst);
    if let Some(Expr::Binary {
        op: BinOp::Add | BinOp::Sub,
        lhs,
        rhs,
    }) = inputs.ast.expr(acc_side)
    {
        let (l, r) = (
            resolve_alias(inputs, *lhs, subst),
            resolve_alias(inputs, *rhs, subst),
        );
        let is_add = matches!(
            inputs.ast.expr(acc_side),
            Some(Expr::Binary { op: BinOp::Add, .. })
        );
        let shift_ok = if is_add {
            split_acc_pure_pair(inputs, l, r, acc, subst, true).is_some()
        } else {
            is_acc_ref(inputs, l, acc) && !expr_mentions_acc(inputs, r, acc, subst)
        };
        if shift_ok {
            let semiring = if outer_op == ScanMonoidOp::Max {
                ScanSemiring::MaxAdd
            } else {
                ScanSemiring::MinAdd
            };
            return Some(AffineMatch {
                semiring,
                const_a: None,
                b_expr: Some(other_side),
            });
        }
    }
    if let Some((inner_op, b0, b1)) = extract_extremum_pair(inputs, acc_side, subst, true)
        && outer_op != inner_op
        && split_acc_pure_pair(inputs, b0, b1, acc, subst, true).is_some()
    {
        return Some(AffineMatch {
            semiring: ScanSemiring::MaxMin,
            const_a: None,
            b_expr: Some(other_side),
        });
    }
    None
}

fn recognize_or_and_affine(
    inputs: &CheckInputs<'_>,
    eid: ExprId,
    acc: AccRef,
    subst: &LocalSubst,
) -> Option<AffineMatch> {
    match inputs.ast.expr(eid)? {
        Expr::Binary {
            op: BinOp::Or | BinOp::And,
            lhs,
            rhs,
        } => {
            let (l, r) = (
                resolve_alias(inputs, *lhs, subst),
                resolve_alias(inputs, *rhs, subst),
            );
            let (acc_arm, pure_arm) = split_acc_pure_pair(inputs, l, r, acc, subst, false)?;
            let Some(Expr::Binary {
                op: BinOp::And | BinOp::Or,
                lhs: il,
                rhs: ir,
            }) = inputs.ast.expr(acc_arm)
            else {
                return None;
            };
            let (il, ir) = (
                resolve_alias(inputs, *il, subst),
                resolve_alias(inputs, *ir, subst),
            );
            split_acc_pure_pair(inputs, il, ir, acc, subst, true).map(|_| AffineMatch {
                semiring: ScanSemiring::OrAnd,
                const_a: None,
                b_expr: Some(pure_arm),
            })
        }
        Expr::If {
            cond,
            then_branch,
            else_branch: Some(else_br),
        } if !expr_mentions_acc(inputs, *cond, acc, subst) => {
            let (t, e) = (
                resolve_alias(inputs, *then_branch, subst),
                resolve_alias(inputs, *else_br, subst),
            );
            split_acc_pure_pair(inputs, t, e, acc, subst, true).map(|_| AffineMatch {
                semiring: ScanSemiring::OrAnd,
                const_a: None,
                b_expr: None,
            })
        }
        _ => None,
    }
}
