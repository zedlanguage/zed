//! Signed 64-bit inline integer interval bound lattice and bitwise/arithmetic
//! transfer functions backing `effects::cryptosafe_width` (`design/04-04 §7.3`).

#![forbid(unsafe_code)]

use zed_domains::{Bound, Interval};
use zed_ds::DenseMap;
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_syntax::ast::{AstArena, BinOp, CallArg, Expr, ExprId};
use zed_types::{TypeId, TypeNode};

use crate::env::TypeEnv;
use crate::lit::eval_const_int;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum IntBound {
    /// Proved `lo <= v <= hi` within inline signed 64-bit `i64` (`[i64::MIN, i64::MAX]`).
    Fin(i64, i64),
    /// Range not statically proved to fit within inline signed 64-bit `i64`.
    Top,
}

impl IntBound {
    pub(super) fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Fin(a0, a1), Self::Fin(b0, b1)) => Self::Fin(a0.min(b0), a1.max(b1)),
            _ => Self::Top,
        }
    }

    pub(super) fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Fin(a0, a1), Self::Fin(b0, b1)) => {
                let lo = a0.max(b0);
                let hi = a1.min(b1);
                if lo <= hi {
                    Self::Fin(lo, hi)
                } else {
                    Self::Fin(0, 0)
                }
            }
            (Self::Fin(lo, hi), Self::Top) | (Self::Top, Self::Fin(lo, hi)) => Self::Fin(lo, hi),
            (Self::Top, Self::Top) => Self::Top,
        }
    }
}

pub(super) fn eval_bin_bound(op: BinOp, lhs: IntBound, rhs: IntBound) -> IntBound {
    let (IntBound::Fin(a0, a1), IntBound::Fin(b0, b1)) = (lhs, rhs) else {
        return IntBound::Top;
    };
    match op {
        BinOp::Add => a0
            .checked_add(b0)
            .zip(a1.checked_add(b1))
            .map_or(IntBound::Top, |(lo, hi)| IntBound::Fin(lo, hi)),
        BinOp::Sub => a0
            .checked_sub(b1)
            .zip(a1.checked_sub(b0))
            .map_or(IntBound::Top, |(lo, hi)| IntBound::Fin(lo, hi)),
        BinOp::Mul => {
            let (x0, x1, y0, y1) = (
                i128::from(a0),
                i128::from(a1),
                i128::from(b0),
                i128::from(b1),
            );
            let prods = [x0 * y0, x0 * y1, x1 * y0, x1 * y1];
            let lo = prods.into_iter().min().unwrap_or(0);
            let hi = prods.into_iter().max().unwrap_or(0);
            match (i64::try_from(lo), i64::try_from(hi)) {
                (Ok(l), Ok(h)) => IntBound::Fin(l, h),
                _ => IntBound::Top,
            }
        }
        _ => IntBound::Top,
    }
}

pub(super) fn eval_call_bound(
    ast: &AstArena,
    interner: &Interner,
    memo: &DenseMap<u32, IntBound>,
    callee: ExprId,
    args: &[CallArg],
) -> IntBound {
    let Some(Expr::Name(sym)) = ast.expr(callee) else {
        return IntBound::Top;
    };
    let Some(name) = interner.resolve(*sym) else {
        return IntBound::Top;
    };
    let (Some(a0), Some(a1)) = (
        args.first().and_then(|a| a.value),
        args.get(1).and_then(|a| a.value),
    ) else {
        return IntBound::Top;
    };
    let b0 = memo.get(a0.0).copied().unwrap_or(IntBound::Top);
    let b1 = memo.get(a1.0).copied().unwrap_or(IntBound::Top);
    match name {
        "bitAnd" => match (b0, b1) {
            (IntBound::Fin(a0, a1), IntBound::Fin(b0, b1)) if a0 >= 0 && b0 >= 0 => {
                IntBound::Fin(0, a1.min(b1))
            }
            (IntBound::Fin(a0, a1), _) if a0 >= 0 => IntBound::Fin(0, a1),
            (_, IntBound::Fin(b0, b1)) if b0 >= 0 => IntBound::Fin(0, b1),
            (IntBound::Fin(a0, a1), IntBound::Fin(b0, b1)) => signed_bit_cover(a0, a1, b0, b1),
            _ => IntBound::Top,
        },
        "bitOr" | "bitXor" => match (b0, b1) {
            (IntBound::Fin(a0, a1), IntBound::Fin(b0, b1)) if a0 >= 0 && b0 >= 0 => {
                IntBound::Fin(0, bit_mask_cover(a1.max(b1)))
            }
            (IntBound::Fin(a0, a1), IntBound::Fin(b0, b1)) => signed_bit_cover(a0, a1, b0, b1),
            _ => IntBound::Top,
        },
        "shr" => match b0 {
            IntBound::Fin(lo, hi) => {
                if let Some(k) = eval_const_int(ast, interner, a1).and_then(|v| v.to_u32()) {
                    let sh = |v: i64| {
                        if k >= 63 {
                            if v < 0 { -1 } else { 0 }
                        } else {
                            v >> k
                        }
                    };
                    IntBound::Fin(sh(lo), sh(hi))
                } else if matches!(b1, IntBound::Fin(klo, _) if klo >= 0) {
                    IntBound::Fin(if lo >= 0 { 0 } else { lo }, if hi < 0 { -1 } else { hi })
                } else {
                    IntBound::Top
                }
            }
            IntBound::Top => IntBound::Top,
        },
        "shl" => eval_shl_bound(ast, interner, b0, b1, a1),
        _ => IntBound::Top,
    }
}

fn eval_shl_bound(
    ast: &AstArena,
    interner: &Interner,
    b0: IntBound,
    b1: IntBound,
    shift_expr: ExprId,
) -> IntBound {
    let IntBound::Fin(lo, hi) = b0 else {
        return IntBound::Top;
    };
    let shift_range = eval_const_int(ast, interner, shift_expr)
        .and_then(|v| v.to_u32())
        .map(|k| (k, k))
        .or_else(|| match b1 {
            IntBound::Fin(k0, k1) if k0 >= 0 => u32::try_from(k0).ok().zip(u32::try_from(k1).ok()),
            _ => None,
        });
    let Some((klo, khi)) = shift_range else {
        return IntBound::Top;
    };
    if lo == 0 && hi == 0 {
        return IntBound::Fin(0, 0);
    }
    if khi >= 64 {
        return IntBound::Top;
    }
    let s_lo = (i128::from(lo) << klo).min(i128::from(lo) << khi);
    let s_hi = (i128::from(hi) << klo).max(i128::from(hi) << khi);
    match (i64::try_from(s_lo), i64::try_from(s_hi)) {
        (Ok(l), Ok(h)) => IntBound::Fin(l, h),
        _ => IntBound::Top,
    }
}

const fn bit_mask_cover(m: i64) -> i64 {
    if m <= 0 {
        0
    } else {
        (u64::MAX >> (m as u64).leading_zeros()) as i64
    }
}

const fn signed_bit_cover(a0: i64, a1: i64, b0: i64, b1: i64) -> IntBound {
    let m0 = a0.unsigned_abs();
    let m1 = a1.unsigned_abs();
    let m2 = b0.unsigned_abs();
    let m3 = b1.unsigned_abs();
    let ma = if m0 >= m1 { m0 } else { m1 };
    let mb = if m2 >= m3 { m2 } else { m3 };
    let m = if ma >= mb { ma } else { mb };
    if m == 0 {
        IntBound::Fin(0, 0)
    } else if m > (i64::MAX as u64) >> 1 {
        IntBound::Fin(i64::MIN, i64::MAX)
    } else {
        let c = (u64::MAX >> m.leading_zeros()) as i64;
        IntBound::Fin(-c - 1, c)
    }
}

pub(super) fn def_type_bound(env: &TypeEnv, def_id: DefId) -> IntBound {
    env.def_types
        .get(def_id)
        .copied()
        .map_or(IntBound::Top, |t| type_bound(env, t))
}

pub(super) fn type_bound(env: &TypeEnv, root: TypeId) -> IntBound {
    let mut stack = vec![root];
    let mut acc: Option<IntBound> = None;
    while let Some(tid) = stack.pop() {
        let b = match env.arena.get(tid) {
            Some(TypeNode::Int(dom)) => match dom.interval() {
                Interval::Empty => IntBound::Fin(0, 0),
                Interval::Range {
                    lo: Bound::Finite(lo),
                    hi: Bound::Finite(hi),
                } => match (lo.to_i64(), hi.to_i64()) {
                    (Some(a), Some(b)) if a <= b => IntBound::Fin(a, b),
                    _ => IntBound::Top,
                },
                Interval::Range { .. } => IntBound::Top,
            },
            Some(TypeNode::Union(parts)) => {
                for &p in parts {
                    if !matches!(
                        env.arena.get(p),
                        Some(TypeNode::Atom(_) | TypeNode::AtomPayload { .. })
                    ) {
                        stack.push(p);
                    }
                }
                continue;
            }
            _ => IntBound::Top,
        };
        acc = Some(acc.map_or(b, |cur| cur.join(b)));
    }
    acc.unwrap_or(IntBound::Top)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bound_lattice_and_bit_covers_cover_zero_and_disjoint_edges() {
        assert_eq!(
            IntBound::Fin(0, 1).meet(IntBound::Fin(5, 6)),
            IntBound::Fin(0, 0)
        );
        assert_eq!(bit_mask_cover(0), 0);
        assert_eq!(signed_bit_cover(0, 0, 0, 0), IntBound::Fin(0, 0));
        assert_eq!(
            signed_bit_cover(i64::MIN, i64::MAX, -1, 1),
            IntBound::Fin(i64::MIN, i64::MAX)
        );
    }
}
