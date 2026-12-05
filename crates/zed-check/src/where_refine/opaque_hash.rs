//! Iterative alpha-normalized BLAKE3 content addressing and conservative HC4
//! outer domain bound derivation for opaque `where` predicates
//! (`design/04-02 §1.2.2, §3.4`).

#![forbid(unsafe_code)]

use zed_domains::{Bound, FiniteSet, Interval};
use zed_hash::Hasher;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_types::{TypeArena, TypeId, format_type};

use super::opaque::OpaqueAtomId;
use super::predicate::{WhereBinOp, WhereExpr, WhereUnaryOp};

const DOMAIN_OPAQUE_ATOM: &str = "zed.where.opaque.v1";
const MAX_OUTER_BITS: u64 = 4096;

/// Computes the alpha-normalized BLAKE3 [`OpaqueAtomId`] of `expr` in one
/// iterative pass (strictly invariant to renaming `binder`, `SymId` numbering,
/// and `TypeArena` allocation order).
#[must_use]
pub fn compute_opaque_atom_id(
    expr: &WhereExpr,
    binder: SymId,
    arena: &TypeArena,
    interner: &Interner,
) -> OpaqueAtomId {
    let mut h = Hasher::with_domain(DOMAIN_OPAQUE_ATOM);
    let mut stack: Vec<&WhereExpr> = vec![expr];
    while let Some(cur) = stack.pop() {
        hash_where_step(&mut h, cur, binder, arena, interner, &mut stack);
    }
    OpaqueAtomId(h.finish())
}

fn hash_where_step<'a>(
    h: &mut Hasher,
    cur: &'a WhereExpr,
    binder: SymId,
    arena: &TypeArena,
    interner: &Interner,
    stack: &mut Vec<&'a WhereExpr>,
) {
    if hash_where_leaf(h, cur, binder, interner) {
        return;
    }
    hash_where_compound(h, cur, arena, interner, stack);
}

fn hash_where_leaf(h: &mut Hasher, cur: &WhereExpr, binder: SymId, interner: &Interner) -> bool {
    match cur {
        WhereExpr::Var(sym) => {
            if *sym == binder {
                h.write_tag(0x01);
            } else {
                h.write_tag(0x02);
                h.write_str(interner.resolve(*sym).unwrap_or(""));
            }
        }
        WhereExpr::IntLit(n) => {
            h.write_tag(0x03);
            h.write_str(&n.to_string());
        }
        WhereExpr::FloatLit(f) => {
            h.write_tag(0x04);
            h.write_u64(f.to_bits());
        }
        WhereExpr::BoolLit(b) => {
            h.write_tag(0x05);
            h.write_bool(*b);
        }
        WhereExpr::StrLit(s) => {
            h.write_tag(0x06);
            h.write_str(s);
        }
        WhereExpr::AtomLit(sym) => {
            h.write_tag(0x07);
            h.write_str(interner.resolve(*sym).unwrap_or(""));
        }
        _ => return false,
    }
    true
}

fn hash_where_compound<'a>(
    h: &mut Hasher,
    cur: &'a WhereExpr,
    arena: &TypeArena,
    interner: &Interner,
    stack: &mut Vec<&'a WhereExpr>,
) {
    match cur {
        WhereExpr::Len(inner) => {
            h.write_tag(0x08);
            stack.push(inner);
        }
        WhereExpr::Field(inner, field) => {
            h.write_tag(0x09);
            h.write_str(interner.resolve(*field).unwrap_or(""));
            stack.push(inner);
        }
        WhereExpr::Unary(op, inner) => {
            h.write_tag(0x0A);
            h.write_u8(match op {
                WhereUnaryOp::Neg => 0,
                WhereUnaryOp::Not => 1,
            });
            stack.push(inner);
        }
        WhereExpr::Binary(op, lhs, rhs) => {
            h.write_tag(0x0B);
            h.write_u8(*op as u8);
            stack.push(rhs);
            stack.push(lhs);
        }
        WhereExpr::InRange {
            target,
            lo,
            hi,
            inclusive,
        } => {
            h.write_tag(0x0C);
            h.write_str(&lo.to_string());
            h.write_str(&hi.to_string());
            h.write_bool(*inclusive);
            stack.push(target);
        }
        WhereExpr::InSet { target, elems } => {
            h.write_tag(0x0D);
            h.write_u32(elems.len() as u32);
            for e in elems {
                h.write_str(&e.to_string());
            }
            stack.push(target);
        }
        WhereExpr::IsType { target, ty } => {
            h.write_tag(0x0E);
            h.write_str(&format_type(arena, interner, *ty));
            stack.push(target);
        }
        WhereExpr::Call {
            callee_digest,
            args,
            ..
        } => {
            h.write_tag(0x0F);
            h.write_digest(*callee_digest);
            h.write_u32(args.len() as u32);
            for arg in args.iter().rev() {
                stack.push(arg);
            }
        }
        _ => {}
    }
}

/// Derives conservative outer integer domain bounds for nonlinear predicates
/// via exact HC4 hull consistency (`design/04-02 §1.2.2, §3.4`), e.g.
/// `x * x < 100` -> `int[-9..=9]`, `x * x <= 100` -> `int[-10..=10]`.
#[must_use]
pub fn derive_outer_bound(
    arena: &mut TypeArena,
    binder: SymId,
    expr: &WhereExpr,
) -> Option<TypeId> {
    let WhereExpr::Binary(op, lhs, rhs) = expr else {
        return None;
    };
    let (eff_op, rhs_const) = if is_binder_square(lhs, binder)
        && let WhereExpr::IntLit(c) = rhs.as_ref()
    {
        (*op, c)
    } else if is_binder_square(rhs, binder)
        && let WhereExpr::IntLit(c) = lhs.as_ref()
        && let Some(flipped) = op.flip_cmp()
    {
        (flipped, c)
    } else {
        return None;
    };
    if rhs_const.bit_len() > MAX_OUTER_BITS {
        return None;
    }
    match eff_op {
        WhereBinOp::Lt => {
            if *rhs_const <= Int::zero() {
                Some(arena.never)
            } else {
                let k = int_isqrt_floor(&rhs_const.sub(&Int::one()));
                Some(arena.int_interval(Interval::closed(Bound::Finite(k.neg()), Bound::Finite(k))))
            }
        }
        WhereBinOp::Le => {
            if *rhs_const < Int::zero() {
                Some(arena.never)
            } else {
                let k = int_isqrt_floor(rhs_const);
                Some(arena.int_interval(Interval::closed(Bound::Finite(k.neg()), Bound::Finite(k))))
            }
        }
        WhereBinOp::Eq => {
            if *rhs_const < Int::zero() {
                Some(arena.never)
            } else if rhs_const.is_zero() {
                Some(arena.int_singleton(Int::zero()))
            } else {
                let k = int_isqrt_floor(rhs_const);
                if &k.mul(&k) == rhs_const {
                    Some(arena.int_set(FiniteSet::from_elements([k.neg(), k])))
                } else {
                    Some(arena.never)
                }
            }
        }
        _ => None,
    }
}

fn is_binder_square(expr: &WhereExpr, binder: SymId) -> bool {
    matches!(
        expr,
        WhereExpr::Binary(WhereBinOp::Mul, a, b)
            if matches!(a.as_ref(), WhereExpr::Var(s) if *s == binder)
                && matches!(b.as_ref(), WhereExpr::Var(s) if *s == binder)
    )
}

/// Exact integer floor square root `floor(sqrt(n))` for `0 <= n` with `n.bit_len() <= 4096`.
fn int_isqrt_floor(n: &Int) -> Int {
    if *n <= Int::zero() {
        return Int::zero();
    }
    if *n == Int::one() {
        return Int::one();
    }
    let mut lo = Int::one();
    let half_bits = ((n.bit_len() / 2) + 1) as u16;
    let mut hi = Int::pow2(half_bits);
    let two = Int::from(2i64);
    while lo < hi {
        let Ok(mid) = lo.add(&hi).add(&Int::one()).div_floor(&two) else {
            break;
        };
        if mid.mul(&mid) <= *n {
            lo = mid;
        } else {
            hi = mid.sub(&Int::one());
        }
    }
    lo
}
