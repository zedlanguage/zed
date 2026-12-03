//! Symbolic GF(2) bit-vector algebra for [`super::swizzle`] (`BitVal`,
//! `SymBitVec`, bitwise operators, two-level affine combination, and finalization).

use zed_domains::{Bound, KeyDomain, KeyExpr, width_mask};
use zed_num::Int;
use zed_syntax::ast::BinOp;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum BitOp {
    Xor,
    And,
    Or,
    Shl,
    Shr,
}

#[derive(Clone)]
pub(crate) struct SymBitVec {
    pub(crate) coord: u32,
    pub(crate) cols: [u64; 64],
    pub(crate) high_pass: bool,
    pub(crate) shifted_from_high: Option<u8>,
    pub(crate) overflowed_u64: bool,
    pub(crate) pure_shr: Option<u8>,
}

#[derive(Clone)]
pub(crate) enum BitVal {
    Const(Int),
    Lin(Box<SymBitVec>),
    Outer {
        coord: u32,
        shift: u8,
        stride: Int,
        offset: Int,
    },
    Combined {
        coord: u32,
        width_bits: u8,
        basis: Vec<u64>,
        stride: Int,
        offset: Int,
    },
}

pub(crate) fn identity_sym_vec(coord: u32) -> BitVal {
    let mut cols = [0u64; 64];
    for (j, slot) in cols.iter_mut().enumerate() {
        *slot = 1u64 << j;
    }
    BitVal::Lin(Box::new(SymBitVec {
        coord,
        cols,
        high_pass: true,
        shifted_from_high: None,
        overflowed_u64: false,
        pure_shr: Some(0),
    }))
}

pub(crate) fn apply_bit_op(op: BitOp, lhs: BitVal, rhs: BitVal) -> Option<BitVal> {
    match (op, lhs, rhs) {
        (BitOp::Xor, BitVal::Lin(a), BitVal::Lin(b)) if a.coord == b.coord => {
            let mut cols = [0u64; 64];
            for j in 0..64 {
                cols[j] = a.cols[j] ^ b.cols[j];
            }
            Some(BitVal::Lin(Box::new(SymBitVec {
                coord: a.coord,
                cols,
                high_pass: a.high_pass ^ b.high_pass,
                shifted_from_high: a.shifted_from_high.max(b.shifted_from_high),
                overflowed_u64: a.overflowed_u64 || b.overflowed_u64,
                pure_shr: None,
            })))
        }
        (BitOp::And, BitVal::Lin(a), BitVal::Const(m))
        | (BitOp::And, BitVal::Const(m), BitVal::Lin(a)) => apply_and_mask(*a, &m),
        (BitOp::Or, BitVal::Lin(a), BitVal::Lin(b)) if a.coord == b.coord => {
            apply_disjoint_or(*a, *b)
        }
        (BitOp::Shr, BitVal::Lin(a), BitVal::Const(s)) => apply_shr(*a, &s),
        (BitOp::Shl, BitVal::Lin(a), BitVal::Const(s)) => apply_shl(*a, &s),
        _ => None,
    }
}

fn apply_and_mask(mut a: SymBitVec, mask_int: &Int) -> Option<BitVal> {
    let mask = int_to_u64_exact(mask_int)?;
    for c in &mut a.cols {
        *c &= mask;
    }
    a.high_pass = false;
    a.overflowed_u64 = false;
    a.pure_shr = None;
    if let Some(s) = a.shifted_from_high {
        let max_bit = if mask == 0 {
            0
        } else {
            63 - mask.leading_zeros() as u8
        };
        if mask == 0 || u16::from(max_bit) + u16::from(s) < 64 {
            a.shifted_from_high = None;
        }
    }
    Some(BitVal::Lin(Box::new(a)))
}

fn apply_disjoint_or(a: SymBitVec, b: SymBitVec) -> Option<BitVal> {
    if (a.high_pass && b.high_pass)
        || a.shifted_from_high.is_some()
        || b.shifted_from_high.is_some()
        || a.overflowed_u64
        || b.overflowed_u64
    {
        return None;
    }
    let supp_a = a.cols.iter().fold(0u64, |acc, &c| acc | c);
    let supp_b = b.cols.iter().fold(0u64, |acc, &c| acc | c);
    if (supp_a & supp_b) != 0 {
        return None;
    }
    let mut cols = [0u64; 64];
    for j in 0..64 {
        cols[j] = a.cols[j] | b.cols[j];
    }
    Some(BitVal::Lin(Box::new(SymBitVec {
        coord: a.coord,
        cols,
        high_pass: a.high_pass || b.high_pass,
        shifted_from_high: None,
        overflowed_u64: false,
        pure_shr: None,
    })))
}

fn apply_shr(mut a: SymBitVec, shift_int: &Int) -> Option<BitVal> {
    let s = u8::try_from(shift_int.as_small()?).ok()?;
    if s >= 64 || (s > 0 && a.overflowed_u64) {
        return None;
    }
    for c in &mut a.cols {
        *c >>= s;
    }
    let next_pure = a
        .pure_shr
        .and_then(|p| p.checked_add(s))
        .filter(|&t| t <= 64);
    let shifted_from_high = if let Some(p) = a.shifted_from_high {
        Some(p.saturating_add(s))
    } else if a.high_pass && s > 0 {
        Some(s)
    } else {
        None
    };
    a.high_pass = a.high_pass && s == 0;
    a.shifted_from_high = shifted_from_high;
    a.pure_shr = next_pure;
    Some(BitVal::Lin(Box::new(a)))
}

fn apply_shl(mut a: SymBitVec, shift_int: &Int) -> Option<BitVal> {
    let s = u8::try_from(shift_int.as_small()?).ok()?;
    if s >= 64 {
        return None;
    }
    if (a.high_pass || a.shifted_from_high.is_some()) && s > 0 {
        a.overflowed_u64 = true;
    }
    let top_mask = if s == 0 { 0 } else { !width_mask(64 - s) };
    for c in &mut a.cols {
        if (*c & top_mask) != 0 {
            a.overflowed_u64 = true;
        }
        *c <<= s;
    }
    a.high_pass = a.high_pass && s == 0;
    a.pure_shr = None;
    Some(BitVal::Lin(Box::new(a)))
}

impl BitVal {
    fn shift_offset(self, delta: &Int) -> Option<Self> {
        match self {
            Self::Outer {
                coord,
                shift,
                stride,
                offset,
            } => Some(Self::Outer {
                coord,
                shift,
                stride,
                offset: offset.add(delta),
            }),
            Self::Combined {
                coord,
                width_bits,
                basis,
                stride,
                offset,
            } => Some(Self::Combined {
                coord,
                width_bits,
                basis,
                stride,
                offset: offset.add(delta),
            }),
            _ => None,
        }
    }
}

pub(crate) fn apply_bin_op(op: BinOp, lhs: BitVal, rhs: BitVal) -> Option<BitVal> {
    match (op, lhs, rhs) {
        (BinOp::IntDiv, BitVal::Lin(a), BitVal::Const(d)) => {
            let s = exact_pow2_shift(&d)?;
            apply_shr(*a, &Int::from(u64::from(s)))
        }
        (BinOp::Mod, BitVal::Lin(a), BitVal::Const(m)) => {
            let bits = exact_pow2_shift(&m)?;
            let mask = Int::from(width_mask(bits));
            apply_and_mask(*a, &mask)
        }
        (BinOp::Mul, BitVal::Const(s), BitVal::Lin(a))
        | (BinOp::Mul, BitVal::Lin(a), BitVal::Const(s)) => {
            let shift = a.pure_shr.filter(|&sh| (1..=64).contains(&sh))?;
            Some(BitVal::Outer {
                coord: a.coord,
                shift,
                stride: s,
                offset: Int::zero(),
            })
        }
        (BinOp::Add, a, b) => combine_add(a, b),
        (BinOp::Sub, val, BitVal::Const(c)) => val.shift_offset(&c.neg()),
        _ => None,
    }
}

fn combine_add(lhs: BitVal, rhs: BitVal) -> Option<BitVal> {
    match (lhs, rhs) {
        (val, BitVal::Const(c)) | (BitVal::Const(c), val) => val.shift_offset(&c),
        (
            BitVal::Outer {
                coord,
                shift,
                stride,
                offset,
            },
            BitVal::Lin(inner),
        )
        | (
            BitVal::Lin(inner),
            BitVal::Outer {
                coord,
                shift,
                stride,
                offset,
            },
        ) if coord == inner.coord => combine_outer_inner(coord, shift, stride, offset, &inner),
        (BitVal::Lin(a), BitVal::Lin(b)) if a.coord == b.coord => apply_disjoint_or(*a, *b),
        _ => None,
    }
}

fn combine_outer_inner(
    coord: u32,
    shift: u8,
    stride: Int,
    offset: Int,
    inner: &SymBitVec,
) -> Option<BitVal> {
    if inner.high_pass || inner.shifted_from_high.is_some() || inner.overflowed_u64 {
        return None;
    }
    let w = usize::from(shift);
    let excess = !width_mask(shift);
    if inner.cols[..w].iter().any(|&m| (m & excess) != 0) || inner.cols[w..].iter().any(|&m| m != 0)
    {
        return None;
    }
    Some(BitVal::Combined {
        coord,
        width_bits: shift,
        basis: inner.cols[..w].to_vec(),
        stride,
        offset,
    })
}

pub(crate) fn finalize_bit_val(val: BitVal, domains: &[KeyDomain]) -> Option<KeyExpr> {
    match val {
        BitVal::Combined {
            coord,
            width_bits,
            basis,
            stride,
            offset,
        } => Some(KeyExpr::BitSwizzle {
            coord,
            width_bits,
            basis_masks: basis,
            outer_affine: Some((stride, offset)),
        }),
        BitVal::Lin(v) => finalize_linear(*v, domains),
        BitVal::Const(_) | BitVal::Outer { .. } => None,
    }
}

fn finalize_linear(v: SymBitVec, domains: &[KeyDomain]) -> Option<KeyExpr> {
    if v.overflowed_u64 {
        return None;
    }
    if let Some(dom_w) = bounded_u64_domain_width(domains.get(v.coord as usize)) {
        let w = usize::from(dom_w);
        let excess = !width_mask(dom_w);
        if v.cols[..w].iter().all(|&m| (m & excess) == 0) {
            return Some(KeyExpr::BitSwizzle {
                coord: v.coord,
                width_bits: dom_w,
                basis_masks: v.cols[..w].to_vec(),
                outer_affine: None,
            });
        }
    }
    if v.shifted_from_high.is_some() || !v.high_pass {
        return None;
    }
    let w = minimal_modified_width(&v.cols)?;
    let stride = Int::from(2u64).pow(u32::from(w));
    Some(KeyExpr::BitSwizzle {
        coord: v.coord,
        width_bits: w,
        basis_masks: v.cols[..usize::from(w)].to_vec(),
        outer_affine: Some((stride, Int::zero())),
    })
}

fn bounded_u64_domain_width(dom: Option<&KeyDomain>) -> Option<u8> {
    let KeyDomain::Int(id) = dom? else {
        return None;
    };
    let (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) =
        (id.interval().lo(), id.interval().hi())
    else {
        return None;
    };
    if lo.is_negative() {
        return None;
    }
    let hi_u64 = int_to_u64_exact(hi)?;
    Some(if hi_u64 == 0 {
        1
    } else {
        (64 - hi_u64.leading_zeros()) as u8
    })
}

fn minimal_modified_width(cols: &[u64; 64]) -> Option<u8> {
    let mut w = 1usize;
    for (j, &m) in cols.iter().enumerate() {
        if m != (1u64 << j) {
            w = w.max(j + 1);
            if m != 0 {
                w = w.max((64 - m.leading_zeros()) as usize);
            }
        }
    }
    let w_u8 = w as u8;
    let excess = !width_mask(w_u8);
    cols[..w].iter().all(|&m| (m & excess) == 0).then_some(w_u8)
}

fn exact_pow2_shift(n: &Int) -> Option<u8> {
    let v = int_to_u64_exact(n)?;
    if v.is_power_of_two() {
        let s = v.trailing_zeros() as u8;
        (s > 0 && s < 64).then_some(s)
    } else {
        None
    }
}

fn int_to_u64_exact(n: &Int) -> Option<u64> {
    if n.is_negative() {
        return None;
    }
    if let Some(s) = n.as_small() {
        return u64::try_from(s).ok();
    }
    let (_, bytes) = n.to_bigint().to_bytes_le();
    if bytes.len() > 8 {
        return None;
    }
    let mut buf = [0u8; 8];
    buf[..bytes.len()].copy_from_slice(&bytes);
    Some(u64::from_le_bytes(buf))
}
