//! Zero-allocation scalar (`tag::INT` and `tag::BOOL`) fast paths for
//! `zed_jit_prim_binary`, bypassing `Word::from_raw_parts`, `user_atom_id_of`,
//! `zed_num::Int`, and `BigInt` allocations on non-overflowing inline operands.

#![forbid(unsafe_code)]

use num_bigint::{BigInt, Sign};
use zed_num::{CanonF32, Int, Rat};
use zed_rt::{Word, tag};

use crate::abi_map::AtomTable;

const OP_ADD: u32 = 1;
const OP_SUB: u32 = 2;
const OP_MUL: u32 = 3;
const OP_DIV: u32 = 4;
const OP_MOD: u32 = 5;
const OP_EQ: u32 = 9;
const OP_NE: u32 = 10;
const OP_LT: u32 = 11;
const OP_LE: u32 = 12;
const OP_GT: u32 = 13;
const OP_GE: u32 = 14;
const OP_AND: u32 = 15;
const OP_OR: u32 = 16;
const OP_XOR: u32 = 18;
const OP_BIT_AND: u32 = 19;
const OP_BIT_OR: u32 = 20;
const OP_BIT_XOR: u32 = 21;
const OP_SHL: u32 = 23;
const OP_SHR: u32 = 24;
const SHIFT_BITS_LIMIT: i64 = 64;

/// Attempts to evaluate a binary primitive directly on raw `(tag, payload)`
/// scalar halves when both operands are inline `tag::INT` or `tag::BOOL`.
#[inline(always)]
pub(crate) fn try_fast_scalar_binary(
    op: u32,
    a_tag: u64,
    a_payload: u64,
    b_tag: u64,
    b_payload: u64,
) -> Option<Word> {
    if a_tag == tag::INT && b_tag == tag::INT {
        return try_fast_i64_binary(op, a_payload.cast_signed(), b_payload.cast_signed());
    }
    if a_tag == tag::BOOL && b_tag == tag::BOOL {
        return try_fast_bool_binary(op, a_payload != 0, b_payload != 0);
    }
    None
}

#[inline(always)]
fn try_fast_i64_binary(op: u32, x: i64, y: i64) -> Option<Word> {
    Some(match op {
        OP_ADD => Word::int(x.checked_add(y)?),
        OP_SUB => Word::int(x.checked_sub(y)?),
        OP_MUL => Word::int(x.checked_mul(y)?),
        OP_DIV if x >= 0 && y > 0 => Word::int(x / y),
        OP_MOD if x >= 0 && y > 0 => Word::int(x % y),
        OP_EQ => Word::bool(x == y),
        OP_NE => Word::bool(x != y),
        OP_LT => Word::bool(x < y),
        OP_LE => Word::bool(x <= y),
        OP_GT => Word::bool(x > y),
        OP_GE => Word::bool(x >= y),
        OP_BIT_AND => Word::int(x & y),
        OP_BIT_OR => Word::int(x | y),
        OP_BIT_XOR => Word::int(x ^ y),
        OP_SHL if (0..SHIFT_BITS_LIMIT).contains(&y) => {
            let s = y as u32;
            let r = x.wrapping_shl(s);
            if r >> s != x {
                return None;
            }
            Word::int(r)
        }
        OP_SHR if (0..SHIFT_BITS_LIMIT).contains(&y) => Word::int(x >> (y as u32)),
        _ => return None,
    })
}

#[inline(always)]
fn try_fast_bool_binary(op: u32, x: bool, y: bool) -> Option<Word> {
    Some(Word::bool(match op {
        OP_EQ => x == y,
        OP_NE | OP_XOR => x != y,
        OP_AND => x && y,
        OP_OR => x || y,
        _ => return None,
    }))
}

/// Result of zero-allocation `i128` binary primitive evaluation.
pub(crate) enum FastI128Res {
    Word(Word),
    Int(i128),
}

/// Decodes a signed `(sign, limbs)` pair into an exact `i128` when it fits (zero heap alloc).
#[inline]
pub(crate) fn bigint_parts_to_i128(sign: i8, limbs: &[u64]) -> Option<i128> {
    if sign == 0 || limbs.is_empty() {
        return Some(0);
    }
    if limbs.len() > 2 {
        return None;
    }
    let mag = u128::from(limbs[0]) | (u128::from(*limbs.get(1).unwrap_or(&0)) << 64);
    if sign < 0 {
        if mag == (1u128 << 127) {
            Some(i128::MIN)
        } else if mag < (1u128 << 127) {
            Some(-(mag as i128))
        } else {
            None
        }
    } else if mag < (1u128 << 127) {
        Some(mag as i128)
    } else {
        None
    }
}

/// Evaluates `op` on exact `i128` operands without heap allocation, returning `None`
/// when the result overflows `i128` or requires arbitrary-precision fallback.
#[inline]
pub(crate) fn try_eval_i128_binary(
    op: u32,
    at: &AtomTable,
    x: i128,
    y: i128,
) -> Option<FastI128Res> {
    use FastI128Res::{Int as I, Word as W};
    Some(match op {
        OP_ADD => I(x.checked_add(y)?),
        OP_SUB => I(x.checked_sub(y)?),
        OP_MUL => I(x.checked_mul(y)?),
        OP_DIV => {
            if y == 0 {
                W(Word::atom(at.div_by_zero))
            } else if x == i128::MIN && y == -1 {
                return None;
            } else {
                I(x.div_euclid(y))
            }
        }
        OP_MOD => {
            if y <= 0 {
                W(Word::atom(at.div_by_zero))
            } else {
                I(x.rem_euclid(y))
            }
        }
        OP_EQ => W(Word::bool(x == y)),
        OP_NE => W(Word::bool(x != y)),
        OP_LT => W(Word::bool(x < y)),
        OP_LE => W(Word::bool(x <= y)),
        OP_GT => W(Word::bool(x > y)),
        OP_GE => W(Word::bool(x >= y)),
        OP_BIT_AND => I(x & y),
        OP_BIT_OR => I(x | y),
        OP_BIT_XOR => I(x ^ y),
        OP_SHL => {
            if y < 0 {
                W(Word::atom(at.invalid))
            } else if x == 0 {
                W(Word::int(0))
            } else if y < 127 {
                let s = y as u32;
                let r = x.wrapping_shl(s);
                if (r >> s) != x {
                    return None;
                }
                I(r)
            } else {
                return None;
            }
        }
        OP_SHR => {
            if y < 0 {
                W(Word::atom(at.invalid))
            } else if y < 127 {
                I(x >> (y as u32))
            } else {
                W(Word::int(if x < 0 { -1 } else { 0 }))
            }
        }
        _ => return None,
    })
}

/// Evaluates unary `neg` (`6`), `abs` (`7`), or `bitNot` (`22`) on an exact `i128`.
#[inline]
pub(crate) fn try_eval_i128_unary(op: u32, x: i128) -> Option<i128> {
    match op {
        6 => x.checked_neg(),
        7 => x.checked_abs(),
        22 => Some(!x),
        _ => None,
    }
}

pub(crate) fn limbs_u64_to_u32(limbs: &[u64]) -> Vec<u32> {
    let mut out = Vec::with_capacity(limbs.len() * 2);
    for &limb in limbs {
        out.push(limb as u32);
        out.push((limb >> 32) as u32);
    }
    out
}

pub(crate) fn le_u64_limbs(raw: &[u8]) -> Vec<u64> {
    raw.as_chunks::<8>()
        .0
        .iter()
        .copied()
        .map(u64::from_le_bytes)
        .collect()
}

#[inline]
fn hash_pair_key(a: Word, b: Word, mode: u8) -> usize {
    let mut h = a.tag().wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ a.payload_bits();
    h = (h.rotate_left(17).wrapping_mul(0x517c_c1b7_2722_0a95) ^ b.tag())
        .rotate_left(13)
        .wrapping_mul(0xff51_afd7_ed55_8ccd)
        ^ b.payload_bits()
        ^ u64::from(mode).wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    (h ^ (h >> 33)).wrapping_mul(0xff51_afd7_ed55_8ccd) as usize
}

/// Open-addressed set for `O(1)` shared-DAG visited-pair memoization.
#[derive(Default)]
pub(crate) struct VisitedPairs {
    slots: Vec<Option<(Word, Word, u8)>>,
    len: usize,
}

impl VisitedPairs {
    pub(crate) fn insert(&mut self, a: Word, b: Word, mode: u8) -> bool {
        if self.len.saturating_mul(10) >= self.slots.len().saturating_mul(7) {
            let cap = (self.slots.len() * 2).max(16);
            let old = std::mem::replace(&mut self.slots, vec![None; cap]);
            let mask = cap - 1;
            for entry in old.into_iter().flatten() {
                let mut idx = hash_pair_key(entry.0, entry.1, entry.2) & mask;
                while self.slots[idx].is_some() {
                    idx = (idx + 1) & mask;
                }
                self.slots[idx] = Some(entry);
            }
        }
        let mask = self.slots.len() - 1;
        let mut idx = hash_pair_key(a, b, mode) & mask;
        while let Some(k) = self.slots[idx] {
            if k == (a, b, mode) {
                return false;
            }
            idx = (idx + 1) & mask;
        }
        self.slots[idx] = Some((a, b, mode));
        self.len += 1;
        true
    }
}

/// Encodes a [`Rat`] into a compact binary blob `[sign_n: u8, n_limbs: u32, d_limbs: u32, ...]`.
#[must_use]
pub fn encode_rat_blob(r: &Rat) -> Vec<u8> {
    let (sn, dn) = r.num().to_bigint().to_u64_digits();
    let (_, dd) = r.den().to_bigint().to_u64_digits();
    let sign_byte: u8 = match sn {
        Sign::Minus => 2,
        Sign::Plus => 1,
        Sign::NoSign => 0,
    };
    let mut out = Vec::with_capacity(9 + (dn.len() + dd.len()) * 8);
    out.push(sign_byte);
    out.extend_from_slice(&(dn.len() as u32).to_le_bytes());
    out.extend_from_slice(&(dd.len() as u32).to_le_bytes());
    for limb in dn.into_iter().chain(dd) {
        out.extend_from_slice(&limb.to_le_bytes());
    }
    out
}

pub(crate) fn decode_rat_blob(raw: &[u8]) -> Option<Rat> {
    if raw.len() < 9 {
        return None;
    }
    let sign = match raw[0] {
        1 => Sign::Plus,
        2 => Sign::Minus,
        _ => Sign::NoSign,
    };
    let n_len = u32::from_le_bytes([raw[1], raw[2], raw[3], raw[4]]) as usize;
    let d_len = u32::from_le_bytes([raw[5], raw[6], raw[7], raw[8]]) as usize;
    let body = &raw[9..];
    let expected = n_len.checked_add(d_len)?.checked_mul(8)?;
    if body.len() != expected {
        return None;
    }
    let limbs = le_u64_limbs(body);
    let num = Int::from_bigint(BigInt::from_slice(sign, &limbs_u64_to_u32(&limbs[..n_len])));
    let den = Int::from_bigint(BigInt::from_slice(
        Sign::Plus,
        &limbs_u64_to_u32(&limbs[n_len..]),
    ));
    Rat::new(num, den).ok()
}

/// Evaluates a binary `f32` primitive opcode `op` with canonical NaN preservation.
pub(crate) fn eval_f32_arith(op: u32, at: &AtomTable, x: f32, y: f32) -> Word {
    let raw = match op {
        OP_ADD => x + y,
        OP_SUB => x - y,
        OP_MUL => x * y,
        OP_DIV => x / y,
        OP_MOD => x % y,
        _ => return Word::atom(at.type_mismatch),
    };
    Word::f64(f64::from(CanonF32::new(raw).get()))
}

/// Evaluates a binary `f64` primitive opcode `op` with canonical NaN preservation.
pub(crate) fn eval_f64_arith(op: u32, at: &AtomTable, x: f64, y: f64) -> Word {
    let raw = match op {
        OP_ADD => x + y,
        OP_SUB => x - y,
        OP_MUL => x * y,
        OP_DIV => x / y,
        OP_MOD => x % y,
        _ => return Word::atom(at.type_mismatch),
    };
    Word::f64(raw)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fast_i64_and_bool_cover_all_opcodes_and_fallbacks() {
        let it = tag::INT;
        let bt = tag::BOOL;
        assert_eq!(
            try_fast_scalar_binary(OP_ADD, it, 10, it, 3),
            Some(Word::int(13))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_ADD, it, i64::MAX as u64, it, 1),
            None
        );
        assert_eq!(
            try_fast_scalar_binary(OP_SUB, it, 10, it, 3),
            Some(Word::int(7))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_SUB, it, i64::MIN as u64, it, 1),
            None
        );
        assert_eq!(
            try_fast_scalar_binary(OP_MUL, it, 6, it, 7),
            Some(Word::int(42))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_MUL, it, i64::MAX as u64, it, 2),
            None
        );
        assert_eq!(
            try_fast_scalar_binary(OP_DIV, it, 17, it, 5),
            Some(Word::int(3))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_DIV, it, (-1_i64) as u64, it, 5),
            None
        );
        assert_eq!(try_fast_scalar_binary(OP_DIV, it, 17, it, 0), None);
        assert_eq!(
            try_fast_scalar_binary(OP_MOD, it, 17, it, 5),
            Some(Word::int(2))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_MOD, it, (-1_i64) as u64, it, 5),
            None
        );
        assert_eq!(
            try_fast_scalar_binary(OP_EQ, it, 5, it, 5),
            Some(Word::bool(true))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_NE, it, 5, it, 6),
            Some(Word::bool(true))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_LT, it, 5, it, 6),
            Some(Word::bool(true))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_LE, it, 5, it, 5),
            Some(Word::bool(true))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_GT, it, 6, it, 5),
            Some(Word::bool(true))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_GE, it, 6, it, 6),
            Some(Word::bool(true))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_BIT_AND, it, 0xFF, it, 0x0F),
            Some(Word::int(0x0F))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_BIT_OR, it, 0xF0, it, 0x0F),
            Some(Word::int(0xFF))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_BIT_XOR, it, 0xFF, it, 0x0F),
            Some(Word::int(0xF0))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_SHL, it, 1, it, 8),
            Some(Word::int(256))
        );
        assert_eq!(try_fast_scalar_binary(OP_SHL, it, 1, it, 63), None);
        assert_eq!(try_fast_scalar_binary(OP_SHL, it, 1, it, 64), None);
        assert_eq!(
            try_fast_scalar_binary(OP_SHR, it, 256, it, 4),
            Some(Word::int(16))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_SHR, it, 256, it, (-1_i64) as u64),
            None
        );
        assert_eq!(try_fast_scalar_binary(99, it, 1, it, 1), None);

        assert_eq!(
            try_fast_scalar_binary(OP_EQ, bt, 1, bt, 1),
            Some(Word::bool(true))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_NE, bt, 1, bt, 0),
            Some(Word::bool(true))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_XOR, bt, 1, bt, 0),
            Some(Word::bool(true))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_AND, bt, 1, bt, 0),
            Some(Word::bool(false))
        );
        assert_eq!(
            try_fast_scalar_binary(OP_OR, bt, 1, bt, 0),
            Some(Word::bool(true))
        );
        assert_eq!(try_fast_scalar_binary(OP_ADD, bt, 1, bt, 0), None);
        assert_eq!(
            try_fast_scalar_binary(OP_ADD, tag::F64, 0, tag::F64, 0),
            None
        );

        let at = AtomTable::default();
        assert_eq!(eval_f32_arith(OP_ADD, &at, 1.5, 2.5), Word::f64(4.0));
        assert_eq!(eval_f32_arith(OP_SUB, &at, 5.0, 2.0), Word::f64(3.0));
        assert_eq!(eval_f32_arith(OP_MUL, &at, 3.0, 4.0), Word::f64(12.0));
        assert_eq!(eval_f32_arith(OP_DIV, &at, 8.0, 2.0), Word::f64(4.0));
        assert_eq!(eval_f32_arith(OP_MOD, &at, 7.0, 4.0), Word::f64(3.0));
        assert_eq!(
            eval_f32_arith(99, &at, 1.0, 1.0),
            Word::atom(at.type_mismatch)
        );

        assert_eq!(eval_f64_arith(OP_ADD, &at, 1.5, 2.5), Word::f64(4.0));
        assert_eq!(eval_f64_arith(OP_SUB, &at, 5.0, 2.0), Word::f64(3.0));
        assert_eq!(eval_f64_arith(OP_MUL, &at, 3.0, 4.0), Word::f64(12.0));
        assert_eq!(eval_f64_arith(OP_DIV, &at, 8.0, 2.0), Word::f64(4.0));
        assert_eq!(eval_f64_arith(OP_MOD, &at, 7.0, 4.0), Word::f64(3.0));
        assert_eq!(
            eval_f64_arith(99, &at, 1.0, 1.0),
            Word::atom(at.type_mismatch)
        );
    }
}
