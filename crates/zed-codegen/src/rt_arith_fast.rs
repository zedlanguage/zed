//! Zero-allocation scalar (`tag::INT` and `tag::BOOL`) fast paths for
//! `zed_jit_prim_binary`, bypassing `Word::from_raw_parts`, `user_atom_id_of`,
//! `zed_num::Int`, and `BigInt` allocations on non-overflowing inline operands.

#![forbid(unsafe_code)]

use zed_num::CanonF32;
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
