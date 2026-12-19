//! Exact arithmetic and constant-materialization C-ABI runtime helpers for
//! Cranelift JIT (`R1-08a`), preserving bit-for-bit parity with `zed-kernel`.

use num_bigint::{BigInt, Sign};
use zed_num::{CanonF32, CanonF64, DEFAULT_POW_MAX_BITS, Int, NumError, Rat, float_pow_int};
use zed_rt::{RtContext, Word, builtin_atom};

use crate::abi_map::{AtomTable, F32_OP_FLAG, INTERNAL_RAT_TAG};
pub use crate::rt_arith_fast::encode_rat_blob;
use crate::rt_arith_fast::{
    FastI128Res, bigint_parts_to_i128, decode_rat_blob, le_u64_limbs, limbs_u64_to_u32,
    try_eval_i128_binary, try_eval_i128_unary,
};
use crate::rt_cmp::{eval_order_binary, is_rope, word_surface_eq};
use crate::rt_shims::{atoms_ref, ctx_mut, or_atom, slice_from_raw, user_atom_id_of};

/// Converts a [`zed_num::Int`] into a runtime [`Word`] (inline `i64` or RC `BigInt`).
pub fn int_to_word(ctx: &mut RtContext, value: &Int) -> Word {
    int_to_word_with_atom(ctx, value, builtin_atom::ALLOC_FAILED)
}

pub(crate) fn int_to_word_with_atom(ctx: &mut RtContext, value: &Int, alloc_failed: u32) -> Word {
    if let Some(small) = value.as_small() {
        return Word::int(small);
    }
    let big = value.to_bigint();
    let (sign, digits) = big.to_u64_digits();
    let sign_i8 = if sign == Sign::Minus { -1 } else { 1 };
    or_atom(ctx.heap.alloc_bigint(sign_i8, &digits), alloc_failed)
}

/// Decodes an inline `Int` or heap `ObjTag::BigInt` [`Word`] into a [`zed_num::Int`].
///
/// # Safety
/// If `word.is_heap_ptr()`, `word` must point to a live object owned by `ctx.heap`.
#[expect(unsafe_code, reason = "unsafe-contract raw Word BigInt decoding")]
#[must_use]
pub unsafe fn word_to_int(ctx: &RtContext, word: Word) -> Option<Int> {
    if let Some(n) = word.as_int() {
        return Some(Int::from(n));
    }
    // SAFETY: Caller guarantees `word` is a live heap word in `ctx.heap`.
    let (sign, limbs) = unsafe { ctx.heap.bigint_parts(word) }.ok()?;
    let s = match sign {
        -1 => Sign::Minus,
        1 => Sign::Plus,
        _ => Sign::NoSign,
    };
    Some(Int::from_bigint(BigInt::from_slice(
        s,
        &limbs_u64_to_u32(limbs),
    )))
}

/// Decodes an inline `Int` or 1–2-limb `ObjTag::BigInt` [`Word`] into an exact `i128`
/// without heap allocation.
///
/// # Safety
/// If `word.is_heap_ptr()`, `word` must point to a live object owned by `ctx.heap`.
#[expect(unsafe_code, reason = "zero-alloc raw Word i128 decoding")]
#[inline]
pub(crate) unsafe fn word_to_i128(ctx: &RtContext, word: Word) -> Option<i128> {
    if let Some(n) = word.as_int() {
        return Some(i128::from(n));
    }
    // SAFETY: Caller guarantees `word` is a live heap word in `ctx.heap`.
    let (sign, limbs) = unsafe { ctx.heap.bigint_parts(word) }.ok()?;
    bigint_parts_to_i128(sign, limbs)
}

/// Encodes an exact `i128` into an inline `Word::int` or a recycled `ObjTag::BigInt`
/// without temporary `Vec`/`BigInt` heap allocations.
#[inline]
pub(crate) fn i128_to_word_with_atom(ctx: &mut RtContext, value: i128, alloc_failed: u32) -> Word {
    if let Ok(small) = i64::try_from(value) {
        return Word::int(small);
    }
    let sign_i8: i8 = if value < 0 { -1 } else { 1 };
    let mag = value.unsigned_abs();
    let lo = mag as u64;
    let hi = (mag >> 64) as u64;
    let res = if hi == 0 {
        ctx.heap.alloc_bigint(sign_i8, &[lo])
    } else {
        ctx.heap.alloc_bigint(sign_i8, &[lo, hi])
    };
    or_atom(res, alloc_failed)
}

/// Converts a [`zed_num::Rat`] into an RC runtime [`Word`].
pub fn rat_to_word(ctx: &mut RtContext, value: &Rat) -> Word {
    rat_to_word_with_atom(ctx, value, builtin_atom::ALLOC_FAILED)
}

#[expect(
    unsafe_code,
    reason = "wrapping freshly allocated Rat words inside ctx.heap"
)]
pub(crate) fn rat_to_word_with_atom(ctx: &mut RtContext, value: &Rat, alloc_failed: u32) -> Word {
    let af = Word::atom(alloc_failed);
    let num_w = int_to_word_with_atom(ctx, &value.num(), alloc_failed);
    if num_w == af {
        return af;
    }
    let den_w = int_to_word_with_atom(ctx, &value.den(), alloc_failed);
    // SAFETY: `num_w`, `den_w`, and `tup_w` are freshly allocated inside `ctx.heap`.
    unsafe {
        if den_w == af {
            let _ = ctx.heap.dec_rc(num_w);
            return af;
        }
        let tup = ctx.heap.alloc_tuple(&[num_w, den_w]);
        let _ = ctx.heap.dec_rc(num_w);
        let _ = ctx.heap.dec_rc(den_w);
        let Ok(tup_w) = tup else {
            return af;
        };
        let out = or_atom(
            ctx.heap.alloc_atom_payload(INTERNAL_RAT_TAG, tup_w),
            alloc_failed,
        );
        let _ = ctx.heap.dec_rc(tup_w);
        out
    }
}

/// Decodes an internal `Rat` [`Word`] back into a [`zed_num::Rat`].
///
/// # Safety
/// If `word.is_heap_ptr()`, `word` must point to a live object owned by `ctx.heap`.
#[expect(unsafe_code, reason = "unsafe-contract raw Word Rat decoding")]
#[must_use]
pub unsafe fn word_to_rat(ctx: &RtContext, word: Word) -> Option<Rat> {
    // SAFETY: Caller guarantees `word` and its nested payload/tuple live in `ctx.heap`.
    unsafe {
        let (id, tup) = ctx.heap.atom_payload_parts(word).ok()?;
        if id != INTERNAL_RAT_TAG {
            return None;
        }
        let [num_w, den_w] = ctx.heap.tuple_items(tup).ok()? else {
            return None;
        };
        Rat::new(word_to_int(ctx, *num_w)?, word_to_int(ctx, *den_w)?).ok()
    }
}

/// Materializes a `BigInt` constant from `(sign, limbs_ptr, byte_len)`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for BigInt constant allocation")]
pub(crate) unsafe extern "C" fn zed_jit_const_bigint(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    sign: i8,
    ptr: *const u8,
    byte_len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and pinned little-endian `u64` limb blob.
    unsafe {
        let at = atoms_ref(atoms);
        let (Some(c), Some(raw)) = (ctx_mut(ctx), slice_from_raw(ptr, byte_len)) else {
            return Word::atom(at.type_mismatch);
        };
        if !raw.len().is_multiple_of(8) {
            return Word::atom(at.type_mismatch);
        }
        const INLINE_LIMBS: usize = 8;
        let chunks = raw.as_chunks::<8>().0;
        if chunks.len() <= INLINE_LIMBS {
            let mut limbs = [0u64; INLINE_LIMBS];
            for (dst, &ch) in limbs.iter_mut().zip(chunks.iter()) {
                *dst = u64::from_le_bytes(ch);
            }
            return or_atom(
                c.heap.alloc_bigint(sign, &limbs[..chunks.len()]),
                at.alloc_failed,
            );
        }
        or_atom(
            c.heap.alloc_bigint(sign, &le_u64_limbs(raw)),
            at.alloc_failed,
        )
    }
}

/// Materializes a [`Rat`] constant from a blob produced by [`encode_rat_blob`].
#[expect(unsafe_code, reason = "C-ABI JIT shim for Rat constant allocation")]
pub(crate) unsafe extern "C" fn zed_jit_const_rat(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ptr: *const u8,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and pinned rat constant blob.
    unsafe {
        let at = atoms_ref(atoms);
        let (Some(c), Some(raw)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(at.type_mismatch);
        };
        decode_rat_blob(raw).map_or_else(
            || Word::atom(at.type_mismatch),
            |r| rat_to_word_with_atom(c, &r, at.alloc_failed),
        )
    }
}

/// Fast-path Euclidean integer division for proved non-zero, non-overflowing `i64` operands.
pub extern "C" fn zed_jit_i64_div_euclid(a: i64, b: i64) -> i64 {
    if b == 0 { 0 } else { a.wrapping_div_euclid(b) }
}

/// Fast-path positive-modulus remainder for proved `b >= 1` `i64` operands.
pub extern "C" fn zed_jit_i64_rem_pos(a: i64, b: i64) -> i64 {
    if b == 0 {
        return 0;
    }
    a.wrapping_rem_euclid(b)
}

/// Evaluates unary primitive opcode `op` on a borrowed [`Word`], returning an owned [`Word`].
#[expect(unsafe_code, reason = "C-ABI JIT shim for boxed unary primitives")]
pub(crate) unsafe extern "C" fn zed_jit_prim_unary(
    ctx: *mut RtContext,
    op: u32,
    atoms: *const AtomTable,
    a_tag: u64,
    a_payload: u64,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and live `a`.
    unsafe {
        let a = Word::from_raw_parts(a_tag, a_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, a).is_some() {
            let _ = c.heap.inc_rc(a);
            return a;
        }
        let is_f32 = (op & F32_OP_FLAG) != 0;
        let base_op = op & !F32_OP_FLAG;
        if let Some(x) = word_to_i128(c, a)
            && let Some(v) = try_eval_i128_unary(base_op, x)
        {
            return i128_to_word_with_atom(c, v, at.alloc_failed);
        }
        match base_op {
            6 => eval_unary_num(c, at, a, is_f32, false),
            7 => eval_unary_num(c, at, a, is_f32, true),
            17 => a
                .as_bool()
                .map_or_else(|| Word::atom(at.type_mismatch), |b| Word::bool(!b)),
            22 => word_to_int(c, a).map_or_else(
                || Word::atom(at.type_mismatch),
                |n| int_to_word_with_atom(c, &Int::from_bigint(!n.as_bigint()), at.alloc_failed),
            ),
            _ => Word::atom(at.type_mismatch),
        }
    }
}

#[expect(unsafe_code, reason = "unary neg/abs decoding raw Word on RtHeap")]
unsafe fn eval_unary_num(
    ctx: &mut RtContext,
    at: &AtomTable,
    a: Word,
    is_f32: bool,
    is_abs: bool,
) -> Word {
    // SAFETY: Caller guarantees `a` is a live word in `ctx.heap`.
    unsafe {
        if let Some(n) = word_to_int(ctx, a) {
            let v = if is_abs { n.abs() } else { n.neg() };
            return int_to_word_with_atom(ctx, &v, at.alloc_failed);
        }
        if let Some(f) = a.as_f64() {
            let out = if is_f32 {
                let raw = if is_abs {
                    (f as f32).abs()
                } else {
                    -(f as f32)
                };
                f64::from(CanonF32::new(raw).get())
            } else if is_abs {
                f.abs()
            } else {
                -f
            };
            return Word::f64(out);
        }
        if let Some(r) = word_to_rat(ctx, a) {
            let v = if is_abs { r.abs() } else { r.neg() };
            return rat_to_word_with_atom(ctx, &v, at.alloc_failed);
        }
        Word::atom(at.type_mismatch)
    }
}

/// Evaluates binary primitive opcode `op` on borrowed `(a, b)`, returning an owned [`Word`].
#[expect(unsafe_code, reason = "C-ABI JIT shim for boxed binary primitives")]
pub(crate) unsafe extern "C" fn zed_jit_prim_binary(
    ctx: *mut RtContext,
    op: u32,
    atoms: *const AtomTable,
    a_tag: u64,
    a_payload: u64,
    b_tag: u64,
    b_payload: u64,
) -> Word {
    if !ctx.is_null()
        && let Some(fast) =
            crate::rt_arith_fast::try_fast_scalar_binary(op, a_tag, a_payload, b_tag, b_payload)
    {
        return fast;
    }
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and live `a`/`b`.
    unsafe {
        let a = Word::from_raw_parts(a_tag, a_payload);
        let b = Word::from_raw_parts(b_tag, b_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        let is_f32 = (op & F32_OP_FLAG) != 0;
        let base_op = op & !F32_OP_FLAG;
        if base_op == 9 {
            return Word::bool(word_surface_eq(c, a, b));
        }
        if base_op == 10 {
            return Word::bool(!word_surface_eq(c, a, b));
        }
        let a_atom = user_atom_id_of(c, a).is_some();
        let b_atom = user_atom_id_of(c, b).is_some();
        if a_atom || b_atom {
            if a_atom && b_atom {
                return crate::rt_coll::merge_failure_words(c, at, &[a, b]);
            }
            let winner = if a_atom { a } else { b };
            let _ = c.heap.inc_rc(winner);
            return winner;
        }
        if let (Some(x), Some(y)) = (word_to_i128(c, a), word_to_i128(c, b))
            && let Some(res) = try_eval_i128_binary(base_op, at, x, y)
        {
            return match res {
                FastI128Res::Word(w) => w,
                FastI128Res::Int(v) => i128_to_word_with_atom(c, v, at.alloc_failed),
            };
        }
        match base_op {
            1..=5 | 8 => eval_arith_binary(c, base_op, at, a, b, is_f32),
            11..=14 => eval_order_binary(c, base_op, at, a, b),
            15..=24 => eval_logic_bit_binary(c, base_op, at, a, b),
            _ => Word::atom(at.type_mismatch),
        }
    }
}

#[expect(unsafe_code, reason = "binary arithmetic on raw Words in RtHeap")]
unsafe fn eval_arith_binary(
    ctx: &mut RtContext,
    op: u32,
    at: &AtomTable,
    a: Word,
    b: Word,
    is_f32: bool,
) -> Word {
    // SAFETY: Caller guarantees `a` and `b` are live words in `ctx.heap`.
    unsafe {
        if op == 1 && is_rope(ctx, a) && is_rope(ctx, b) {
            return or_atom(ctx.heap.rope_concat(a, b), at.alloc_failed);
        }
        if let (Some(x), Some(y)) = (word_to_int(ctx, a), word_to_int(ctx, b)) {
            return eval_int_arith(ctx, op, at, &x, &y);
        }
        if let (Some(x), Some(y)) = (a.as_f64(), b.as_f64()) {
            return if is_f32 {
                crate::rt_arith_fast::eval_f32_arith(op, at, x as f32, y as f32)
            } else {
                crate::rt_arith_fast::eval_f64_arith(op, at, x, y)
            };
        }
        if op == 8
            && let (Some(base), Some(exp)) = (a.as_f64(), word_to_int(ctx, b))
        {
            let res = if base.is_nan() {
                CanonF64::new(f64::NAN).get()
            } else {
                float_pow_int(base, &exp)
            };
            return Word::f64(res);
        }
        if op == 8
            && let (Some(x), Some(y)) = (word_to_rat(ctx, a), word_to_int(ctx, b))
        {
            return match x.pow_checked(&y, DEFAULT_POW_MAX_BITS) {
                Ok(v) => rat_to_word(ctx, &v),
                Err(NumError::DivisionByZero) => Word::atom(at.div_by_zero),
                Err(_) => Word::atom(at.int_overflow),
            };
        }
        if let (Some(x), Some(y)) = (word_to_rat(ctx, a), word_to_rat(ctx, b)) {
            return eval_rat_arith(ctx, op, at, &x, &y);
        }
        Word::atom(at.type_mismatch)
    }
}

fn eval_int_arith(ctx: &mut RtContext, op: u32, at: &AtomTable, x: &Int, y: &Int) -> Word {
    let res = match op {
        1 => Ok(x.add(y)),
        2 => Ok(x.sub(y)),
        3 => Ok(x.mul(y)),
        4 => x.div_euclid(y).map_err(|_| at.div_by_zero),
        5 => x.rem_positive(y).map_err(|_| at.div_by_zero),
        _ => x.pow_checked(y, DEFAULT_POW_MAX_BITS).map_err(|e| {
            if matches!(e, NumError::NegativeExponent) {
                at.invalid
            } else {
                at.int_overflow
            }
        }),
    };
    match res {
        Ok(v) => int_to_word_with_atom(ctx, &v, at.alloc_failed),
        Err(atom) => Word::atom(atom),
    }
}

fn eval_rat_arith(ctx: &mut RtContext, op: u32, at: &AtomTable, x: &Rat, y: &Rat) -> Word {
    match op {
        1 => rat_to_word_with_atom(ctx, &x.add(y), at.alloc_failed),
        2 => rat_to_word_with_atom(ctx, &x.sub(y), at.alloc_failed),
        3 => rat_to_word_with_atom(ctx, &x.mul(y), at.alloc_failed),
        4 => match Rat::div(x, y) {
            Ok(v) => rat_to_word_with_atom(ctx, &v, at.alloc_failed),
            Err(_) => Word::atom(at.div_by_zero),
        },
        _ => Word::atom(at.type_mismatch),
    }
}

#[expect(unsafe_code, reason = "bitwise/logic ops decoding raw Words on RtHeap")]
unsafe fn eval_logic_bit_binary(
    ctx: &mut RtContext,
    op: u32,
    at: &AtomTable,
    a: Word,
    b: Word,
) -> Word {
    if let (Some(x), Some(y)) = (a.as_bool(), b.as_bool()) {
        return match op {
            15 => Word::bool(x && y),
            16 => Word::bool(x || y),
            18 => Word::bool(x ^ y),
            _ => Word::atom(at.type_mismatch),
        };
    }
    // SAFETY: Caller guarantees `a` and `b` are live words in `ctx.heap`.
    if let (Some(x), Some(y)) = unsafe { (word_to_int(ctx, a), word_to_int(ctx, b)) } {
        let out = match op {
            19 => Int::from_bigint(x.as_bigint() & y.as_bigint()),
            20 => Int::from_bigint(x.as_bigint() | y.as_bigint()),
            21 => Int::from_bigint(x.as_bigint() ^ y.as_bigint()),
            23 => {
                if y.is_negative() {
                    return Word::atom(at.invalid);
                }
                if x.is_zero() {
                    return Word::int(0);
                }
                let Some(sh) = y.to_u64() else {
                    return Word::atom(at.int_overflow);
                };
                let res_bits = x.as_bigint().bits().saturating_add(sh);
                if res_bits > DEFAULT_POW_MAX_BITS {
                    return Word::atom(at.int_overflow);
                }
                let need_bytes =
                    usize::try_from(res_bits.div_ceil(64).saturating_mul(8)).unwrap_or(usize::MAX);
                if ctx.heap.check_budget(need_bytes).is_err() {
                    return Word::atom(at.alloc_failed);
                }
                Int::from_bigint(x.as_bigint() << (sh as usize))
            }
            24 => {
                if y.is_negative() {
                    return Word::atom(at.invalid);
                }
                let x_bits = x.as_bigint().bits();
                match y.to_u64() {
                    Some(sh) if sh <= x_bits => Int::from_bigint(x.as_bigint() >> (sh as usize)),
                    _ => Int::from(if x.is_negative() { -1_i64 } else { 0_i64 }),
                }
            }
            _ => return Word::atom(at.type_mismatch),
        };
        return int_to_word_with_atom(ctx, &out, at.alloc_failed);
    }
    Word::atom(at.type_mismatch)
}
