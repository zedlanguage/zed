//! Exact arithmetic and constant-materialization C-ABI runtime helpers for
//! Cranelift JIT (`R1-08a`), preserving bit-for-bit parity with `zed-kernel`.

use std::cmp::Ordering;

use num_bigint::{BigInt, Sign};
use zed_num::{CanonF32, CanonF64, DEFAULT_POW_MAX_BITS, Int, NumError, Rat, float_pow_int};
use zed_rt::{ObjTag, RtContext, Word, builtin_atom};

use crate::abi_map::{AtomTable, F32_OP_FLAG, INTERNAL_RAT_TAG};
use crate::rt_cmp::{word_ieee_order, word_surface_eq};
use crate::rt_shims::{
    atoms_ref, ctx_mut, or_alloc_failed, or_atom, slice_from_raw, user_atom_id_of,
};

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
#[must_use]
pub fn word_to_int(ctx: &RtContext, word: Word) -> Option<Int> {
    if let Some(n) = word.as_int() {
        return Some(Int::from(n));
    }
    let (sign, limbs) = ctx.heap.bigint_parts(word).ok()?;
    let s = match sign {
        -1 => Sign::Minus,
        1 => Sign::Plus,
        _ => Sign::NoSign,
    };
    let big = BigInt::from_slice(s, &limbs_u64_to_u32(limbs));
    Some(Int::from_bigint(big))
}

fn limbs_u64_to_u32(limbs: &[u64]) -> Vec<u32> {
    let mut out = Vec::with_capacity(limbs.len() * 2);
    for &limb in limbs {
        out.push(limb as u32);
        out.push((limb >> 32) as u32);
    }
    out
}

/// Converts a [`zed_num::Rat`] into an RC runtime [`Word`].
pub fn rat_to_word(ctx: &mut RtContext, value: &Rat) -> Word {
    rat_to_word_with_atom(ctx, value, builtin_atom::ALLOC_FAILED)
}

pub(crate) fn rat_to_word_with_atom(ctx: &mut RtContext, value: &Rat, alloc_failed: u32) -> Word {
    let af = Word::atom(alloc_failed);
    let num_w = int_to_word_with_atom(ctx, &value.num(), alloc_failed);
    if num_w == af {
        return af;
    }
    let den_w = int_to_word_with_atom(ctx, &value.den(), alloc_failed);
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

/// Decodes an internal `Rat` [`Word`] back into a [`zed_num::Rat`].
#[must_use]
pub fn word_to_rat(ctx: &RtContext, word: Word) -> Option<Rat> {
    let (id, tup) = ctx.heap.atom_payload_parts(word).ok()?;
    if id != INTERNAL_RAT_TAG {
        return None;
    }
    let items = ctx.heap.tuple_items(tup).ok()?;
    let [num_w, den_w] = items else {
        return None;
    };
    let n = word_to_int(ctx, *num_w)?;
    let d = word_to_int(ctx, *den_w)?;
    Rat::new(n, d).ok()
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

/// Materializes a `BigInt` constant from `(sign, limbs_ptr, byte_len)`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for BigInt constant allocation")]
pub(crate) unsafe extern "C" fn zed_jit_const_bigint(
    ctx: *mut RtContext,
    sign: i8,
    ptr: *const u8,
    byte_len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx` and pinned byte blob of little-endian `u64` limbs.
    let (Some(c), Some(raw)) = (unsafe { ctx_mut(ctx) }, unsafe {
        slice_from_raw(ptr, byte_len)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let limbs: Vec<u64> = raw
        .as_chunks::<8>()
        .0
        .iter()
        .copied()
        .map(u64::from_le_bytes)
        .collect();
    or_alloc_failed(c.heap.alloc_bigint(sign, &limbs))
}

/// Materializes a [`Rat`] constant from a blob produced by [`encode_rat_blob`].
#[expect(unsafe_code, reason = "C-ABI JIT shim for Rat constant allocation")]
pub(crate) unsafe extern "C" fn zed_jit_const_rat(
    ctx: *mut RtContext,
    ptr: *const u8,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx` and pinned rat constant blob.
    let (Some(c), Some(raw)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Some(r) = decode_rat_blob(raw) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    rat_to_word(c, &r)
}

fn decode_rat_blob(raw: &[u8]) -> Option<Rat> {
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
    if body.len() != (n_len + d_len) * 8 {
        return None;
    }
    let limbs: Vec<u64> = body
        .as_chunks::<8>()
        .0
        .iter()
        .copied()
        .map(u64::from_le_bytes)
        .collect();
    let num = Int::from_bigint(BigInt::from_slice(sign, &limbs_u64_to_u32(&limbs[..n_len])));
    let den = Int::from_bigint(BigInt::from_slice(
        Sign::Plus,
        &limbs_u64_to_u32(&limbs[n_len..]),
    ));
    Rat::new(num, den).ok()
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
    let r = a.wrapping_rem(b);
    if r < 0 { r.wrapping_add(b) } else { r }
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
    let a = Word {
        tag: a_tag,
        payload: a_payload,
    };
    // SAFETY: JIT caller provides valid `ctx` and `atoms`.
    let (Some(c), at) = (unsafe { ctx_mut(ctx) }, unsafe { atoms_ref(atoms) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if user_atom_id_of(c, a).is_some() {
        let _ = c.heap.inc_rc(a);
        return a;
    }
    let is_f32 = (op & F32_OP_FLAG) != 0;
    let base_op = op & !F32_OP_FLAG;
    match base_op {
        6 => eval_neg(c, at, a, is_f32),
        7 => eval_abs(c, at, a, is_f32),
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

fn eval_neg(ctx: &mut RtContext, at: &AtomTable, a: Word, is_f32: bool) -> Word {
    if let Some(n) = word_to_int(ctx, a) {
        return int_to_word_with_atom(ctx, &n.neg(), at.alloc_failed);
    }
    if let Some(f) = a.as_f64() {
        let out = if is_f32 {
            f64::from(CanonF32::new(-(f as f32)).get())
        } else {
            -f
        };
        return Word::f64(out);
    }
    if let Some(r) = word_to_rat(ctx, a) {
        return rat_to_word_with_atom(ctx, &r.neg(), at.alloc_failed);
    }
    Word::atom(at.type_mismatch)
}

fn eval_abs(ctx: &mut RtContext, at: &AtomTable, a: Word, is_f32: bool) -> Word {
    if let Some(n) = word_to_int(ctx, a) {
        return int_to_word_with_atom(ctx, &n.abs(), at.alloc_failed);
    }
    if let Some(f) = a.as_f64() {
        let out = if is_f32 {
            f64::from(CanonF32::new((f as f32).abs()).get())
        } else {
            f.abs()
        };
        return Word::f64(out);
    }
    if let Some(r) = word_to_rat(ctx, a) {
        return rat_to_word_with_atom(ctx, &r.abs(), at.alloc_failed);
    }
    Word::atom(at.type_mismatch)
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
    let a = Word {
        tag: a_tag,
        payload: a_payload,
    };
    let b = Word {
        tag: b_tag,
        payload: b_payload,
    };
    // SAFETY: JIT caller provides valid `ctx` and `atoms`.
    let (Some(c), at) = (unsafe { ctx_mut(ctx) }, unsafe { atoms_ref(atoms) }) else {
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
    match base_op {
        1..=5 | 8 => eval_arith_binary(c, base_op, at, a, b, is_f32),
        11..=14 => eval_order_binary(c, base_op, at, a, b),
        15..=24 => eval_logic_bit_binary(c, base_op, at, a, b),
        _ => Word::atom(at.type_mismatch),
    }
}

fn eval_arith_binary(
    ctx: &mut RtContext,
    op: u32,
    at: &AtomTable,
    a: Word,
    b: Word,
    is_f32: bool,
) -> Word {
    if op == 1 && is_rope(ctx, a) && is_rope(ctx, b) {
        return or_atom(ctx.heap.rope_concat(a, b), at.alloc_failed);
    }
    if let (Some(x), Some(y)) = (word_to_int(ctx, a), word_to_int(ctx, b)) {
        return eval_int_arith(ctx, op, at, &x, &y);
    }
    if let (Some(x), Some(y)) = (a.as_f64(), b.as_f64()) {
        return if is_f32 {
            eval_f32_arith(op, at, x as f32, y as f32)
        } else {
            eval_f64_arith(op, at, x, y)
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
    if let (Some(x), Some(y)) = (word_to_rat(ctx, a), word_to_rat(ctx, b)) {
        return eval_rat_arith(ctx, op, at, &x, &y);
    }
    Word::atom(at.type_mismatch)
}

fn eval_int_arith(ctx: &mut RtContext, op: u32, at: &AtomTable, x: &Int, y: &Int) -> Word {
    match op {
        1 => int_to_word_with_atom(ctx, &x.add(y), at.alloc_failed),
        2 => int_to_word_with_atom(ctx, &x.sub(y), at.alloc_failed),
        3 => int_to_word_with_atom(ctx, &x.mul(y), at.alloc_failed),
        4 => match x.div_euclid(y) {
            Ok(q) => int_to_word_with_atom(ctx, &q, at.alloc_failed),
            Err(_) => Word::atom(at.div_by_zero),
        },
        5 => match x.rem_positive(y) {
            Ok(r) => int_to_word_with_atom(ctx, &r, at.alloc_failed),
            Err(_) => Word::atom(at.div_by_zero),
        },
        _ => match x.pow_checked(y, DEFAULT_POW_MAX_BITS) {
            Ok(p) => int_to_word_with_atom(ctx, &p, at.alloc_failed),
            Err(NumError::NegativeExponent) => Word::atom(at.invalid),
            Err(_) => Word::atom(at.int_overflow),
        },
    }
}

fn eval_f32_arith(op: u32, at: &AtomTable, x: f32, y: f32) -> Word {
    let raw = match op {
        1 => x + y,
        2 => x - y,
        3 => x * y,
        4 => x / y,
        5 => x % y,
        _ => return Word::atom(at.type_mismatch),
    };
    Word::f64(f64::from(CanonF32::new(raw).get()))
}

fn eval_f64_arith(op: u32, at: &AtomTable, x: f64, y: f64) -> Word {
    match op {
        1 => Word::f64(x + y),
        2 => Word::f64(x - y),
        3 => Word::f64(x * y),
        4 => Word::f64(x / y),
        5 => Word::f64(x % y),
        _ => Word::atom(at.type_mismatch),
    }
}

fn eval_rat_arith(ctx: &mut RtContext, op: u32, at: &AtomTable, x: &Rat, y: &Rat) -> Word {
    match op {
        1 => rat_to_word_with_atom(ctx, &x.add(y), at.alloc_failed),
        2 => rat_to_word_with_atom(ctx, &x.sub(y), at.alloc_failed),
        3 => rat_to_word_with_atom(ctx, &x.mul(y), at.alloc_failed),
        4 => match Rat::div(x, y) {
            Ok(q) => rat_to_word_with_atom(ctx, &q, at.alloc_failed),
            Err(_) => Word::atom(at.div_by_zero),
        },
        _ => Word::atom(at.type_mismatch),
    }
}

fn eval_logic_bit_binary(ctx: &mut RtContext, op: u32, at: &AtomTable, a: Word, b: Word) -> Word {
    if let (Some(x), Some(y)) = (a.as_bool(), b.as_bool()) {
        return match op {
            15 => Word::bool(x && y),
            16 => Word::bool(x || y),
            18 => Word::bool(x ^ y),
            _ => Word::atom(at.type_mismatch),
        };
    }
    if let (Some(x), Some(y)) = (word_to_int(ctx, a), word_to_int(ctx, b)) {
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

fn eval_order_binary(ctx: &RtContext, op: u32, at: &AtomTable, a: Word, b: Word) -> Word {
    let Some(ord) = word_ieee_order(ctx, a, b) else {
        return Word::atom(at.type_mismatch);
    };
    let ans = match (op, ord) {
        (_, None) => false,
        (11, Some(Ordering::Less)) => true,
        (12, Some(Ordering::Less | Ordering::Equal)) => true,
        (13, Some(Ordering::Greater)) => true,
        (14, Some(Ordering::Greater | Ordering::Equal)) => true,
        _ => false,
    };
    Word::bool(ans)
}

pub(crate) fn is_rope(ctx: &RtContext, w: Word) -> bool {
    ctx.heap
        .header(w)
        .is_ok_and(|h| matches!(h.tag, ObjTag::RopeLeaf | ObjTag::RopeConcat))
}
