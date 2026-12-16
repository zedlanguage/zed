//! Split per-operation-family C-ABI binary primitive helpers (`Wave S2`).
//!
//! Breaking monolithic `zed_jit_prim_binary` into focused entrypoints lets
//! `ld.lld --gc-sections` prune unused `num_bigint` algorithms (`mac3`,
//! `div_rem_core`, bitwise), `Rat`, `word_surface_eq`, `word_cmp`, `map_fast`,
//! and `rope_concat` independently per compiled program.

use zed_num::{CanonF32, Int};
use zed_rt::{RtContext, Word, builtin_atom};

use crate::abi_map::{AtomTable, F32_OP_FLAG};
use crate::rt_arith::{int_to_word_with_atom, word_to_int};
use crate::rt_cmp::{eval_order_binary, is_rope, word_surface_eq};
use crate::rt_shims::{atoms_ref, ctx_mut, or_atom, user_atom_id_of};

#[expect(unsafe_code, reason = "checking failure-atom propagation on raw Words")]
unsafe fn propagate_failure_pair(
    c: &mut RtContext,
    at: &AtomTable,
    a: Word,
    b: Word,
) -> Option<Word> {
    // SAFETY: Caller guarantees `a` and `b` are live words in `c.heap`.
    unsafe {
        let a_atom = user_atom_id_of(c, a).is_some();
        let b_atom = user_atom_id_of(c, b).is_some();
        if !a_atom && !b_atom {
            return None;
        }
        if a_atom && b_atom {
            return Some(crate::rt_coll::merge_failure_words(c, at, &[a, b]));
        }
        let winner = if a_atom { a } else { b };
        let _ = c.heap.inc_rc(winner);
        Some(winner)
    }
}

/// Evaluates string concatenation (`++`) with failure-atom propagation, without
/// referencing `num_bigint`, `word_cmp`, or `Rat`.
#[expect(unsafe_code, reason = "C-ABI slim shim for string concatenation")]
pub(crate) unsafe extern "C" fn zed_jit_prim_str_concat(
    ctx: *mut RtContext,
    _op: u32,
    atoms: *const AtomTable,
    a_tag: u64,
    a_payload: u64,
    b_tag: u64,
    b_payload: u64,
) -> Word {
    // SAFETY: Caller provides valid `ctx`, `atoms`, and live words `a`, `b`.
    unsafe {
        let a = Word::from_raw_parts(a_tag, a_payload);
        let b = Word::from_raw_parts(b_tag, b_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(fail) = propagate_failure_pair(c, at, a, b) {
            return fail;
        }
        if is_rope(c, a) && is_rope(c, b) {
            return or_atom(c.heap.rope_concat(a, b), at.alloc_failed);
        }
        Word::atom(at.type_mismatch)
    }
}

/// Evaluates exact `Int` addition (`op == 1`) or subtraction (`op == 2`) without
/// pulling `BigInt` multiplication, division, bitwise, `word_cmp`, or `rope_concat`.
#[expect(unsafe_code, reason = "C-ABI slim shim for exact Int add/sub")]
pub(crate) unsafe extern "C" fn zed_jit_prim_int_addsub(
    ctx: *mut RtContext,
    op: u32,
    atoms: *const AtomTable,
    a_tag: u64,
    a_payload: u64,
    b_tag: u64,
    b_payload: u64,
) -> Word {
    // SAFETY: Caller provides valid `ctx`, `atoms`, and live words `a`, `b`.
    unsafe {
        let a = Word::from_raw_parts(a_tag, a_payload);
        let b = Word::from_raw_parts(b_tag, b_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(fail) = propagate_failure_pair(c, at, a, b) {
            return fail;
        }
        let (Some(x), Some(y)) = (word_to_int(c, a), word_to_int(c, b)) else {
            return Word::atom(at.type_mismatch);
        };
        let out: Int = if op == 2 { x.sub(&y) } else { x.add(&y) };
        int_to_word_with_atom(c, &out, at.alloc_failed)
    }
}

/// Evaluates exact `Int` multiplication (`op == 3`) without pulling division,
/// bitwise, `word_cmp`, or `rope_concat`.
#[expect(unsafe_code, reason = "C-ABI slim shim for exact Int mul")]
pub(crate) unsafe extern "C" fn zed_jit_prim_int_mul(
    ctx: *mut RtContext,
    _op: u32,
    atoms: *const AtomTable,
    a_tag: u64,
    a_payload: u64,
    b_tag: u64,
    b_payload: u64,
) -> Word {
    // SAFETY: Caller provides valid `ctx`, `atoms`, and live words `a`, `b`.
    unsafe {
        let a = Word::from_raw_parts(a_tag, a_payload);
        let b = Word::from_raw_parts(b_tag, b_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(fail) = propagate_failure_pair(c, at, a, b) {
            return fail;
        }
        let (Some(x), Some(y)) = (word_to_int(c, a), word_to_int(c, b)) else {
            return Word::atom(at.type_mismatch);
        };
        let out = x.mul(&y);
        int_to_word_with_atom(c, &out, at.alloc_failed)
    }
}

/// Evaluates exact `Int` Euclidean division (`op == 4`) or positive remainder
/// (`op == 5`) without pulling `mac3`, bitwise, `word_cmp`, or `rope_concat`.
#[expect(unsafe_code, reason = "C-ABI slim shim for exact Int div/mod")]
pub(crate) unsafe extern "C" fn zed_jit_prim_int_divmod(
    ctx: *mut RtContext,
    op: u32,
    atoms: *const AtomTable,
    a_tag: u64,
    a_payload: u64,
    b_tag: u64,
    b_payload: u64,
) -> Word {
    // SAFETY: Caller provides valid `ctx`, `atoms`, and live words `a`, `b`.
    unsafe {
        let a = Word::from_raw_parts(a_tag, a_payload);
        let b = Word::from_raw_parts(b_tag, b_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(fail) = propagate_failure_pair(c, at, a, b) {
            return fail;
        }
        let (Some(x), Some(y)) = (word_to_int(c, a), word_to_int(c, b)) else {
            return Word::atom(at.type_mismatch);
        };
        let res = if op == 5 {
            x.rem_positive(&y)
        } else {
            x.div_euclid(&y)
        };
        match res {
            Ok(v) => int_to_word_with_atom(c, &v, at.alloc_failed),
            Err(_) => Word::atom(at.div_by_zero),
        }
    }
}

/// Evaluates `f64`/`f32` binary arithmetic (`1..=5`) with failure-atom propagation
/// without pulling `num_bigint`, `word_cmp`, or `rope_concat`.
#[expect(
    unsafe_code,
    reason = "C-ABI slim shim for boxed float binary arithmetic"
)]
pub(crate) unsafe extern "C" fn zed_jit_prim_f64_bin(
    ctx: *mut RtContext,
    op: u32,
    atoms: *const AtomTable,
    a_tag: u64,
    a_payload: u64,
    b_tag: u64,
    b_payload: u64,
) -> Word {
    // SAFETY: Caller provides valid `ctx`, `atoms`, and live words `a`, `b`.
    unsafe {
        let a = Word::from_raw_parts(a_tag, a_payload);
        let b = Word::from_raw_parts(b_tag, b_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(fail) = propagate_failure_pair(c, at, a, b) {
            return fail;
        }
        let (Some(x), Some(y)) = (a.as_f64(), b.as_f64()) else {
            return Word::atom(at.type_mismatch);
        };
        let base_op = op & !F32_OP_FLAG;
        if (op & F32_OP_FLAG) != 0 {
            let (xf, yf) = (x as f32, y as f32);
            let raw = match base_op {
                1 => xf + yf,
                2 => xf - yf,
                3 => xf * yf,
                4 => xf / yf,
                5 => xf % yf,
                _ => return Word::atom(at.type_mismatch),
            };
            return Word::f64(f64::from(CanonF32::new(raw).get()));
        }
        let raw = match base_op {
            1 => x + y,
            2 => x - y,
            3 => x * y,
            4 => x / y,
            5 => x % y,
            _ => return Word::atom(at.type_mismatch),
        };
        Word::f64(raw)
    }
}

/// Evaluates surface equality (`op == 9`) or inequality (`op == 10`) without
/// pulling `num_bigint` arithmetic, `rope_concat`, or `Rat`.
#[expect(unsafe_code, reason = "C-ABI slim shim for surface equality")]
pub(crate) unsafe extern "C" fn zed_jit_prim_eq(
    ctx: *mut RtContext,
    op: u32,
    _atoms: *const AtomTable,
    a_tag: u64,
    a_payload: u64,
    b_tag: u64,
    b_payload: u64,
) -> Word {
    // SAFETY: Caller provides valid `ctx` and live words `a`, `b`.
    unsafe {
        let a = Word::from_raw_parts(a_tag, a_payload);
        let b = Word::from_raw_parts(b_tag, b_payload);
        let Some(c) = ctx_mut(ctx) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        let eq = word_surface_eq(c, a, b);
        Word::bool(if op == 10 { !eq } else { eq })
    }
}

/// Evaluates ordering comparisons (`11..=14`) with failure-atom propagation
/// without pulling `num_bigint` arithmetic, `rope_concat`, or `Rat`.
#[expect(unsafe_code, reason = "C-ABI slim shim for ordering comparisons")]
pub(crate) unsafe extern "C" fn zed_jit_prim_ord(
    ctx: *mut RtContext,
    op: u32,
    atoms: *const AtomTable,
    a_tag: u64,
    a_payload: u64,
    b_tag: u64,
    b_payload: u64,
) -> Word {
    // SAFETY: Caller provides valid `ctx`, `atoms`, and live words `a`, `b`.
    unsafe {
        let a = Word::from_raw_parts(a_tag, a_payload);
        let b = Word::from_raw_parts(b_tag, b_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(fail) = propagate_failure_pair(c, at, a, b) {
            return fail;
        }
        eval_order_binary(c, op & !F32_OP_FLAG, at, a, b)
    }
}

/// Evaluates exact `Int` ordering comparisons (`11..=14`) with failure-atom
/// propagation without pulling `word_cmp`, `Rat`, `num_bigint::mac3`, or `pmap`.
#[expect(
    unsafe_code,
    reason = "C-ABI slim shim for exact Int ordering comparisons"
)]
pub(crate) unsafe extern "C" fn zed_jit_prim_int_ord(
    ctx: *mut RtContext,
    op: u32,
    atoms: *const AtomTable,
    a_tag: u64,
    a_payload: u64,
    b_tag: u64,
    b_payload: u64,
) -> Word {
    // SAFETY: Caller provides valid `ctx`, `atoms`, and live words `a`, `b`.
    unsafe {
        let a = Word::from_raw_parts(a_tag, a_payload);
        let b = Word::from_raw_parts(b_tag, b_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(fail) = propagate_failure_pair(c, at, a, b) {
            return fail;
        }
        let (Some(x), Some(y)) = (word_to_int(c, a), word_to_int(c, b)) else {
            return Word::atom(at.type_mismatch);
        };
        let ord = x.cmp(&y);
        let hit = match op & !F32_OP_FLAG {
            11 => ord.is_lt(),
            12 => ord.is_le(),
            13 => ord.is_gt(),
            14 => ord.is_ge(),
            _ => return Word::atom(at.type_mismatch),
        };
        Word::bool(hit)
    }
}

/// Evaluates IEEE-754 `f64`/`f32` ordering comparisons (`11..=14`) with
/// failure-atom propagation without pulling `word_cmp`, `Rat`, or `num_bigint`.
#[expect(unsafe_code, reason = "C-ABI slim shim for float ordering comparisons")]
pub(crate) unsafe extern "C" fn zed_jit_prim_f64_ord(
    ctx: *mut RtContext,
    op: u32,
    atoms: *const AtomTable,
    a_tag: u64,
    a_payload: u64,
    b_tag: u64,
    b_payload: u64,
) -> Word {
    // SAFETY: Caller provides valid `ctx`, `atoms`, and live words `a`, `b`.
    unsafe {
        let a = Word::from_raw_parts(a_tag, a_payload);
        let b = Word::from_raw_parts(b_tag, b_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(fail) = propagate_failure_pair(c, at, a, b) {
            return fail;
        }
        let (Some(x), Some(y)) = (a.as_f64(), b.as_f64()) else {
            return Word::atom(at.type_mismatch);
        };
        let hit = match op & !F32_OP_FLAG {
            11 => x < y,
            12 => x <= y,
            13 => x > y,
            14 => x >= y,
            _ => return Word::atom(at.type_mismatch),
        };
        Word::bool(hit)
    }
}
