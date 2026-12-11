//! C-ABI runtime entrypoints for `R3-02a/keypaths` runtime keypath provenance,
//! opaque `Origin` handles, deterministic BLAKE3 prefix sharding, and
//! collection keypath enumeration (`zed_rt_keypath_*`).

#![expect(
    unsafe_code,
    reason = "unmangled C-ABI keypath provenance entrypoints borrowing live RtContext and Word operands"
)]

use crate::abi::{ctx_mut, error_atom, slice_from_raw};
use crate::keypath_fmt::{format_keypath_steps, is_user_atom};
use crate::keypath_shard::{collect_keypath_entries, compute_keypath_shard};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

/// Formats the canonical runtime keypath string (`"[c1, c2, ...]"`) from
/// `[target_val, step_kind_0, step_val_0, ...]`.
///
/// All input words are borrowed; the returned `Rope` owns one reference (`RC = 1`).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `(ptr, len)` must denote `len` live words.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_keypath_show(
    ctx: *mut RtContext,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and borrowed `(ptr, len)` word slice.
    let (Some(c), Some(args)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if args.is_empty() {
        return Word::atom(builtin_atom::ARITY_MISMATCH);
    }
    match format_keypath_steps(&c.heap, &args[1..]) {
        Ok(text) => c
            .heap
            .alloc_rope_str(&text)
            .unwrap_or_else(|e| error_atom(&e)),
        Err(err) => error_atom(&err),
    }
}

/// Constructs a runtime opaque `Origin` tuple `(show_str, keypath_str)` from
/// `[target_val, anchor_str, kind_str, step_kind_0, step_val_0, ...]`.
///
/// Dynamically classifies loose `#atom` failure values in `target_val` as `"failure"`.
/// All input words are borrowed; the returned tuple owns one reference (`RC = 1`).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `(ptr, len)` must denote `len` live words.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_keypath_origin(
    ctx: *mut RtContext,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and borrowed `(ptr, len)` word slice.
    let (Some(c), Some(args)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if args.len() < 3 {
        return Word::atom(builtin_atom::ARITY_MISMATCH);
    }
    let val = args[0];
    let Ok(anchor) = c.heap.rope_to_string_inner(args[1]) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Ok(kind_raw) = c.heap.rope_to_string_inner(args[2]) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let kp_str = match format_keypath_steps(&c.heap, &args[3..]) {
        Ok(s) => s,
        Err(err) => return error_atom(&err),
    };
    let eff_kind = if is_user_atom(&c.heap, val) {
        "failure"
    } else {
        kind_raw.as_str()
    };
    let show_str = format!("{anchor}@{kp_str} ({eff_kind})");
    let show_w = match c.heap.alloc_rope_str(&show_str) {
        Ok(w) => w,
        Err(err) => return error_atom(&err),
    };
    let kp_w = match c.heap.alloc_rope_str(&kp_str) {
        Ok(w) => w,
        Err(err) => {
            let _ = c.heap.dec_rc_inner(show_w);
            return error_atom(&err);
        }
    };
    let out = c.heap.alloc_tuple_inner(&[show_w, kp_w]);
    let _ = c.heap.dec_rc_inner(show_w);
    let _ = c.heap.dec_rc_inner(kp_w);
    out.unwrap_or_else(|e| error_atom(&e))
}

/// Extracts the diagnostic display string from an opaque runtime `Origin` handle
/// in `O(1)` time with zero heap allocation (`inc_rc` on slot 0).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `origin` must be a live word from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_keypath_origin_show(
    ctx: *mut RtContext,
    origin_tag: u64,
    origin_payload: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and borrowed `origin` split into `(tag, payload)`.
    let (Some(c), origin) = (unsafe { ctx_mut(ctx) }, unsafe {
        Word::from_raw_parts(origin_tag, origin_payload)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if is_user_atom(&c.heap, origin) {
        return match c.heap.inc_rc_inner(origin) {
            Ok(()) => origin,
            Err(err) => error_atom(&err),
        };
    }
    let show_w = match c.heap.tuple_get_inner(origin, 0) {
        Ok(w) => w,
        Err(err) => return error_atom(&err),
    };
    match c.heap.inc_rc_inner(show_w) {
        Ok(()) => show_w,
        Err(err) => error_atom(&err),
    }
}

/// Computes the deterministic BLAKE3 prefix shard index in `0..<shard_count` for
/// keypath `kp`, matching `zed_kernel::KeyPath::shard_for_prefix` bit-for-bit.
///
/// Allocates zero heap objects on the `RtHeap` (returns inline `Word::int`).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; all word arguments must be live in `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_keypath_shard(
    ctx: *mut RtContext,
    kp_tag: u64,
    kp_payload: u64,
    plen_tag: u64,
    plen_payload: u64,
    sc_tag: u64,
    sc_payload: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and borrowed words split into `(tag, payload)`.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    // SAFETY: Caller passes live `(tag, payload)` register halves belonging to `c.heap`.
    let (kp, prefix_len, shard_count) = unsafe {
        (
            Word::from_raw_parts(kp_tag, kp_payload),
            Word::from_raw_parts(plen_tag, plen_payload),
            Word::from_raw_parts(sc_tag, sc_payload),
        )
    };
    for w in [kp, prefix_len, shard_count] {
        if is_user_atom(&c.heap, w) {
            return match c.heap.inc_rc_inner(w) {
                Ok(()) => w,
                Err(err) => error_atom(&err),
            };
        }
    }
    let (Some(plen_i), Some(sc_i)) = (prefix_len.as_int(), shard_count.as_int()) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if sc_i <= 0 {
        return Word::int(0);
    }
    let plen = usize::try_from(plen_i.max(0)).unwrap_or(usize::MAX);
    let sc = sc_i as u64;
    match compute_keypath_shard(&c.heap, kp, plen, sc) {
        Ok(idx) => Word::int(idx as i64),
        Err(err) => error_atom(&err),
    }
}

/// Enumerates canonical sorted keypath strings of every entry in a collection
/// (`PMap`, `PSet`, `PVec`, `Array`, `PamSeq`, or finite `Range`), returning a
/// newly owned `PVec` of `Utf8String` ropes (`RC = 1`).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `coll` must be a live word from `ctx`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_keypath_entries(
    ctx: *mut RtContext,
    invalid_atom: u32,
    coll_tag: u64,
    coll_payload: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and borrowed `coll` split into `(tag, payload)`.
    let (Some(c), coll) = (unsafe { ctx_mut(ctx) }, unsafe {
        Word::from_raw_parts(coll_tag, coll_payload)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if is_user_atom(&c.heap, coll) {
        return match c.heap.inc_rc_inner(coll) {
            Ok(()) => coll,
            Err(err) => error_atom(&err),
        };
    }
    let paths = match collect_keypath_entries(&c.heap, coll) {
        Ok(ps) => ps,
        Err(crate::heap::RtError::InvalidRange { .. }) => {
            let sym = if invalid_atom == 0 {
                builtin_atom::INVALID_LIMIT
            } else {
                invalid_atom
            };
            return Word::atom(sym);
        }
        Err(err) => return error_atom(&err),
    };
    let mut words = Vec::with_capacity(paths.len());
    let out = (|| {
        for p in paths {
            words.push(c.heap.alloc_rope_str(&p)?);
        }
        c.heap.alloc_pvec_inner(&words)
    })();
    for w in words {
        let _ = c.heap.dec_rc_inner(w);
    }
    out.unwrap_or_else(|e| error_atom(&e))
}
