//! C-ABI runtime shims for failure-atom payloads, closure allocations, batch drops,
//! and raw `Bytes` constants over [`zed_rt::RtContext`].

use zed_rt::{RtContext, RtError, Word, builtin_atom};

use crate::abi_map::{AtomTable, INTERNAL_BYTES_TAG, INTERNAL_RAT_TAG};
use crate::rt_shims::{
    atoms_ref, ctx_mut, ctx_ref, or_alloc_failed, release_items, slice_from_raw, user_atom_id_of,
};

/// Allocates a payload-bearing atom consuming owned `items[0..len]`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for owned-move atom wrapping")]
pub(crate) unsafe extern "C" fn zed_jit_atom_wrap_owned(
    ctx: *mut RtContext,
    atom_id: u32,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx` and `(ptr, len)` word buffer.
    let (Some(c), Some(items)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let out = match items {
        [] => Word::atom(atom_id),
        [single] => or_alloc_failed(c.heap.alloc_atom_payload(atom_id, *single)),
        many => match c.heap.alloc_tuple(many) {
            Ok(tup) => {
                let res = or_alloc_failed(c.heap.alloc_atom_payload(atom_id, tup));
                let _ = c.heap.dec_rc(tup);
                res
            }
            Err(_) => Word::atom(builtin_atom::ALLOC_FAILED),
        },
    };
    release_items(c, items);
    out
}

/// Reuses `old` in place via [`zed_rt::RtHeap::atom_payload_or_reuse`] when wrapping a single payload.
#[expect(unsafe_code, reason = "C-ABI JIT shim for Perceus AtomPayload reuse")]
pub(crate) unsafe extern "C" fn zed_jit_atom_wrap_reuse_owned(
    ctx: *mut RtContext,
    old_tag: u64,
    old_payload: u64,
    atom_id: u32,
    ptr: *const Word,
    len: usize,
) -> Word {
    let old = Word {
        tag: old_tag,
        payload: old_payload,
    };
    // SAFETY: JIT caller provides valid `ctx` and `(ptr, len)` word buffer.
    let (Some(c), Some(items)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let out = match items {
        [single] => match c.heap.atom_payload_or_reuse(old, atom_id, *single) {
            Ok(w) => w,
            Err(_) => {
                let _ = c.heap.dec_rc(old);
                Word::atom(builtin_atom::ALLOC_FAILED)
            }
        },
        _ => {
            let _ = c.heap.dec_rc(old);
            // SAFETY: Forwarding already-validated `ctx`, `ptr`, `len` after dropping `old`.
            return unsafe { zed_jit_atom_wrap_owned(ctx, atom_id, ptr, len) };
        }
    };
    release_items(c, items);
    out
}

/// Extracts the bare tag atom from a bare or payload-bearing atom.
#[expect(unsafe_code, reason = "C-ABI JIT shim for AtomTag extraction")]
pub(crate) unsafe extern "C" fn zed_jit_atom_tag(
    ctx: *const RtContext,
    atoms: *const AtomTable,
    w_tag: u64,
    w_payload: u64,
) -> Word {
    let word = Word {
        tag: w_tag,
        payload: w_payload,
    };
    // SAFETY: JIT caller provides valid `ctx` and `atoms`.
    let (Some(c), at) = (unsafe { ctx_ref(ctx) }, unsafe { atoms_ref(atoms) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    user_atom_id_of(c, word).map_or_else(|| Word::atom(at.type_mismatch), Word::atom)
}

/// Extracts and retains the payload of an `AtomPayload` word.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for retained AtomPayload extraction"
)]
pub(crate) unsafe extern "C" fn zed_jit_atom_payload_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    w_tag: u64,
    w_payload: u64,
) -> Word {
    let word = Word {
        tag: w_tag,
        payload: w_payload,
    };
    // SAFETY: JIT caller provides valid `ctx` and `atoms`.
    let (Some(c), at) = (unsafe { ctx_mut(ctx) }, unsafe { atoms_ref(atoms) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.atom_payload_parts(word) {
        Ok((id, payload)) if id != INTERNAL_RAT_TAG && id != INTERNAL_BYTES_TAG => {
            let _ = c.heap.inc_rc(payload);
            payload
        }
        _ => Word::atom(at.type_mismatch),
    }
}

/// Returns `1` iff `word` is a bare or payload atom carrying `atom_id`, else `0`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for AtomIs predicate")]
pub(crate) unsafe extern "C" fn zed_jit_atom_is(
    ctx: *const RtContext,
    w_tag: u64,
    w_payload: u64,
    atom_id: u32,
) -> u8 {
    let word = Word {
        tag: w_tag,
        payload: w_payload,
    };
    // SAFETY: JIT caller provides valid `ctx`.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return 0;
    };
    u8::from(user_atom_id_of(c, word) == Some(atom_id))
}

/// Returns `atom_id as i64` when `word` is a user/failure atom, or `-1` otherwise.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for ElseHandle user-atom dispatch"
)]
pub(crate) unsafe extern "C" fn zed_jit_user_atom_id(
    ctx: *const RtContext,
    w_tag: u64,
    w_payload: u64,
) -> i64 {
    let word = Word {
        tag: w_tag,
        payload: w_payload,
    };
    // SAFETY: JIT caller provides valid `ctx`.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    user_atom_id_of(c, word).map_or(-1, i64::from)
}

/// Allocates a closure consuming owned capture words in `caps[0..len]`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for owned-move closure allocation"
)]
pub(crate) unsafe extern "C" fn zed_jit_closure_new_owned(
    ctx: *mut RtContext,
    fn_ptr: usize,
    arity: u16,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx` and `(ptr, len)` capture slice.
    let (Some(c), Some(caps)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let out = or_alloc_failed(c.heap.alloc_closure(fn_ptr, arity, caps));
    release_items(c, caps);
    out
}

/// Replaces `old` with a newly constructed closure consuming `old` and `caps`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for closure reuse/allocation")]
pub(crate) unsafe extern "C" fn zed_jit_closure_reuse_owned(
    ctx: *mut RtContext,
    old_tag: u64,
    old_payload: u64,
    fn_ptr: usize,
    arity: u16,
    ptr: *const Word,
    len: usize,
) -> Word {
    let old = Word {
        tag: old_tag,
        payload: old_payload,
    };
    // SAFETY: JIT caller provides valid `ctx` and `(ptr, len)` capture slice.
    let (Some(c), Some(caps)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let out = or_alloc_failed(c.heap.alloc_closure(fn_ptr, arity, caps));
    let _ = c.heap.dec_rc(old);
    release_items(c, caps);
    out
}

/// Drops `len` owned words stored in a contiguous slice (used on arity-mismatch cleanup).
#[expect(unsafe_code, reason = "C-ABI JIT shim for batch owned-word release")]
pub(crate) unsafe extern "C" fn zed_jit_drop_words(
    ctx: *mut RtContext,
    ptr: *const Word,
    len: usize,
) {
    // SAFETY: JIT caller provides valid `ctx` and `(ptr, len)` word slice.
    if let (Some(c), Some(items)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) }) {
        release_items(c, items);
    }
}

/// Materializes a raw `Bytes` constant as an internal tagged `AtomPayload(INTERNAL_BYTES_TAG, Array)`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for Bytes constant allocation")]
pub(crate) unsafe extern "C" fn zed_jit_const_bytes(
    ctx: *mut RtContext,
    ptr: *const u8,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx` and pinned `(ptr, len)` byte buffer.
    let (Some(c), Some(bytes)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let words: Vec<Word> = bytes.iter().map(|&b| Word::int(i64::from(b))).collect();
    match c.heap.alloc_array(&words) {
        Ok(arr) => {
            let out = or_alloc_failed(c.heap.alloc_atom_payload(INTERNAL_BYTES_TAG, arr));
            let _ = c.heap.dec_rc(arr);
            out
        }
        Err(_) => Word::atom(builtin_atom::ALLOC_FAILED),
    }
}

fn unpack_record_pairs(items: &[Word]) -> Option<Vec<(u32, Word)>> {
    let (chunks, rem) = items.as_chunks::<2>();
    if !rem.is_empty() {
        return None;
    }
    let mut pairs = Vec::with_capacity(chunks.len());
    for &[tag_w, val_w] in chunks {
        let key = tag_w.as_atom()?;
        pairs.push((key, val_w));
    }
    Some(pairs)
}

/// Allocates a sorted-field immutable record from interleaved `[tag0, val0, ...]`
/// owned words, consuming all owned references in `items[0..len]`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for owned-move record allocation"
)]
pub(crate) unsafe extern "C" fn zed_jit_record_make_owned(
    ctx: *mut RtContext,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx` and `(ptr, len)` word buffer.
    let (Some(c), Some(items)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let out = match unpack_record_pairs(items) {
        Some(pairs) => or_alloc_failed(c.heap.alloc_record(&pairs)),
        None => Word::atom(builtin_atom::TYPE_MISMATCH),
    };
    release_items(c, items);
    out
}

/// Reuses `old` in place via Perceus for a record allocation when unique and
/// layout-compatible, consuming `old` and all owned words in `items[0..len]`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for Perceus record reuse")]
pub(crate) unsafe extern "C" fn zed_jit_record_make_reuse_owned(
    ctx: *mut RtContext,
    old_tag: u64,
    old_payload: u64,
    ptr: *const Word,
    len: usize,
) -> Word {
    let old = Word {
        tag: old_tag,
        payload: old_payload,
    };
    // SAFETY: JIT caller provides valid `ctx` and `(ptr, len)` word buffer.
    let (Some(c), Some(items)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let out = match unpack_record_pairs(items) {
        Some(pairs) => match c.heap.record_alloc_or_reuse(old, &pairs) {
            Ok(w) => w,
            Err(_) => {
                let _ = c.heap.dec_rc(old);
                Word::atom(builtin_atom::ALLOC_FAILED)
            }
        },
        None => {
            let _ = c.heap.dec_rc(old);
            Word::atom(builtin_atom::TYPE_MISMATCH)
        }
    };
    release_items(c, items);
    out
}

/// Projects record field `field_id` in `O(log F)` and retains the returned word
/// (bubbling user/failure atoms unchanged to match `zed-kernel`).
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for retained record field projection"
)]
pub(crate) unsafe extern "C" fn zed_jit_record_get_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    w_tag: u64,
    w_payload: u64,
    field_id: u32,
) -> Word {
    let word = Word {
        tag: w_tag,
        payload: w_payload,
    };
    // SAFETY: JIT caller provides valid `ctx` and `atoms`.
    let (Some(c), at) = (unsafe { ctx_mut(ctx) }, unsafe { atoms_ref(atoms) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if user_atom_id_of(c, word).is_some() {
        let _ = c.heap.inc_rc(word);
        return word;
    }
    match c.heap.record_get(word, field_id) {
        Ok(val) => {
            let _ = c.heap.inc_rc(val);
            val
        }
        Err(_) => Word::atom(at.type_mismatch),
    }
}

/// Functional record update (`base with { field_id = val }`), consuming owned
/// `base` and `val` and reusing `base` in place via Perceus when uniquely owned.
#[expect(unsafe_code, reason = "C-ABI JIT shim for owned-move record update")]
pub(crate) unsafe extern "C" fn zed_jit_record_with_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    b_tag: u64,
    b_payload: u64,
    field_id: u32,
    v_tag: u64,
    v_payload: u64,
) -> Word {
    let base = Word {
        tag: b_tag,
        payload: b_payload,
    };
    let val = Word {
        tag: v_tag,
        payload: v_payload,
    };
    // SAFETY: JIT caller provides valid `ctx` and `atoms`.
    let (Some(c), at) = (unsafe { ctx_mut(ctx) }, unsafe { atoms_ref(atoms) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if user_atom_id_of(c, base).is_some() {
        let _ = c.heap.dec_rc(val);
        return base;
    }
    match c.heap.record_with_or_reuse(base, field_id, val) {
        Ok(updated) => {
            let _ = c.heap.dec_rc(val);
            updated
        }
        Err(err) => {
            let _ = c.heap.dec_rc(base);
            let _ = c.heap.dec_rc(val);
            let atom = if matches!(err, RtError::OutOfMemory { .. }) {
                at.alloc_failed
            } else {
                at.type_mismatch
            };
            Word::atom(atom)
        }
    }
}
