//! C-ABI runtime shims for failure-atom payloads, closure allocations, batch drops,
//! and raw `Bytes` constants over [`zed_rt::RtContext`].

use zed_rt::{RtContext, RtError, Word, builtin_atom, tag};

use crate::abi_map::{AtomTable, INTERNAL_BYTES_TAG, INTERNAL_MULTI_PAYLOAD_TAG, INTERNAL_RAT_TAG};
use crate::rt_shims::{
    atoms_ref, ctx_mut, ctx_ref, or_atom, release_items, slice_from_raw, user_atom_id_of,
};

/// Encodes an atom with `0`, `1`, or `>= 2` payload words, preserving multi-element
/// arity distinct from a single tuple payload via [`INTERNAL_MULTI_PAYLOAD_TAG`].
///
/// # Safety
/// Every heap pointer in `items` must point to a live object owned by `ctx.heap`.
#[expect(unsafe_code, reason = "unsafe-contract raw Word atom payload encoder")]
pub unsafe fn encode_atom_payload(
    ctx: &mut RtContext,
    atom_id: u32,
    items: &[Word],
) -> Result<Word, RtError> {
    // SAFETY: Caller guarantees every heap word in `items` belongs to `ctx.heap`.
    unsafe {
        match items {
            [] => Ok(Word::atom(atom_id)),
            [single] => ctx.heap.alloc_atom_payload(atom_id, *single),
            many => {
                let tup = ctx.heap.alloc_tuple(many)?;
                let marker = match ctx.heap.alloc_atom_payload(INTERNAL_MULTI_PAYLOAD_TAG, tup) {
                    Ok(m) => {
                        let _ = ctx.heap.dec_rc(tup);
                        m
                    }
                    Err(err) => {
                        let _ = ctx.heap.dec_rc(tup);
                        return Err(err);
                    }
                };
                let out = ctx.heap.alloc_atom_payload(atom_id, marker);
                let _ = ctx.heap.dec_rc(marker);
                out
            }
        }
    }
}

/// Decodes a bare, single-payload, or multi-payload user atom into `(atom_id, payloads)`
/// without altering reference counts.
///
/// # Safety
/// If `word.is_heap_ptr()`, `word` must point to a live object owned by `ctx.heap`.
#[expect(unsafe_code, reason = "unsafe-contract raw Word atom payload decoder")]
#[must_use]
pub unsafe fn decode_atom_payload(ctx: &RtContext, word: Word) -> Option<(u32, Vec<Word>)> {
    if let Some(id) = word.as_atom() {
        return Some((id, Vec::new()));
    }
    // SAFETY: Caller guarantees `word` is a live heap word in `ctx.heap`.
    unsafe {
        let id = user_atom_id_of(ctx, word)?;
        let (_, pay) = ctx.heap.atom_payload_parts(word).ok()?;
        if let Ok((INTERNAL_MULTI_PAYLOAD_TAG, inner)) = ctx.heap.atom_payload_parts(pay)
            && let Ok(items) = ctx.heap.tuple_items(inner)
        {
            return Some((id, items.to_vec()));
        }
        Some((id, vec![pay]))
    }
}

/// Allocates a payload-bearing atom consuming owned `items[0..len]`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for owned-move atom wrapping")]
pub(crate) unsafe extern "C" fn zed_jit_atom_wrap_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    atom_id: u32,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and `(ptr, len)` owned words.
    unsafe {
        let at = atoms_ref(atoms);
        let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(at.type_mismatch);
        };
        let out = or_atom(encode_atom_payload(c, atom_id, items), at.alloc_failed);
        release_items(c, items);
        out
    }
}

/// Reuses `old` in place via [`zed_rt::RtHeap::atom_payload_or_reuse`] when wrapping a single payload.
#[expect(unsafe_code, reason = "C-ABI JIT shim for Perceus AtomPayload reuse")]
pub(crate) unsafe extern "C" fn zed_jit_atom_wrap_reuse_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    old_tag: u64,
    old_payload: u64,
    atom_id: u32,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, live `old`, and `(ptr, len)` owned words.
    unsafe {
        let at = atoms_ref(atoms);
        let old = Word::from_raw_parts(old_tag, old_payload);
        let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(at.type_mismatch);
        };
        let out = match items {
            [single] => match c.heap.atom_payload_or_reuse(old, atom_id, *single) {
                Ok(w) => w,
                Err(_) => {
                    let _ = c.heap.dec_rc(old);
                    Word::atom(at.alloc_failed)
                }
            },
            _ => {
                let _ = c.heap.dec_rc(old);
                return zed_jit_atom_wrap_owned(ctx, atoms, atom_id, ptr, len);
            }
        };
        release_items(c, items);
        out
    }
}

/// Extracts the bare tag atom from a bare or payload-bearing atom.
#[expect(unsafe_code, reason = "C-ABI JIT shim for AtomTag extraction")]
pub(crate) unsafe extern "C" fn zed_jit_atom_tag(
    ctx: *const RtContext,
    atoms: *const AtomTable,
    w_tag: u64,
    w_payload: u64,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and live `word`.
    unsafe {
        let word = Word::from_raw_parts(w_tag, w_payload);
        let (Some(c), at) = (ctx_ref(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        user_atom_id_of(c, word).map_or_else(|| Word::atom(at.type_mismatch), Word::atom)
    }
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
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and live `word`.
    unsafe {
        let word = Word::from_raw_parts(w_tag, w_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        match c.heap.atom_payload_parts(word) {
            Ok((id, payload))
                if !matches!(
                    id,
                    INTERNAL_RAT_TAG | INTERNAL_BYTES_TAG | INTERNAL_MULTI_PAYLOAD_TAG
                ) =>
            {
                let target = match c.heap.atom_payload_parts(payload) {
                    Ok((INTERNAL_MULTI_PAYLOAD_TAG, inner)) => inner,
                    _ => payload,
                };
                let _ = c.heap.inc_rc(target);
                target
            }
            _ => Word::atom(at.type_mismatch),
        }
    }
}

/// Translates `zed_rt::builtin_atom::*` IDs returned by `zed_rt_port_*` into `atoms`.
#[expect(unsafe_code, reason = "C-ABI port builtin-atom translator")]
pub(crate) unsafe extern "C" fn zed_jit_translate_port_word(
    atoms: *const AtomTable,
    w_tag: u64,
    w_payload: u64,
) -> Word {
    if w_tag != tag::ATOM {
        // SAFETY: Forwarding non-atom C-ABI Word returned by `zed_rt_port_*`.
        return unsafe { Word::from_raw_parts(w_tag, w_payload) };
    }
    // SAFETY: Caller passes a valid aligned `*const AtomTable` (or null -> DEFAULT_ATOMS).
    let at = unsafe { atoms_ref(atoms) };
    let mapped = match w_payload as u32 {
        builtin_atom::DIV_BY_ZERO => at.div_by_zero,
        builtin_atom::INT_OVERFLOW => at.int_overflow,
        builtin_atom::OUT_OF_BOUNDS => at.out_of_bounds,
        builtin_atom::NOT_FOUND => at.not_found,
        builtin_atom::STACK_OVERFLOW => at.stack_overflow,
        builtin_atom::TYPE_MISMATCH => at.type_mismatch,
        builtin_atom::ALLOC_FAILED => at.alloc_failed,
        builtin_atom::INVALID_UTF8 => at.invalid_utf8,
        builtin_atom::ARITY_MISMATCH => at.arity_mismatch,
        builtin_atom::TIMEOUT => at.timeout,
        builtin_atom::PERMISSION_DENIED => at.permission_denied,
        builtin_atom::IO_ERROR => at.io_error,
        builtin_atom::REPLAY_MISMATCH => at.replay_mismatch,
        builtin_atom::INVALID_LIMIT => at.invalid_limit,
        other => other,
    };
    Word::atom(mapped)
}

/// Returns `1` iff `word` is a bare or payload atom carrying `atom_id`, else `0`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for AtomIs predicate")]
pub(crate) unsafe extern "C" fn zed_jit_atom_is(
    ctx: *const RtContext,
    w_tag: u64,
    w_payload: u64,
    atom_id: u32,
) -> u8 {
    // SAFETY: JIT caller provides valid `ctx` and live `word`.
    unsafe {
        let word = Word::from_raw_parts(w_tag, w_payload);
        ctx_ref(ctx).map_or(0, |c| u8::from(user_atom_id_of(c, word) == Some(atom_id)))
    }
}

/// Returns `atom_id as i64` when `word` is a user/failure atom, or `-1` otherwise.
#[expect(unsafe_code, reason = "C-ABI JIT shim for ElseHandle dispatch")]
pub(crate) unsafe extern "C" fn zed_jit_user_atom_id(
    ctx: *const RtContext,
    w_tag: u64,
    w_payload: u64,
) -> i64 {
    // SAFETY: JIT caller provides valid `ctx` and live `word`.
    unsafe {
        let word = Word::from_raw_parts(w_tag, w_payload);
        ctx_ref(ctx)
            .and_then(|c| user_atom_id_of(c, word))
            .map_or(-1, i64::from)
    }
}

/// Allocates a closure consuming owned capture words in `caps[0..len]`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for owned-move closure allocation"
)]
pub(crate) unsafe extern "C" fn zed_jit_closure_new_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    fn_ptr: usize,
    arity: u16,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and `(ptr, len)` owned capture slice.
    unsafe {
        let at = atoms_ref(atoms);
        let (Some(c), Some(caps)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(at.type_mismatch);
        };
        let out = or_atom(c.heap.alloc_closure(fn_ptr, arity, caps), at.alloc_failed);
        release_items(c, caps);
        out
    }
}

/// Replaces `old` with a newly constructed closure consuming `old` and `caps`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for closure reuse/allocation")]
pub(crate) unsafe extern "C" fn zed_jit_closure_reuse_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    old_tag: u64,
    old_payload: u64,
    fn_ptr: usize,
    arity: u16,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, live `old`, and `(ptr, len)` capture slice.
    unsafe {
        let at = atoms_ref(atoms);
        let old = Word::from_raw_parts(old_tag, old_payload);
        let (Some(c), Some(caps)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(at.type_mismatch);
        };
        let out = or_atom(c.heap.alloc_closure(fn_ptr, arity, caps), at.alloc_failed);
        let _ = c.heap.dec_rc(old);
        release_items(c, caps);
        out
    }
}

/// Drops `len` owned words stored in a contiguous slice (used on arity-mismatch cleanup).
#[expect(unsafe_code, reason = "C-ABI JIT shim for batch owned-word release")]
pub(crate) unsafe extern "C" fn zed_jit_drop_words(
    ctx: *mut RtContext,
    ptr: *const Word,
    len: usize,
) {
    // SAFETY: JIT caller provides valid `ctx` and `(ptr, len)` owned word slice.
    unsafe {
        if let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) {
            release_items(c, items);
        }
    }
}

/// Materializes a UTF-8 string constant using the module's shifted [`AtomTable`].
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for UTF-8 string constant allocation"
)]
pub(crate) unsafe extern "C" fn zed_jit_const_str(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ptr: *const u8,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and pinned UTF-8 byte buffer.
    unsafe {
        let at = atoms_ref(atoms);
        let (Some(c), Some(raw)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(at.type_mismatch);
        };
        let Ok(text) = std::str::from_utf8(raw) else {
            return Word::atom(at.invalid_utf8);
        };
        or_atom(c.heap.alloc_rope_str(text), at.alloc_failed)
    }
}

/// Materializes a raw `Bytes` constant as a zero-copy [`zed_rt::ObjTag::BytesSlice`].
#[expect(unsafe_code, reason = "C-ABI JIT shim for Bytes constant allocation")]
pub(crate) unsafe extern "C" fn zed_jit_const_bytes(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ptr: *const u8,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and pinned `(ptr, len)` byte buffer.
    unsafe {
        let at = atoms_ref(atoms);
        let (Some(c), Some(bytes)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(at.type_mismatch);
        };
        or_atom(c.heap.alloc_bytes(bytes), at.alloc_failed)
    }
}

fn unpack_record_pairs(items: &[Word]) -> Option<Vec<(u32, Word)>> {
    let (chunks, rem) = items.as_chunks::<2>();
    if !rem.is_empty() {
        return None;
    }
    let mut pairs = Vec::with_capacity(chunks.len());
    for &[tag_w, val_w] in chunks {
        pairs.push((tag_w.as_atom()?, val_w));
    }
    Some(pairs)
}

/// Allocates a sorted-field immutable record consuming owned `items[0..len]`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT shim for owned-move record allocation"
)]
pub(crate) unsafe extern "C" fn zed_jit_record_make_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and `(ptr, len)` owned word buffer.
    unsafe {
        let at = atoms_ref(atoms);
        let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(at.type_mismatch);
        };
        let out = match unpack_record_pairs(items) {
            Some(pairs) => or_atom(c.heap.alloc_record(&pairs), at.alloc_failed),
            None => Word::atom(at.type_mismatch),
        };
        release_items(c, items);
        out
    }
}

/// Reuses `old` in place via Perceus for a record allocation consuming `old` and `items`.
#[expect(unsafe_code, reason = "C-ABI JIT shim for Perceus record reuse")]
pub(crate) unsafe extern "C" fn zed_jit_record_make_reuse_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    old_tag: u64,
    old_payload: u64,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, live `old`, and `(ptr, len)` owned words.
    unsafe {
        let at = atoms_ref(atoms);
        let old = Word::from_raw_parts(old_tag, old_payload);
        let (Some(c), Some(items)) = (ctx_mut(ctx), slice_from_raw(ptr, len)) else {
            return Word::atom(at.type_mismatch);
        };
        let out = match unpack_record_pairs(items) {
            Some(pairs) => match c.heap.record_alloc_or_reuse(old, &pairs) {
                Ok(w) => w,
                Err(_) => {
                    let _ = c.heap.dec_rc(old);
                    Word::atom(at.alloc_failed)
                }
            },
            None => {
                let _ = c.heap.dec_rc(old);
                Word::atom(at.type_mismatch)
            }
        };
        release_items(c, items);
        out
    }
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
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and live `word`.
    unsafe {
        let word = Word::from_raw_parts(w_tag, w_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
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
    // SAFETY: JIT caller provides valid `ctx`, `atoms`, and live `base`/`val`.
    unsafe {
        let base = Word::from_raw_parts(b_tag, b_payload);
        let val = Word::from_raw_parts(v_tag, v_payload);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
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
}
