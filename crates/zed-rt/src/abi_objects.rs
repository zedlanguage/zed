//! C-ABI (`extern "C"`) runtime entrypoints for tuples, arrays, failure atom payloads,
//! and closures.

use crate::abi::{ctx_mut, ctx_ref, error_atom, slice_from_raw};
use crate::record::RecordField;
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

/// Allocates an immutable tuple from `(ptr, len)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; when `len > 0`, `ptr` must point
/// to `len` initialized [`Word`] values belonging to `ctx`.
#[expect(unsafe_code, reason = "C-ABI tuple constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_tuple_new(
    ctx: *mut RtContext,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: `ctx` and `(ptr, len)` satisfy C-ABI caller preconditions.
    let (Some(c), Some(items)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.alloc_tuple_inner(items) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the element count of a tuple, or `-1` on error.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI tuple length query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_tuple_len(ctx: *const RtContext, word: Word) -> i64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap
        .tuple_items_inner(word)
        .ok()
        .and_then(|s| i64::try_from(s.len()).ok())
        .unwrap_or(-1)
}

/// Reads element `idx` of a tuple (returns error atom if out of bounds or wrong tag).
///
/// Returns a **borrowed (unretained)** [`Word`] valid only while `word` remains live;
/// callers keeping a heap element past `word`'s release must retain it via `zed_rt_inc_rc`.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer, and the returned borrowed
/// [`Word`] must not be dereferenced after `word` is freed unless retained first.
#[expect(unsafe_code, reason = "C-ABI tuple element lookup")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_tuple_get(ctx: *const RtContext, word: Word, idx: usize) -> Word {
    // SAFETY: Forwarded to `ctx_ref` with caller's context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.tuple_get_inner(word, idx) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Updates tuple element `idx`, reusing `old` in place via Perceus when unique.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` and `val` must be live words
/// from `ctx` with one owned reference transferred for `old`.
#[expect(unsafe_code, reason = "C-ABI Perceus tuple update entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_tuple_set_reuse(
    ctx: *mut RtContext,
    old: Word,
    idx: usize,
    val: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.tuple_set_or_reuse_inner(old, idx, val) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Allocates a flat array from `(ptr, len)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; when `len > 0`, `ptr` must point
/// to `len` initialized [`Word`] values belonging to `ctx`.
#[expect(unsafe_code, reason = "C-ABI array constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_array_new(
    ctx: *mut RtContext,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: `ctx` and `(ptr, len)` satisfy C-ABI caller preconditions.
    let (Some(c), Some(items)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.alloc_array_inner(items) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the element count of a flat array, or `-1` on error.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI array length query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_array_len(ctx: *const RtContext, word: Word) -> i64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap
        .array_items_inner(word)
        .ok()
        .and_then(|s| i64::try_from(s.len()).ok())
        .unwrap_or(-1)
}

/// Reads element `idx` of an array (returns error atom if out of bounds or wrong tag).
///
/// Returns a **borrowed (unretained)** [`Word`] valid only while `word` remains live;
/// callers keeping a heap element past `word`'s release must retain it via `zed_rt_inc_rc`.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer, and the returned borrowed
/// [`Word`] must not be dereferenced after `word` is freed unless retained first.
#[expect(unsafe_code, reason = "C-ABI array element lookup")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_array_get(ctx: *const RtContext, word: Word, idx: usize) -> Word {
    // SAFETY: Forwarded to `ctx_ref` with caller's context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.array_get_inner(word, idx) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Updates array element `idx`, reusing `old` in place via Perceus when unique.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` and `val` must be live words
/// from `ctx` with one owned reference transferred for `old`.
#[expect(unsafe_code, reason = "C-ABI Perceus array update entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_array_set_reuse(
    ctx: *mut RtContext,
    old: Word,
    idx: usize,
    val: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.array_set_or_reuse_inner(old, idx, val) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Allocates a tagged failure/variant atom carrying one payload [`Word`].
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `payload` must be a live word from `ctx`.
#[expect(unsafe_code, reason = "C-ABI atom payload constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_atom_payload_new(
    ctx: *mut RtContext,
    atom_id: u32,
    payload: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.alloc_atom_payload_inner(atom_id, payload) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the atom ID of an `AtomPayload` (or bare `Atom`), or `0` on error.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI atom tag query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_atom_payload_tag(ctx: *const RtContext, word: Word) -> u32 {
    if let Some(id) = word.as_atom() {
        return id;
    }
    // SAFETY: Forwarded to `ctx_ref` with caller's context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return 0;
    };
    c.heap
        .atom_payload_parts_inner(word)
        .map_or(0, |(id, _)| id)
}

/// Returns the payload [`Word`] of an `AtomPayload`, or `#typeMismatch`.
///
/// Returns a **borrowed (unretained)** [`Word`] valid only while `word` remains live;
/// callers keeping a heap payload past `word`'s release must retain it via `zed_rt_inc_rc`.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer, and the returned borrowed
/// [`Word`] must not be dereferenced after `word` is freed unless retained first.
#[expect(unsafe_code, reason = "C-ABI atom payload getter")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_atom_payload_get(ctx: *const RtContext, word: Word) -> Word {
    // SAFETY: Forwarded to `ctx_ref` with caller's context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.atom_payload_parts_inner(word) {
        Ok((_, payload)) => payload,
        Err(ref err) => error_atom(err),
    }
}

/// Allocates a closure with `fn_ptr`, `arity`, and captured `(captures_ptr, captures_len)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; when `captures_len > 0`, `captures_ptr`
/// must point to `captures_len` initialized [`Word`] values belonging to `ctx`.
#[expect(unsafe_code, reason = "C-ABI closure constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_closure_new(
    ctx: *mut RtContext,
    fn_ptr: usize,
    arity: u16,
    captures_ptr: *const Word,
    captures_len: usize,
) -> Word {
    // SAFETY: `ctx` and `(captures_ptr, captures_len)` satisfy C-ABI caller preconditions.
    let (Some(c), Some(caps)) = (unsafe { ctx_mut(ctx) }, unsafe {
        slice_from_raw(captures_ptr, captures_len)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.alloc_closure_inner(fn_ptr, arity, caps) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the function pointer of a closure, or `0` on error.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI closure fn_ptr getter")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_closure_fn_ptr(ctx: *const RtContext, word: Word) -> usize {
    // SAFETY: Forwarded to `ctx_ref` with caller's context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return 0;
    };
    c.heap.closure_info_inner(word).map_or(0, |(ptr, _, _)| ptr)
}

/// Returns the arity of a closure, or `u16::MAX` on error.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI closure arity getter")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_closure_arity(ctx: *const RtContext, word: Word) -> u16 {
    // SAFETY: Forwarded to `ctx_ref` with caller's context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return u16::MAX;
    };
    c.heap
        .closure_info_inner(word)
        .map_or(u16::MAX, |(_, arity, _)| arity)
}

/// Reads captured slot `idx` of a closure, or returns an error atom.
///
/// Returns a **borrowed (unretained)** [`Word`] valid only while `word` remains live;
/// callers keeping a captured heap value past `word`'s release must retain it via `zed_rt_inc_rc`.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer, and the returned borrowed
/// [`Word`] must not be dereferenced after `word` is freed unless retained first.
#[expect(unsafe_code, reason = "C-ABI closure capture lookup")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_closure_capture(
    ctx: *const RtContext,
    word: Word,
    idx: usize,
) -> Word {
    // SAFETY: Forwarded to `ctx_ref` with caller's context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.closure_info_inner(word) {
        Ok((_, _, caps)) => caps
            .get(idx)
            .copied()
            .unwrap_or_else(|| Word::atom(builtin_atom::OUT_OF_BOUNDS)),
        Err(ref err) => error_atom(err),
    }
}

/// Allocates an immutable sorted-field record from `(fields_ptr, len)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; when `len > 0`, `fields_ptr` must
/// point to `len` initialized [`RecordField`] entries whose values belong to `ctx`.
#[expect(unsafe_code, reason = "C-ABI record constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_record_new(
    ctx: *mut RtContext,
    fields_ptr: *const RecordField,
    len: usize,
) -> Word {
    // SAFETY: `ctx` and `(fields_ptr, len)` satisfy C-ABI caller preconditions.
    let (Some(c), Some(fields)) = (unsafe { ctx_mut(ctx) }, unsafe {
        slice_from_raw(fields_ptr, len)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let tmp_bytes = fields
        .len()
        .saturating_mul(std::mem::size_of::<(u32, Word)>());
    if let Err(ref err) = c.heap.check_budget(tmp_bytes) {
        return error_atom(err);
    }
    let pairs: Vec<(u32, Word)> = fields.iter().map(|f| (f.key, f.value)).collect();
    match c.heap.alloc_record_inner(&pairs) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Reads field `field_id` of a record in `O(log F)`, or returns an error atom.
///
/// Returns a **borrowed (unretained)** [`Word`] valid only while `word` remains live;
/// callers keeping a heap field value past `word`'s release must retain it via `zed_rt_inc_rc`.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer, and the returned borrowed
/// [`Word`] must not be dereferenced after `word` is freed unless retained first.
#[expect(unsafe_code, reason = "C-ABI record field lookup")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_record_get(
    ctx: *const RtContext,
    word: Word,
    field_id: u32,
) -> Word {
    // SAFETY: Forwarded to `ctx_ref` with caller's context precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.record_get_inner(word, field_id) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Updates or inserts `field_id` in a record, reusing `old` in place via Perceus
/// when `old` is uniquely owned and `field_id` already exists.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` and `val` must be live words
/// from `ctx` with one owned reference transferred for `old`.
#[expect(unsafe_code, reason = "C-ABI Perceus record update entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_record_with(
    ctx: *mut RtContext,
    old: Word,
    field_id: u32,
    val: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.record_with_or_reuse_inner(old, field_id, val) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}
