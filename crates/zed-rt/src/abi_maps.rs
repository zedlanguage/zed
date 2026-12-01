//! C-ABI (`extern "C"`) runtime entrypoints for canonical persistent ordered maps
//! (`ObjTag::PMap`) and sets (`ObjTag::PSet`).

use crate::abi::{ctx_mut, ctx_ref, error_atom};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

/// Allocates an empty canonical persistent `Map(K, V)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI empty PMap constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_empty(ctx: *mut RtContext) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.alloc_pmap_empty() {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the cardinality of a `PMap`, or `-1` on error.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI PMap length query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_len(ctx: *const RtContext, map: Word) -> i64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap
        .pmap_len_inner(map)
        .ok()
        .and_then(|n| i64::try_from(n).ok())
        .unwrap_or(-1)
}

/// Looks up `key` in `map`, returning the mapped value or `#notFound` / error atom.
///
/// Returns a **borrowed (unretained)** [`Word`] valid only while `map` remains live;
/// callers keeping a mapped heap value past `map`'s release must retain it via `zed_rt_inc_rc`.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer, and the returned borrowed
/// [`Word`] must not be dereferenced after `map` is freed unless retained first.
#[expect(unsafe_code, reason = "C-ABI PMap lookup")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_get(ctx: *const RtContext, map: Word, key: Word) -> Word {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pmap_get_inner(map, key) {
        Ok(Some(v)) => v,
        Ok(None) => Word::atom(builtin_atom::NOT_FOUND),
        Err(ref err) => error_atom(err),
    }
}

/// Tests whether `map` contains `key` (`1` = true, `0` = false, `-1` = error).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI PMap membership query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_contains(ctx: *const RtContext, map: Word, key: Word) -> i32 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap.pmap_contains_inner(map, key).map_or(-1, i32::from)
}

/// Inserts or updates `(key, val)` in `old` with Perceus in-place reuse.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` transfers one owned reference on `Ok`.
#[expect(unsafe_code, reason = "C-ABI PMap Perceus insert")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_insert(
    ctx: *mut RtContext,
    old: Word,
    key: Word,
    val: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pmap_insert_inner(old, key, val) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Removes `key` from `old` with Perceus in-place reuse, returning the updated map.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` transfers one owned reference on `Ok`.
#[expect(unsafe_code, reason = "C-ABI PMap Perceus remove")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_remove(ctx: *mut RtContext, old: Word, key: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pmap_remove_inner(old, key) {
        Ok((new_map, removed)) => {
            if let Some(v) = removed {
                let _ = c.heap.dec_rc_inner(v);
            }
            new_map
        }
        Err(ref err) => error_atom(err),
    }
}

/// Computes canonical union of two `PMap`s (`b` overrides `a` on duplicate keys).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI PMap union")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_union(ctx: *mut RtContext, a: Word, b: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pmap_union_inner(a, b) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Computes canonical intersection of two `PMap`s (`a`'s value retained).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI PMap intersection")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_intersect(ctx: *mut RtContext, a: Word, b: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pmap_intersect_inner(a, b) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Computes canonical difference `a \ b` of two `PMap`s.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI PMap difference")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_diff(ctx: *mut RtContext, a: Word, b: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pmap_diff_inner(a, b) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Allocates an empty canonical persistent `Set(T)`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI empty PSet constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_empty(ctx: *mut RtContext) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.alloc_pset_empty() {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Returns the cardinality of a `PSet`, or `-1` on error.
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI PSet length query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_len(ctx: *const RtContext, set: Word) -> i64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap
        .pset_len_inner(set)
        .ok()
        .and_then(|n| i64::try_from(n).ok())
        .unwrap_or(-1)
}

/// Tests whether `set` contains `item` (`1` = true, `0` = false, `-1` = error).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI PSet membership query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_contains(ctx: *const RtContext, set: Word, item: Word) -> i32 {
    // SAFETY: Forwarded to `ctx_ref` with caller's validity precondition.
    let Some(c) = (unsafe { ctx_ref(ctx) }) else {
        return -1;
    };
    c.heap.pset_contains_inner(set, item).map_or(-1, i32::from)
}

/// Inserts `item` into `old` with Perceus in-place reuse.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` transfers one owned reference on `Ok`.
#[expect(unsafe_code, reason = "C-ABI PSet Perceus insert")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_insert(ctx: *mut RtContext, old: Word, item: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pset_insert_inner(old, item) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Removes `item` from `old` with Perceus in-place reuse.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `old` transfers one owned reference on `Ok`.
#[expect(unsafe_code, reason = "C-ABI PSet Perceus remove")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_remove(ctx: *mut RtContext, old: Word, item: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pset_remove_inner(old, item) {
        Ok((new_set, _)) => new_set,
        Err(ref err) => error_atom(err),
    }
}

/// Computes canonical set union `a ∪ b`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI PSet union")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_union(ctx: *mut RtContext, a: Word, b: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pset_union_inner(a, b) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Computes canonical set intersection `a ∩ b`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI PSet intersection")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_intersect(ctx: *mut RtContext, a: Word, b: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pset_intersect_inner(a, b) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Computes canonical set difference `a \ b`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI PSet difference")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pset_diff(ctx: *mut RtContext, a: Word, b: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.pset_diff_inner(a, b) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}
