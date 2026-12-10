//! C-ABI (`extern "C"`) runtime entrypoints for transactional
//! [`crate::store::Store`] and [`crate::store::StoreTxn`] (`R5-01a/resilience`).

use crate::abi::{ctx_mut, error_atom};
use crate::abi_ports::budgeted_rope_string;
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

pub(crate) fn decode_u64(w: Word) -> Result<u64, Word> {
    let n = w.as_int().ok_or(Word::atom(builtin_atom::TYPE_MISMATCH))?;
    u64::try_from(n).map_err(|_| Word::atom(builtin_atom::INVALID_LIMIT))
}

pub(crate) fn u64_to_word(v: u64) -> Word {
    i64::try_from(v).map_or(Word::atom(builtin_atom::INT_OVERFLOW), Word::int)
}

/// Opens a transactional KV [`crate::store::Store`] starting at `init_gen` (`-1` selects `u64::MAX`
/// to exercise fail-closed `checked_add` generation overflow).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI transactional store open entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_store_new(ctx: *mut RtContext, init_gen: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let start_gen = if init_gen.is_unit() {
        0u64
    } else if let Some(n) = init_gen.as_int() {
        if n == -1 {
            u64::MAX
        } else if let Ok(v) = u64::try_from(n) {
            v
        } else {
            return Word::atom(builtin_atom::INVALID_LIMIT);
        }
    } else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.stores_mut().open_store(start_gen) {
        Ok(id) => u64_to_word(id),
        Err(ref err) => err.to_atom_word(),
    }
}

/// Begins a generation-stamped [`crate::store::StoreTxn`] on `store_id`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI store transaction begin entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_store_begin(ctx: *mut RtContext, store_id: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let sid = match decode_u64(store_id) {
        Ok(v) => v,
        Err(atom) => return atom,
    };
    match c.stores_mut().begin(sid) {
        Ok(tid) => u64_to_word(tid),
        Err(ref err) => err.to_atom_word(),
    }
}

/// Reads `key` from open transaction `txn_id` on `store_id` (pinned `base_gen` snapshot + staged writes).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`]; `key` must be a live word.
#[expect(unsafe_code, reason = "C-ABI store transaction get entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_store_get(
    ctx: *mut RtContext,
    store_t: u64,
    store_p: u64,
    txn_t: u64,
    txn_p: u64,
    key_t: u64,
    key_p: u64,
) -> Word {
    // SAFETY: Caller passes valid boxed Word raw parts belonging to `ctx`.
    let (store_id, txn_id, key) = unsafe {
        (
            Word::from_raw_parts(store_t, store_p),
            Word::from_raw_parts(txn_t, txn_p),
            Word::from_raw_parts(key_t, key_p),
        )
    };
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let (Ok(sid), Ok(tid)) = (decode_u64(store_id), decode_u64(txn_id)) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let key_s = match budgeted_rope_string(c, key) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    let val = match c.stores_mut().get(sid, tid, &key_s) {
        Ok(v) => v,
        Err(ref err) => return err.to_atom_word(),
    };
    match c.heap.alloc_rope_str(&val) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Stages an insert/update `(key, value)` inside open transaction `txn_id`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`]; `key`/`val` must be live.
#[expect(unsafe_code, reason = "C-ABI store transaction put entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_store_put(
    ctx: *mut RtContext,
    store_t: u64,
    store_p: u64,
    txn_t: u64,
    txn_p: u64,
    key_t: u64,
    key_p: u64,
    val_t: u64,
    val_p: u64,
) -> Word {
    // SAFETY: Caller passes valid boxed Word raw parts belonging to `ctx`.
    let (store_id, txn_id, key, val) = unsafe {
        (
            Word::from_raw_parts(store_t, store_p),
            Word::from_raw_parts(txn_t, txn_p),
            Word::from_raw_parts(key_t, key_p),
            Word::from_raw_parts(val_t, val_p),
        )
    };
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let (Ok(sid), Ok(tid)) = (decode_u64(store_id), decode_u64(txn_id)) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let key_s = match budgeted_rope_string(c, key) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    let val_s = match budgeted_rope_string(c, val) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    match c.stores_mut().put(sid, tid, &key_s, &val_s) {
        Ok(()) => Word::atom(builtin_atom::OK),
        Err(ref err) => err.to_atom_word(),
    }
}

/// Stages a deletion for `key` inside open transaction `txn_id`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`]; `key` must be live.
#[expect(unsafe_code, reason = "C-ABI store transaction delete entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_store_delete(
    ctx: *mut RtContext,
    store_t: u64,
    store_p: u64,
    txn_t: u64,
    txn_p: u64,
    key_t: u64,
    key_p: u64,
) -> Word {
    // SAFETY: Caller passes valid boxed Word raw parts belonging to `ctx`.
    let (store_id, txn_id, key) = unsafe {
        (
            Word::from_raw_parts(store_t, store_p),
            Word::from_raw_parts(txn_t, txn_p),
            Word::from_raw_parts(key_t, key_p),
        )
    };
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let (Ok(sid), Ok(tid)) = (decode_u64(store_id), decode_u64(txn_id)) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let key_s = match budgeted_rope_string(c, key) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    match c.stores_mut().delete(sid, tid, &key_s) {
        Ok(()) => Word::atom(builtin_atom::OK),
        Err(ref err) => err.to_atom_word(),
    }
}

/// Atomically commits `txn_id` on `store_id`, returning the new generation or `#collision`/`#intOverflow`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI store transaction commit entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_store_commit(
    ctx: *mut RtContext,
    store_id: Word,
    txn_id: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let (Ok(sid), Ok(tid)) = (decode_u64(store_id), decode_u64(txn_id)) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.stores_mut().commit(sid, tid) {
        Ok(gen_val) => u64_to_word(gen_val),
        Err(ref err) => err.to_atom_word(),
    }
}

/// Explicitly rolls back `txn_id` on `store_id`, discarding staged writes.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI store transaction rollback entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_store_rollback(
    ctx: *mut RtContext,
    store_id: Word,
    txn_id: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let (Ok(sid), Ok(tid)) = (decode_u64(store_id), decode_u64(txn_id)) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.stores_mut().rollback(sid, tid) {
        Ok(()) => Word::atom(builtin_atom::OK),
        Err(ref err) => err.to_atom_word(),
    }
}

/// Returns the current commit generation of `store_id`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI store generation query entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_store_gen(ctx: *mut RtContext, store_id: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let sid = match decode_u64(store_id) {
        Ok(v) => v,
        Err(atom) => return atom,
    };
    match c.stores_mut().generation(sid) {
        Ok(gen_val) => u64_to_word(gen_val),
        Err(ref err) => err.to_atom_word(),
    }
}
