//! Extended Phase-2 C-ABI (`extern "C"`) runtime entrypoints for `stdin` bytes,
//! `fs` (`exists`/`list`), structured `log`, and sandboxed `process` spawn
//! (`R5-01a/wire-ports-cabi`, `R5-01a/net-proc`).

use crate::abi::{ctx_mut, error_atom};
use crate::abi_ports::{admit_port, budgeted_rope_string, call_host};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

const MAX_BOUNDED_IO_BYTES: usize = 64 * 1024 * 1024;

pub(crate) fn decode_nonneg_u64(w: Word) -> Result<u64, Word> {
    let n = w.as_int().ok_or(Word::atom(builtin_atom::TYPE_MISMATCH))?;
    u64::try_from(n).map_err(|_| Word::atom(builtin_atom::INVALID_LIMIT))
}

pub(crate) fn decode_max_bytes(c: &RtContext, w: Word) -> Result<usize, Word> {
    let n = decode_nonneg_u64(w)?;
    let Ok(req) = usize::try_from(n) else {
        return Err(Word::atom(builtin_atom::INVALID_LIMIT));
    };
    if req > MAX_BOUNDED_IO_BYTES {
        return Err(Word::atom(builtin_atom::INVALID_LIMIT));
    }
    if let Some(rem) = c.heap.remaining_budget()
        && req > rem
    {
        return Err(Word::atom(builtin_atom::ALLOC_FAILED));
    }
    Ok(req)
}

pub(crate) fn alloc_str_or_err(c: &mut RtContext, s: &str) -> Word {
    match c.heap.alloc_rope_str(s) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

pub(crate) fn alloc_utf8_or_err(c: &mut RtContext, bytes: &[u8]) -> Word {
    match c.heap.alloc_rope_utf8(bytes) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

pub(crate) fn handle_to_word(id: u64) -> Word {
    i64::try_from(id).map_or(Word::atom(builtin_atom::INT_OVERFLOW), Word::int)
}

#[expect(unsafe_code, reason = "reading live PVec elements on RtHeap")]
unsafe fn decode_str_list(c: &RtContext, arr: Word) -> Result<Vec<String>, Word> {
    // SAFETY: Caller guarantees `arr` is a live `Word` in `c.heap`.
    let raw_len = unsafe { c.heap.pvec_len(arr) }.map_err(|e| error_atom(&e))?;
    let Ok(len) = usize::try_from(raw_len) else {
        return Err(Word::atom(builtin_atom::INVALID_LIMIT));
    };
    let mut out = Vec::with_capacity(len);
    for idx in 0..raw_len {
        // SAFETY: `idx < raw_len` on validated live `PVec` in `c.heap`.
        let item = match unsafe { c.heap.pvec_get(arr, idx) } {
            Ok(v) => v,
            Err(ref e) => return Err(error_atom(e)),
        };
        let s = budgeted_rope_string(c, item).map_err(|e| error_atom(&e))?;
        out.push(s);
    }
    Ok(out)
}

/// Reads up to `max_bytes` raw bytes from `stdin`, returning a `Bytes` heap word or failure atom.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI stdin byte-read port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_stdin_read_bytes(
    ctx: *mut RtContext,
    max_bytes: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[], |caps| caps.stdin) {
        return atom;
    }
    let limit = match decode_max_bytes(c, max_bytes) {
        Ok(n) => n,
        Err(atom) => return atom,
    };
    match call_host(c, |h| h.stdin_read_bytes_bounded(limit)) {
        Ok(bytes) => match c.heap.alloc_bytes(&bytes) {
            Ok(w) => w,
            Err(ref err) => error_atom(err),
        },
        Err(atom) => atom,
    }
}

/// Checks whether a file or directory exists inside `PortCaps.read_paths`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`]; `path` must be a live word.
#[expect(unsafe_code, reason = "C-ABI file exists port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_file_exists(ctx: *mut RtContext, path: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[path], |caps| !caps.read_paths.is_empty()) {
        return atom;
    }
    let path_str = match budgeted_rope_string(c, path) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    match call_host(c, |h| h.file_exists(&path_str)) {
        Ok(exists) => Word::bool(exists),
        Err(atom) => atom,
    }
}

/// Lists sorted UTF-8 directory entry names inside `PortCaps.read_paths` as a `PVec` of strings.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`]; `path` must be a live word.
#[expect(unsafe_code, reason = "C-ABI directory listing port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_file_list(ctx: *mut RtContext, path: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[path], |caps| !caps.read_paths.is_empty()) {
        return atom;
    }
    let path_str = match budgeted_rope_string(c, path) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    let entries = match call_host(c, |h| h.file_list(&path_str)) {
        Ok(v) => v,
        Err(atom) => return atom,
    };
    let mut words = Vec::with_capacity(entries.len());
    for name in &entries {
        match c.heap.alloc_rope_str(name) {
            Ok(w) => words.push(w),
            Err(ref err) => {
                for w in words {
                    // SAFETY: Temporary words allocated on `c.heap` with rc=1.
                    let _ = unsafe { c.heap.dec_rc(w) };
                }
                return error_atom(err);
            }
        }
    }
    // SAFETY: Every word in `words` is a live owned rope on `c.heap`.
    let arr = unsafe { c.heap.alloc_pvec(&words) };
    for w in words {
        // SAFETY: `alloc_pvec` retained each element; release our temporary ref.
        let _ = unsafe { c.heap.dec_rc(w) };
    }
    match arr {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Writes a structured log message via the attached `log` port (`#ok` or `#permissionDenied`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`]; `msg` must be a live word.
#[expect(unsafe_code, reason = "C-ABI structured log port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_log_write(ctx: *mut RtContext, msg: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[msg], |caps| caps.log) {
        return atom;
    }
    let text = match budgeted_rope_string(c, msg) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    call_host(c, |h| h.log_write(&text)).map_or_else(|atom| atom, |()| Word::atom(builtin_atom::OK))
}

/// Runs a sandboxed child process directly (no shell) and returns `(exit_code, stdout, stderr)`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`]; `exe` and `args` must be live.
#[expect(unsafe_code, reason = "C-ABI sandboxed process spawn entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_proc_run(ctx: *mut RtContext, exe: Word, args: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[exe], |caps| !caps.proc_spawn.is_empty()) {
        return atom;
    }
    let exe_str = match budgeted_rope_string(c, exe) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    // SAFETY: `args` is a live `Word` from `c.heap` per caller contract.
    let arg_list = match unsafe { decode_str_list(c, args) } {
        Ok(v) => v,
        Err(atom) => return atom,
    };
    let budget = c.heap.remaining_budget();
    let (status, out_b, err_b) = match call_host(c, |h| h.proc_run(&exe_str, &arg_list, budget)) {
        Ok(res) => res,
        Err(atom) => return atom,
    };
    let out_w = alloc_utf8_or_err(c, &out_b);
    if out_w.as_atom().is_some() {
        return out_w;
    }
    let err_w = alloc_utf8_or_err(c, &err_b);
    if err_w.as_atom().is_some() {
        // SAFETY: `out_w` was freshly allocated on `c.heap` with rc=1.
        let _ = unsafe { c.heap.dec_rc(out_w) };
        return err_w;
    }
    let tup = c
        .heap
        .alloc_tuple_inner(&[Word::int(i64::from(status)), out_w, err_w]);
    // SAFETY: `alloc_tuple_inner` retained `out_w` and `err_w` (or failed cleanly).
    let _ = unsafe { c.heap.dec_rc(out_w) };
    // SAFETY: Same ownership transfer for `err_w`.
    let _ = unsafe { c.heap.dec_rc(err_w) };
    match tup {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}
