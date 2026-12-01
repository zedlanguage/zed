//! C-ABI (`extern "C"`) runtime entrypoints for `MainLimits` checking and
//! capability-enforced R1 ports (`stdio`, `fs`, `clock`).

use crate::abi::{ctx_mut, error_atom};
use crate::limits::MainLimits;
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

/// Allocates an [`RtContext`] configured with [`MainLimits`] (`0` means unbounded for
/// `max_wall_ns`/`max_steps`/`max_heap_bytes`, and default depth for `max_stack_depth`).
#[expect(
    unsafe_code,
    reason = "exporting unmangled C-ABI symbol for Cranelift JIT/AOT linkage"
)]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_ctx_new_with_limits(
    max_wall_ns: u64,
    max_steps: u64,
    max_heap_bytes: usize,
    max_stack_depth: u32,
) -> *mut RtContext {
    let mut limits = MainLimits::unbounded();
    if max_wall_ns != 0 {
        limits = limits.with_wall_ns(max_wall_ns);
    }
    if max_steps != 0 {
        limits = limits.with_steps(max_steps);
    }
    if max_heap_bytes != 0 {
        limits = limits.with_heap_bytes(max_heap_bytes);
    }
    if max_stack_depth != 0 {
        limits = limits.with_stack_depth(max_stack_depth);
    }
    Box::into_raw(Box::new(RtContext::with_main_limits(limits)))
}

/// Advances the context step counter by `delta_steps` and checks all [`MainLimits`].
///
/// Returns `Word::unit()` when within budget, or `#timeout`, `#outOfMemory`,
/// `#stackOverflow`, or `#typeMismatch` (null `ctx`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI MainLimits enforcement entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_check_limits(ctx: *mut RtContext, delta_steps: u64) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.check_limits(delta_steps) {
        Ok(()) => Word::unit(),
        Err(atom) => atom,
    }
}

/// Reads one UTF-8 line from the attached `stdin` port.
///
/// Returns a rope string [`Word`] for a line, `Word::unit()` on EOF, or a failure atom
/// (`#permissionDenied`, `#ioError`, `#replayMismatch`, `#allocFailed`, `#typeMismatch`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI stdin line-read port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_stdin_read_line(ctx: *mut RtContext) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let budget = c.heap.remaining_budget();
    let Some(host) = c.ports_mut() else {
        return Word::atom(builtin_atom::PERMISSION_DENIED);
    };
    match host.stdin_read_line_bounded(budget) {
        Ok(Some(line)) => match c.heap.alloc_rope_str(&line) {
            Ok(w) => w,
            Err(ref err) => error_atom(err),
        },
        Ok(None) => Word::unit(),
        Err(ref err) => err.to_atom(),
    }
}

/// Writes a UTF-8 rope string [`Word`] to the attached `stdout` port.
///
/// Returns `Word::unit()` on success or a failure atom on tag mismatch or port error.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer; `text`
/// must be a live word from `ctx`.
#[expect(unsafe_code, reason = "C-ABI stdout write port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_stdout_write(ctx: *mut RtContext, text: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let s = match budgeted_rope_string(c, text) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    let Some(host) = c.ports_mut() else {
        return Word::atom(builtin_atom::PERMISSION_DENIED);
    };
    match host.stdout_write(s.as_bytes()) {
        Ok(()) => Word::unit(),
        Err(ref err) => err.to_atom(),
    }
}

/// Writes a UTF-8 rope string [`Word`] to the attached `stderr` port.
///
/// Returns `Word::unit()` on success or a failure atom on tag mismatch or port error.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer; `text`
/// must be a live word from `ctx`.
#[expect(unsafe_code, reason = "C-ABI stderr write port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_stderr_write(ctx: *mut RtContext, text: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let s = match budgeted_rope_string(c, text) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    let Some(host) = c.ports_mut() else {
        return Word::atom(builtin_atom::PERMISSION_DENIED);
    };
    match host.stderr_write(s.as_bytes()) {
        Ok(()) => Word::unit(),
        Err(ref err) => err.to_atom(),
    }
}

/// Reads a UTF-8 file identified by rope `path` via the attached `fs.read` port.
///
/// Returns a UTF-8 rope [`Word`] or a failure atom (`#permissionDenied`, `#notFound`,
/// `#invalidUtf8`, `#ioError`, `#replayMismatch`, `#allocFailed`, `#typeMismatch`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer; `path`
/// must be a live word from `ctx`.
#[expect(unsafe_code, reason = "C-ABI file read port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_file_read(ctx: *mut RtContext, path: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let path_str = match budgeted_rope_string(c, path) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    let budget = c.heap.remaining_budget();
    let Some(host) = c.ports_mut() else {
        return Word::atom(builtin_atom::PERMISSION_DENIED);
    };
    match host.file_read_bounded(&path_str, budget) {
        Ok(bytes) => match c.heap.alloc_rope_utf8(&bytes) {
            Ok(w) => w,
            Err(ref err) => error_atom(err),
        },
        Err(ref err) => err.to_atom(),
    }
}

/// Writes UTF-8 rope `content` to rope `path` via the attached `fs.write` port.
///
/// Returns `Word::unit()` on success or a failure atom.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer; `path`
/// and `content` must be live words from `ctx`.
#[expect(unsafe_code, reason = "C-ABI file write port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_file_write(
    ctx: *mut RtContext,
    path: Word,
    content: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let (path_str, body_str) = match budgeted_rope_pair(c, path, content) {
        Ok(pair) => pair,
        Err(ref err) => return error_atom(err),
    };
    let Some(host) = c.ports_mut() else {
        return Word::atom(builtin_atom::PERMISSION_DENIED);
    };
    match host.file_write(&path_str, body_str.as_bytes()) {
        Ok(()) => Word::unit(),
        Err(ref err) => err.to_atom(),
    }
}

#[inline]
fn saturating_len(n: u64) -> usize {
    usize::try_from(n).unwrap_or(usize::MAX)
}

fn budgeted_rope_string(c: &RtContext, word: Word) -> Result<String, crate::heap::RtError> {
    let len = saturating_len(c.heap.rope_byte_len_inner(word)?);
    c.heap.check_budget(len)?;
    c.heap.rope_to_string_inner(word)
}

fn budgeted_rope_pair(
    c: &RtContext,
    a: Word,
    b: Word,
) -> Result<(String, String), crate::heap::RtError> {
    let len_a = saturating_len(c.heap.rope_byte_len_inner(a)?);
    let len_b = saturating_len(c.heap.rope_byte_len_inner(b)?);
    let total = len_a.saturating_add(len_b);
    c.heap.check_budget(total)?;
    Ok((
        c.heap.rope_to_string_inner(a)?,
        c.heap.rope_to_string_inner(b)?,
    ))
}

/// Queries the attached `clock` port and returns a 2-tuple `(wall_ns, monotonic_ns)`.
///
/// Consumes a single atomic `ClockNow` event in [`crate::ReplayLog`]. Returns a
/// failure atom (`#permissionDenied`, `#replayMismatch`, `#intOverflow`, `#allocFailed`,
/// `#typeMismatch`) on error.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI atomic clock port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_clock_now(ctx: *mut RtContext) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Some(host) = c.ports_mut() else {
        return Word::atom(builtin_atom::PERMISSION_DENIED);
    };
    let reading = match host.clock_now() {
        Ok(r) => r,
        Err(ref err) => return err.to_atom(),
    };
    let (Ok(wall), Ok(mono)) = (
        i64::try_from(reading.wall_ns),
        i64::try_from(reading.monotonic_ns),
    ) else {
        return Word::atom(builtin_atom::INT_OVERFLOW);
    };
    match c
        .heap
        .alloc_tuple_inner(&[Word::int(wall), Word::int(mono)])
    {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Queries the attached `clock` port and returns `wall_ns` as an inline `i64` [`Word`].
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI clock wall_ns port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_clock_wall_ns(ctx: *mut RtContext) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Some(host) = c.ports_mut() else {
        return Word::atom(builtin_atom::PERMISSION_DENIED);
    };
    match host.clock_now() {
        Ok(r) => i64::try_from(r.wall_ns).map_or(Word::atom(builtin_atom::INT_OVERFLOW), Word::int),
        Err(ref err) => err.to_atom(),
    }
}

/// Queries the attached `clock` port and returns `monotonic_ns` as an inline `i64` [`Word`].
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI clock monotonic_ns port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_clock_monotonic_ns(ctx: *mut RtContext) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Some(host) = c.ports_mut() else {
        return Word::atom(builtin_atom::PERMISSION_DENIED);
    };
    match host.clock_now() {
        Ok(r) => {
            i64::try_from(r.monotonic_ns).map_or(Word::atom(builtin_atom::INT_OVERFLOW), Word::int)
        }
        Err(ref err) => err.to_atom(),
    }
}
