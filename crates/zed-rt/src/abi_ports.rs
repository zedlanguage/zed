//! C-ABI (`extern "C"`) runtime entrypoints for `MainLimits` checking and
//! capability-enforced R1 ports (`stdio`, `fs`, `clock`).

use crate::abi::{ctx_mut, error_atom};
use crate::limits::MainLimits;
use crate::ports::{ClockReading, PortCaps, PortError, RtPortHost};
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
    if let Err(atom) = admit_port(c, &[], |caps| caps.stdin) {
        return atom;
    }
    match call_host(c, |host| host.stdin_read_line_bounded(budget)) {
        Ok(Some(line)) => match c.heap.alloc_rope_str(&line) {
            Ok(w) => w,
            Err(ref err) => error_atom(err),
        },
        Ok(None) => Word::unit(),
        Err(atom) => atom,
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
    write_stream(c, text, |caps| caps.stdout, |h, s| h.stdout_write(s))
        .map_or_else(|atom| atom, |()| Word::unit())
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
    write_stream(c, text, |caps| caps.stderr, |h, s| h.stderr_write(s))
        .map_or_else(|atom| atom, |()| Word::unit())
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
    if let Err(atom) = admit_port(c, &[path], |caps| !caps.read_paths.is_empty()) {
        return atom;
    }
    let path_str = match budgeted_rope_string(c, path) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    let budget = c.heap.remaining_budget();
    match call_host(c, |host| host.file_read_bounded(&path_str, budget)) {
        Ok(bytes) => match c.heap.alloc_rope_utf8(&bytes) {
            Ok(w) => w,
            Err(ref err) => error_atom(err),
        },
        Err(atom) => atom,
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
    if let Err(atom) = admit_port(c, &[path, content], |caps| !caps.write_paths.is_empty()) {
        return atom;
    }
    let (path_str, body_str) = match file_write_args(c, path, content) {
        Ok(pair) => pair,
        Err(atom) => return atom,
    };
    call_host(c, |host| host.file_write(&path_str, body_str.as_bytes()))
        .map_or_else(|atom| atom, |()| Word::unit())
}

/// Reads raw binary bytes from the file identified by rope `path` via `fs.readBytes`.
///
/// Reuses `PortCaps.read_paths` and [`RtPortHost::file_read_bounded`]. Returns a
/// `Bytes` (`ObjTag::BytesSlice`) heap [`Word`] or a failure atom
/// (`#permissionDenied`, `#notFound`, `#ioError`, `#replayMismatch`, `#allocFailed`,
/// `#typeMismatch`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer; `path`
/// must be a live word from `ctx`.
#[expect(unsafe_code, reason = "C-ABI binary file read port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_file_read_bytes(ctx: *mut RtContext, path: Word) -> Word {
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
    let budget = c.heap.remaining_budget();
    match call_host(c, |host| host.file_read_bounded(&path_str, budget)) {
        Ok(bytes) => c
            .heap
            .alloc_bytes(&bytes)
            .unwrap_or_else(|e| error_atom(&e)),
        Err(atom) => atom,
    }
}

/// Writes raw binary `Bytes` `data` to rope `path` via `fs.writeBytes`.
///
/// Reuses `PortCaps.write_paths` and [`RtPortHost::file_write`]. Returns
/// `Word::unit()` on success or a failure atom (`#permissionDenied`, `#ioError`,
/// `#replayMismatch`, `#allocFailed`, `#typeMismatch`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer; `path`
/// and `data` must be live words from `ctx`.
#[expect(unsafe_code, reason = "C-ABI binary file write port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_file_write_bytes(
    ctx: *mut RtContext,
    path: Word,
    data: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_file_write_bytes(c, path, data) {
        return atom;
    }
    let (path_str, body_bytes) = match file_write_bytes_args(c, path, data) {
        Ok(pair) => pair,
        Err(atom) => return atom,
    };
    call_host(c, |host| host.file_write(&path_str, &body_bytes))
        .map_or_else(|atom| atom, |()| Word::unit())
}

pub(crate) fn call_host<T>(
    ctx: &mut RtContext,
    call: impl FnOnce(&mut dyn RtPortHost) -> Result<T, PortError>,
) -> Result<T, Word> {
    let host = ctx
        .ports_mut()
        .ok_or(Word::atom(builtin_atom::PERMISSION_DENIED))?;
    call(host).map_err(|err| err.to_atom())
}

fn write_stream(
    ctx: &mut RtContext,
    text: Word,
    allowed: impl FnOnce(&PortCaps) -> bool,
    write: impl FnOnce(&mut dyn RtPortHost, &[u8]) -> Result<(), PortError>,
) -> Result<(), Word> {
    admit_port(ctx, &[text], allowed)?;
    let text = budgeted_rope_string(ctx, text).map_err(|err| error_atom(&err))?;
    call_host(ctx, |host| write(host, text.as_bytes()))
}

fn read_clock(ctx: &mut RtContext) -> Result<ClockReading, Word> {
    admit_port(ctx, &[], |caps| caps.clock)?;
    call_host(ctx, |host| host.clock_now())
}

// Charge one step and check the current limits before host I/O or rope materialization.
// A missing grant takes precedence over exhausted limits for well-typed operands.
pub(crate) fn admit_port(
    ctx: &mut RtContext,
    operands: &[Word],
    granted: impl FnOnce(&PortCaps) -> bool,
) -> Result<(), Word> {
    if ctx.ports().is_some_and(|host| granted(host.caps())) {
        return ctx.check_limits(1);
    }
    for &operand in operands {
        ctx.heap
            .rope_byte_len_inner(operand)
            .map_err(|err| error_atom(&err))?;
    }
    Err(Word::atom(builtin_atom::PERMISSION_DENIED))
}

#[inline]
fn saturating_len(n: u64) -> usize {
    usize::try_from(n).unwrap_or(usize::MAX)
}

pub(crate) fn budgeted_rope_string(
    c: &RtContext,
    word: Word,
) -> Result<String, crate::heap::RtError> {
    let len = saturating_len(c.heap.rope_byte_len_inner(word)?);
    c.heap.check_budget(len)?;
    c.heap.rope_to_string_inner(word)
}

#[inline]
fn rt_err_atom(err: crate::heap::RtError) -> Word {
    error_atom(&err)
}

fn file_write_args(c: &RtContext, path: Word, content: Word) -> Result<(String, String), Word> {
    let rope_len = |w| {
        c.heap
            .rope_byte_len_inner(w)
            .map(saturating_len)
            .map_err(rt_err_atom)
    };
    let bytes = rope_len(path)?.saturating_add(rope_len(content)?);
    c.heap.check_budget(bytes).map_err(rt_err_atom)?;
    let path = c.heap.rope_to_string_inner(path).map_err(rt_err_atom)?;
    let host = c
        .ports()
        .ok_or(Word::atom(builtin_atom::PERMISSION_DENIED))?;
    host.caps()
        .check_write_path(&path)
        .map_err(|e| e.to_atom())?;
    let text = c.heap.rope_to_string_inner(content).map_err(rt_err_atom)?;
    Ok((path, text))
}

fn admit_file_write_bytes(ctx: &mut RtContext, path: Word, data: Word) -> Result<(), Word> {
    if ctx
        .ports()
        .is_some_and(|host| !host.caps().write_paths.is_empty())
    {
        return ctx.check_limits(1);
    }
    ctx.heap.rope_byte_len_inner(path).map_err(rt_err_atom)?;
    ctx.heap.bytes_len_inner(data).map_err(rt_err_atom)?;
    Err(Word::atom(builtin_atom::PERMISSION_DENIED))
}

fn file_write_bytes_args(c: &RtContext, path: Word, data: Word) -> Result<(String, Vec<u8>), Word> {
    let path_len = saturating_len(c.heap.rope_byte_len_inner(path).map_err(rt_err_atom)?);
    let raw = c.heap.bytes_as_slice_inner(data).map_err(rt_err_atom)?;
    let bytes = path_len.saturating_add(raw.len());
    c.heap.check_budget(bytes).map_err(rt_err_atom)?;
    let path_str = c.heap.rope_to_string_inner(path).map_err(rt_err_atom)?;
    let host = c
        .ports()
        .ok_or(Word::atom(builtin_atom::PERMISSION_DENIED))?;
    host.caps()
        .check_write_path(&path_str)
        .map_err(|e| e.to_atom())?;
    Ok((path_str, raw.to_vec()))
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
    let reading = match read_clock(c) {
        Ok(r) => r,
        Err(atom) => return atom,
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
    match read_clock(c) {
        Ok(r) => i64::try_from(r.wall_ns).map_or(Word::atom(builtin_atom::INT_OVERFLOW), Word::int),
        Err(atom) => atom,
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
    match read_clock(c) {
        Ok(r) => {
            i64::try_from(r.monotonic_ns).map_or(Word::atom(builtin_atom::INT_OVERFLOW), Word::int)
        }
        Err(atom) => atom,
    }
}
