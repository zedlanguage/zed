//! Ultra-slim standalone AOT runners (`zed_aot_run_pure`, `zed_aot_run_pure_imm`)
//! for 0-argument `main()` programs with `PortCaps = []` and zero foreign imports.
//!
//! Avoids retaining `ScalarStdPortHost` (`StdinRaw`/`BufReader`), `build_main_args_record`
//! (`alloc_pmap`/`alloc_record`/sort), `ResourceFinalizerRegistry` (`BTreeMap`),
//! `std::io::stdio` (`BufWriter`/`core::io::error::Error`), and — for scalar/ASCII
//! return types — `format_word_canonical` (`num_bigint`, `core::unicode`, `core::fmt`,
//! and `RtHeap::cmp_words_inner`).

use zed_rt::{ExitReclaimPolicy, MainLimits, ObjTag, RtContext, Word, tag};

use crate::rt_cli::decode_output_mode_and_reclaim;
use crate::rt_cmp::format_word_canonical;
use crate::rt_shims::user_atom_id_of;

const HEX_LOWER: &[u8; 16] = b"0123456789abcdef";
const DEC_CHUNK_BASE: u128 = 1_000_000_000;
const DEC_CHUNK_DIGITS: usize = 9;
const STDOUT_FD: i32 = 1;

#[cfg(unix)]
#[expect(
    unsafe_code,
    reason = "direct POSIX write(1) avoids pulling std::io::stdio BufWriter"
)]
fn write_stdout_raw(mut bytes: &[u8]) {
    unsafe extern "C" {
        fn write(fd: i32, buf: *const std::ffi::c_void, count: usize) -> isize;
    }
    while !bytes.is_empty() {
        // SAFETY: `bytes.as_ptr()` is valid for `bytes.len()` readable bytes.
        let n = unsafe { write(STDOUT_FD, bytes.as_ptr().cast(), bytes.len()) };
        if n <= 0 {
            break;
        }
        bytes = &bytes[n as usize..];
    }
}

#[cfg(not(unix))]
fn write_stdout_raw(bytes: &[u8]) {
    use std::io::Write as _;
    let mut out = std::io::stdout();
    let _ = out.write_all(bytes);
    let _ = out.flush();
}

fn push_u64_dec(out: &mut Vec<u8>, mut v: u64) {
    let mut digits = [0u8; 20];
    let mut pos = digits.len();
    loop {
        pos -= 1;
        digits[pos] = b'0' + (v % 10) as u8;
        v /= 10;
        if v == 0 {
            break;
        }
    }
    out.extend_from_slice(&digits[pos..]);
}

fn push_i64_dec(out: &mut Vec<u8>, v: i64) {
    if v < 0 {
        out.push(b'-');
    }
    push_u64_dec(out, v.unsigned_abs());
}

fn push_u32_dec_padded9(out: &mut Vec<u8>, mut v: u32) {
    let mut digits = [b'0'; DEC_CHUNK_DIGITS];
    let mut pos = DEC_CHUNK_DIGITS;
    while pos > 0 {
        pos -= 1;
        digits[pos] = b'0' + (v % 10) as u8;
        v /= 10;
    }
    out.extend_from_slice(&digits);
}

fn push_bigint_limbs_dec(out: &mut Vec<u8>, limbs: &[u64]) {
    if limbs.is_empty() {
        out.push(b'0');
        return;
    }
    if limbs.len() == 1 {
        push_u64_dec(out, limbs[0]);
        return;
    }
    let mut rem = limbs.to_vec();
    let mut chunks = Vec::new();
    while let Some(&top) = rem.last() {
        if top == 0 {
            rem.pop();
            continue;
        }
        let mut carry: u128 = 0;
        for limb in rem.iter_mut().rev() {
            let cur = (carry << 64) | u128::from(*limb);
            *limb = (cur / DEC_CHUNK_BASE) as u64;
            carry = cur % DEC_CHUNK_BASE;
        }
        chunks.push(carry as u32);
    }
    if let Some(msd) = chunks.pop() {
        push_u64_dec(out, u64::from(msd));
        for &chunk in chunks.iter().rev() {
            push_u32_dec_padded9(out, chunk);
        }
    } else {
        out.push(b'0');
    }
}

fn push_hex_u64(out: &mut Vec<u8>, v: u64) {
    let mut buf = [0u8; 16];
    for (i, slot) in buf.iter_mut().enumerate() {
        let shift = (15 - i) * 4;
        *slot = HEX_LOWER[((v >> shift) & 0xf) as usize];
    }
    out.extend_from_slice(&buf);
}

fn push_ascii_debug_str(out: &mut Vec<u8>, bytes: &[u8]) -> bool {
    if bytes.iter().any(|&b| b >= 0x80) {
        return false;
    }
    out.extend_from_slice(b"str:\"");
    for &b in bytes {
        match b {
            b'\\' => out.extend_from_slice(b"\\\\"),
            b'"' => out.extend_from_slice(b"\\\""),
            b'\t' => out.extend_from_slice(b"\\t"),
            b'\r' => out.extend_from_slice(b"\\r"),
            b'\n' => out.extend_from_slice(b"\\n"),
            b'\0' => out.extend_from_slice(b"\\0"),
            0x20..=0x7e => out.push(b),
            _ => {
                out.extend_from_slice(b"\\u{");
                if b >= 0x10 {
                    out.push(HEX_LOWER[(b >> 4) as usize]);
                }
                out.push(HEX_LOWER[(b & 0xf) as usize]);
                out.push(b'}');
            }
        }
    }
    out.push(b'"');
    true
}

#[expect(
    unsafe_code,
    reason = "inspecting live RtHeap Word without core::fmt or num_bigint"
)]
unsafe fn format_slim_heap_word(ctx: &RtContext, word: Word, out: &mut Vec<u8>) -> bool {
    // SAFETY: Caller guarantees `word` is a live Word belonging to `ctx.heap`.
    if let Ok((sign, limbs)) = unsafe { ctx.heap.bigint_parts(word) } {
        out.extend_from_slice(b"int:");
        if sign < 0 && !limbs.is_empty() {
            out.push(b'-');
        }
        push_bigint_limbs_dec(out, limbs);
        return true;
    }
    let is_str = word.is_small_str()
        // SAFETY: Caller guarantees `word` belongs to `ctx.heap`.
        || unsafe { ctx.heap.header(word) }
            .is_ok_and(|h| matches!(h.tag, ObjTag::RopeLeaf | ObjTag::RopeConcat));
    if is_str
        // SAFETY: `word` is verified to be a SmallStr or Rope object in `ctx.heap`.
        && let Ok(s) = unsafe { ctx.heap.rope_to_string(word) }
    {
        return push_ascii_debug_str(out, s.as_bytes());
    }
    false
}

/// Formats an immediate scalar, arbitrary-precision `BigInt`, or ASCII `Utf8String`
/// [`Word`] into `out` matching `format_word_canonical` byte-for-byte without pulling
/// in `core::fmt`, `num_bigint`, `core::unicode`, or `RtHeap::cmp_words_inner`.
///
/// # Safety
/// `word` must be a valid immediate or live heap [`Word`] belonging to `ctx.heap`.
#[expect(
    unsafe_code,
    reason = "formatting raw Word without full canonical formatter"
)]
pub unsafe fn format_word_slim_into(ctx: &RtContext, word: Word, out: &mut Vec<u8>) -> bool {
    if word.is_unit() {
        out.extend_from_slice(b"unit");
        true
    } else if let Some(b) = word.as_bool() {
        out.extend_from_slice(if b { b"bool:true" } else { b"bool:false" });
        true
    } else if let Some(n) = word.as_int() {
        out.extend_from_slice(b"int:");
        push_i64_dec(out, n);
        true
    } else if word.tag() == tag::F64 {
        out.extend_from_slice(b"f64:0x");
        push_hex_u64(out, word.payload_bits());
        true
    } else if let Some(id) = word.as_atom() {
        out.extend_from_slice(b"atom:");
        push_u64_dec(out, u64::from(id));
        true
    } else {
        // SAFETY: Caller guarantees `word` is a live heap Word in `ctx.heap`.
        unsafe { format_slim_heap_word(ctx, word, out) }
    }
}

#[expect(
    unsafe_code,
    reason = "releasing owned AOT exit root and verifying zero leaks"
)]
unsafe fn finish_pure_teardown_roots(
    ctx: &mut RtContext,
    pure_roots: &[Word],
    policy: ExitReclaimPolicy,
    exit_code: i32,
) -> i32 {
    if policy == ExitReclaimPolicy::FullTeardownVerify {
        ctx.heap.set_retire_quantum(0);
        for &root in pure_roots {
            // SAFETY: Every root in `pure_roots` is an owned live Word on `ctx.heap`.
            if unsafe { ctx.heap.dec_rc(root) }.is_err() {
                return 2;
            }
        }
        if ctx.heap.retire_drain_all().is_err() {
            return 2;
        }
        if ctx.heap.live_objects() != 0 || ctx.heap.stats().live_bytes != 0 {
            return 2;
        }
    }
    exit_code
}

#[expect(
    unsafe_code,
    reason = "releasing owned AOT exit root and verifying zero leaks"
)]
unsafe fn finish_pure_teardown(
    ctx: &mut RtContext,
    ret: Word,
    policy: ExitReclaimPolicy,
    exit_code: i32,
) -> i32 {
    // SAFETY: `ret` is an owned live Word returned by the AOT entry wrapper.
    unsafe { finish_pure_teardown_roots(ctx, &[ret], policy, exit_code) }
}

#[expect(unsafe_code, reason = "computing pure AOT exit code for ExitCode mode")]
unsafe fn pure_exit_code(ctx: &RtContext, ret: Word, output_mode: i32) -> i32 {
    if output_mode != 2 {
        return 0;
    }
    if let Some(n) = ret.as_int() {
        n as i32
    // SAFETY: Caller guarantees `ret` is a live Word in `ctx.heap`.
    } else if unsafe { user_atom_id_of(ctx, ret) }.is_some() {
        1
    } else {
        0
    }
}

/// Ultra-slim AOT entrypoint for pure 0-arg `main()` programs (`PortCaps = []`,
/// zero foreign imports) returning scalar/ASCII values or using `Silent` /
/// `ExitCode` output mode.
///
/// # Safety
/// `entry` must be a valid 0-arg `zed_entry_*` C-ABI wrapper returning an owned `Word`.
#[expect(unsafe_code, reason = "C-ABI pure slim AOT entrypoint driver")]
pub unsafe fn run_aot_pure_imm(
    entry: unsafe extern "C" fn(*mut RtContext, *const Word, usize) -> Word,
    stack_limit: u32,
    raw_output_mode: i32,
) -> i32 {
    let limits = MainLimits {
        max_stack_depth: Some(stack_limit),
        ..MainLimits::unbounded()
    };
    let mut ctx = RtContext::with_main_limits(limits);
    // SAFETY: 0-arg `main()` wrapper invocation with exclusive live `RtContext`.
    let ret = unsafe { entry(&raw mut ctx, std::ptr::null(), 0) };
    let (output_mode, policy) = decode_output_mode_and_reclaim(raw_output_mode);
    if output_mode == 1 {
        let mut line = Vec::with_capacity(32);
        // SAFETY: `ret` is a live owned Word belonging to `ctx.heap`.
        if unsafe { format_word_slim_into(&ctx, ret, &mut line) } {
            line.push(b'\n');
            write_stdout_raw(&line);
        }
    }
    // SAFETY: `ret` is a live owned Word belonging to `ctx.heap`.
    let code = unsafe { pure_exit_code(&ctx, ret, output_mode) };
    // SAFETY: `ret` ownership transfers into teardown.
    unsafe { finish_pure_teardown(&mut ctx, ret, policy, code) }
}

/// Slim AOT entrypoint for pure 0-arg `main()` programs (`PortCaps = []`, zero
/// foreign imports) that return composite or non-ASCII values under `PrintResult`.
///
/// # Safety
/// `entry` must be a valid 0-arg `zed_entry_*` C-ABI wrapper returning an owned `Word`.
#[expect(unsafe_code, reason = "C-ABI pure general AOT entrypoint driver")]
pub unsafe fn run_aot_pure(
    entry: unsafe extern "C" fn(*mut RtContext, *const Word, usize) -> Word,
    stack_limit: u32,
    raw_output_mode: i32,
) -> i32 {
    let limits = MainLimits {
        max_stack_depth: Some(stack_limit),
        ..MainLimits::unbounded()
    };
    let mut ctx = RtContext::with_main_limits(limits);
    // SAFETY: 0-arg `main()` wrapper invocation with exclusive live `RtContext`.
    let ret = unsafe { entry(&raw mut ctx, std::ptr::null(), 0) };
    let (output_mode, policy) = decode_output_mode_and_reclaim(raw_output_mode);
    if output_mode == 1 {
        // SAFETY: `ret` is a live owned Word belonging to `ctx.heap`.
        let mut formatted = unsafe { format_word_canonical(&ctx, ret) };
        formatted.push('\n');
        write_stdout_raw(formatted.as_bytes());
    }
    // SAFETY: `ret` is a live owned Word belonging to `ctx.heap`.
    let code = unsafe { pure_exit_code(&ctx, ret, output_mode) };
    // SAFETY: `ret` ownership transfers into teardown.
    unsafe { finish_pure_teardown(&mut ctx, ret, policy, code) }
}

#[expect(
    unsafe_code,
    reason = "formatting and exiting slim stdout/CLI AOT entry"
)]
unsafe fn finish_stdout_imm(
    ctx: &mut RtContext,
    pure_roots: &[Word],
    ret: Word,
    raw_output_mode: i32,
    cli_entry: bool,
) -> i32 {
    let (output_mode, policy) = decode_output_mode_and_reclaim(raw_output_mode);
    // SAFETY: `ret` and `pure_roots` are owned live Words belonging to `ctx.heap`.
    unsafe {
        let mut exit_code: i32 = 0;
        if cli_entry {
            if ret.is_unit() {
                exit_code = 0;
            } else if let Some(n) = ret.as_int() {
                exit_code = n as i32;
            } else if user_atom_id_of(ctx, ret).is_some() {
                exit_code = 1;
            } else if output_mode == 1 {
                let mut line = Vec::with_capacity(32);
                if format_word_slim_into(ctx, ret, &mut line) {
                    line.push(b'\n');
                    write_stdout_raw(&line);
                }
            }
        } else if output_mode == 1 {
            let mut line = Vec::with_capacity(32);
            if format_word_slim_into(ctx, ret, &mut line) {
                line.push(b'\n');
                write_stdout_raw(&line);
            }
        } else if output_mode == 2 {
            exit_code = pure_exit_code(ctx, ret, output_mode);
        }
        finish_pure_teardown_roots(ctx, pure_roots, policy, exit_code)
    }
}

/// Ultra-slim AOT entrypoint for CLI and/or `stdout`/`stderr`-only programs with
/// unbounded wall-clock limits and slim scalar/Unit return types.
///
/// Avoids pulling `ScalarStdPortHost` (`Stdin`/`BufReader`/`BufWriter`),
/// `ResourceFinalizerRegistry` (`BTreeMap`), and `format_word_canonical`.
///
/// # Safety
/// `entry` must match `cli_spec`'s arity; `cli_spec` must be null or valid;
/// `argv` must contain `argc` valid NUL-terminated C strings when `argc > 0`.
#[expect(unsafe_code, reason = "C-ABI slim stdout/CLI AOT entrypoint driver")]
pub unsafe fn run_aot_stdout_imm(
    entry: unsafe extern "C" fn(*mut RtContext, *const Word, usize) -> Word,
    stack_limit: u32,
    caps_bits: i32,
    raw_output_mode: i32,
    cli_spec: *const crate::rt_cli::AotCliSpec,
    argc: i32,
    argv: *const *const u8,
) -> i32 {
    // SAFETY: Generated main passes null or a valid static descriptor.
    let spec = unsafe { cli_spec.as_ref() };
    if spec.is_some_and(|s| s.reserved != 0) {
        return 2;
    }
    let caps = crate::rt_cli::scalar_port_caps(caps_bits);
    let limits = MainLimits {
        max_stack_depth: Some(stack_limit),
        ..MainLimits::unbounded()
    };
    let host = Box::new(zed_rt::port_stdout::StdoutOnlyPortHost::new(caps));
    let mut ctx = RtContext::with_main_limits(limits).with_ports(host);
    match spec {
        Some(s) if s.entry_arity == 1 => {
            // SAFETY: Caller guarantees POSIX `argc`/`argv` validity.
            let Ok(raw_args) = (unsafe { crate::rt_cli::collect_c_argv(argc, argv) }) else {
                return 2;
            };
            // SAFETY: `ctx` is exclusively borrowed and live.
            let Ok(main_args) =
                (unsafe { crate::rt_cli::build_main_args_record(&mut ctx, s, &raw_args) })
            else {
                return 2;
            };
            // SAFETY: `entry` expects 1 boxed `Word` matching `s.param0_owned`.
            let ret = unsafe { entry(&raw mut ctx, &raw const main_args, 1) };
            let roots_buf = [main_args, ret];
            let pure_roots = if s.param0_owned == 0 {
                &roots_buf[..]
            } else {
                &roots_buf[1..]
            };
            // SAFETY: Every word in `pure_roots` is an owned live Word on `ctx.heap`.
            unsafe { finish_stdout_imm(&mut ctx, pure_roots, ret, raw_output_mode, true) }
        }
        _ => {
            // SAFETY: 0-arg `main()` wrapper invocation.
            let ret = unsafe { entry(&raw mut ctx, std::ptr::null(), 0) };
            // SAFETY: `ret` is an owned live Word on `ctx.heap`.
            unsafe { finish_stdout_imm(&mut ctx, &[ret], ret, raw_output_mode, false) }
        }
    }
}

#[cfg(test)]
#[path = "rt_cli_pure_tests.rs"]
mod tests;
