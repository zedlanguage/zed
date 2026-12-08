//! Standalone AOT & JIT `argc`/`argv` -> `MainArgs` record marshaling and
//! `zed_aot_run` process driver (`R9-05/aot-cli-stdio`, `design/03-06 §6.4`).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both `zed-codegen` (for JIT / tests / PMU scaling) and the standalone
//! `< 1 MB` `libzed_aot_rt.a` archive.

use std::ffi::CStr;
use std::io::Write as _;

use zed_rt::{PortCaps, RtContext, StdPortHost, Word};

use crate::rt_cmp::format_word_canonical;
use crate::rt_shims::{release_items, user_atom_id_of};

/// Compact 32-byte `.rodata` descriptor emitted by `obj_emit_main` when an AOT
/// entry function takes `main(m: MainArgs)` (`entry_arity == 1`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AotCliSpec {
    /// Entry parameter count (`0` for `main()`, `1` for `main(m: MainArgs)`).
    pub entry_arity: u32,
    /// `1` when parameter 0 is `OwnershipMode::Owned` (callee drops it), `0` when `Borrowed`.
    pub param0_owned: u32,
    /// Interned `SymId` for `"args"` (`u32::MAX` if absent).
    pub args_sym: u32,
    /// Interned `SymId` for `"env"` (`u32::MAX` if absent).
    pub env_sym: u32,
    /// Interned `SymId` for `"stderr"` (`u32::MAX` if absent).
    pub stderr_sym: u32,
    /// Interned `SymId` for `"stdin"` (`u32::MAX` if absent).
    pub stdin_sym: u32,
    /// Interned `SymId` for `"stdout"` (`u32::MAX` if absent).
    pub stdout_sym: u32,
    /// Reserved padding (always `0`) for 8-byte alignment.
    pub reserved: u32,
}

const _: () = {
    assert!(std::mem::size_of::<AotCliSpec>() == 32);
    assert!(std::mem::align_of::<AotCliSpec>() == 4);
};

impl AotCliSpec {
    /// Serializes `self` into deterministic little-endian bytes for `.rodata`.
    #[must_use]
    pub const fn to_le_bytes(self) -> [u8; 32] {
        let fields = [
            self.entry_arity,
            self.param0_owned,
            self.args_sym,
            self.env_sym,
            self.stderr_sym,
            self.stdin_sym,
            self.stdout_sym,
            self.reserved,
        ];
        let mut out = [0u8; 32];
        let mut i = 0;
        while i < 8 {
            let b = fields[i].to_le_bytes();
            let base = i * 4;
            out[base] = b[0];
            out[base + 1] = b[1];
            out[base + 2] = b[2];
            out[base + 3] = b[3];
            i += 1;
        }
        out
    }
}

/// Decodes raw C `argc`/`argv` into borrowed byte slices without copying.
///
/// Returns `Err(2)` if any pointer in `argv[0..argc]` is null.
///
/// # Safety
/// When `argc > 0` and `argv` is non-null, `argv` must point to `argc` valid
/// NUL-terminated C string pointers that outlive the returned slice vector.
#[expect(unsafe_code, reason = "decoding POSIX main(argc, argv) pointers")]
pub unsafe fn collect_c_argv<'a>(argc: i32, argv: *const *const u8) -> Result<Vec<&'a [u8]>, i32> {
    if argc <= 0 || argv.is_null() {
        return Ok(Vec::new());
    }
    let count = argc as usize;
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        // SAFETY: Caller guarantees `argv` has `argc` readable pointer slots.
        let ptr = unsafe { *argv.add(i) };
        if ptr.is_null() {
            return Err(2);
        }
        // SAFETY: Caller guarantees each non-null `argv[i]` is NUL-terminated.
        let bytes = unsafe { CStr::from_ptr(ptr.cast()).to_bytes() };
        out.push(bytes);
    }
    Ok(out)
}

/// Validates every element of `raw_args` as UTF-8 and allocates a persistent
/// `[Utf8String]` array (`PVec`) on `ctx.heap` in `O(total_bytes)`.
///
/// On invalid UTF-8 or allocation failure, releases every partial allocation
/// (`live_objects()` unchanged) and returns `Err(2)` (`design/03-06 §6.4`).
///
/// # Safety
/// `ctx` must hold a valid live heap; caller owns the returned `Word` on `Ok`.
#[expect(unsafe_code, reason = "allocating and releasing live Words on RtHeap")]
pub unsafe fn build_argv_array(ctx: &mut RtContext, raw_args: &[&[u8]]) -> Result<Word, i32> {
    let mut words = Vec::with_capacity(raw_args.len());
    for &raw in raw_args {
        let Ok(text) = std::str::from_utf8(raw) else {
            // SAFETY: All `words` were just allocated on `ctx.heap` with rc=1.
            unsafe { release_items(ctx, &words) };
            return Err(2);
        };
        let Ok(w) = ctx.heap.alloc_rope_str(text) else {
            // SAFETY: All `words` were just allocated on `ctx.heap` with rc=1.
            unsafe { release_items(ctx, &words) };
            return Err(2);
        };
        words.push(w);
    }
    // SAFETY: Every element in `words` is a live owned Word in `ctx.heap`.
    let arr = unsafe { ctx.heap.alloc_pvec(&words) };
    // SAFETY: `alloc_pvec` retained each element (or failed cleanly); drop our temp owns.
    unsafe { release_items(ctx, &words) };
    arr.map_err(|_| 2)
}

/// Constructs a live `MainArgs` structural record `Word` on `ctx.heap` populated
/// with `args: [Utf8String]` from `raw_args` and empty default `env`/`stdin`/
/// `stdout`/`stderr` fields for all non-`u32::MAX` field symbols in `spec`.
///
/// On invalid UTF-8 or allocation failure, releases all temporary objects and
/// returns `Err(2)` with zero leaks.
///
/// # Safety
/// `ctx` must hold a valid live heap; caller owns the returned record `Word` on `Ok`.
#[expect(
    unsafe_code,
    reason = "allocating and releasing MainArgs record Words on RtHeap"
)]
pub unsafe fn build_main_args_record(
    ctx: &mut RtContext,
    spec: &AotCliSpec,
    raw_args: &[&[u8]],
) -> Result<Word, i32> {
    let mut pairs: Vec<(u32, Word)> = Vec::with_capacity(5);
    let mut owned: Vec<Word> = Vec::with_capacity(5);
    if spec.args_sym != u32::MAX {
        // SAFETY: `ctx` is exclusively borrowed and valid.
        let args_arr = unsafe { build_argv_array(ctx, raw_args) }?;
        pairs.push((spec.args_sym, args_arr));
        owned.push(args_arr);
    }
    if spec.env_sym != u32::MAX {
        // SAFETY: Empty slice requires no retained elements.
        let Ok(env_map) = (unsafe { ctx.heap.alloc_pmap(&[]) }) else {
            // SAFETY: `owned` holds our live temporary Words on `ctx.heap`.
            unsafe { release_items(ctx, &owned) };
            return Err(2);
        };
        pairs.push((spec.env_sym, env_map));
        owned.push(env_map);
    }
    for sym in [spec.stderr_sym, spec.stdin_sym, spec.stdout_sym] {
        if sym != u32::MAX {
            // SAFETY: Empty slice requires no retained elements.
            let Ok(empty_arr) = (unsafe { ctx.heap.alloc_pvec(&[]) }) else {
                // SAFETY: `owned` holds our live temporary Words on `ctx.heap`.
                unsafe { release_items(ctx, &owned) };
                return Err(2);
            };
            pairs.push((sym, empty_arr));
            owned.push(empty_arr);
        }
    }
    pairs.sort_by_key(|&(id, _)| id);
    // SAFETY: All values in `pairs` are live owned Words in `ctx.heap`.
    let rec = unsafe { ctx.heap.alloc_record(&pairs) };
    // SAFETY: `alloc_record` retained every value (or failed cleanly); drop our temp owns.
    unsafe { release_items(ctx, &owned) };
    rec.map_err(|_| 2)
}

#[expect(unsafe_code, reason = "inspecting returned Word for AOT exit protocol")]
unsafe fn finish_aot_result(
    ctx: &mut RtContext,
    ret: Word,
    output_mode: i32,
    cli_entry: bool,
) -> i32 {
    // SAFETY: `ret` is an owned live Word returned by `entry` belonging to `ctx.heap`.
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
                let formatted = format_word_canonical(ctx, ret);
                let _ = writeln!(std::io::stdout(), "{formatted}");
            }
        } else if output_mode == 1 {
            let formatted = format_word_canonical(ctx, ret);
            let _ = writeln!(std::io::stdout(), "{formatted}");
        } else if output_mode == 2 {
            if let Some(n) = ret.as_int() {
                exit_code = n as i32;
            } else if user_atom_id_of(ctx, ret).is_some() {
                exit_code = 1;
            }
        }
        let _ = std::io::stdout().flush();
        let _ = std::io::stderr().flush();
        let _ = ctx.heap.dec_rc(ret);
        if ctx.heap.live_objects() != 0 {
            return 2;
        }
        exit_code
    }
}

/// Core AOT process entrypoint driver invoked by `zed_aot_run` in `libzed_aot_rt.a`.
///
/// # Safety
/// `entry` must be a valid `zed_entry_*` C-ABI wrapper; when `cli_spec` is
/// non-null it must point to a valid [`AotCliSpec`]; when `argc > 0` and `argv`
/// is non-null, `argv` must contain `argc` NUL-terminated C strings.
#[expect(
    unsafe_code,
    reason = "C-ABI AOT entrypoint invocation and argv marshaling"
)]
pub unsafe fn run_aot_entry(
    entry: unsafe extern "C" fn(*mut RtContext, *const Word, usize) -> Word,
    stack_limit: u32,
    caps_bits: i32,
    output_mode: i32,
    cli_spec: *const AotCliSpec,
    argc: i32,
    argv: *const *const u8,
) -> i32 {
    let caps = PortCaps {
        stdin: (caps_bits & 1) != 0,
        stdout: (caps_bits & 2) != 0,
        stderr: (caps_bits & 4) != 0,
        clock: (caps_bits & 8) != 0,
        ..PortCaps::default()
    };
    let mut ctx = RtContext::new(stack_limit).with_ports(Box::new(StdPortHost::new(caps)));
    let spec = if cli_spec.is_null() {
        None
    } else {
        // SAFETY: Caller guarantees non-null `cli_spec` points to a valid `AotCliSpec`.
        Some(unsafe { *cli_spec })
    };
    match spec {
        Some(s) if s.entry_arity == 1 => {
            // SAFETY: Caller guarantees POSIX `argc`/`argv` validity.
            let Ok(raw_args) = (unsafe { collect_c_argv(argc, argv) }) else {
                return 2;
            };
            // SAFETY: `ctx` is exclusively borrowed and live.
            let Ok(main_args) = (unsafe { build_main_args_record(&mut ctx, &s, &raw_args) }) else {
                return 2;
            };
            // SAFETY: `entry` expects 1 boxed `Word` matching `s.param0_owned`.
            let ret = unsafe { entry(&raw mut ctx, &raw const main_args, 1) };
            if s.param0_owned == 0 {
                // SAFETY: Callee borrowed `main_args`; driver releases its single ref.
                let _ = unsafe { ctx.heap.dec_rc(main_args) };
            }
            // SAFETY: `ret` belongs to `ctx.heap`.
            unsafe { finish_aot_result(&mut ctx, ret, output_mode, true) }
        }
        _ => {
            // SAFETY: 0-arg `main()` wrapper invocation.
            let ret = unsafe { entry(&raw mut ctx, std::ptr::null(), 0) };
            // SAFETY: `ret` belongs to `ctx.heap`.
            unsafe { finish_aot_result(&mut ctx, ret, output_mode, false) }
        }
    }
}

#[cfg(test)]
#[path = "rt_cli_tests.rs"]
mod tests;
