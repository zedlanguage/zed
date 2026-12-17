//! Standalone AOT & JIT `argc`/`argv` -> `MainArgs` record marshaling and
//! `zed_aot_run` process driver (`R9-05/aot-cli-stdio`, `design/03-06 §6.4`).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both `zed-codegen` (for JIT / tests / PMU scaling) and the standalone
//! `< 1 MB` `libzed_aot_rt.a` archive.

use std::ffi::CStr;
use std::io::Write as _;

use zed_rt::{
    ExitReclaimError, ExitReclaimPolicy, ExitReclaimReport, MainLimits, OwnedWord, PortCaps,
    ResourceFinalizerRegistry, RtContext, StdPortHost, Word,
};

use crate::rt_cmp::format_word_canonical;
use crate::rt_shims::{release_items, user_atom_id_of};

/// Bit flag ORed into `output_mode` passed to `zed_aot_run` / `zed_aot_run_scalar`
/// to select [`ExitReclaimPolicy::ExitNoFreePure`] (`EXIT-nofree`, `design/05-01 §2.9(3)`).
pub const AOT_MODE_EXIT_NOFREE_FLAG: i32 = 1 << 8;

/// Splits a packed C-ABI AOT `raw_mode` word into `(output_mode, ExitReclaimPolicy)`.
#[must_use]
pub const fn decode_output_mode_and_reclaim(raw_mode: i32) -> (i32, ExitReclaimPolicy) {
    let policy = if (raw_mode & AOT_MODE_EXIT_NOFREE_FLAG) != 0 {
        ExitReclaimPolicy::ExitNoFreePure
    } else {
        ExitReclaimPolicy::FullTeardownVerify
    };
    (raw_mode & !AOT_MODE_EXIT_NOFREE_FLAG, policy)
}

/// Encodes `(output_mode, policy)` into the packed C-ABI AOT `mode_bits` word.
#[must_use]
pub const fn encode_output_mode_and_reclaim(output_mode: i32, policy: ExitReclaimPolicy) -> i32 {
    match policy {
        ExitReclaimPolicy::FullTeardownVerify => output_mode & !AOT_MODE_EXIT_NOFREE_FLAG,
        ExitReclaimPolicy::ExitNoFreePure => output_mode | AOT_MODE_EXIT_NOFREE_FLAG,
    }
}

/// Safe linear-handle normal-exit reclamation helper for JIT/test and host
/// drivers, delegating directly to [`zed_rt::RtHeap::exit_reclaim_owned_roots`].
pub fn finish_owned_exit_reclaim<C>(
    ctx: &mut RtContext,
    pure_roots: &mut Vec<OwnedWord>,
    resources: &mut ResourceFinalizerRegistry<C>,
    res_ctx: &mut C,
    policy: ExitReclaimPolicy,
) -> Result<ExitReclaimReport, ExitReclaimError> {
    ctx.heap
        .exit_reclaim_owned_roots(resources, res_ctx, pure_roots, policy)
}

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
    /// Byte length of the extended grant table following this descriptor, or zero.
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
    if !argv.is_aligned() {
        return Err(2);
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
        let Ok(env_map) = ctx.heap.alloc_pmap_empty() else {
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
    for i in 1..pairs.len() {
        let mut j = i;
        while j > 0 && pairs[j - 1].0 > pairs[j].0 {
            pairs.swap(j - 1, j);
            j -= 1;
        }
    }
    // SAFETY: All values in `pairs` are live owned Words in `ctx.heap`.
    let rec = unsafe { ctx.heap.alloc_record(&pairs) };
    // SAFETY: `alloc_record` retained every value (or failed cleanly); drop our temp owns.
    unsafe { release_items(ctx, &owned) };
    rec.map_err(|_| 2)
}

#[expect(
    unsafe_code,
    reason = "inspecting returned Word and reclaiming AOT exit roots via zed-rt exit_reclaim_raw"
)]
unsafe fn finish_aot_result(
    ctx: &mut RtContext,
    pure_roots: &[Word],
    ret: Word,
    raw_output_mode: i32,
    cli_entry: bool,
) -> i32 {
    let (output_mode, policy) = decode_output_mode_and_reclaim(raw_output_mode);
    // SAFETY: `ret` and every word in `pure_roots` are owned live Words belonging to `ctx.heap`.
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
        let mut resources = ResourceFinalizerRegistry::<()>::new();
        let _ = resources.register("aot_stdout_flush", &[], |_| {
            let _ = std::io::stdout().flush();
        });
        let _ = resources.register("aot_stderr_flush", &[], |_| {
            let _ = std::io::stderr().flush();
        });
        match ctx
            .heap
            .exit_reclaim_raw_roots(&mut resources, &mut (), pure_roots, policy)
        {
            Ok(_) => exit_code,
            Err(_) => 2,
        }
    }
}

/// Decodes scalar grants embedded by the object emitter.
#[must_use]
pub(crate) fn scalar_port_caps(bits: i32) -> PortCaps {
    PortCaps {
        stdin: bits & 1 != 0,
        stdout: bits & 2 != 0,
        stderr: bits & 4 != 0,
        clock: bits & 8 != 0,
        log: bits & 16 != 0,
        pmu: bits & 32 != 0,
        ..PortCaps::default()
    }
}

/// Restores file, environment, executable, network, and `MainLimits` grants from
/// tagged records emitted by `obj_emit_main::encode_grant_table`.
pub(crate) fn decode_grant_table(
    mut caps: PortCaps,
    mut bytes: &[u8],
) -> Option<(PortCaps, MainLimits)> {
    let mut limits = MainLimits::unbounded();
    while let Some((&tag, tail)) = bytes.split_first() {
        bytes = tail;
        match tag {
            b'r' => caps = caps.allow_read(next_grant_string(&mut bytes)?).ok()?,
            b'w' => caps = caps.allow_write(next_grant_string(&mut bytes)?).ok()?,
            b'e' => caps = caps.allow_env(next_grant_string(&mut bytes)?).ok()?,
            b'p' => {
                let exe = next_grant_string(&mut bytes)?;
                let mut grant = zed_rt::port_proc::ProcGrant::new(exe).ok()?;
                loop {
                    let name = next_grant_string(&mut bytes)?;
                    if name.is_empty() {
                        break;
                    }
                    grant = grant.allow_env(name).ok()?;
                }
                caps = caps.allow_proc_spawn(grant);
            }
            b'c' | b'l' => {
                let host_s = next_grant_string(&mut bytes)?;
                let host = zed_rt::port_net::HostPattern::parse_str(host_s).ok()?;
                let start = next_le_u16(&mut bytes)?;
                let end = next_le_u16(&mut bytes)?;
                let range = zed_rt::port_net::PortRange::new(start, end).ok()?;
                let grant = zed_rt::port_net::NetGrant::new(host, range);
                caps = if tag == b'c' {
                    caps.allow_net_connect(grant)
                } else {
                    caps.allow_net_listen(grant)
                };
            }
            b'M' => {
                let steps = next_le_u64(&mut bytes)?;
                let wall = next_le_u64(&mut bytes)?;
                let heap = next_le_u64(&mut bytes)?;
                limits.max_steps = (steps != u64::MAX).then_some(steps);
                limits.max_wall_ns = (wall != u64::MAX).then_some(wall);
                limits.max_heap_bytes = if heap == u64::MAX {
                    None
                } else {
                    Some(usize::try_from(heap).ok()?)
                };
            }
            _ => return None,
        }
    }
    Some((caps, limits))
}

fn next_le_u16(bytes: &mut &[u8]) -> Option<u16> {
    let (head, rest) = bytes.split_at_checked(2)?;
    *bytes = rest;
    Some(u16::from_le_bytes([head[0], head[1]]))
}

fn next_le_u64(bytes: &mut &[u8]) -> Option<u64> {
    let (head, rest) = bytes.split_at_checked(8)?;
    *bytes = rest;
    let arr: [u8; 8] = head.try_into().ok()?;
    Some(u64::from_le_bytes(arr))
}

fn next_grant_string<'a>(bytes: &mut &'a [u8]) -> Option<&'a str> {
    let end = bytes.iter().position(|&b| b == 0)?;
    let (value, rest) = bytes.split_at(end);
    *bytes = &rest[1..];
    std::str::from_utf8(value).ok()
}

/// Core AOT process entrypoint driver invoked by `zed_aot_run` in `libzed_aot_rt.a`.
///
/// # Safety
/// `entry` must be a valid `zed_entry_*` C-ABI wrapper; when `cli_spec` is
/// non-null it must point to a valid [`AotCliSpec`] followed by `reserved` readable
/// bytes in the same allocation. When `argc > 0` and `argv`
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
    if argc >= 2 {
        // SAFETY: Caller guarantees POSIX `argc`/`argv` validity when `argc >= 2`.
        if let Ok(raw_args) = (unsafe { collect_c_argv(argc, argv) })
            && raw_args.get(1).copied() == Some(zed_rt::ZED_ISOLATE_WORKER_ARG.as_bytes())
        {
            return zed_rt::run_ffi_isolate_child_worker();
        }
    }
    let mut caps = scalar_port_caps(caps_bits);
    let mut limits = MainLimits::unbounded();
    if !cli_spec.is_null() && !cli_spec.is_aligned() {
        return 2;
    }
    // SAFETY: Caller supplies either null or an aligned live descriptor.
    let spec = unsafe { cli_spec.as_ref() };
    if let Some(spec) = spec
        && spec.reserved != 0
    {
        let grant_len = spec.reserved as usize;
        if grant_len > isize::MAX as usize {
            return 2;
        }
        // SAFETY: The descriptor and its grant table form one caller-provided allocation.
        let bytes = unsafe { std::slice::from_raw_parts(cli_spec.add(1).cast::<u8>(), grant_len) };
        let Some((decoded_caps, decoded_limits)) = decode_grant_table(caps, bytes) else {
            return 2;
        };
        caps = decoded_caps;
        limits = decoded_limits;
    }
    let eff_limits = MainLimits {
        max_stack_depth: Some(limits.max_stack_depth.unwrap_or(stack_limit)),
        ..limits
    };
    // SAFETY: The entry and argv satisfy this function's caller contract.
    unsafe {
        run_aot_with_host(
            entry,
            Box::new(StdPortHost::new(caps)),
            eff_limits,
            output_mode,
            spec,
            argc,
            argv,
        )
    }
}

/// Runs the compiled entry with the host and limits decoded by its archive entry point.
///
/// # Safety
/// `entry` must be a live compiled wrapper for the arity in `spec`, and any
/// non-null `argv` must identify `argc` valid C strings when `argc > 0`.
#[expect(unsafe_code, reason = "invocation of a compiled AOT entry with C argv")]
pub(crate) unsafe fn run_aot_with_host(
    entry: unsafe extern "C" fn(*mut RtContext, *const Word, usize) -> Word,
    host: Box<dyn zed_rt::RtPortHost>,
    limits: MainLimits,
    output_mode: i32,
    spec: Option<&AotCliSpec>,
    argc: i32,
    argv: *const *const u8,
) -> i32 {
    let mut ctx = RtContext::with_main_limits(limits).with_ports(host);
    match spec {
        Some(s) if s.entry_arity == 1 => {
            // SAFETY: Caller guarantees POSIX `argc`/`argv` validity.
            let Ok(raw_args) = (unsafe { collect_c_argv(argc, argv) }) else {
                return 2;
            };
            // SAFETY: `ctx` is exclusively borrowed and live.
            let Ok(main_args) = (unsafe { build_main_args_record(&mut ctx, s, &raw_args) }) else {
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
            unsafe { finish_aot_result(&mut ctx, pure_roots, ret, output_mode, true) }
        }
        _ => {
            // SAFETY: 0-arg `main()` wrapper invocation.
            let ret = unsafe { entry(&raw mut ctx, std::ptr::null(), 0) };
            // SAFETY: `ret` is an owned live Word on `ctx.heap`.
            unsafe { finish_aot_result(&mut ctx, &[ret], ret, output_mode, false) }
        }
    }
}

#[cfg(test)]
#[path = "rt_cli_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "rt_cli_grant_tests.rs"]
mod grant_table_tests;
