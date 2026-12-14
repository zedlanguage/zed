//! Audited C-ABI dynamic symbol loader (`dlopen`/`dlsym`/`dlclose`), IEEE 754
//! FP rounding/MXCSR isolation, SysV/AAPCS64 register-bank foreign dispatcher,
//! and C-ABI export invocation helpers (`R7-03a/foreign-call`, `R7-03a/dag-export`).

use std::ffi::{CString, c_char, c_int, c_void};
use std::os::fd::AsRawFd;
use std::ptr;

use crate::ffi_arena::{FfiArenaLimits, encode_dag_arena};
use crate::ffi_runtime_audit::open_and_audit_library;
use crate::ffi_runtime_desc::candidate_library_paths;
use crate::owned::OwnedWord;
use crate::stack::{DEFAULT_STACK_LIMIT, RtContext};
use crate::word::{Word, builtin_atom, tag};

const RTLD_NOW: c_int = 2;
const RTLD_LOCAL: c_int = 0;
const FE_TONEAREST: c_int = 0;

#[expect(
    unsafe_code,
    reason = "POSIX dynamic loader and C allocator declarations"
)]
unsafe extern "C" {
    fn dlopen(filename: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> c_int;
    fn malloc(size: usize) -> *mut c_void;
}

#[expect(unsafe_code, reason = "C99 fenv rounding mode save/restore from libm")]
#[link(name = "m")]
unsafe extern "C" {
    fn fegetround() -> c_int;
    fn fesetround(round: c_int) -> c_int;
}

/// Safe wrapper around an OS dynamic library handle closed cleanly on drop.
pub(crate) struct DynLibHandle {
    raw: *mut c_void,
}

impl DynLibHandle {
    pub(crate) fn open_checked(library: &str, enforce_ctor_ban: bool) -> Option<Self> {
        for cand in candidate_library_paths(library) {
            let (_guarded_file, target) = if cand.contains('/') {
                let Some(file) = open_and_audit_library(&cand, enforce_ctor_ban) else {
                    continue;
                };
                let fd_path = format!("/proc/self/fd/{}", file.as_raw_fd());
                (Some(file), fd_path)
            } else {
                (None, cand)
            };
            let Ok(cstr) = CString::new(target.as_str()) else {
                continue;
            };
            #[expect(
                unsafe_code,
                reason = "loading audited shared library via POSIX dlopen"
            )]
            // SAFETY: `cstr` is a valid NUL-terminated audited fd path (kept alive by
            // `_guarded_file` across `dlopen`) or a system soname.
            let raw = unsafe { dlopen(cstr.as_ptr(), RTLD_NOW | RTLD_LOCAL) };
            if !raw.is_null() {
                return Some(Self { raw });
            }
        }
        None
    }

    pub(crate) fn symbol(&self, sym: &str) -> Option<*mut c_void> {
        let cstr = CString::new(sym).ok()?;
        #[expect(unsafe_code, reason = "resolving C symbol via POSIX dlsym")]
        // SAFETY: `self.raw` is a live handle returned by `dlopen` and `cstr` is NUL-terminated.
        let ptr = unsafe { dlsym(self.raw, cstr.as_ptr()) };
        (!ptr.is_null()).then_some(ptr)
    }
}

impl Drop for DynLibHandle {
    fn drop(&mut self) {
        if !self.raw.is_null() {
            #[expect(
                unsafe_code,
                reason = "closing loaded shared library handle via dlclose"
            )]
            // SAFETY: `self.raw` is uniquely owned by this handle and opened via `dlopen`.
            let _ = unsafe { dlclose(self.raw) };
            self.raw = ptr::null_mut();
        }
    }
}

/// Packs `(param_prims, raw_args)` into SysV/AAPCS64 integer and float register
/// banks and invokes `sym_ptr` with full IEEE 754 FP rounding/MXCSR isolation.
///
/// Returns `(ret_is_float, raw_u64_bits)`.
pub(crate) fn invoke_c_symbol_isolated_fp(
    sym_ptr: *mut c_void,
    param_prims: &[u8],
    raw_args: &[u64],
    ret_prim: u8,
) -> Option<u64> {
    if param_prims.len() != raw_args.len() {
        return None;
    }
    let mut gpr = [0u64; 6];
    let mut fpr = [0.0f64; 4];
    let mut gi = 0usize;
    let mut fi = 0usize;
    for (&prim, &raw) in param_prims.iter().zip(raw_args.iter()) {
        match prim {
            12 => {
                // F32: store raw f32 bits in low 32 bits of xmm register.
                if fi >= fpr.len() {
                    return None;
                }
                let f = f64::from_bits(raw) as f32;
                fpr[fi] = f64::from_bits(u64::from(f.to_bits()));
                fi += 1;
            }
            13 => {
                // F64
                if fi >= fpr.len() {
                    return None;
                }
                fpr[fi] = f64::from_bits(raw);
                fi += 1;
            }
            _ => {
                if gi >= gpr.len() {
                    return None;
                }
                gpr[gi] = raw;
                gi += 1;
            }
        }
    }
    Some(call_c_fn_with_fp_guard(sym_ptr, gpr, fpr, ret_prim))
}

#[expect(
    unsafe_code,
    reason = "invoking verified C ABI symbol with IEEE 754 FP rounding and MXCSR save/restore"
)]
fn call_c_fn_with_fp_guard(sym_ptr: *mut c_void, g: [u64; 6], f: [f64; 4], ret_prim: u8) -> u64 {
    // SAFETY: `fegetround` / `fesetround` and x86_64 `stmxcsr` / `ldmxcsr`
    // operate strictly on the calling thread's FP control state; `sym_ptr` was
    // resolved by `dlsym` for a statically verified `@foreign` C signature.
    unsafe {
        let saved_round = fegetround();
        #[cfg(target_arch = "x86_64")]
        let saved_csr = {
            let mut csr: u32 = 0;
            std::arch::asm!(
                "stmxcsr [{}]",
                in(reg) &raw mut csr,
                options(nostack, preserves_flags),
            );
            csr
        };
        let _ = fesetround(FE_TONEAREST);
        #[cfg(target_arch = "x86_64")]
        {
            let default_csr: u32 = 0x1F80;
            std::arch::asm!(
                "ldmxcsr [{}]",
                in(reg) &raw const default_csr,
                options(nostack, preserves_flags),
            );
        }

        let ret_bits = match ret_prim {
            12 => {
                let func: extern "C" fn(u64, u64, u64, u64, u64, u64, f64, f64, f64, f64) -> f32 =
                    std::mem::transmute(sym_ptr);
                let v = func(g[0], g[1], g[2], g[3], g[4], g[5], f[0], f[1], f[2], f[3]);
                f64::from(v).to_bits()
            }
            13 => {
                let func: extern "C" fn(u64, u64, u64, u64, u64, u64, f64, f64, f64, f64) -> f64 =
                    std::mem::transmute(sym_ptr);
                let v = func(g[0], g[1], g[2], g[3], g[4], g[5], f[0], f[1], f[2], f[3]);
                v.to_bits()
            }
            _ => {
                let func: extern "C" fn(u64, u64, u64, u64, u64, u64, f64, f64, f64, f64) -> u64 =
                    std::mem::transmute(sym_ptr);
                func(g[0], g[1], g[2], g[3], g[4], g[5], f[0], f[1], f[2], f[3])
            }
        };

        let _ = fesetround(saved_round);
        #[cfg(target_arch = "x86_64")]
        {
            std::arch::asm!(
                "ldmxcsr [{}]",
                in(reg) &raw const saved_csr,
                options(nostack, preserves_flags),
            );
        }
        ret_bits
    }
}

/// Invokes a single-argument C finalizer `void fn(void *handle)` with FP isolation.
pub(crate) fn invoke_c_release_ptr(sym_ptr: *mut c_void, raw_ptr: u64) {
    let _ = call_c_fn_with_fp_guard(sym_ptr, [raw_ptr, 0, 0, 0, 0, 0], [0.0; 4], 0);
}

/// C-ABI entrypoint invoked by Cranelift codegen for direct `@foreign` calls.
///
/// # Safety
/// `ctx` must be a valid exclusive `*mut RtContext`; `desc_ptr[..desc_len]` must
/// be valid readable `ZFFI` bytes; when `args_len > 0`, `args_ptr[..args_len]`
/// must point to valid [`Word`] values.
#[expect(
    unsafe_code,
    reason = "C-ABI runtime entrypoint for direct @foreign calls"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_ffi_call_direct(
    ctx: *mut RtContext,
    desc_ptr: *const u8,
    desc_len: usize,
    args_ptr: *const Word,
    args_len: usize,
) -> Word {
    // SAFETY: Caller passes valid `RtContext`, descriptor slice, and argument slice.
    let Some(rt) = (unsafe { ctx.as_mut() }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if desc_ptr.is_null() {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    }
    // SAFETY: Non-null `desc_ptr` covers `desc_len` readable bytes from `.rodata`.
    let desc_bytes = unsafe { std::slice::from_raw_parts(desc_ptr, desc_len) };
    let args = if args_len == 0 || args_ptr.is_null() {
        &[]
    } else {
        // SAFETY: Caller passed `args_len` initialized `Word` slots on the stack.
        unsafe { std::slice::from_raw_parts(args_ptr, args_len) }
    };
    crate::ffi_runtime::execute_ffi_call_direct(rt, desc_bytes, args)
}

/// C-ABI entrypoint invoked by Cranelift codegen for `@foreign(..., isolate: true)`.
///
/// # Safety
/// Same pointer validity requirements as [`zed_rt_ffi_call_direct`].
#[expect(
    unsafe_code,
    reason = "C-ABI runtime entrypoint for isolated @foreign calls"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_ffi_call_isolated(
    ctx: *mut RtContext,
    desc_ptr: *const u8,
    desc_len: usize,
    args_ptr: *const Word,
    args_len: usize,
) -> Word {
    // SAFETY: Caller passes valid `RtContext`, descriptor slice, and argument slice.
    let Some(rt) = (unsafe { ctx.as_mut() }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if desc_ptr.is_null() {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    }
    // SAFETY: Non-null `desc_ptr` covers `desc_len` readable bytes from `.rodata`.
    let desc_bytes = unsafe { std::slice::from_raw_parts(desc_ptr, desc_len) };
    let args = if args_len == 0 || args_ptr.is_null() {
        &[]
    } else {
        // SAFETY: Caller passed `args_len` initialized `Word` slots on the stack.
        unsafe { std::slice::from_raw_parts(args_ptr, args_len) }
    };
    crate::ffi_runtime::execute_ffi_call_isolated(rt, desc_bytes, args)
}

/// C-ABI entrypoint promptly releasing a live direct or isolated `@foreign` handle
/// without waiting for [`RtContext`] teardown.
///
/// # Safety
/// `ctx` must be null or a valid exclusive `*mut RtContext`.
#[expect(
    unsafe_code,
    reason = "C-ABI runtime entrypoint for prompt @foreign handle release"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_ffi_handle_release(
    ctx: *mut RtContext,
    handle_tag: u64,
    handle_payload: u64,
) -> Word {
    // SAFETY: Caller guarantees `ctx` is null or exclusively borrowed.
    let Some(rt) = (unsafe { ctx.as_mut() }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    Word::bool(rt.release_ffi_handle(Word {
        tag: handle_tag,
        payload: handle_payload,
    }))
}

/// Marshaling argument record passed by `--c-library` C bridge wrappers to
/// [`zed_rt_export_invoke`].
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct ExportInvokeArg {
    /// `0` = raw `Word { tag: a, payload: b }`, `1` = lent UTF-8 string `(ptr = a, len = b)`.
    pub kind: u64,
    /// Tag (`kind == 0`) or UTF-8 pointer (`kind == 1`).
    pub a: u64,
    /// Payload (`kind == 0`) or byte length (`kind == 1`).
    pub b: u64,
}

/// C-ABI bridge entrypoint invoked by `--c-library` `@export("c")` trampolines.
///
/// Creates a scoped [`RtContext`], marshals lent C arguments into [`Word`]s,
/// invokes the compiled `zed_entry_*` function, optionally serializes heap DAG
/// returns into a single `malloc()`-backed [`crate::ffi_arena::FfiArenaBuf`]
/// freed via C `free()` (`<prefix>_free`), releases all heap allocations, and
/// enforces `ctx.heap.live_objects() == 0`.
///
/// Returns `0` on clean completion, `1` on invalid arguments / heap leak, `2`
/// on arena serialization error.
///
/// # Safety
/// `entry` must be a valid compiled `zed_entry_*` wrapper; `args_ptr[..args_len]`
/// must be valid [`ExportInvokeArg`] slots; `out_word` must be non-null writable.
#[expect(
    unsafe_code,
    reason = "C-ABI bridge entrypoint for @export(\"c\") libraries"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_export_invoke(
    entry: unsafe extern "C" fn(*mut RtContext, *const Word, usize) -> Word,
    args_ptr: *const ExportInvokeArg,
    args_len: usize,
    owned_mask: u64,
    arena_mode: u8,
    out_word: *mut Word,
    out_arena_ptr: *mut *mut c_void,
    out_arena_len: *mut usize,
) -> u32 {
    if out_word.is_null() {
        return 1;
    }
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let max_args = (isize::MAX as usize) / std::mem::size_of::<ExportInvokeArg>();
    let raw_args = if args_len == 0 {
        &[]
    } else if args_ptr.is_null() || args_len > max_args {
        return 1;
    } else {
        // SAFETY: Caller passes `args_len` initialized `ExportInvokeArg` records.
        unsafe { std::slice::from_raw_parts(args_ptr, args_len) }
    };
    let Some(words) = marshal_export_args(&mut ctx, raw_args) else {
        return 1;
    };
    // SAFETY: `entry` is a valid compiled `zed_entry_*` matching `words.len()`.
    let ret = unsafe {
        entry(
            &raw mut ctx,
            if words.is_empty() {
                ptr::null()
            } else {
                words.as_ptr()
            },
            words.len(),
        )
    };
    for (idx, &w) in words.iter().enumerate() {
        if idx >= 64 || (owned_mask & (1u64 << idx)) == 0 {
            // SAFETY: Callee borrowed parameter `idx`; bridge releases its temporary ref.
            let _ = unsafe { ctx.heap.dec_rc(w) };
        }
    }
    let atom_payload_id = if ret.tag == tag::HEAP_PTR {
        // SAFETY: `ret` is a live `Word` owned by `ctx.heap` prior to `dec_rc`.
        unsafe { ctx.heap.atom_payload_parts(ret) }
            .ok()
            .map(|(id, _)| id)
    } else {
        None
    };
    // SAFETY: `out_word` was verified non-null above.
    unsafe {
        *out_word = atom_payload_id.map_or(ret, Word::atom);
    }
    let rc = finish_export_return(
        &mut ctx,
        ret,
        arena_mode != 0 && atom_payload_id.is_none(),
        out_arena_ptr,
        out_arena_len,
    );
    if ctx.heap.live_objects() != 0 {
        return 1;
    }
    rc
}

fn marshal_scalar_arg(t: u64, payload: u64) -> Option<Word> {
    match t {
        tag::UNIT if payload == 0 => Some(Word::unit()),
        tag::BOOL if payload <= 1 => Some(Word::bool(payload != 0)),
        tag::INT => Some(Word::int(payload as i64)),
        tag::F64 => Some(Word::f64(f64::from_bits(payload))),
        tag::ATOM => u32::try_from(payload).ok().map(Word::atom),
        _ => None,
    }
}

#[expect(
    unsafe_code,
    reason = "marshaling validated C-ABI export arguments into scoped RtContext heap"
)]
fn marshal_export_args(ctx: &mut RtContext, raw_args: &[ExportInvokeArg]) -> Option<Vec<Word>> {
    let mut words = Vec::with_capacity(raw_args.len());
    for arg in raw_args {
        let w = match arg.kind {
            0 => {
                let Some(sw) = marshal_scalar_arg(arg.a, arg.b) else {
                    release_temp_words(ctx, &words);
                    return None;
                };
                sw
            }
            1 => {
                let bytes = if arg.b == 0 {
                    &[]
                } else if arg.a == 0 || arg.b > isize::MAX as u64 {
                    release_temp_words(ctx, &words);
                    return None;
                } else {
                    // SAFETY: Non-null pointer and length within `isize::MAX`.
                    unsafe {
                        std::slice::from_raw_parts(arg.a as usize as *const u8, arg.b as usize)
                    }
                };
                let Some(sw) = std::str::from_utf8(bytes)
                    .ok()
                    .and_then(|s| ctx.heap.alloc_rope_str(s).ok())
                else {
                    release_temp_words(ctx, &words);
                    return None;
                };
                sw
            }
            _ => {
                release_temp_words(ctx, &words);
                return None;
            }
        };
        words.push(w);
    }
    Some(words)
}

#[expect(
    unsafe_code,
    reason = "encoding flat DAG arena return buffer or releasing Word before RtContext drop"
)]
fn finish_export_return(
    ctx: &mut RtContext,
    ret: Word,
    want_arena: bool,
    out_arena_ptr: *mut *mut c_void,
    out_arena_len: *mut usize,
) -> u32 {
    let emit_arena = want_arena
        && ret.tag == tag::HEAP_PTR
        && !out_arena_ptr.is_null()
        && !out_arena_len.is_null();
    if emit_arena {
        let lim = FfiArenaLimits::default();
        // SAFETY: `ret` is a live owned `Word` allocated on `ctx.heap`.
        let encode_res = unsafe { OwnedWord::from_raw_word(&ctx.heap, ret) }.map(|owned| {
            let enc = owned
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|w| encode_dag_arena(&ctx.heap, w, &lim).ok());
            let _ = ctx.heap.release(owned);
            enc
        });
        let Ok(Some(buf)) = encode_res else {
            return 2;
        };
        let bytes = buf.as_bytes();
        // SAFETY: Allocating `bytes.len()` via C `malloc` for `<prefix>_free` (`free`).
        let mem = unsafe { malloc(bytes.len().max(1)) };
        if mem.is_null() {
            return 2;
        }
        // SAFETY: `mem` has at least `bytes.len()` writable non-overlapping bytes.
        unsafe {
            ptr::copy_nonoverlapping(bytes.as_ptr(), mem.cast::<u8>(), bytes.len());
            *out_arena_ptr = mem;
            *out_arena_len = bytes.len();
        }
        return 0;
    }
    // SAFETY: `ret` belongs to `ctx.heap`; release before context teardown.
    let _ = unsafe { ctx.heap.dec_rc(ret) };
    0
}

#[expect(unsafe_code, reason = "releasing temp Words in scoped RtContext")]
fn release_temp_words(ctx: &mut RtContext, words: &[Word]) {
    for &w in words {
        // SAFETY: Every Word in `words` was allocated on `ctx.heap` with rc=1.
        let _ = unsafe { ctx.heap.dec_rc(w) };
    }
}
