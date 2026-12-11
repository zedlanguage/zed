//! C-ABI runtime entrypoints and trampolines for in-language `.zed` `compile(...)`
//! expressions (`R7-01/rt-compile`, `design/05-02 §3.6(3)`).
//!
//! Supports both:
//! 1. Live Layer-4 JIT specialization via [`crate::RtCompileHost`] attached to
//!    [`RtContext`] (checking capability grants, `RtCompileCache`, and `StageLimits`);
//! 2. Zero-compiler-symbol standalone AOT / fallback partial-application closures
//!    preserving identical semantics and `live_objects() == 0`.

use std::marker::PhantomData;

use crate::abi::{ctx_mut, slice_from_raw};
use crate::owned::{OwnedWord, WordRef};
use crate::rt_compile_hook::RtCompileHookResult;
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom, tag};

type RtCompileTrampolineFn = unsafe extern "C" fn(*mut RtContext, Word, *const Word, usize) -> Word;

/// 8-byte-aligned `[tail_fn = 0, c_fn]` closure dispatch descriptor matching
/// `zed-codegen`'s tagged closure ABI (`(desc_addr | 1)`) even under `-Oz`
/// 1-byte code alignment.
#[repr(C, align(8))]
struct CClosureDesc {
    tail_fn: usize,
    c_fn: RtCompileTrampolineFn,
}

static HOST_TRAMPOLINE_DESC: CClosureDesc = CClosureDesc {
    tail_fn: 0,
    c_fn: zed_rt_compile_host_trampoline,
};

static PARTIAL_TRAMPOLINE_DESC: CClosureDesc = CClosureDesc {
    tail_fn: 0,
    c_fn: zed_rt_compile_partial_trampoline,
};

#[derive(Clone, Copy)]
struct RtCompileAtoms {
    perm_denied: u32,
    invalid_limit: u32,
    type_mismatch: u32,
    arity_mismatch: u32,
    alloc_failed: u32,
}

impl RtCompileAtoms {
    const fn unpack(pack0: u64, pack1: u64, alloc_failed: u32) -> Self {
        Self {
            perm_denied: pack0 as u32,
            invalid_limit: (pack0 >> 32) as u32,
            type_mismatch: pack1 as u32,
            arity_mismatch: (pack1 >> 32) as u32,
            alloc_failed,
        }
    }
}

/// Binds an in-language `compile(target, static_args...)` expression into an
/// executable closure handle (either host JIT-compiled or partial-application
/// fallback), validating `StageLimits(W, M)` and closure arity fail-closed.
///
/// `args[0]` is `work_limit: int`, `args[1]` is `mem_limit: int`, `args[2]` is
/// `target_clo: Closure`, and `args[3..]` are borrowed static specialization arguments.
/// All input words are borrowed; returns one owned [`Word`].
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `args_ptr` must point to
/// `args_len` initialized live [`Word`]s from `ctx`.
#[expect(
    unsafe_code,
    reason = "exporting unmangled C-ABI runtime compile entrypoint for Cranelift JIT/AOT"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_compile_bind(
    ctx: *mut RtContext,
    atoms_pack0: u64,
    atoms_pack1: u64,
    alloc_failed: u32,
    target_func_id: i64,
    args_ptr: *const Word,
    args_len: usize,
) -> Word {
    let atoms = RtCompileAtoms::unpack(atoms_pack0, atoms_pack1, alloc_failed);
    // SAFETY: Caller guarantees `ctx` and `(args_ptr, args_len)` satisfy C-ABI preconditions.
    let (Some(c), Some(args)) = (unsafe { ctx_mut(ctx) }, unsafe {
        slice_from_raw(args_ptr, args_len)
    }) else {
        return Word::atom(atoms.type_mismatch);
    };
    if args.len() < 3 {
        return Word::atom(atoms.arity_mismatch);
    }
    let (Some(work_i), Some(mem_i)) = (args[0].as_int(), args[1].as_int()) else {
        return Word::atom(atoms.invalid_limit);
    };
    if work_i <= 0 || mem_i <= 0 {
        return Word::atom(atoms.invalid_limit);
    }
    let work_limit = work_i as u64;
    let Ok(mem_limit) = usize::try_from(mem_i) else {
        return Word::atom(atoms.invalid_limit);
    };
    let target_clo = args[2];
    let static_args = &args[3..];
    let Ok((_, target_arity, _)) = c.heap.closure_info_inner(target_clo) else {
        return Word::atom(atoms.type_mismatch);
    };
    if static_args.len() > usize::from(target_arity) {
        return Word::atom(atoms.arity_mismatch);
    }
    let remaining_arity = target_arity.saturating_sub(static_args.len() as u16);

    if let Some(word) =
        try_compile_via_host(c, target_func_id, work_limit, mem_limit, static_args, atoms)
    {
        return word;
    }

    let mut caps = Vec::with_capacity(3 + static_args.len());
    caps.push(Word::int(i64::from(atoms.type_mismatch)));
    caps.push(Word::int(i64::from(atoms.arity_mismatch)));
    caps.push(target_clo);
    caps.extend_from_slice(static_args);
    let fn_ptr = (&raw const PARTIAL_TRAMPOLINE_DESC as usize) | 1;
    c.heap
        .alloc_closure_inner(fn_ptr, remaining_arity, &caps)
        .unwrap_or_else(|_| Word::atom(atoms.alloc_failed))
}

fn try_compile_via_host(
    c: &mut RtContext,
    target_func_id: i64,
    work_limit: u64,
    mem_limit: usize,
    static_args: &[Word],
    atoms: RtCompileAtoms,
) -> Option<Word> {
    let mut host = c.take_rt_compile_host()?;
    let heap_id = c.heap.heap_id();
    let refs: Vec<WordRef<'_>> = static_args
        .iter()
        .map(|&w| WordRef {
            word: w,
            heap_id: if w.is_heap_ptr() { heap_id } else { 0 },
            _heap: PhantomData,
        })
        .collect();
    let outcome = host.compile_target(&c.heap, target_func_id, work_limit, mem_limit, &refs);
    c.set_rt_compile_host(host);
    match outcome {
        RtCompileHookResult::CompiledHandle {
            handle_id,
            remaining_arity,
        } => {
            let caps = [
                Word::int(handle_id.cast_signed()),
                Word::int(i64::from(atoms.perm_denied)),
                Word::int(i64::from(atoms.arity_mismatch)),
            ];
            let fn_ptr = (&raw const HOST_TRAMPOLINE_DESC as usize) | 1;
            Some(
                c.heap
                    .alloc_closure_inner(fn_ptr, remaining_arity, &caps)
                    .unwrap_or_else(|_| Word::atom(atoms.alloc_failed)),
            )
        }
        RtCompileHookResult::Refused(atom_id) => Some(Word::atom(map_refusal_atom(atom_id, atoms))),
        RtCompileHookResult::Fallback => None,
    }
}

const fn map_refusal_atom(raw: u32, atoms: RtCompileAtoms) -> u32 {
    match raw {
        builtin_atom::PERMISSION_DENIED => atoms.perm_denied,
        builtin_atom::INVALID_LIMIT => atoms.invalid_limit,
        builtin_atom::ARITY_MISMATCH => atoms.arity_mismatch,
        builtin_atom::ALLOC_FAILED => atoms.alloc_failed,
        builtin_atom::TYPE_MISMATCH => atoms.type_mismatch,
        other => other,
    }
}

fn release_owned_slice(ctx: &mut RtContext, args: &[Word]) {
    for &w in args {
        let _ = ctx.heap.dec_rc_inner(w);
    }
}

/// Closure trampoline dispatching directly into a host-compiled [`crate::RtCompileHost`]
/// native handle while obeying Zed's closure ABI (consumes `args[0..args_len]` owned).
///
/// # Safety
/// Called exclusively via Zed's `ApplyTarget::Indirect` closure dispatch with a valid
/// `ctx`, live closure `clo`, and `args_len` owned argument [`Word`]s at `args_ptr`.
#[expect(
    unsafe_code,
    reason = "C-ABI closure trampoline bridging indirect apply to RtCompileHost"
)]
unsafe extern "C" fn zed_rt_compile_host_trampoline(
    ctx: *mut RtContext,
    clo: Word,
    args_ptr: *const Word,
    args_len: usize,
) -> Word {
    // SAFETY: Indirect closure dispatch supplies exclusively borrowed `ctx` and valid args slice.
    let (Some(c), Some(args)) = (unsafe { ctx_mut(ctx) }, unsafe {
        slice_from_raw(args_ptr, args_len)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let (arity, handle_id, perm_denied, arity_mismatch) = match c.heap.closure_info_inner(clo) {
        Ok((_, arity, caps)) if caps.len() >= 3 => (
            arity,
            caps[0].as_int().unwrap_or(0).cast_unsigned(),
            caps[1]
                .as_int()
                .map_or(builtin_atom::PERMISSION_DENIED, |v| v as u32),
            caps[2]
                .as_int()
                .map_or(builtin_atom::ARITY_MISMATCH, |v| v as u32),
        ),
        _ => {
            release_owned_slice(c, args);
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        }
    };
    if args.len() != usize::from(arity) {
        release_owned_slice(c, args);
        return Word::atom(arity_mismatch);
    }
    let Some(mut host) = c.take_rt_compile_host() else {
        release_owned_slice(c, args);
        return Word::atom(perm_denied);
    };
    let heap_id = c.heap.heap_id();
    let owned_args: Vec<OwnedWord> = args
        .iter()
        .map(|&w| {
            if w.tag() == tag::HEAP_PTR {
                OwnedWord::heap_word(heap_id, w)
            } else {
                OwnedWord::scalar_unchecked(w)
            }
        })
        .collect();
    let res = host.invoke_handle(c, handle_id, &owned_args);
    c.set_rt_compile_host(host);
    for ow in owned_args {
        let _ = c.heap.release(ow);
    }
    match res {
        Ok(out) => out.into_raw_word(),
        Err(atom_id) => Word::atom(atom_id),
    }
}

/// Closure trampoline executing partial application `[static_args..., dyn_args...]`
/// against the captured target closure (used by standalone AOT ELFs and `StageLimits`
/// fallback with zero compiler symbols and exact Perceus RC balance).
///
/// # Safety
/// Called exclusively via Zed's `ApplyTarget::Indirect` closure dispatch with a valid
/// `ctx`, live closure `clo`, and `args_len` owned argument [`Word`]s at `args_ptr`.
#[expect(
    unsafe_code,
    reason = "C-ABI closure trampoline forwarding partial-applied args to target closure"
)]
unsafe extern "C" fn zed_rt_compile_partial_trampoline(
    ctx: *mut RtContext,
    clo: Word,
    args_ptr: *const Word,
    args_len: usize,
) -> Word {
    // SAFETY: Indirect closure dispatch supplies exclusively borrowed `ctx` and valid args slice.
    let (Some(c), Some(dyn_args)) = (unsafe { ctx_mut(ctx) }, unsafe {
        slice_from_raw(args_ptr, args_len)
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let (arity, type_mismatch, arity_mismatch, target_clo, static_copy) =
        match c.heap.closure_info_inner(clo) {
            Ok((_, arity, caps)) if caps.len() >= 3 => (
                arity,
                caps[0]
                    .as_int()
                    .map_or(builtin_atom::TYPE_MISMATCH, |v| v as u32),
                caps[1]
                    .as_int()
                    .map_or(builtin_atom::ARITY_MISMATCH, |v| v as u32),
                caps[2],
                caps[3..].to_vec(),
            ),
            _ => {
                release_owned_slice(c, dyn_args);
                return Word::atom(builtin_atom::TYPE_MISMATCH);
            }
        };
    if dyn_args.len() != usize::from(arity) {
        release_owned_slice(c, dyn_args);
        return Word::atom(arity_mismatch);
    }
    let Ok((raw_target_fn_ptr, _, _)) = c.heap.closure_info_inner(target_clo) else {
        release_owned_slice(c, dyn_args);
        return Word::atom(type_mismatch);
    };
    if raw_target_fn_ptr == 0 {
        release_owned_slice(c, dyn_args);
        return Word::atom(type_mismatch);
    }
    let target_fn_ptr = if (raw_target_fn_ptr & 1) != 0 {
        let desc_ptr = (raw_target_fn_ptr & !1usize) as *const [usize; 2];
        // SAFETY: Compiled Zed closures store `(desc_addr | 1)` pointing to static
        // align-8 `[tail_fn, c_adapter_fn]`; direct C trampolines store an even pointer.
        unsafe { (*desc_ptr)[1] }
    } else {
        raw_target_fn_ptr
    };
    if target_fn_ptr == 0 {
        release_owned_slice(c, dyn_args);
        return Word::atom(type_mismatch);
    }
    let mut combined = Vec::with_capacity(static_copy.len() + dyn_args.len());
    for &s in &static_copy {
        if c.heap.inc_rc_inner(s).is_err() {
            release_owned_slice(c, &combined);
            release_owned_slice(c, dyn_args);
            return Word::atom(type_mismatch);
        }
        combined.push(s);
    }
    combined.extend_from_slice(dyn_args);
    // SAFETY: `target_clo` is a live Zed `ObjTag::Closure` whose `fn_ptr` obeys the
    // exact closure trampoline ABI `unsafe extern "C" fn(*mut RtContext, Word, *const Word, usize) -> Word`,
    // consuming all owned elements in `combined` and returning one owned `Word`.
    unsafe {
        let callee: unsafe extern "C" fn(*mut RtContext, Word, *const Word, usize) -> Word =
            std::mem::transmute(target_fn_ptr);
        callee(ctx, target_clo, combined.as_ptr(), combined.len())
    }
}
