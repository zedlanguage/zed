//! Security, soundness, and resource-leak regression tests for the `zed-rt` FFI
//! runtime, ELF64 constructor auditor, generational handle registry, and IPC
//! framing (`ffi_runtime_dl`, `ffi_runtime_audit`, `ffi_handle`, `ffi_isolate`).

use std::ffi::c_void;
use std::ptr;

use zed_rt::ffi_handle::{
    ConsumeMode, FailureAtom, FfiHandleError, FfiHandleRegistry, FinalizerReturnMapping,
    HandleConsumePolicy, HandleKind, HandleSpec,
};
use zed_rt::ffi_isolate::{
    IPC_FRAME_HEADER_BYTES, IsolateFailure, IsolateFrame, IsolateFrameKind, MAX_FRAME_HANDLES,
    decode_frame_slice, encode_frame_into,
};
use zed_rt::ffi_runtime_audit::audit_elf64_no_user_ctors;
use zed_rt::ffi_runtime_dl::{
    ExportInvokeArg, zed_rt_export_invoke, zed_rt_ffi_call_direct, zed_rt_ffi_call_isolated,
    zed_rt_ffi_handle_release,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext, RtHeap, Word, builtin_atom, tag};

#[expect(
    unsafe_code,
    reason = "freeing malloc-backed export arena buffer in test"
)]
unsafe extern "C" {
    fn free(ptr: *mut c_void);
}

fn minimal_elf64_header() -> Vec<u8> {
    let mut b = vec![0u8; 64];
    b[0..4].copy_from_slice(b"\x7fELF");
    b[4] = 2; // ELFCLASS64
    b[5] = 1; // ELFDATA2LSB
    b
}

#[test]
fn c_abi_handle_release_and_calls_reject_unaligned_and_null_ctx() {
    let mut buf = [0u64; 4];
    let unaligned_ctx = buf
        .as_mut_ptr()
        .cast::<u8>()
        .wrapping_add(1)
        .cast::<RtContext>();
    #[expect(unsafe_code, reason = "testing C-ABI fail-closed alignment guards")]
    // SAFETY: `unaligned_ctx` is intentionally misaligned to verify `ctx_mut` rejects it without dereferencing.
    unsafe {
        assert_eq!(
            zed_rt_ffi_handle_release(ptr::null_mut(), tag::INT, 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_ffi_handle_release(unaligned_ctx, tag::INT, 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_ffi_call_direct(unaligned_ctx, ptr::null(), 0, ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_ffi_call_isolated(unaligned_ctx, ptr::null(), 0, ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
    }
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    #[expect(
        unsafe_code,
        reason = "testing C-ABI handle release on valid RtContext"
    )]
    // SAFETY: `&raw mut ctx` points to a valid, aligned `RtContext` for the duration of the call.
    let res = unsafe { zed_rt_ffi_handle_release(&raw mut ctx, tag::INT, 999) };
    assert_eq!(res, Word::bool(false));
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[expect(
    unsafe_code,
    reason = "C-ABI test trampoline returning a heap rope with an extra leak"
)]
unsafe extern "C" fn leaking_export_entry(
    ctx: *mut RtContext,
    _args: *const Word,
    _len: usize,
) -> Word {
    // SAFETY: `zed_rt_export_invoke` passes a valid exclusive `*mut RtContext`.
    let rt = unsafe { &mut *ctx };
    // Intentionally leak one extra heap object so `live_objects() != 0` after returning `ret`.
    let _leaked = rt
        .heap
        .alloc_rope_str("leaked-heap-object-0123456789abcdef")
        .ok();
    rt.heap
        .alloc_rope_str("returned-heap-object-0123456789abcdef")
        .unwrap_or(Word::unit())
}

#[expect(
    unsafe_code,
    reason = "C-ABI test trampoline returning a clean heap rope"
)]
unsafe extern "C" fn clean_export_entry(
    ctx: *mut RtContext,
    _args: *const Word,
    _len: usize,
) -> Word {
    // SAFETY: `zed_rt_export_invoke` passes a valid exclusive `*mut RtContext`.
    let rt = unsafe { &mut *ctx };
    rt.heap
        .alloc_rope_str("clean-arena-heap-payload-0123456789abcdef")
        .unwrap_or(Word::unit())
}

#[test]
fn export_invoke_does_not_leak_malloc_arena_on_heap_leak_error() {
    let mut out_word = Word::unit();
    let mut out_arena_ptr: *mut c_void = ptr::null_mut();
    let mut out_arena_len: usize = 0;
    #[expect(
        unsafe_code,
        reason = "invoking zed_rt_export_invoke C-ABI bridge in test"
    )]
    // SAFETY: All pointers are valid stack locals; `export_leaking_object` matches the expected export callback ABI.
    let rc = unsafe {
        zed_rt_export_invoke(
            leaking_export_entry,
            ptr::null(),
            0,
            0,
            1,
            &raw mut out_word,
            &raw mut out_arena_ptr,
            &raw mut out_arena_len,
        )
    };
    assert_eq!(rc, 1, "heap leak must return error code 1");
    assert!(
        out_arena_ptr.is_null(),
        "must not allocate/leak malloc buffer when returning error code 1"
    );
    assert_eq!(out_arena_len, 0);
}

#[test]
fn export_invoke_clean_arena_roundtrip_and_zero_leak() {
    let mut out_word = Word::unit();
    let mut out_arena_ptr: *mut c_void = ptr::null_mut();
    let mut out_arena_len: usize = 0;
    let arg = ExportInvokeArg {
        kind: 0,
        a: tag::INT,
        b: 42,
    };
    #[expect(
        unsafe_code,
        reason = "invoking zed_rt_export_invoke and freeing returned arena"
    )]
    // SAFETY: Both pointers are valid stack locals; `export_clean_return` matches the expected export callback ABI.
    unsafe {
        let rc = zed_rt_export_invoke(
            clean_export_entry,
            &raw const arg,
            1,
            0,
            1,
            &raw mut out_word,
            &raw mut out_arena_ptr,
            &raw mut out_arena_len,
        );
        assert_eq!(rc, 0);
        assert!(!out_arena_ptr.is_null());
        assert!(out_arena_len > 0);
        free(out_arena_ptr);
    }
}

#[test]
fn elf64_audit_fails_closed_on_malformed_phentsize_truncated_dynamic_and_overflow() {
    assert!(audit_elf64_no_user_ctors(&minimal_elf64_header()));

    // 1. phnum > 0 with phentsize < 56 must fail closed.
    let mut bad_phent = minimal_elf64_header();
    bad_phent[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff = 64
    bad_phent[54..56].copy_from_slice(&40u16.to_le_bytes()); // e_phentsize = 40 (< 56)
    bad_phent[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum = 1
    assert!(!audit_elf64_no_user_ctors(&bad_phent));

    // 2. Truncated PT_DYNAMIC segment (off + filesz > bytes.len()) must fail closed.
    let mut trunc_dyn = minimal_elf64_header();
    trunc_dyn[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff = 64
    trunc_dyn[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize = 56
    trunc_dyn[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum = 1
    let mut phdr = [0u8; 56];
    phdr[0..4].copy_from_slice(&2u32.to_le_bytes()); // PT_DYNAMIC = 2
    phdr[8..16].copy_from_slice(&120u64.to_le_bytes()); // p_offset = 120
    phdr[32..40].copy_from_slice(&64u64.to_le_bytes()); // p_filesz = 64 (exceeds len 120)
    trunc_dyn.extend_from_slice(&phdr);
    assert!(!audit_elf64_no_user_ctors(&trunc_dyn));

    // 3. Overflowing section header offset (e_shoff near u64::MAX) must fail closed without panic.
    let mut ovf_sh = minimal_elf64_header();
    ovf_sh[40..48].copy_from_slice(&(u64::MAX - 8).to_le_bytes()); // e_shoff
    ovf_sh[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
    ovf_sh[60..62].copy_from_slice(&2u16.to_le_bytes()); // e_shnum
    ovf_sh[62..64].copy_from_slice(&1u16.to_le_bytes()); // e_shstrndx
    assert!(!audit_elf64_no_user_ctors(&ovf_sh));

    // 4. Overflowing program header offset (e_phoff near u64::MAX) must fail closed without panic.
    let mut ovf_ph = minimal_elf64_header();
    ovf_ph[32..40].copy_from_slice(&(u64::MAX - 8).to_le_bytes()); // e_phoff
    ovf_ph[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    ovf_ph[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum
    assert!(!audit_elf64_no_user_ctors(&ovf_ph));
}

#[test]
fn ffi_handle_aba_stale_generation_double_release_and_zero_leak() {
    let mut heap = RtHeap::new();
    let mut reg = FfiHandleRegistry::new();
    let owned = heap
        .alloc_rope_str_owned("pinned-heap-payload-0123456789abcdef")
        .expect("alloc");
    let spec = HandleSpec {
        kind: HandleKind::OpaquePtr {
            raw_addr: 0x1000,
            type_tag: "Conn".to_owned(),
            required_align: 8,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "conn_close".to_owned(),
        },
        keeps: Vec::new(),
        not_passed_during_stop: false,
    };
    let mapping = FinalizerReturnMapping::ZeroIsOk {
        nonzero_atom: FailureAtom::Lost,
        overrides: Vec::new(),
    };
    let h1 = reg
        .register_with_pinned_word(spec.clone(), &owned, &mut heap)
        .expect("register h1");
    heap.release(owned).expect("release caller ref");
    assert_eq!(heap.live_objects(), 1, "handle pins heap object");

    reg.consume_with_finalizer(
        h1,
        "conn_close",
        ConsumeMode::Unconditional,
        &mapping,
        Some(&mut heap),
        |_| 0,
    )
    .expect("first consume");
    assert_eq!(heap.live_objects(), 0, "pinned word released on consume");
    assert_eq!(reg.live_count(), 0);

    // Double-release on h1 fails closed with AlreadyConsumed.
    let dup = reg.consume_with_finalizer(
        h1,
        "conn_close",
        ConsumeMode::Unconditional,
        &mapping,
        Some(&mut heap),
        |_| 0,
    );
    assert!(matches!(dup, Err(FfiHandleError::AlreadyConsumed { .. })));

    // Reusing the slot increments generation; stale h1 fails closed with StaleGeneration (ABA-safe).
    let h2 = reg.register(spec).expect("register h2");
    assert_eq!(h2.slot, h1.slot);
    assert_eq!(h2.generation, h1.generation + 1);
    assert!(!reg.is_live(h1));
    assert!(reg.is_live(h2));
    let stale = reg.consume_with_finalizer(
        h1,
        "conn_close",
        ConsumeMode::Unconditional,
        &mapping,
        None,
        |_| 0,
    );
    assert!(matches!(stale, Err(FfiHandleError::StaleGeneration { .. })));
    reg.consume_with_finalizer(
        h2,
        "conn_close",
        ConsumeMode::Unconditional,
        &mapping,
        None,
        |_| 0,
    )
    .expect("consume h2");
    assert_eq!(reg.live_count(), 0);
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn ipc_frame_rejects_oversized_handles_payload_and_tampered_digest() {
    let mut wire = Vec::new();
    let frame = IsolateFrame::new(
        IsolateFrameKind::Request,
        7,
        3,
        Vec::new(),
        vec![0xAA, 0xBB, 0xCC, 0xDD],
    );
    encode_frame_into(&frame, 64, &mut wire).expect("encode ok");
    assert_eq!(decode_frame_slice(&wire, 64).expect("decode ok"), frame);

    // Tamper 1 payload byte -> BLAKE3 integrity failure.
    let mut bad = wire.clone();
    bad[IPC_FRAME_HEADER_BYTES] ^= 0x01;
    assert!(matches!(
        decode_frame_slice(&bad, 64),
        Err(IsolateFailure::ProtocolError { .. })
    ));

    // Oversized payload ceiling -> ResourceLimit.
    assert!(matches!(
        encode_frame_into(&frame, 2, &mut wire),
        Err(IsolateFailure::ResourceLimit { .. })
    ));

    // Oversized handle count -> ResourceLimit.
    let too_many = IsolateFrame::new(
        IsolateFrameKind::Request,
        1,
        0,
        vec![zed_rt::ffi_handle::HandleId::new(0, 1); MAX_FRAME_HANDLES + 1],
        Vec::new(),
    );
    assert!(matches!(
        encode_frame_into(&too_many, 64, &mut wire),
        Err(IsolateFailure::ResourceLimit { .. })
    ));
}
