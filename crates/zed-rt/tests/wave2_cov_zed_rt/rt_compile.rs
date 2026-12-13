#![expect(
    unsafe_code,
    reason = "testing C-ABI zed_rt_compile_bind and closure trampolines"
)]

use zed_rt::abi_rt_compile::zed_rt_compile_bind;
use zed_rt::{
    OwnedWord, RtCompileHookResult, RtCompileHost, RtContext, RtHeap, Word, WordRef, builtin_atom,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;
type TrampolineFn = unsafe extern "C" fn(*mut RtContext, Word, *const Word, usize) -> Word;

#[repr(C, align(8))]
struct TestDesc {
    tail_fn: usize,
    c_fn: Option<TrampolineFn>,
}

unsafe extern "C" fn target_sum_trampoline(
    ctx: *mut RtContext,
    _clo: Word,
    args_ptr: *const Word,
    args_len: usize,
) -> Word {
    // SAFETY: Test passes valid `ctx` and `args_len` initialized `Word`s.
    let (c, args) = unsafe { (&mut *ctx, std::slice::from_raw_parts(args_ptr, args_len)) };
    let mut sum = 0i64;
    for &w in args {
        if let Some(n) = w.as_int() {
            sum += n;
        } else if w.is_heap_ptr() || w.is_small_str() {
            // SAFETY: `w` is an owned live heap word transferred into this trampoline.
            if let Ok(s) = unsafe { c.heap.rope_to_string(w) } {
                sum += s.len() as i64;
            }
            // SAFETY: Release owned heap word transferred to callee.
            let _ = unsafe { c.heap.dec_rc(w) };
        }
    }
    Word::int(sum)
}

static TAGGED_TARGET_DESC: TestDesc = TestDesc {
    tail_fn: 0,
    c_fn: Some(target_sum_trampoline),
};

static ZERO_C_FN_DESC: TestDesc = TestDesc {
    tail_fn: 0,
    c_fn: None,
};

struct MockHost {
    mode: MockMode,
}

enum MockMode {
    Compiled { handle_id: u64, rem_arity: u16 },
    Refuse(u32),
    Fallback,
}

impl RtCompileHost for MockHost {
    fn compile_target(
        &mut self,
        _heap: &RtHeap,
        _target_func_id: i64,
        _work_limit: u64,
        _mem_limit: usize,
        _static_args: &[WordRef<'_>],
    ) -> RtCompileHookResult {
        match self.mode {
            MockMode::Compiled {
                handle_id,
                rem_arity,
            } => RtCompileHookResult::CompiledHandle {
                handle_id,
                remaining_arity: rem_arity,
            },
            MockMode::Refuse(atom) => RtCompileHookResult::Refused(atom),
            MockMode::Fallback => RtCompileHookResult::Fallback,
        }
    }

    fn invoke_handle(
        &mut self,
        ctx: &mut RtContext,
        handle_id: u64,
        dyn_args: &[OwnedWord],
    ) -> Result<OwnedWord, u32> {
        if handle_id == 999 {
            return Err(builtin_atom::INVALID_LIMIT);
        }
        let mut total = handle_id as i64;
        for a in dyn_args {
            if let Some(n) = a.as_raw_word().as_int() {
                total += n;
            } else if a.as_raw_word().is_heap_ptr() || a.as_raw_word().is_small_str() {
                // SAFETY: `a` is a live `OwnedWord` on `ctx.heap`.
                if let Ok(s) = unsafe { ctx.heap.rope_to_string(a.as_raw_word()) } {
                    total += s.len() as i64;
                }
            }
        }
        Ok(OwnedWord::int(total))
    }

    fn into_any(self: Box<Self>) -> Box<dyn std::any::Any> {
        self
    }
}

fn pack_compile_atoms() -> (u64, u64, u32) {
    let p0 =
        u64::from(builtin_atom::PERMISSION_DENIED) | (u64::from(builtin_atom::INVALID_LIMIT) << 32);
    let p1 =
        u64::from(builtin_atom::TYPE_MISMATCH) | (u64::from(builtin_atom::ARITY_MISMATCH) << 32);
    (p0, p1, builtin_atom::ALLOC_FAILED)
}

fn extract_trampoline(
    heap: &RtHeap,
    clo: &OwnedWord,
) -> Result<TrampolineFn, Box<dyn std::error::Error>> {
    // SAFETY: `clo` is a live closure owned on `heap`.
    let (raw_fn_ptr, _, _) = unsafe { heap.closure_info(clo.as_raw_word())? };
    let fn_addr = if (raw_fn_ptr & 1) != 0 {
        let desc_ptr = (raw_fn_ptr & !1usize) as *const [usize; 2];
        // SAFETY: `abi_rt_compile` stores `(&raw const *_TRAMPOLINE_DESC as usize) | 1`.
        unsafe { (*desc_ptr)[1] }
    } else {
        raw_fn_ptr
    };
    // SAFETY: `fn_addr` is the exact `TrampolineFn` pointer stored in `CClosureDesc`.
    Ok(unsafe { std::mem::transmute::<usize, TrampolineFn>(fn_addr) })
}

#[test]
fn rt_compile_bind_validation_and_host_refusals() -> TestRes {
    let (p0, p1, af) = pack_compile_atoms();
    // SAFETY: Null ctx handled fail-closed.
    let r_null =
        unsafe { zed_rt_compile_bind(std::ptr::null_mut(), p0, p1, af, 1, std::ptr::null(), 0) };
    assert_eq!(r_null.as_atom(), Some(builtin_atom::TYPE_MISMATCH));

    let mut ctx = RtContext::new(256);
    let ctx_ptr = std::ptr::from_mut(&mut ctx);

    let short = [Word::int(10), Word::int(10)];
    // SAFETY: Valid `ctx_ptr` and stack slice.
    let r_short =
        unsafe { zed_rt_compile_bind(ctx_ptr, p0, p1, af, 1, short.as_ptr(), short.len()) };
    assert_eq!(r_short.as_atom(), Some(builtin_atom::ARITY_MISMATCH));

    for (w, m) in [
        (Word::bool(true), Word::int(10)),
        (Word::int(0), Word::int(10)),
        (Word::int(10), Word::int(-1)),
    ] {
        let args = [w, m, Word::unit()];
        // SAFETY: Valid `ctx_ptr` and stack slice.
        let r = unsafe { zed_rt_compile_bind(ctx_ptr, p0, p1, af, 1, args.as_ptr(), args.len()) };
        assert_eq!(r.as_atom(), Some(builtin_atom::INVALID_LIMIT));
    }

    let bad_t = [Word::int(10), Word::int(10), Word::int(7)];
    // SAFETY: Valid `ctx_ptr` and stack slice.
    let r_bt = unsafe { zed_rt_compile_bind(ctx_ptr, p0, p1, af, 1, bad_t.as_ptr(), bad_t.len()) };
    assert_eq!(r_bt.as_atom(), Some(builtin_atom::TYPE_MISMATCH));

    let target =
        ctx.heap
            .alloc_closure_owned(target_sum_trampoline as *const () as usize, 1, &[])?;
    let too_many = [
        Word::int(10),
        Word::int(10),
        target.as_raw_word(),
        Word::int(1),
        Word::int(2),
    ];
    // SAFETY: Valid `ctx_ptr` and live target closure.
    let r_tm =
        unsafe { zed_rt_compile_bind(ctx_ptr, p0, p1, af, 1, too_many.as_ptr(), too_many.len()) };
    assert_eq!(r_tm.as_atom(), Some(builtin_atom::ARITY_MISMATCH));

    let rope_arg = ctx.heap.alloc_rope_str_owned("abc")?;
    for raw_atom in [
        builtin_atom::PERMISSION_DENIED,
        builtin_atom::INVALID_LIMIT,
        builtin_atom::ARITY_MISMATCH,
        builtin_atom::ALLOC_FAILED,
        builtin_atom::TYPE_MISMATCH,
        0x7777,
    ] {
        ctx.set_rt_compile_host(Box::new(MockHost {
            mode: MockMode::Refuse(raw_atom),
        }));
        let args = [
            Word::int(10),
            Word::int(10),
            target.as_raw_word(),
            rope_arg.as_raw_word(),
        ];
        // SAFETY: Valid `ctx_ptr` and live args.
        let r = unsafe { zed_rt_compile_bind(ctx_ptr, p0, p1, af, 1, args.as_ptr(), args.len()) };
        assert_eq!(r.as_atom(), Some(raw_atom));
    }
    let taken = ctx.take_rt_compile_host().ok_or("missing host")?;
    let _any = taken.into_any();
    ctx.heap.release(rope_arg)?;
    ctx.heap.release(target)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn rt_compile_host_and_partial_trampolines_full_paths() -> TestRes {
    let (p0, p1, af) = pack_compile_atoms();
    let mut ctx = RtContext::new(256);
    let target_even =
        ctx.heap
            .alloc_closure_owned(target_sum_trampoline as *const () as usize, 2, &[])?;
    let target_tagged =
        ctx.heap
            .alloc_closure_owned((&raw const TAGGED_TARGET_DESC as usize) | 1, 2, &[])?;
    let target_zero = ctx.heap.alloc_closure_owned(0, 1, &[])?;
    let target_zero_desc =
        ctx.heap
            .alloc_closure_owned((&raw const ZERO_C_FN_DESC as usize) | 1, 1, &[])?;
    let s_static = ctx.heap.alloc_rope_str_owned("hi")?;

    // 1. Host-compiled closure + all host trampoline branches
    ctx.set_rt_compile_host(Box::new(MockHost {
        mode: MockMode::Compiled {
            handle_id: 100,
            rem_arity: 2,
        },
    }));
    let bind_args = [Word::int(100), Word::int(1024), target_even.as_raw_word()];
    // SAFETY: Valid ctx and live target closure.
    let host_clo_raw = unsafe {
        zed_rt_compile_bind(
            std::ptr::from_mut(&mut ctx),
            p0,
            p1,
            af,
            7,
            bind_args.as_ptr(),
            bind_args.len(),
        )
    };
    // SAFETY: `host_clo_raw` is newly owned on `ctx.heap`.
    let host_clo = unsafe { OwnedWord::from_raw_word(&ctx.heap, host_clo_raw)? };
    let host_tramp = extract_trampoline(&ctx.heap, &host_clo)?;

    // SAFETY: Null ctx handled fail-closed.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            host_tramp(
                std::ptr::null_mut(),
                host_clo.as_raw_word(),
                std::ptr::null(),
                0,
            )
        }
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    let dyn_s = ctx.heap.alloc_rope_str_owned("z")?;
    let dyn_one = [dyn_s.into_raw_word()];
    // SAFETY: Valid ctx and owned arg consumed by trampoline.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            host_tramp(
                std::ptr::from_mut(&mut ctx),
                Word::int(5),
                dyn_one.as_ptr(),
                1,
            )
        }
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    let dyn_bad = [Word::int(1)];
    // SAFETY: Valid ctx and scalar arg.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            host_tramp(
                std::ptr::from_mut(&mut ctx),
                host_clo.as_raw_word(),
                dyn_bad.as_ptr(),
                1,
            )
        }
        .as_atom(),
        Some(builtin_atom::ARITY_MISMATCH)
    );
    let dyn_str = ctx.heap.alloc_rope_str_owned("abcd")?;
    let dyn_ok = [Word::int(5), dyn_str.into_raw_word()];
    // SAFETY: Valid ctx and owned args consumed by trampoline.
    let host_out = unsafe {
        host_tramp(
            std::ptr::from_mut(&mut ctx),
            host_clo.as_raw_word(),
            dyn_ok.as_ptr(),
            2,
        )
    };
    assert_eq!(host_out.as_int(), Some(109));

    let saved_host = ctx.take_rt_compile_host();
    let dyn_no_host = [Word::int(1), Word::int(2)];
    // SAFETY: Valid ctx and scalar args.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            host_tramp(
                std::ptr::from_mut(&mut ctx),
                host_clo.as_raw_word(),
                dyn_no_host.as_ptr(),
                2,
            )
        }
        .as_atom(),
        Some(builtin_atom::PERMISSION_DENIED)
    );
    drop(saved_host);

    ctx.set_rt_compile_host(Box::new(MockHost {
        mode: MockMode::Compiled {
            handle_id: 999,
            rem_arity: 0,
        },
    }));
    // SAFETY: Valid ctx and live target.
    let err_clo_raw = unsafe {
        zed_rt_compile_bind(
            std::ptr::from_mut(&mut ctx),
            p0,
            p1,
            af,
            8,
            bind_args.as_ptr(),
            bind_args.len(),
        )
    };
    // SAFETY: Newly owned closure on `ctx.heap`.
    let err_clo = unsafe { OwnedWord::from_raw_word(&ctx.heap, err_clo_raw)? };
    // SAFETY: Valid ctx and 0 args.
    let err_out = unsafe {
        host_tramp(
            std::ptr::from_mut(&mut ctx),
            err_clo.as_raw_word(),
            std::ptr::null(),
            0,
        )
    };
    assert_eq!(err_out.as_atom(), Some(builtin_atom::INVALID_LIMIT));
    ctx.heap.release(err_clo)?;
    ctx.heap.release(host_clo)?;

    // 2. Host returning Fallback -> partial trampoline
    ctx.set_rt_compile_host(Box::new(MockHost {
        mode: MockMode::Fallback,
    }));
    let p_args_even = [
        Word::int(100),
        Word::int(1024),
        target_even.as_raw_word(),
        s_static.as_raw_word(),
    ];
    // SAFETY: Valid ctx and live args.
    let part_even_raw = unsafe {
        zed_rt_compile_bind(
            std::ptr::from_mut(&mut ctx),
            p0,
            p1,
            af,
            9,
            p_args_even.as_ptr(),
            p_args_even.len(),
        )
    };
    // SAFETY: Newly owned closure on `ctx.heap`.
    let part_even = unsafe { OwnedWord::from_raw_word(&ctx.heap, part_even_raw)? };
    let part_tramp = extract_trampoline(&ctx.heap, &part_even)?;

    // SAFETY: Null ctx handled fail-closed.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            part_tramp(
                std::ptr::null_mut(),
                part_even.as_raw_word(),
                std::ptr::null(),
                0,
            )
        }
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    let dummy_s = ctx.heap.alloc_rope_str_owned("q")?;
    let dummy_args = [dummy_s.into_raw_word()];
    // SAFETY: Valid ctx and owned arg consumed.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            part_tramp(
                std::ptr::from_mut(&mut ctx),
                Word::int(1),
                dummy_args.as_ptr(),
                1,
            )
        }
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    // SAFETY: Valid ctx and 0 args.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            part_tramp(
                std::ptr::from_mut(&mut ctx),
                part_even.as_raw_word(),
                std::ptr::null(),
                0,
            )
        }
        .as_atom(),
        Some(builtin_atom::ARITY_MISMATCH)
    );
    let p_dyn = [Word::int(40)];
    // SAFETY: Valid ctx and scalar arg.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            part_tramp(
                std::ptr::from_mut(&mut ctx),
                part_even.as_raw_word(),
                p_dyn.as_ptr(),
                1,
            )
        }
        .as_int(),
        Some(42)
    );

    let _ = ctx.take_rt_compile_host();
    let p_args_tagged = [
        Word::int(100),
        Word::int(1024),
        target_tagged.as_raw_word(),
        Word::int(10),
    ];
    // SAFETY: Valid ctx and live args.
    let part_tagged_raw = unsafe {
        zed_rt_compile_bind(
            std::ptr::from_mut(&mut ctx),
            p0,
            p1,
            af,
            10,
            p_args_tagged.as_ptr(),
            p_args_tagged.len(),
        )
    };
    // SAFETY: Newly owned closure on `ctx.heap`.
    let part_tagged = unsafe { OwnedWord::from_raw_word(&ctx.heap, part_tagged_raw)? };
    let p_dyn2 = [Word::int(32)];
    // SAFETY: Valid ctx and scalar arg.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            part_tramp(
                std::ptr::from_mut(&mut ctx),
                part_tagged.as_raw_word(),
                p_dyn2.as_ptr(),
                1,
            )
        }
        .as_int(),
        Some(42)
    );

    for bad_t in [&target_zero, &target_zero_desc] {
        let ba = [Word::int(10), Word::int(10), bad_t.as_raw_word()];
        // SAFETY: Valid ctx and live target.
        let c_raw = unsafe {
            zed_rt_compile_bind(
                std::ptr::from_mut(&mut ctx),
                p0,
                p1,
                af,
                11,
                ba.as_ptr(),
                ba.len(),
            )
        };
        // SAFETY: Newly owned closure on `ctx.heap`.
        let c_ow = unsafe { OwnedWord::from_raw_word(&ctx.heap, c_raw)? };
        let d1 = [Word::int(1)];
        // SAFETY: Valid ctx and scalar arg.
        assert_eq!(
            // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
            unsafe {
                part_tramp(
                    std::ptr::from_mut(&mut ctx),
                    c_ow.as_raw_word(),
                    d1.as_ptr(),
                    1,
                )
            }
            .as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );
        ctx.heap.release(c_ow)?;
    }

    let c0 = OwnedWord::int(i64::from(builtin_atom::TYPE_MISMATCH));
    let c1 = OwnedWord::int(i64::from(builtin_atom::ARITY_MISMATCH));
    let c2 = OwnedWord::int(99);
    let bad_part =
        ctx.heap
            .alloc_closure_owned(part_tramp as *const () as usize, 0, &[&c0, &c1, &c2])?;
    // SAFETY: Valid ctx and 0 args.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            part_tramp(
                std::ptr::from_mut(&mut ctx),
                bad_part.as_raw_word(),
                std::ptr::null(),
                0,
            )
        }
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    ctx.heap.release(bad_part)?;

    ctx.heap.release(part_tagged)?;
    ctx.heap.release(part_even)?;
    ctx.heap.release(s_static)?;
    ctx.heap.release(target_zero_desc)?;
    ctx.heap.release(target_zero)?;
    ctx.heap.release(target_tagged)?;
    ctx.heap.release(target_even)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // Cover scalar static arg in try_compile_via_host, OOM on host closure alloc & partial closure alloc,
    // and partial trampoline inc_rc_inner error on static arg!
    let mut octx = RtContext::with_limits(64, 512);
    let ot = octx
        .heap
        .alloc_closure_owned(target_sum_trampoline as *const () as usize, 2, &[])?;
    let mut fillers = Vec::new();
    while let Ok(f) = octx.heap.alloc_bytes_owned(&[0u8; 32]) {
        fillers.push(f);
    }
    // 1. OOM on host closure alloc (L166 closure) + scalar static arg (L146 false branch)
    octx.set_rt_compile_host(Box::new(MockHost {
        mode: MockMode::Compiled {
            handle_id: 5,
            rem_arity: 1,
        },
    }));
    let h_args = [Word::int(10), Word::int(10), ot.as_raw_word(), Word::int(7)];
    // SAFETY: Valid `octx` and live target closure.
    let r_hoom = unsafe {
        zed_rt_compile_bind(
            std::ptr::from_mut(&mut octx),
            p0,
            p1,
            af,
            12,
            h_args.as_ptr(),
            h_args.len(),
        )
    };
    assert_eq!(r_hoom.as_atom(), Some(af));
    let _ = octx.take_rt_compile_host();

    // 2. OOM on partial closure alloc (L129 closure)
    // SAFETY: Valid `octx` and live target closure.
    let r_poom = unsafe {
        zed_rt_compile_bind(
            std::ptr::from_mut(&mut octx),
            p0,
            p1,
            af,
            13,
            h_args.as_ptr(),
            h_args.len(),
        )
    };
    assert_eq!(r_poom.as_atom(), Some(af));
    for f in fillers {
        octx.heap.release(f)?;
    }
    octx.heap.release(ot)?;
    assert_eq!(octx.heap.live_objects(), 0);

    // 3. Partial trampoline static arg inc_rc_inner error (L327-329) via RC_COUNT_MASK on static rope
    let mut rctx = RtContext::new(64);
    let rt_target =
        rctx.heap
            .alloc_closure_owned(target_sum_trampoline as *const () as usize, 2, &[])?;
    let sat_rope = rctx.heap.alloc_rope_str_owned("sat-heap-saturated-rope")?;
    let b_args = [
        Word::int(10),
        Word::int(10),
        rt_target.as_raw_word(),
        sat_rope.as_raw_word(),
    ];
    // SAFETY: Valid `rctx` and live words.
    let sat_part_raw = unsafe {
        zed_rt_compile_bind(
            std::ptr::from_mut(&mut rctx),
            p0,
            p1,
            af,
            14,
            b_args.as_ptr(),
            b_args.len(),
        )
    };
    // SAFETY: Newly owned closure on `rctx.heap`.
    let sat_part = unsafe { OwnedWord::from_raw_word(&rctx.heap, sat_part_raw)? };
    let sat_tramp = extract_trampoline(&rctx.heap, &sat_part)?;
    let rope_addr = sat_rope.as_raw_word().payload_bits() as usize;
    // SAFETY: Live `RcHeader` exclusively accessed while `&mut rctx` is owned by test.
    let hdr = unsafe { &*(std::ptr::with_exposed_provenance::<zed_rt::RcHeader>(rope_addr)) };
    let prev_rc = hdr
        .refcount
        .swap(zed_rt::RC_COUNT_MASK, std::sync::atomic::Ordering::Relaxed);
    let dyn_r = rctx.heap.alloc_rope_str_owned("d")?;
    let d_args = [dyn_r.into_raw_word()];
    // SAFETY: Valid `rctx` and owned arg; `inc_rc_inner` fails cleanly with RefCount overflow.
    let sat_out = unsafe {
        sat_tramp(
            std::ptr::from_mut(&mut rctx),
            sat_part.as_raw_word(),
            d_args.as_ptr(),
            1,
        )
    };
    assert_eq!(sat_out.as_atom(), Some(builtin_atom::TYPE_MISMATCH));
    hdr.refcount
        .store(prev_rc, std::sync::atomic::Ordering::Relaxed);
    rctx.heap.release(sat_part)?;
    rctx.heap.release(sat_rope)?;
    rctx.heap.release(rt_target)?;
    assert_eq!(rctx.heap.live_objects(), 0);
    Ok(())
}
