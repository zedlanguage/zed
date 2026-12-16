//! Unit tests for `rt_cli` C-ABI `argc`/`argv` marshaling and `run_aot_entry`
//! exit/stdio protocols (`R9-05/aot-cli-stdio`).

#![expect(
    unsafe_code,
    reason = "unit testing C-ABI AOT argv marshaling and entry driver"
)]

use std::ffi::CString;

use zed_rt::{RtContext, Word};

use super::*;

unsafe extern "C" fn stub_unit(_ctx: *mut RtContext, _args: *const Word, _len: usize) -> Word {
    Word::unit()
}

unsafe extern "C" fn stub_exit_code(_ctx: *mut RtContext, _args: *const Word, _len: usize) -> Word {
    Word::int(42)
}

unsafe extern "C" fn stub_fail_atom(_ctx: *mut RtContext, _args: *const Word, _len: usize) -> Word {
    Word::atom(7)
}

unsafe extern "C" fn stub_owned_str(ctx: *mut RtContext, args: *const Word, len: usize) -> Word {
    // SAFETY: Test driver passes valid live `ctx` and `len` owned arg words.
    unsafe {
        let c = &mut *ctx;
        if len == 1 {
            let _ = c.heap.dec_rc(*args);
        }
        c.heap.alloc_rope_str("ok").unwrap_or_else(|_| Word::unit())
    }
}

unsafe extern "C" fn stub_leak(ctx: *mut RtContext, _args: *const Word, _len: usize) -> Word {
    // SAFETY: Test driver passes valid live `ctx`.
    unsafe {
        let c = &mut *ctx;
        let _ = c.heap.alloc_rope_str("leaked-heap-string-payload");
        Word::unit()
    }
}

#[test]
fn cli_spec_bytes_and_argv_marshaling_cover_utf8_and_error_paths() {
    let spec = AotCliSpec {
        entry_arity: 1,
        param0_owned: 0,
        args_sym: 10,
        env_sym: 11,
        stderr_sym: 12,
        stdin_sym: 13,
        stdout_sym: 14,
        reserved: 0,
    };
    let bytes = spec.to_le_bytes();
    assert_eq!(
        u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]),
        1
    );
    assert_eq!(
        u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]),
        10
    );

    let mut ctx = RtContext::new(64);
    // SAFETY: `ctx` is live and all returned Words are released before exit.
    unsafe {
        let rec = build_main_args_record(&mut ctx, &spec, &[b"prog", b"50000", b"hi"]).unwrap();
        let args_arr = ctx.heap.record_get(rec, 10).unwrap();
        assert_eq!(ctx.heap.pvec_len(args_arr).unwrap(), 3);
        let a1 = ctx.heap.pvec_get(args_arr, 1).unwrap();
        assert_eq!(ctx.heap.rope_to_string(a1).unwrap(), "50000");
        ctx.heap.dec_rc(rec).unwrap();
        assert_eq!(ctx.heap.live_objects(), 0);

        // Invalid UTF-8 returns Err(2) with zero leaked objects.
        let bad = build_main_args_record(&mut ctx, &spec, &[b"ok", b"\xff\xfe"]);
        assert_eq!(bad, Err(2));
        assert_eq!(ctx.heap.live_objects(), 0);

        // Null/negative argc/argv handling.
        assert_eq!(collect_c_argv(0, std::ptr::null()), Ok(Vec::new()));
        let null_entry = [std::ptr::null::<u8>()];
        assert_eq!(collect_c_argv(1, null_entry.as_ptr()), Err(2));
    }
}

#[test]
fn run_aot_entry_handles_zero_arg_and_cli_protocols() {
    let spec_borrow = AotCliSpec {
        entry_arity: 1,
        param0_owned: 0,
        args_sym: 1,
        env_sym: 2,
        stderr_sym: 3,
        stdin_sym: 4,
        stdout_sym: 5,
        reserved: 0,
    };
    let spec_owned = AotCliSpec {
        param0_owned: 1,
        ..spec_borrow
    };
    let a0 = CString::new("prog").unwrap();
    let a1 = CString::new("123").unwrap();
    let argv = [a0.as_ptr().cast::<u8>(), a1.as_ptr().cast::<u8>()];
    let bad_bytes = [0xffu8, 0x00u8];
    let bad_argv = [a0.as_ptr().cast::<u8>(), bad_bytes.as_ptr()];
    // SAFETY: Stubs match `zed_entry_*` C-ABI and `argv` pointers stay live for each call.
    unsafe {
        assert_eq!(
            run_aot_entry(stub_unit, 64, 15, 0, std::ptr::null(), 0, std::ptr::null()),
            0
        );
        assert_eq!(
            run_aot_entry(
                stub_exit_code,
                64,
                15,
                2,
                std::ptr::null(),
                0,
                std::ptr::null()
            ),
            42
        );
        assert_eq!(
            run_aot_entry(
                stub_fail_atom,
                64,
                15,
                2,
                std::ptr::null(),
                0,
                std::ptr::null()
            ),
            1
        );
        assert_eq!(
            run_aot_entry(
                stub_unit,
                64,
                15,
                1,
                &raw const spec_borrow,
                2,
                argv.as_ptr()
            ),
            0
        );
        assert_eq!(
            run_aot_entry(
                stub_exit_code,
                64,
                15,
                1,
                &raw const spec_borrow,
                2,
                argv.as_ptr()
            ),
            42
        );
        assert_eq!(
            run_aot_entry(
                stub_fail_atom,
                64,
                15,
                1,
                &raw const spec_borrow,
                2,
                argv.as_ptr()
            ),
            1
        );
        assert_eq!(
            run_aot_entry(
                stub_unit,
                64,
                15,
                1,
                &raw const spec_borrow,
                2,
                bad_argv.as_ptr()
            ),
            2
        );
        let null_argv = [std::ptr::null::<u8>()];
        assert_eq!(
            run_aot_entry(
                stub_unit,
                64,
                15,
                1,
                &raw const spec_borrow,
                1,
                null_argv.as_ptr()
            ),
            2
        );
        assert_eq!(
            run_aot_entry(
                stub_owned_str,
                64,
                15,
                0,
                &raw const spec_owned,
                2,
                argv.as_ptr()
            ),
            0
        );
        assert_eq!(
            run_aot_entry(
                stub_owned_str,
                64,
                15,
                1,
                &raw const spec_owned,
                2,
                argv.as_ptr()
            ),
            0
        );
        assert_eq!(
            run_aot_entry(
                stub_leak,
                64,
                15,
                0,
                &raw const spec_borrow,
                1,
                argv.as_ptr()
            ),
            2
        );
        assert_eq!(
            run_aot_entry(
                stub_leak,
                64,
                15,
                encode_output_mode_and_reclaim(0, ExitReclaimPolicy::ExitNoFreePure),
                &raw const spec_borrow,
                1,
                argv.as_ptr()
            ),
            0
        );
        assert_eq!(
            decode_output_mode_and_reclaim(encode_output_mode_and_reclaim(
                1,
                ExitReclaimPolicy::ExitNoFreePure
            )),
            (1, ExitReclaimPolicy::ExitNoFreePure)
        );
        assert_eq!(
            decode_output_mode_and_reclaim(encode_output_mode_and_reclaim(
                2,
                ExitReclaimPolicy::FullTeardownVerify
            )),
            (2, ExitReclaimPolicy::FullTeardownVerify)
        );
        let mut owned_ctx = RtContext::new(64);
        let w = owned_ctx
            .heap
            .alloc_rope_str_owned("reclaim_me_heap_rope")
            .unwrap();
        let mut roots = vec![w];
        let mut log = Vec::<&'static str>::new();
        let mut res_reg = ResourceFinalizerRegistry::new();
        let _ = res_reg.register("port_a", &[], |l: &mut Vec<&'static str>| l.push("port_a"));
        let rep = finish_owned_exit_reclaim(
            &mut owned_ctx,
            &mut roots,
            &mut res_reg,
            &mut log,
            ExitReclaimPolicy::FullTeardownVerify,
        )
        .unwrap();
        assert_eq!(rep.finalizers_run, 1);
        assert_eq!(rep.freed_objects, 1);
        assert_eq!(log, vec!["port_a"]);
        assert_eq!(owned_ctx.heap.live_objects(), 0);
        assert_eq!(
            run_aot_entry(
                stub_owned_str,
                64,
                15,
                1,
                std::ptr::null(),
                0,
                std::ptr::null()
            ),
            0
        );
        assert_eq!(
            run_aot_entry(stub_unit, 64, 15, 2, std::ptr::null(), 0, std::ptr::null()),
            0
        );
    }
}

#[test]
fn build_main_args_oom_rolls_back_with_zero_leaks() {
    let spec = AotCliSpec {
        entry_arity: 1,
        param0_owned: 0,
        args_sym: 10,
        env_sym: 11,
        stderr_sym: 12,
        stdin_sym: 13,
        stdout_sym: 14,
        reserved: 0,
    };
    let mut saw_err = false;
    let mut saw_ok = false;
    for limit in (0..=4096u64).step_by(8) {
        let mut ctx = RtContext::with_limits(64, limit);
        // SAFETY: `ctx` is live; any returned Word is immediately released.
        unsafe {
            match build_main_args_record(&mut ctx, &spec, &[b"prog", b"alpha", b"beta"]) {
                Ok(rec) => {
                    saw_ok = true;
                    ctx.heap.dec_rc(rec).unwrap();
                }
                Err(code) => {
                    saw_err = true;
                    assert_eq!(code, 2);
                }
            }
        }
        assert_eq!(ctx.heap.live_objects(), 0, "leaked at limit={limit}");
    }
    assert!(saw_err && saw_ok);

    let empty_spec = AotCliSpec {
        entry_arity: 1,
        param0_owned: 0,
        args_sym: u32::MAX,
        env_sym: u32::MAX,
        stderr_sym: u32::MAX,
        stdin_sym: u32::MAX,
        stdout_sym: u32::MAX,
        reserved: 0,
    };
    let mut ctx = RtContext::new(64);
    // SAFETY: `ctx` is live; returned record is immediately released.
    unsafe {
        let rec = build_main_args_record(&mut ctx, &empty_spec, &[b"prog"]).unwrap();
        ctx.heap.dec_rc(rec).unwrap();
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // Cover `build_aot_cli_spec` missing func and missing body region fallback paths.
    let empty_zir = zed_zir::ZirModule::new();
    let empty_rc = zed_zir::ModuleRcPlan::default();
    assert_eq!(
        crate::obj_emit_main::build_aot_cli_spec(&empty_zir, &empty_rc, zed_zir::FuncId(99), None),
        None
    );
    let mut bad_body_zir = zed_zir::ZirModule::new();
    let fid = bad_body_zir.funcs.push(zed_zir::FuncDef {
        name: zed_intern::SymId(0),
        body: zed_zir::RegionId(99),
        exported: true,
        span: zed_span::Span::synthetic(),
    });
    assert_eq!(
        crate::obj_emit_main::build_aot_cli_spec(&bad_body_zir, &empty_rc, fid, None),
        None
    );

    // Cover `build_aot_cli_spec` with `names: None` on a 1-arg entry + `emit_main_shim`
    // module-declaration error arms on a conflicting ObjectModule.
    let mut one_arg_b = zed_zir::ModuleBuilder::new();
    let (f1, r1, p1) = one_arg_b
        .begin_function(
            zed_intern::SymId(1),
            &[zed_zir::ParamSpec::new(zed_zir::EdgeFact::typed(
                zed_zir::ZirType::Int,
            ))],
            true,
            zed_span::Span::synthetic(),
        )
        .unwrap();
    one_arg_b.set_region_results(r1, &[p1[0]]).unwrap();
    let one_arg_mod = one_arg_b.finish();
    let one_arg_rc = zed_zir::plan_module_rc(&one_arg_mod).unwrap();
    let none_names =
        crate::obj_emit_main::build_aot_cli_spec(&one_arg_mod, &one_arg_rc, f1, None).unwrap();
    assert_eq!(none_names.args_sym, u32::MAX);

    let mut flag_b = cranelift_codegen::settings::builder();
    let _ = cranelift_codegen::settings::Configurable::set(&mut flag_b, "is_pic", "true");
    let isa = cranelift_native::builder()
        .unwrap()
        .finish(cranelift_codegen::settings::Flags::new(flag_b))
        .unwrap();
    let ob = cranelift_object::ObjectBuilder::new(
        isa,
        "dup_err",
        cranelift_module::default_libcall_names(),
    )
    .unwrap();
    let mut om = cranelift_object::ObjectModule::new(ob);
    let dummy_sig = crate::abi_map::make_sig(&om, &[], &[]);
    let wrap = cranelift_module::Module::declare_function(
        &mut om,
        "w",
        cranelift_module::Linkage::Local,
        &dummy_sig,
    )
    .unwrap();
    // Pre-declare `zed_aot_cli_spec` as a function so `emit_main_shim` hits `declare_data` error.
    let _ = cranelift_module::Module::declare_function(
        &mut om,
        "zed_aot_cli_spec",
        cranelift_module::Linkage::Import,
        &dummy_sig,
    )
    .unwrap();
    assert!(
        crate::obj_emit_main::emit_main_shim(
            &mut om,
            wrap,
            zed_span::Span::synthetic(),
            Some(none_names),
            &crate::AotConfig::default(),
            ExitReclaimPolicy::FullTeardownVerify,
            crate::obj_emit_main::MainShimFlags {
                has_foreign_imports: false,
                uses_ports: false,
                ports_stdout_stderr_only: true,
                ret_is_slim_scalar: false,
            },
        )
        .is_err()
    );
    // Pre-declare `main` as data to hit `declare_function("main")` error.
    let _ = cranelift_module::Module::declare_data(
        &mut om,
        "main",
        cranelift_module::Linkage::Local,
        false,
        false,
    )
    .unwrap();
    assert!(
        crate::obj_emit_main::emit_main_shim(
            &mut om,
            wrap,
            zed_span::Span::synthetic(),
            None,
            &crate::AotConfig::default(),
            ExitReclaimPolicy::ExitNoFreePure,
            crate::obj_emit_main::MainShimFlags {
                has_foreign_imports: true,
                uses_ports: false,
                ports_stdout_stderr_only: true,
                ret_is_slim_scalar: false,
            },
        )
        .is_err()
    );
}
