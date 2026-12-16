//! Adversarial regression tests for Track 2 W7/W8 `zed-codegen` audit findings.

#![forbid(unsafe_code)]
#![expect(clippy::expect_used, reason = "integration test assertions")]

use cranelift_module::Module;
use zed_codegen::wavefront_tiled::{
    WavefrontElemKind, compile_wavefront_tiled_2d_jit_ex, dump_wavefront_tiled_2d_clif_ex,
    emit_wavefront_tiled_2d_object_ex, exec_wavefront_tiled_flat_i64_jit,
};
use zed_codegen::{
    BodyInst, LoopBodyKind, LoopBodyProgram, OptLevel, WavefrontDispatchPolicy,
    WavefrontTiled2DPlan, compile_wavefront_tiled_2d_jit, dump_wavefront_tiled_2d_clif,
    exec_wavefront_tiled_edit_jit,
};
use zed_hash::Digest;
use zed_rt::{HyperplaneSchedule, WavefrontError};

fn default_plan(sym: &str) -> WavefrontTiled2DPlan {
    WavefrontTiled2DPlan {
        symbol: sym.to_owned(),
        schedule: HyperplaneSchedule::plan(&[1, 1], &[&[1, 0], &[0, 1]]).expect("sched"),
        body: None,
        policy: WavefrontDispatchPolicy::default(),
        static_dims: None,
    }
}

/// C1: `emit_auto_dispatch_branches` must check `umulhi(m, n)` so `m * n` overflow does not
/// wrap below `min_work_quantum` and route to the serial path.
#[test]
fn c01_wavefront_dispatch_checks_mul_overflow_with_umulhi() {
    let clif = dump_wavefront_tiled_2d_clif(&default_plan("wf_ovf")).expect("clif dump");
    assert!(
        clif.contains("umulhi"),
        "expected umulhi overflow check in auto-dispatch CLIF:\n{clif}"
    );
}

/// C2a: `build_wavefront_serial_ring2_ir` must reject negative (`< 0`) and `i64::MAX`
/// dimensions with `-2` before reading `top_row[n]` / `left_col[m]`.
#[test]
fn c02_wavefront_serial_rejects_negative_and_i64_max_dims() {
    let clif = dump_wavefront_tiled_2d_clif(&default_plan("wf_neg")).expect("clif dump");
    let serial_sec = clif
        .split("; wf_neg_serial")
        .nth(1)
        .and_then(|s| s.split("; wf_neg_dispatch").next())
        .expect("wf_neg_serial section");
    assert!(
        serial_sec.contains("iconst.i64 -2"),
        "expected invalid-dim -2 rejection in wf_neg_serial CLIF:\n{serial_sec}"
    );
    assert!(
        serial_sec.contains("icmp slt") && serial_sec.contains("0x7fff_ffff_ffff_ffff"),
        "expected m < 0 / i64::MAX bounds guard in wf_neg_serial CLIF:\n{serial_sec}"
    );
}

/// C2b: `build_wavefront_serial_ring2_ir` must guard `last_row_out != 0` on `m == 0` and
/// `n == 0` so a NULL `last_row_out` does not SIGSEGV.
#[test]
fn c03_wavefront_serial_guards_null_last_row_out() {
    let clif = dump_wavefront_tiled_2d_clif(&default_plan("wf_null_lr")).expect("clif dump");
    let serial_sec = clif
        .split("; wf_null_lr_serial")
        .nth(1)
        .and_then(|s| s.split("; wf_null_lr_dispatch").next())
        .expect("wf_null_lr_serial section");
    // Parameter v4 is `last_row_out`; serial IR must null-check v4 before storing/copying.
    assert!(
        serial_sec.contains("icmp.i64 ne v4"),
        "expected null check on last_row_out (v4) in wf_null_lr_serial CLIF:\n{serial_sec}"
    );
}

/// C4: `BytesU8` vs `DenseI64` kernel kind mismatches fail closed and `cryptosafe` CLIF/obj
/// emitters honor explicit element kind and serial-only barriers.
#[test]
fn c04_wavefront_elem_kind_mismatch_and_ex_emitters_fail_closed() {
    let plan = default_plan("wf_kind_guard");
    let bytes_k = compile_wavefront_tiled_2d_jit(&plan, OptLevel::Speed).expect("bytes jit");
    assert_eq!(bytes_k.elem_kind(), WavefrontElemKind::BytesU8);
    assert!(matches!(
        exec_wavefront_tiled_flat_i64_jit(&bytes_k, &[1, 2], &[1, 3], 1),
        Err(WavefrontError::InvalidHyperplane { .. })
    ));

    let i64_k = compile_wavefront_tiled_2d_jit_ex(
        &plan,
        WavefrontElemKind::DenseI64,
        true,
        OptLevel::Speed,
    )
    .expect("i64 cryptosafe jit");
    assert_eq!(i64_k.elem_kind(), WavefrontElemKind::DenseI64);
    assert!(!i64_k.emitted_parallel_path());
    assert!(matches!(
        exec_wavefront_tiled_edit_jit(&i64_k, b"ab", b"ac", 1),
        Err(WavefrontError::InvalidHyperplane { .. })
    ));

    let clif_ct = dump_wavefront_tiled_2d_clif_ex(&plan, WavefrontElemKind::DenseI64, true)
        .expect("cryptosafe clif");
    assert!(!clif_ct.contains("zed_rt_wavefront_tiled_2d_run"));
    let obj = emit_wavefront_tiled_2d_object_ex(
        &plan,
        WavefrontElemKind::DenseI64,
        true,
        OptLevel::Speed,
    )
    .expect("cryptosafe obj");
    assert!(!obj.is_empty());

    // Wrong body kind and structurally invalid body must both fail closed in validate_plan_body.
    let mut bad_kind_plan = default_plan("wf_bad_kind");
    bad_kind_plan.body = Some(LoopBodyProgram {
        kind: LoopBodyKind::Stencil1D,
        param_count: 1,
        insts: vec![BodyInst::Param(0)],
        result_slot: 0,
        has_guard_fail: false,
        module_alpha_digest: Digest::from_bytes([0u8; 32]),
        digest: Digest::from_bytes([0u8; 32]),
    });
    assert!(dump_wavefront_tiled_2d_clif(&bad_kind_plan).is_err());
    let mut bad_struct_plan = default_plan("wf_bad_struct");
    bad_struct_plan.body = Some(LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count: 7,
        insts: Vec::new(),
        result_slot: 0,
        has_guard_fail: false,
        module_alpha_digest: Digest::from_bytes([0u8; 32]),
        digest: Digest::from_bytes([0u8; 32]),
    });
    assert!(dump_wavefront_tiled_2d_clif(&bad_struct_plan).is_err());

    // Pre-declared `rt_tiled_2d_fid = Some(fid)` and incompatible-declaration fail-closed paths.
    let flags = cranelift_codegen::settings::Flags::new(cranelift_codegen::settings::builder());
    let isa = cranelift_native::builder()
        .expect("native isa")
        .finish(flags)
        .expect("finish isa");
    let ob = cranelift_object::ObjectBuilder::new(
        isa,
        "wf_emit_neg",
        cranelift_module::default_libcall_names(),
    )
    .expect("obj builder");
    let mut obj_mod = cranelift_object::ObjectModule::new(ob);
    let mut rt_sig = obj_mod.make_signature();
    for _ in 0..14 {
        rt_sig.params.push(cranelift_codegen::ir::AbiParam::new(
            cranelift_codegen::ir::types::I64,
        ));
    }
    rt_sig.returns.push(cranelift_codegen::ir::AbiParam::new(
        cranelift_codegen::ir::types::I64,
    ));
    let rt_fid = obj_mod
        .declare_function(
            "zed_rt_wavefront_tiled_2d_run",
            cranelift_module::Linkage::Import,
            &rt_sig,
        )
        .expect("declare rt");
    let ok_plan = default_plan("wf_predecl_ok");
    let _ = zed_codegen::wavefront_tiled::lower_wavefront_tiled_2d_into_module(
        &mut obj_mod,
        Some(rt_fid),
        &ok_plan,
    )
    .expect("lower with Some(rt_fid)");

    let empty_sig = obj_mod.make_signature();
    let _ = obj_mod
        .declare_function(
            "wf_dup_cb_tile_cb",
            cranelift_module::Linkage::Local,
            &empty_sig,
        )
        .expect("dup cb");
    assert!(
        zed_codegen::wavefront_tiled::lower_wavefront_tiled_2d_into_module(
            &mut obj_mod,
            Some(rt_fid),
            &default_plan("wf_dup_cb"),
        )
        .is_err()
    );
    let _ = obj_mod
        .declare_function(
            "wf_dup_ser_serial",
            cranelift_module::Linkage::Local,
            &empty_sig,
        )
        .expect("dup ser");
    assert!(
        zed_codegen::wavefront_tiled::lower_wavefront_tiled_2d_into_module(
            &mut obj_mod,
            Some(rt_fid),
            &default_plan("wf_dup_ser"),
        )
        .is_err()
    );
    let _ = obj_mod
        .declare_function(
            "wf_dup_disp_dispatch",
            cranelift_module::Linkage::Export,
            &empty_sig,
        )
        .expect("dup disp");
    assert!(
        zed_codegen::wavefront_tiled::lower_wavefront_tiled_2d_into_module(
            &mut obj_mod,
            Some(rt_fid),
            &default_plan("wf_dup_disp"),
        )
        .is_err()
    );
    let isa2 = cranelift_native::builder()
        .expect("native isa 2")
        .finish(cranelift_codegen::settings::Flags::new(
            cranelift_codegen::settings::builder(),
        ))
        .expect("finish isa 2");
    let mut bad_rt_mod = cranelift_object::ObjectModule::new(
        cranelift_object::ObjectBuilder::new(
            isa2,
            "wf_emit_bad_rt",
            cranelift_module::default_libcall_names(),
        )
        .expect("obj builder 2"),
    );
    let empty_sig2 = bad_rt_mod.make_signature();
    let _ = bad_rt_mod
        .declare_function(
            "zed_rt_wavefront_tiled_2d_run",
            cranelift_module::Linkage::Import,
            &empty_sig2,
        )
        .expect("dup rt");
    assert!(
        zed_codegen::wavefront_tiled::lower_wavefront_tiled_2d_into_module(
            &mut bad_rt_mod,
            None,
            &default_plan("wf_dup_rt"),
        )
        .is_err()
    );
}
