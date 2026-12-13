//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`), CLIF IR structural verification, SIMD/ABI-dual
//! boundary NaN canonicalization, and `copysign` sign-bit regression suite
//! for Track 2 Phase 1 (Boundary-Only IEEE-754 NaN Canonicalization,
//! formally proved in `verify/lean/ZedVerify.lean`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::abi_dual::{
    DualNicheContext, LoweringStrategy, classify_dual_niche, compute_layout_witness,
    emit_dual_strategy_stub_clif, emit_niche_boundary_clif, seal_result_row,
};
use zed_codegen::abi_map::ConstBlobPool;
use zed_codegen::simd::{
    SimdElem, SimdKernelOp, SimdKernelPlan, compile_simd_kernel_jit, inspect_simd_kernel_codegen,
};
use zed_codegen::strategy::TargetKind;
use zed_codegen::{
    EmitKind, InspectConfig, JitConfig, JitModule, OptLevel, inspect_module_codegen,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source,
    verify_differential,
};
use zed_rt::{CANON_F32_NAN_BITS, CANON_NAN_BITS, DEFAULT_STACK_LIMIT, RtContext, tag};
use zed_zir::ZirType;

type TestRes = Result<(), Box<dyn Error>>;

fn compile_with_prelude(
    tag_name: &str,
    src: &str,
) -> Result<zed_driver::CompiledUnit, Box<dyn Error>> {
    let unit = compile_source(&format!("{tag_name}.zed"), src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "[{tag_name}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn assert_four_way(tag_name: &str, src: &str, expected: &str) -> TestRes {
    let report = verify_differential(tag_name, src, &OracleConfig::default())?;
    assert_eq!(
        report.kernel_canonical, expected,
        "[{tag_name}] kernel mismatch"
    );
    assert_eq!(
        report.jit_pre_pe_canonical, expected,
        "[{tag_name}] Pre-PE JIT mismatch"
    );
    assert_eq!(
        report.jit_post_pe_canonical, expected,
        "[{tag_name}] Post-PE JIT mismatch"
    );
    assert_eq!(
        report.aot_canonical, expected,
        "[{tag_name}] AOT ELF mismatch"
    );
    assert!(
        report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag_name}] AOT ELF {} B >= 1 MB",
        report.aot_size_bytes
    );
    Ok(())
}

fn assert_jit_nan_bits(tag_name: &str, src: &str) -> TestRes {
    let unit = compile_with_prelude(tag_name, src)?;
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let word = jit.call_entry_owned(&mut rt)?;
    let raw = word.as_ref(&rt.heap)?;
    assert_eq!(raw.tag(), tag::F64, "[{tag_name}] expected F64 Word tag");
    assert_eq!(
        raw.payload_bits(),
        CANON_NAN_BITS,
        "[{tag_name}] non-canonical NaN bits {:#018x} != {:#018x}",
        raw.payload_bits(),
        CANON_NAN_BITS
    );
    rt.heap.release(word)?;
    assert_eq!(rt.heap.live_objects(), 0, "[{tag_name}] JIT leak");
    Ok(())
}

#[test]
fn t01_four_way_parity_interior_float_and_nan_chains() -> TestRes {
    let finite_src = r#"
step_sum(n: int) -> f64 = loop i {
    initial acc = 1.0;
    while i < n;
    t = sqrt(acc * acc + 3.0);
    acc' = fabs(-fma(0.25, t, 1.0) / 2.0) + 0.5;
    acc'
};

nan_cmp_flags(z: f64) -> int {
    q = -(z / z);
    c1 = if q == q then 1 else 0;
    c2 = if q != q then 2 else 0;
    c3 = if q < 1.0 then 4 else 0;
    c4 = if q <= 1.0 then 8 else 0;
    c5 = if q > 1.0 then 16 else 0;
    c6 = if q >= 1.0 then 32 else 0;
    c1 + c2 + c3 + c4 + c5 + c6
}

main() -> (int, int) {
    s = step_sum(12);
    ok = if s > 1.0 && s < 2.0 then 1 else 0;
    (ok, nan_cmp_flags(0.0))
}
"#;
    assert_four_way(
        "interior_float_finite_and_cmp",
        finite_src,
        "tuple:(int:1,int:2)",
    )?;

    for (name, body) in [
        ("neg_nan_f64", "q = 0.0 / 0.0; -q"),
        ("add_neg_nan_f64", "q = -(0.0 / 0.0); (q + 1.0) * 2.0"),
        ("div_neg_nan_f64", "q = -(0.0 / 0.0); 1.0 / q"),
        ("sqrt_neg_one_f64", "-sqrt(-1.0)"),
        ("fma_neg_nan_f64", "q = -(0.0 / 0.0); fma(q, 2.0, 3.0)"),
        (
            "f32_neg_nan_box",
            "z: f32 = f32(0.0); q: f32 = -(z / z); f64(q)",
        ),
    ] {
        let src = format!("main() -> f64 {{ {body} }}\n");
        assert_jit_nan_bits(name, &src)?;
    }
    Ok(())
}

#[test]
fn t02_four_way_parity_copysign_nan_sign_boundary() -> TestRes {
    let src = r#"
main() -> (f64, f64, f64, f64, f64) {
    neg_nan = -(0.0 / 0.0);
    neg_sqrt_nan = -sqrt(-1.0);
    a = copysign(1.0, neg_nan);
    b = copysign(-2.5, neg_nan);
    c = copysign(4.0, neg_sqrt_nan);
    d = copysign(3.5, -2.0);
    e = copysign(-3.5, 2.0);
    (a, b, c, d, e)
}
"#;
    assert_four_way(
        "copysign_neg_nan_boundary",
        src,
        "tuple:(f64:0x3ff0000000000000,f64:0x4004000000000000,f64:0x4010000000000000,f64:0xc00c000000000000,f64:0x400c000000000000)",
    )?;

    let nan_out_src = "main() -> f64 { q = 0.0 / 0.0; copysign(q, -1.0) }\n";
    assert_jit_nan_bits("copysign_nan_x_boundary", nan_out_src)?;

    // Explicit negative control mirroring `ZedVerify.copysign_without_arg2_canon_unsound`:
    // without canonicalizing arg 2, raw IEEE `copysign(1.0, -qNaN)` yields `-1.0 != +1.0`.
    let neg_qnan = -f64::from_bits(CANON_NAN_BITS);
    assert_eq!(1.0f64.copysign(neg_qnan), -1.0);
    let canon_y = if neg_qnan.is_nan() {
        f64::from_bits(CANON_NAN_BITS)
    } else {
        neg_qnan
    };
    assert_eq!(1.0f64.copysign(canon_y), 1.0);
    Ok(())
}

fn has_fcmp_uno(clif: &str) -> bool {
    clif.contains("fcmp uno") || clif.contains("fcmp.f64 uno") || clif.contains("fcmp.f32 uno")
}

#[test]
fn t03_clif_ir_elides_interior_nan_canon_and_preserves_boundaries() -> TestRes {
    let src = r#"
hot_f64_loop(x0: f64, y0: f64, n: int) -> f64 = loop i {
    initial x = x0;
    initial y = y0;
    while i < n;
    d2 = fma(x, x, y * y) + 0.01;
    inv = 1.0 / sqrt(d2);
    x' = x - y * inv;
    y' = y + (-x) * inv;
    x'
};

hot_f32_chain(a: f32, b: f32) -> f32 = -(a * b + a) / (b - f32(1.0));

copysign_user(x: f64, y: f64) -> f64 = copysign(x, -y);

main() -> f64 = hot_f64_loop(1.0, 2.0, 4) + f64(hot_f32_chain(f32(1.5), f32(2.5))) + copysign_user(1.0, 2.0);
"#;
    let unit = compile_with_prelude("clif_inspect", src)?;
    let res = unit.residual().ok_or("missing residual")?;
    let funcs = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            emit: EmitKind::Clif,
        },
    )?;

    let hot_f64 = funcs
        .iter()
        .find(|f| f.name == "hot_f64_loop")
        .ok_or("missing hot_f64_loop in inspect output")?;
    let loop_body = hot_f64
        .clif
        .split("\nblock")
        .find(|blk| blk.contains("sqrt") && blk.contains("fdiv"))
        .ok_or_else(|| {
            format!(
                "expected unboxed float loop block in hot_f64_loop:\n{}",
                hot_f64.clif
            )
        })?;
    assert!(
        !has_fcmp_uno(loop_body),
        "hot_f64_loop body must emit ZERO interior fcmp uno instructions:\n{loop_body}"
    );
    assert!(
        has_fcmp_uno(&hot_f64.clif) && hot_f64.clif.contains("bitcast.i64"),
        "hot_f64_loop exit Word-boxing boundary must preserve fcmp uno canonicalization:\n{}",
        hot_f64.clif
    );

    let hot_f32 = funcs
        .iter()
        .find(|f| f.name == "hot_f32_chain")
        .ok_or("missing hot_f32_chain in inspect output")?;
    assert!(
        !has_fcmp_uno(&hot_f32.clif),
        "hot_f32_chain must emit ZERO interior fcmp uno instructions:\n{}",
        hot_f32.clif
    );

    let cs_fn = funcs
        .iter()
        .find(|f| f.name == "copysign_user")
        .ok_or("missing copysign_user in inspect output")?;
    assert!(
        cs_fn.clif.contains("fcopysign") && has_fcmp_uno(&cs_fn.clif),
        "copysign_user must emit fcopysign with arg2 fcmp uno boundary canon:\n{}",
        cs_fn.clif
    );

    // Dual-niche ABI boundary adapters for F32 and F64 must canonicalize NaN before bitcast.
    let f32_plan = classify_dual_niche(&ZirType::F32, None, DualNicheContext::default());
    let f32_art = emit_niche_boundary_clif("bnd_f32", &f32_plan)?;
    assert!(f32_art.verified && has_fcmp_uno(&f32_art.clif_ir));
    let f32_wit = compute_layout_witness(&ZirType::F32, None);
    let f32_row = seal_result_row(&ZirType::F32, None, DualNicheContext::default());
    let f32_stub = emit_dual_strategy_stub_clif(
        "stub_f32",
        LoweringStrategy::MonomorphizedSpeed,
        &f32_wit,
        &f32_row,
    )?;
    assert!(f32_stub.verified && f32_stub.clif_ir.contains("f32"));
    let mut blob_pool = ConstBlobPool::default();
    assert!(blob_pool.is_empty());
    assert_eq!(blob_pool.len(), 0);
    assert_eq!(blob_pool.intern_bytes(&[]), (0, 0));
    let _ = blob_pool.intern_bytes(b"nan");
    assert!(!blob_pool.is_empty() && blob_pool.len() == 1);
    let f64_plan = classify_dual_niche(&ZirType::F64, None, DualNicheContext::default());
    let f64_art = emit_niche_boundary_clif("bnd_f64", &f64_plan)?;
    assert!(f64_art.verified && has_fcmp_uno(&f64_art.clif_ir));

    // SIMD canonical binary-tree reduction scalar returns must canonicalize negative/payload NaN.
    let plan64 = SimdKernelPlan::new(
        "simd_nan_ret_f64",
        TargetKind::X86_64Avx2,
        SimdKernelOp::CanonicalTreeReduceSum {
            elem: SimdElem::F64,
        },
        false,
        true,
    )?;
    let clif64 = inspect_simd_kernel_codegen(&plan64, OptLevel::Speed)?;
    assert!(
        has_fcmp_uno(&clif64.clif),
        "SIMD F64 scalar return missing fcmp uno:\n{}",
        clif64.clif
    );
    let k64 = compile_simd_kernel_jit(&plan64, OptLevel::Speed)?;
    let bad_nan64 = f64::from_bits(0xfff8_0000_0000_0042);
    let out64 = k64.exec_reduce_f64(&[1.0, bad_nan64, 2.0, 3.0])?;
    assert_eq!(out64.to_bits(), CANON_NAN_BITS);

    let plan32 = SimdKernelPlan::new(
        "simd_nan_ret_f32",
        TargetKind::X86_64Avx2,
        SimdKernelOp::CanonicalTreeReduceSum {
            elem: SimdElem::F32,
        },
        false,
        true,
    )?;
    let clif32 = inspect_simd_kernel_codegen(&plan32, OptLevel::Speed)?;
    assert!(
        has_fcmp_uno(&clif32.clif),
        "SIMD F32 scalar return missing fcmp uno:\n{}",
        clif32.clif
    );
    let k32 = compile_simd_kernel_jit(&plan32, OptLevel::Speed)?;
    let bad_nan32 = f32::from_bits(0xffc0_002a);
    let out32 = k32.exec_reduce_f32(&[1.0, bad_nan32, 2.0, 3.0, 4.0])?;
    assert_eq!(out32.to_bits(), CANON_F32_NAN_BITS);
    Ok(())
}
