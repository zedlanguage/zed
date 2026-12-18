//! 128/256-bit SIMD contiguous `[f64]` / `[int]` lane packing, horizontal
//! sum/dot/axpy/xor reduction lowering, zero internal NaN-canonicalization
//! verification, 4-way `< 1 MB` stripped ELF parity, and Core-0 PMU scaling.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::simd::reference as sref;
use zed_codegen::simd::{
    CompiledSimdKernel, SimdElem as El, SimdKernelOp as Op, SimdKernelPlan, SimdLowerError,
    SimdTailMode as Tm, compile_simd_kernel_jit, inspect_simd_kernel_codegen,
};
use zed_codegen::strategy::TargetKind;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, emit_module_object,
    link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const SIMD_PARITY_SRC: &str = r#"
make_f64s(n: int, s: int) -> [f64] = loop i {
  initial out: [f64] = []; while i < n; out' = out.push(f64((i * 13 + s) mod 97) * 0.25); out'
};
make_ints(n: int, s: int) -> [int] = loop i {
  initial out: [int] = []; while i < n; out' = out.push(((i * 29 + s) mod 509) - 250); out'
};
dot_f64(xs: [f64], ys: [f64]) -> f64 = loop i {
  initial acc = 0.0; while i < xs.len; acc' = acc + (xs[i] else #_ -> 0.0) * (ys[i] else #_ -> 0.0); acc'
};
axpy_sum_f64(a: f64, xs: [f64], ys: [f64]) -> f64 = loop i {
  initial acc = 0.0; while i < xs.len;
  acc' = acc + (a * (xs[i] else #_ -> 0.0) + (ys[i] else #_ -> 0.0)); acc'
};
sum_ints(xs: [int]) -> int = loop i {
  initial acc = 0; while i < xs.len; acc' = acc + (xs[i] else #_ -> 0); acc'
};
xor_ints(xs: [int]) -> int = loop i {
  initial acc = 0; while i < xs.len; acc' = bitXor(acc, xs[i] else #_ -> 0); acc'
};
main() -> int {
  fx = make_f64s(35, 3); fy = make_f64s(35, 11); ix = make_ints(35, 7);
  if (dot_f64(fx, fy) + axpy_sum_f64(1.5, fx, fy)) > 0.0 { sum_ints(ix) + xor_ints(ix) + 1 } else { 0 }
}
"#;

fn mk_f64(n: usize, s: usize) -> Vec<f64> {
    (0..n)
        .map(|i| (((i.wrapping_mul(17) + s) % 251) as f64 - 125.0) * 0.125)
        .collect()
}

fn mk_i64(n: usize, s: i64) -> Vec<i64> {
    (0..n)
        .map(|i| ((i as i64).wrapping_mul(37).wrapping_add(s) % 1021) - 500)
        .collect()
}

fn plan(sym: &str, op: Op) -> Result<SimdKernelPlan, SimdLowerError> {
    SimdKernelPlan::new(sym, TargetKind::X86_64Avx2, op, false, true)
}

fn jit(sym: &str, op: Op) -> Result<CompiledSimdKernel, SimdLowerError> {
    compile_simd_kernel_jit(&plan(sym, op)?, OptLevel::Speed)
}

#[test]
fn clif_256b_dual_lane_packing_zero_inner_nan_canon_and_validation() -> TestRes {
    let ep = Tm::ScalarEpilogue;
    let map_i = Op::MapAffine {
        elem: El::I64,
        scale_bits: 3,
        bias_bits: 7,
        tail: ep,
    };
    let cases = [
        ("dot_f64", Op::DotProduct { elem: El::F64 }, true),
        ("sum_f64", Op::ReduceSumFast { elem: El::F64 }, true),
        ("dot_i64", Op::DotProduct { elem: El::I64 }, false),
        ("sum_i64", Op::ReduceSumFast { elem: El::I64 }, false),
        (
            "tree_i64",
            Op::CanonicalTreeReduceSum { elem: El::I64 },
            false,
        ),
        ("xor_i64", Op::ReduceXorInt { elem_is_i64: true }, false),
        ("xor_i32", Op::ReduceXorInt { elem_is_i64: false }, false),
        (
            "axpy_f64",
            Op::Axpy {
                elem: El::F64,
                tail: ep,
            },
            false,
        ),
        ("map_i64", map_i, false),
    ];
    for (sym, op, nan_canon) in cases {
        let insp = inspect_simd_kernel_codegen(&plan(sym, op)?, OptLevel::Speed)?;
        assert!(insp.uses_simd_types && insp.clif.contains("+16") && !insp.vcode.is_empty());
        let fcmp_n = insp.clif.matches("fcmp").count();
        if nan_canon {
            assert_eq!(fcmp_n, 1, "sym={sym} clif:\n{}", insp.clif);
            assert!(
                insp.clif.contains("0x7ff8_0000_0000_0000") || insp.clif.contains("NaN"),
                "sym={sym} clif:\n{}",
                insp.clif
            );
        } else {
            assert_eq!(fcmp_n, 0, "sym={sym} clif:\n{}", insp.clif);
        }
    }
    let ub_op = Op::UnsignedBoundsRead { elem_is_i64: true };
    let ub_i = inspect_simd_kernel_codegen(&plan("ub_read", ub_op)?, OptLevel::Speed)?;
    assert!(ub_i.has_unsigned_bounds_cmp && ub_i.clif.contains("cold:"));
    let dot_op = Op::DotProduct { elem: El::F64 };
    let t = TargetKind::X86_64Avx2;
    assert!(matches!(
        SimdKernelPlan::new("b1", t, dot_op, false, false),
        Err(SimdLowerError::NonAffineSwizzleBlocked)
    ));
    assert!(matches!(
        SimdKernelPlan::new("b2", t, dot_op, true, true),
        Err(SimdLowerError::CryptosafeFloatForbidden { elem: El::F64 })
    ));
    Ok(())
}

#[test]
fn bit_exact_simd_reduction_dot_axpy_map_and_nan_canon_parity() -> TestRes {
    let ep = Tm::ScalarEpilogue;
    let dot_f = jit("k_df", Op::DotProduct { elem: El::F64 })?;
    let sum_f = jit("k_sf", Op::ReduceSumFast { elem: El::F64 })?;
    let tree_f = jit("k_tf", Op::CanonicalTreeReduceSum { elem: El::F64 })?;
    let dot_i = jit("k_di", Op::DotProduct { elem: El::I64 })?;
    let dot_i32 = jit("k_di32", Op::DotProduct { elem: El::I32 })?;
    let sum_i = jit("k_si", Op::ReduceSumFast { elem: El::I64 })?;
    let tree_i = jit("k_ti", Op::CanonicalTreeReduceSum { elem: El::I64 })?;
    let xor_i = jit("k_xi", Op::ReduceXorInt { elem_is_i64: true })?;
    let xor_i32 = jit("k_xi32", Op::ReduceXorInt { elem_is_i64: false })?;
    let axpy_f = jit(
        "k_af",
        Op::Axpy {
            elem: El::F64,
            tail: ep,
        },
    )?;
    let axpy_i = jit(
        "k_ai",
        Op::Axpy {
            elem: El::I64,
            tail: ep,
        },
    )?;
    let mf = Op::MapAffine {
        elem: El::F64,
        scale_bits: 2.5_f64.to_bits(),
        bias_bits: (-1.25_f64).to_bits(),
        tail: ep,
    };
    let mi = Op::MapAffine {
        elem: El::I64,
        scale_bits: 5,
        bias_bits: 11,
        tail: ep,
    };
    let (map_f, map_i) = (jit("k_mf", mf)?, jit("k_mi", mi)?);

    for n in [0usize, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 1023] {
        let (fx, fy) = (mk_f64(n, 3), mk_f64(n, 11));
        let (ix, iy) = (mk_i64(n, 5), mk_i64(n, 19));
        let (x32, y32): (Vec<i32>, Vec<i32>) = (
            ix.iter().map(|&v| v as i32).collect(),
            iy.iter().map(|&v| v as i32).collect(),
        );
        assert_eq!(
            dot_f.exec_dot_f64(&fx, &fy)?.to_bits(),
            sref::eval_dot_ref_f64(&fx, &fy).to_bits()
        );
        assert_eq!(
            sum_f.exec_reduce_f64(&fx)?.to_bits(),
            sref::eval_reduce_sum_fast_ref_f64(&fx).to_bits()
        );
        assert_eq!(
            tree_f.exec_reduce_f64(&fx)?.to_bits(),
            sref::eval_canonical_tree_reduce_ref_f64(&fx).to_bits()
        );
        assert_eq!(
            dot_i.exec_dot_i64(&ix, &iy)?,
            sref::eval_dot_ref_i64(&ix, &iy)
        );
        assert_eq!(
            dot_i32.exec_dot_i32(&x32, &y32)?,
            sref::eval_dot_ref_i32(&x32, &y32)
        );
        assert_eq!(
            sum_i.exec_reduce_i64(&ix)?,
            sref::eval_canonical_tree_reduce_ref_i64(&ix)
        );
        assert_eq!(
            tree_i.exec_reduce_i64(&ix)?,
            sref::eval_canonical_tree_reduce_ref_i64(&ix)
        );
        assert_eq!(
            xor_i.exec_reduce_xor_i64(&ix)?,
            sref::eval_reduce_xor_ref_i64(&ix)
        );
        assert_eq!(
            xor_i32.exec_reduce_xor_i32(&x32)?,
            sref::eval_reduce_xor_ref_i32(&x32)
        );
        let (mut gf, mut ef) = (vec![0.0; n], vec![0.0; n]);
        axpy_f.exec_axpy_f64(1.75, &fx, &fy, &mut gf)?;
        sref::eval_axpy_ref_f64(1.75, &fx, &fy, &mut ef);
        assert_eq!(gf, ef);
        map_f.exec_unary_f64(&fx, &mut gf)?;
        sref::eval_map_affine_ref_f64(&fx, 2.5, -1.25, &mut ef);
        assert_eq!(gf, ef);
        let (mut gi, mut ei) = (vec![0_i64; n], vec![0_i64; n]);
        axpy_i.exec_axpy_i64(3, &ix, &iy, &mut gi)?;
        sref::eval_axpy_ref_i64(3, &ix, &iy, &mut ei);
        assert_eq!(gi, ei);
        map_i.exec_unary_i64(&ix, &mut gi)?;
        sref::eval_map_affine_ref_i64(&ix, 5, 11, &mut ei);
        assert_eq!(gi, ei);
    }
    let nan_in = [1.0, f64::from_bits(0x7ff8_0000_0000_0042), 2.0, 3.0, 4.0];
    assert_eq!(
        sum_f.exec_reduce_f64(&nan_in)?.to_bits(),
        0x7ff8_0000_0000_0000
    );
    assert_eq!(
        dot_f.exec_dot_f64(&nan_in, &[1.0; 5])?.to_bits(),
        0x7ff8_0000_0000_0000
    );
    assert!(dot_f.exec_dot_f64(&[1.0], &[1.0, 2.0]).is_err());
    assert!(xor_i.exec_dot_i64(&[1], &[1]).is_err());
    Ok(())
}

#[test]
fn four_way_differential_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let rep = verify_differential_with_mode(
        "simd_parity",
        SIMD_PARITY_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let cu = compile_source_with_mode("simd_parity", SIMD_PARITY_SRC, cfg, DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    let r = cu.residual().ok_or("missing residual")?;
    let out_dir = std::env::temp_dir().join(format!("zed_simd_aot_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    let exe = out_dir.join("simd_parity_bin");
    let acfg = AotConfig {
        opt_level: OptLevel::Speed,
        atoms: cu.atoms,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = emit_module_object(&r.residual_module, &r.residual_rc_plan, None, None, &acfg)?;
    let mut lcfg = LinkConfig::new(&exe);
    lcfg.strip = true;
    link_executable(&obj, &lcfg)?;
    let bytes = fs::read(&exe)?;
    assert!((bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES);
    let elf = inspect_elf64(&bytes)?;
    assert_eq!(elf.debug_bytes, 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    assert!(
        elf.defined
            .iter()
            .all(|s| !COMPILER_SYMBOL_DENYLIST.iter().any(|d| s.name.contains(d)))
    );
    let out = Command::new(&exe)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout)?.trim(), rep.kernel_canonical);
    eprintln!(
        "[4-way] simd_parity: canonical={} elf_bytes={} debug=0 rpaths=0",
        rep.kernel_canonical,
        bytes.len()
    );
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

fn log_pmu(r: &ScalingReport, req_pmu: bool) {
    eprintln!(
        "[PMU] {}: metric={:?} work={:.2}x w={}->{} bytes={}->{} ({:?})",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_small,
        r.bytes_large,
        r.bytes_ratio
    );
    if req_pmu {
        assert_eq!(r.metric, WorkMetric::RetiredInstructions);
    }
}

#[test]
fn core0_pmu_before_after_speedup_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let req = std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some();
    let ep = Tm::ScalarEpilogue;
    let dot_f = jit("p_df", Op::DotProduct { elem: El::F64 })?;
    let sum_f = jit("p_sf", Op::ReduceSumFast { elem: El::F64 })?;
    let axpy_f = jit(
        "p_af",
        Op::Axpy {
            elem: El::F64,
            tail: ep,
        },
    )?;
    let sum_i = jit("p_si", Op::ReduceSumFast { elem: El::I64 })?;
    let xor_i = jit("p_xi", Op::ReduceXorInt { elem_is_i64: true })?;

    let r_dot = check_scaling(
        "simd_dot_f64",
        4_096,
        7,
        |n| (mk_f64(n, 3), mk_f64(n, 7)),
        |(x, y)| black_box(dot_f.exec_dot_f64(x, y).unwrap_or(0.0).to_bits()),
    )?;
    let r_ref = check_scaling(
        "scalar_dot_f64_ref",
        4_096,
        7,
        |n| (mk_f64(n, 3), mk_f64(n, 7)),
        |(x, y)| {
            black_box(
                x.iter()
                    .zip(y)
                    .fold(0.0_f64, |a, (&u, &v)| a + u * v)
                    .to_bits(),
            )
        },
    )?;
    let r_sum_f = check_scaling(
        "simd_sum_f64",
        4_096,
        7,
        |n| mk_f64(n, 5),
        |x| black_box(sum_f.exec_reduce_f64(x).unwrap_or(0.0).to_bits()),
    )?;
    let r_axpy = check_scaling(
        "simd_axpy_f64",
        4_096,
        7,
        |n| (mk_f64(n, 1), mk_f64(n, 2), RefCell::new(vec![0.0; n])),
        |(x, y, o)| {
            let mut out = o.borrow_mut();
            let _ = axpy_f.exec_axpy_f64(1.5, x, y, &mut out);
            black_box(out[0].to_bits())
        },
    )?;
    let r_sum_i = check_scaling(
        "simd_sum_i64",
        4_096,
        7,
        |n| mk_i64(n, 9),
        |x| black_box(sum_i.exec_reduce_i64(x).unwrap_or(0)),
    )?;
    let r_xor_i = check_scaling(
        "simd_xor_i64",
        4_096,
        7,
        |n| mk_i64(n, 13),
        |x| black_box(xor_i.exec_reduce_xor_i64(x).unwrap_or(0)),
    )?;
    let r_o1 = check_scaling(
        "simd_const_o1",
        512,
        7,
        |n| mk_i64(n, 2),
        |x| black_box(xor_i.exec_reduce_xor_i64(&x[..4]).unwrap_or(0)),
    )?;
    let r_alloc = check_scaling(
        "simd_alloc_axpy",
        512,
        5,
        |n| (mk_f64(n, 1), mk_f64(n, 2)),
        |(x, y)| {
            let mut out = vec![0.0; x.len()];
            let _ = axpy_f.exec_axpy_f64(2.0, x, y, &mut out);
            black_box(out[0].to_bits())
        },
    )?;
    for rep in [
        &r_dot, &r_ref, &r_sum_f, &r_axpy, &r_sum_i, &r_xor_i, &r_o1, &r_alloc,
    ] {
        log_pmu(rep, req);
    }
    eprintln!(
        "[PMU-SPEEDUP] dot_f64 scalar/simd large_work={:.2}x",
        (r_ref.work_large as f64) / (r_dot.work_large.max(1) as f64)
    );
    for rep in [&r_dot, &r_sum_f, &r_axpy, &r_sum_i, &r_xor_i] {
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        assert!(rep.work_ratio <= WORK_CAP);
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
    }
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    r_alloc.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    r_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(r_alloc.bytes_ratio.is_some_and(|r| r <= WORK_CAP));

    let neg_q: Result<ScalingReport, BenchError> = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i as u64).wrapping_mul(31) ^ (j as u64));
                }
            }
            black_box(s)
        },
    );
    assert!(neg_q.is_err());
    let neg_sub = check_scaling(
        "neg_sub_lcg",
        2_048,
        5,
        |n| n,
        |&n| {
            let mut st = 0x9e37_79b9_7f4a_7c15_u64;
            for _ in 0..n {
                st = st
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
            }
            black_box(st)
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    assert!(r_alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(r_dot.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
