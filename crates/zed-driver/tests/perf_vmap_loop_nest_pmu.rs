//! End-to-end ZIR, 4-way differential parity, `< 1 MB` stripped AOT ELF audit,
//! and Core-0 Hardware-PMU `1x -> 8x` scaling suite for `vmap_batch_lift` and
//! `loop_nest_opt` (2D/3D loop tiling, interchange, batch lifting, and contiguous
//! stride optimization on dense ML/physics/matmul loop nests).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, build_aot,
    compile_source, compile_source_with_mode, verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_opt::laws::OptLevel as MidOptLevel;
use zed_opt::loop_nest_opt::{
    InterchangeDecision, LoopNestOptConfig, TileRejectReason, optimize_loop_nests,
    plan_loop_nest_tile_interchange,
};
use zed_opt::vmap_batch_lift::{
    BATCH_TILE_LANES, BatchLiftConfig, batched_contract_lifted, batched_contract_reference,
    batched_matmul_tiled_into, plan_batch_lifts,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::NodeId;
use zed_zir::ml_kernel::{BatchLiftPlan, LiftDecision};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

/// Dense 2D matrix-vector / stencil reduction (zero heap allocation in hot loop).
const DENSE_2D_REDUCTION: &str = r#"
bench_dense_2d(rows: int[0..=100000]) -> f64 {
    cols = 16;
    loop i {
        initial .acc = 0.0;
        while i < rows;
        row_sum = loop j {
            initial .s = 0.0;
            while j < cols;
            a = f64(i * 3 + j) * 0.001;
            b = f64((j * 7 + 1) mod 13) * 0.01;
            s' = s + a * b;
        }.s;
        acc' = acc + row_sum;
    }.acc
}

main() -> f64 = bench_dense_2d(16);
"#;

/// Dense 3D batched physics / matrix-multiply contraction (zero heap allocation).
const DENSE_3D_BATCH_MATMUL: &str = r#"
bench_3d_matmul(batches: int[0..=100000]) -> f64 {
    m = 4;
    k = 8;
    loop b {
        initial .total = 0.0;
        while b < batches;
        batch_sum = loop i {
            initial .rs = 0.0;
            while i < m;
            dot = loop p {
                initial .d = 0.0;
                while p < k;
                av = f64((b + i * k + p) mod 29) * 0.01;
                bv = f64((p * 5 + i + 1) mod 17) * 0.02;
                d' = d + av * bv;
            }.d;
            rs' = rs + dot;
        }.rs;
        total' = total + batch_sum;
    }.total
}

main() -> f64 = bench_3d_matmul(8);
"#;

/// 2D array-backed contraction with bounds-checked `ElseHandle` reads and `RC=1` updates.
const ARRAY_2D_ELSE_HANDLE: &str = r#"
bench_arr_2d(n: int[0..=256]) -> f64 {
    xs = loop k {
        initial .a = [];
        while k < n * 4;
        a' = a.push(f64(k mod 19) * 0.05);
    }.a;
    loop i {
        initial .sum = 0.0;
        while i < n;
        inner = loop j {
            initial .s = 0.0;
            while j < 4;
            v = xs[i * 4 + j] else #outOfBounds -> 0.0;
            s' = s + v * 1.5;
        }.s;
        sum' = sum + inner;
    }.sum
}

main() -> f64 = bench_arr_2d(16);
"#;

/// Strict IEEE-754 signed-zero preservation across nested loops.
const STRICT_IEEE_NEST: &str = r#"
main() -> f64 {
    nz = -0.0;
    s = loop i {
        initial .acc = nz;
        while i < 8;
        inner = loop j {
            initial .v = nz;
            while j < 4;
            v' = v + nz;
        }.v;
        acc' = acc + inner;
    }.acc;
    if s == 0.0 { 1.0 / (s + nz) } else { 0.0 }
}
"#;

/// `@cryptosafe` nested loop must never be interchanged or unrolled.
const CRYPTOSAFE_NEST: &str = r#"
@cryptosafe
secret_fold(n: int[0..=64]) -> int {
    loop i {
        initial .acc = 0;
        while i < n;
        inner = loop j {
            initial .s = 0;
            while j < 4;
            s' = s + (i * 4 + j);
        }.s;
        acc' = acc + inner;
    }.acc
}

main() -> int = secret_fold(8);
"#;

struct CompiledFn {
    jit: JitModule,
    interner: Interner,
}

impl CompiledFn {
    fn build(tag: &str, src: &str, level: MiddleEndLevel) -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source_with_mode(tag, src, CompileConfig::at(level), DotAssign)?;
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let atoms = AtomTable::from_interner(&mut unit.interner);
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing function `{name}`").into())
    }

    fn call_i64_to_f64(&self, ctx: &mut RtContext, sym: SymId, n: usize) -> f64 {
        let mut err_msg: Option<String> = None;
        let mut out_val = f64::NAN;
        match i64::try_from(n) {
            Ok(v) => {
                let arg = OwnedWord::int(v);
                match self.jit.call_by_name_owned(sym, ctx, &[&arg]) {
                    Ok(out) => {
                        match out.as_ref(&ctx.heap) {
                            Ok(wref) => match wref.as_f64() {
                                Some(f) => out_val = f,
                                None => err_msg = Some("non-f64 JIT result".to_owned()),
                            },
                            Err(e) => err_msg = Some(e.to_string()),
                        }
                        if let Err(e) = ctx.heap.release(out) {
                            err_msg = Some(e.to_string());
                        }
                    }
                    Err(e) => err_msg = Some(e.to_string()),
                }
            }
            Err(e) => err_msg = Some(e.to_string()),
        }
        assert_eq!(err_msg, None, "JIT entry call failed");
        assert_eq!(ctx.heap.live_objects(), 0, "heap leak after call");
        out_val
    }
}

#[test]
fn zir_planners_and_tiled_kernels_preserve_bit_exact_ieee754() -> TestRes {
    // Verify `optimize_loop_nests`, `plan_loop_nest_tile_interchange`, and `plan_batch_lifts`
    // run cleanly and preserve ZIR validity on all compiled loop nests.
    for (tag, src) in [
        ("dense_2d", DENSE_2D_REDUCTION),
        ("dense_3d", DENSE_3D_BATCH_MATMUL),
        ("arr_2d", ARRAY_2D_ELSE_HANDLE),
        ("cryptosafe", CRYPTOSAFE_NEST),
    ] {
        let unit =
            compile_source_with_mode(tag, src, CompileConfig::at(MiddleEndLevel::Off), DotAssign)?;
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let opt = optimize_loop_nests(&res.residual_module, MidOptLevel::Release);
        zed_zir::validate_module(&opt.module)?;
        let _lift = plan_batch_lifts(&opt.module, &BatchLiftConfig::default())?;
        let tile_plans =
            plan_loop_nest_tile_interchange(&opt.module, &LoopNestOptConfig::default());
        if tag == "cryptosafe" {
            for p in &tile_plans {
                assert_eq!(
                    p.decision,
                    InterchangeDecision::Rejected(TileRejectReason::CryptosafeRegion),
                    "cryptosafe nest must fail closed"
                );
            }
        }
    }

    // Verify L1-tiled `batched_contract_lifted` & `batched_matmul_tiled_into` bit-exact parity.
    let batch = BATCH_TILE_LANES * 3 + 7;
    let d = 17usize;
    let x: Vec<f64> = (0..batch * d)
        .map(|i| ((i as f64) * 0.19 - 2.3).sin())
        .collect();
    let w: Vec<f64> = (0..d).map(|j| ((j as f64) * 0.63).cos()).collect();
    let f = |v: f64| v * v - 0.5 * v;
    let ref_y = batched_contract_reference(&x, &w, batch, &f);
    let plan = BatchLiftPlan {
        outer: NodeId(0),
        inner: NodeId(1),
        batch_stride: 1,
        inner_stride: i64::try_from(batch).unwrap_or(1),
        decision: LiftDecision::LiftInward,
        lanes: 8,
    };
    let lifted_y = batched_contract_lifted(&plan, &x, &w, batch, &f);
    for (r, l) in ref_y.iter().zip(&lifted_y) {
        assert_eq!(r.to_bits(), l.to_bits(), "lifted contraction bit mismatch");
    }

    let (mb, m, k, n) = (3usize, 35usize, 15usize, 39usize);
    let a: Vec<f64> = (0..mb * m * k).map(|i| (i as f64 * 0.09).sin()).collect();
    let b: Vec<f64> = (0..mb * k * n).map(|i| (i as f64 * 0.13).cos()).collect();
    let mut tiled_c = vec![0.0; mb * m * n];
    batched_matmul_tiled_into(&a, &b, &mut tiled_c, mb, m, k, n);
    for bi in 0..mb {
        for i in 0..m {
            for j in 0..n {
                let mut acc = 0.0;
                for p in 0..k {
                    acc += a[bi * m * k + i * k + p] * b[bi * k * n + p * n + j];
                }
                let got = tiled_c[bi * m * n + i * n + j];
                assert_eq!(acc.to_bits(), got.to_bits(), "3D tiled matmul bit mismatch");
            }
        }
    }
    Ok(())
}

#[test]
fn four_way_differential_parity_and_stripped_aot_elf() -> TestRes {
    for (tag, src) in [
        ("dense_2d", DENSE_2D_REDUCTION),
        ("dense_3d", DENSE_3D_BATCH_MATMUL),
        ("arr_2d", ARRAY_2D_ELSE_HANDLE),
        ("strict_ieee_nest", STRICT_IEEE_NEST),
        ("cryptosafe_nest", CRYPTOSAFE_NEST),
    ] {
        let d = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(d.kernel_canonical, d.jit_pre_pe_canonical, "{tag}: pre-PE");
        assert_eq!(
            d.kernel_canonical, d.jit_post_pe_canonical,
            "{tag}: post-PE"
        );
        assert_eq!(d.kernel_canonical, d.aot_canonical, "{tag}: AOT");
        assert!(
            d.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "{tag}: AOT >= 1MB ({} B)",
            d.aot_size_bytes
        );
        eprintln!(
            "[4way:{tag}] canonical={} aot={} B",
            d.aot_canonical, d.aot_size_bytes
        );
    }

    let unit = compile_source(
        "dense_3d_elf",
        DENSE_3D_BATCH_MATMUL,
        CompileConfig::default(),
    )?;
    let elf_path =
        std::env::temp_dir().join(format!("zed_vmap_loop_nest_{}.bin", std::process::id()));
    let _ = fs::remove_file(&elf_path);
    let mut bcfg = BuildConfig::new(elf_path.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&elf_path)?;
    let _ = fs::remove_file(&elf_path);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "stripped ELF must have 0 debug bytes");
    assert!(
        extract_elf_rpaths(&bytes)?.is_empty(),
        "stripped ELF must have 0 RPATH entries"
    );
    Ok(())
}

#[test]
fn pmu_scaling_dense_2d_and_3d_zero_alloc_before_vs_after() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    for (tag, src, fn_name, base_n) in [
        ("dense_2d", DENSE_2D_REDUCTION, "bench_dense_2d", 500usize),
        (
            "dense_3d",
            DENSE_3D_BATCH_MATMUL,
            "bench_3d_matmul",
            250usize,
        ),
    ] {
        let off = CompiledFn::build(tag, src, MiddleEndLevel::Off)?;
        let rel = CompiledFn::build(tag, src, MiddleEndLevel::Release)?;
        let sym_off = off.sym(fn_name)?;
        let sym_rel = rel.sym(fn_name)?;

        let r_off = off.call_i64_to_f64(&mut ctx, sym_off, base_n);
        let r_rel = rel.call_i64_to_f64(&mut ctx, sym_rel, base_n);
        assert_eq!(
            r_off.to_bits(),
            r_rel.to_bits(),
            "{tag}: Off vs Release bit-exact mismatch ({r_off} vs {r_rel})"
        );

        let before = check_scaling(
            &format!("{tag}_before_off"),
            base_n,
            5,
            |n| n,
            |&n| black_box(off.call_i64_to_f64(&mut ctx, sym_off, n)),
        )?;
        let after = check_scaling(
            &format!("{tag}_after_release"),
            base_n,
            5,
            |n| n,
            |&n| black_box(rel.call_i64_to_f64(&mut ctx, sym_rel, n)),
        )?;
        after.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        after.assert_bytes(BytesExpectation::ExpectZero)?;
        assert!(
            after.work_ratio <= LINEAR_WORK_CAP,
            "{tag}: work ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
            after.work_ratio
        );
        assert_eq!(after.bytes_small, 0);
        assert_eq!(after.bytes_large, 0);
        assert_eq!(ctx.heap.live_objects(), 0, "{tag}: live_objects must be 0");
        eprintln!(
            "[pmu:{tag}] metric={:?} n1={base_n}: {}->{} n2={}: {}->{} ratio={:.2}x bytes=0B",
            after.metric,
            before.work_small,
            after.work_small,
            base_n * 8,
            before.work_large,
            after.work_large,
            after.work_ratio
        );
    }
    Ok(())
}

#[test]
fn pmu_negative_controls_super_sub_and_hidden_alloc() -> TestRes {
    // 1. Super-linear quadratic work must fail closed with WorkLimitExceeded.
    let quad = check_scaling(
        "neg_super_quadratic",
        250,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic control must fail closed with WorkLimitExceeded, got {quad:?}"
    );

    // 2. Sub-linear O(1) LCG work must fail WorkExpectation::Linear.
    let sub = check_scaling(
        "neg_sub_lcg_const",
        1_000,
        3,
        |n| n,
        |&n| {
            let mut st = (n as u64)
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            for _ in 0..64 {
                st = st.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            }
            black_box(st)
        },
    )?;
    assert!(
        sub.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err(),
        "O(1) LCG control must fail linear scaling assertion"
    );

    // 3. Hidden heap allocation must fail ExpectZero and pass MustAllocate.
    let alloc_rep = check_scaling(
        "neg_hidden_alloc",
        1_000,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "hidden heap allocation must fail BytesExpectation::ExpectZero"
    );
    alloc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(alloc_rep.bytes_large > alloc_rep.bytes_small);
    Ok(())
}
