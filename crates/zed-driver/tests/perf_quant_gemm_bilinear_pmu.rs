//! Quantized GEMM/GEMV fusion (`zed_opt::quant_gemm_fuse`) and bilinear
//! contraction lowering (`zed_opt::bilinear_lower`) end-to-end 4-way `< 1 MB`
//! stripped AOT ELF parity, zero-heap (`ExpectZero`) verification, Core-0
//! hardware-PMU `1x -> 8x` scaling, retired-instruction reduction, and
//! fail-closed negative control suite.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_opt::bilinear_lower::{
    bilinear_contract_schoolbook_f16_into, bilinear_contract_schoolbook_f64_into,
    bilinear_gemm_2x2_tiled_f16_into, bilinear_gemm_2x2_tiled_f64_into,
};
use zed_opt::quant_gemm_fuse::{
    QuantOperand, f16_gemm_fused_into, f16_gemv_fused_into, f16_gemv_reference, f32_to_f16,
    quant_gemm_fused_into, quant_gemm_reference, quant_gemv_f32_fused_into,
    quant_gemv_f32_reference, quant_gemv_fused_into, quant_gemv_reference,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_zir::NodeId;
use zed_zir::ml_kernel::{KernelShape, QuantFormat, QuantKernelPlan, ReductionOrder};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const QUANT_BILINEAR_ZED_SRC: &str = r#"
make_words(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  v = ((i * 73 + 19) mod 65536);
  out' = out.push(v);
  out'
};

make_scales(n: int) -> [f64] = loop i {
  initial out: [f64] = [];
  while i < n;
  v = if (i mod 2) == 0 then 0.125 else -0.0625;
  out' = out.push(v);
  out'
};

make_act(n: int) -> [f64] = loop i {
  initial out: [f64] = [];
  while i < n;
  v = if (i mod 3) == 0 then 0.5 else -0.25;
  out' = out.push(v);
  out'
};

q4_fused_dot(words: [int], scales: [f64], xs: [f64], cols: int) -> f64 = loop i {
  initial acc = 0.0;
  while i < cols;
  w = words[i / 16] else #outOfBounds -> 0;
  code = (w mod 16) - 8;
  s = scales[i / 32] else #outOfBounds -> 0.0;
  x = xs[i] else #outOfBounds -> 0.0;
  acc' = acc + (s * f64(code)) * x;
  acc'
};

strassen_2x2_sum(
  a00: f64, a01: f64, a10: f64, a11: f64,
  b00: f64, b01: f64, b10: f64, b11: f64,
) -> f64 {
  s1 = a10 + a11; s2 = s1 - a00; s3 = a00 - a10; s4 = a01 - s2;
  t1 = b01 - b00; t2 = b11 - t1; t3 = b11 - b01; t4 = t2 - b10;
  m1 = a00 * b00; m2 = a01 * b10; m3 = s4 * b11; m4 = a11 * t4;
  m5 = s1 * t1; m6 = s2 * t2; m7 = s3 * t3;
  u1 = m1 + m2; u2 = m1 + m6; u3 = u2 + m7; u4 = u2 + m5;
  (u1 + (u4 + m3)) + ((u3 - m4) + (u3 + m5))
}

main() -> f64 {
  words = make_words(8);
  scales = make_scales(4);
  xs = make_act(128);
  q = q4_fused_dot(words, scales, xs, 128);
  b = strassen_2x2_sum(3.0, -2.0, 5.0, 7.0, 4.0, 1.0, -6.0, 2.0);
  q + b
}
"#;

fn compile_unit(name: &str, src: &str, me: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: me,
        ..CompileConfig::default()
    };
    let cu = compile_source_with_mode(name, src, cfg, DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn compile_jit(cu: &CompiledUnit, opt: OptLevel) -> Result<JitModule, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    let cfg = JitConfig {
        opt_level: opt,
        atoms: cu.atoms,
        ..JitConfig::default()
    };
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        cfg,
    )?)
}

fn find_func(cu: &CompiledUnit, name: &str) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(name))
        .map(|(fid, _)| fid)
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn make_plan(format: QuantFormat, order: ReductionOrder) -> QuantKernelPlan {
    QuantKernelPlan {
        theta: NodeId(0),
        update: NodeId(1),
        format,
        codec: format.canonical_codec(),
        shape: KernelShape::Gemv,
        block: format.canonical_block(),
        super_block: if format == QuantFormat::Q4K { 64 } else { 0 },
        lanes: 8,
        order,
        row_parallel: true,
    }
}

fn synth_f64(n: usize, seed: u64) -> Vec<f64> {
    let mut s = seed | 1;
    (0..n)
        .map(|_| {
            s = s
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            ((s >> 11) as f64 / (1u64 << 53) as f64) - 0.5
        })
        .collect()
}

fn synth_words(plan: &QuantKernelPlan, rows: usize, cols: usize) -> Vec<i64> {
    let cpw = plan.codec.codes_per_word.max(1) as usize;
    (0..(rows * cols).div_ceil(cpw))
        .map(|i| {
            let v = i64::try_from(i.wrapping_mul(2_654_435_761) % 65_536).unwrap_or(0);
            if plan.codec.mask == 0 {
                (v % 255) - 127
            } else {
                v
            }
        })
        .collect()
}

struct QuantFixture {
    rows: usize,
    cols: usize,
    words: Vec<i64>,
    scales: Vec<f64>,
    x: Vec<f64>,
    out: RefCell<Vec<f64>>,
}

impl QuantFixture {
    fn new(plan: &QuantKernelPlan, rows: usize, cols: usize, seed: u64) -> Self {
        Self {
            rows,
            cols,
            words: synth_words(plan, rows, cols),
            scales: synth_f64(rows * (cols / 32), seed),
            x: synth_f64(cols, seed + 12),
            out: RefCell::new(vec![0.0f64; rows]),
        }
    }

    fn operand(&self) -> QuantOperand<'_> {
        QuantOperand {
            words: &self.words,
            scales: &self.scales,
            super_scales: &[],
            lut: &[],
            rows: self.rows,
            cols: self.cols,
        }
    }
}

#[test]
fn quant_bilinear_four_way_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let out_dir = std::env::temp_dir().join(format!("zed_qgb_aot_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    let name = "quant_bilinear";
    let rep = verify_differential_with_mode(
        name,
        QUANT_BILINEAR_ZED_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    for (me, cg) in [
        (MiddleEndLevel::Off, OptLevel::Fast),
        (MiddleEndLevel::Release, OptLevel::Speed),
    ] {
        let cu = compile_unit(name, QUANT_BILINEAR_ZED_SRC, me)?;
        let fid = find_func(&cu, "main")?;
        let jit = compile_jit(&cu, cg)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_func_owned(fid, &mut ctx, &[])?;
        assert!(out.as_f64().is_some(), "expected f64 result");
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let cu = compile_unit(name, QUANT_BILINEAR_ZED_SRC, MiddleEndLevel::Release)?;
    let res = cu.residual().ok_or("missing residual")?;
    let exe_path = out_dir.join("quant_bilinear_bin");
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &AotConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&exe_path)?;
    assert!((elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES);
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(elf.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    for sym in &elf.defined {
        for denied in COMPILER_SYMBOL_DENYLIST {
            assert!(!sym.name.contains(denied));
        }
    }
    let run_out = Command::new(&exe_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(run_out.status.success());
    assert_eq!(
        String::from_utf8(run_out.stdout)?.trim(),
        rep.kernel_canonical
    );
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn quant_gemv_gemm_f16_bilinear_bit_exact_parity() {
    let (rows, n, cols) = (8, 4, 128);
    let x = synth_f64(cols, 101);
    let x32: Vec<f32> = x.iter().map(|&v| v as f32).collect();
    let b = synth_f64(cols * n, 103);
    let scales = synth_f64(rows * cols, 107);
    let supers = synth_f64(rows * cols, 109);

    for format in [QuantFormat::I4, QuantFormat::Q80, QuantFormat::Q4K] {
        let p = make_plan(format, ReductionOrder::SequentialLeftToRight);
        let words = synth_words(&p, rows, cols);
        let op = QuantOperand {
            words: &words,
            scales: &scales,
            super_scales: &supers,
            lut: &[],
            rows,
            cols,
        };
        let mut out_v = vec![0.0f64; rows];
        quant_gemv_fused_into(&p, &op, &x, &mut out_v);
        let ref_v = quant_gemv_reference(&p, &op, &x);
        assert_eq!(
            out_v.iter().map(|v| v.to_bits()).collect::<Vec<_>>(),
            ref_v.iter().map(|v| v.to_bits()).collect::<Vec<_>>()
        );

        let mut out_m = vec![0.0f64; rows * n];
        quant_gemm_fused_into(&p, &op, &b, n, &mut out_m);
        let ref_m = quant_gemm_reference(&p, &op, &b, n);
        assert_eq!(
            out_m.iter().map(|v| v.to_bits()).collect::<Vec<_>>(),
            ref_m.iter().map(|v| v.to_bits()).collect::<Vec<_>>()
        );

        let mut out_32 = vec![0.0f32; rows];
        quant_gemv_f32_fused_into(&p, &op, &x32, &mut out_32);
        let ref_32 = quant_gemv_f32_reference(&p, &op, &x32);
        assert_eq!(
            out_32.iter().map(|v| v.to_bits()).collect::<Vec<_>>(),
            ref_32.iter().map(|v| v.to_bits()).collect::<Vec<_>>()
        );
    }

    let w_f16: Vec<u16> = synth_f64(rows * cols, 113)
        .into_iter()
        .map(|v| f32_to_f16((v * 2.0) as f32))
        .collect();
    let mut f16_out = vec![0.0f32; rows];
    f16_gemv_fused_into(&w_f16, rows, cols, &x32, &mut f16_out);
    let f16_ref = f16_gemv_reference(&w_f16, rows, cols, &x32);
    assert_eq!(
        f16_out.iter().map(|v| v.to_bits()).collect::<Vec<_>>(),
        f16_ref.iter().map(|v| v.to_bits()).collect::<Vec<_>>()
    );
    let b32: Vec<f32> = b.iter().map(|&v| v as f32).collect();
    let mut f16_mm = vec![0.0f32; rows * n];
    f16_gemm_fused_into(&w_f16, &b32, rows, n, cols, &mut f16_mm);
    assert!(f16_mm.iter().all(|v| v.is_finite()));

    let a64: Vec<f64> = (0..16).map(|i| f64::from((i % 5) - 2)).collect();
    let b64: Vec<f64> = (0..16).map(|i| f64::from((i % 3) - 1)).collect();
    let (mut bi64, mut ref64) = (vec![0.0f64; 16], vec![0.0f64; 16]);
    bilinear_gemm_2x2_tiled_f64_into(4, 4, 4, &a64, &b64, &mut bi64);
    bilinear_contract_schoolbook_f64_into(4, 4, 4, &a64, &b64, &mut ref64);
    assert_eq!(bi64, ref64);

    let a16: Vec<u16> = a64.iter().map(|&v| f32_to_f16(v as f32)).collect();
    let b16: Vec<u16> = b64.iter().map(|&v| f32_to_f16(v as f32)).collect();
    let (mut bi16, mut ref16) = (vec![0.0f32; 16], vec![0.0f32; 16]);
    bilinear_gemm_2x2_tiled_f16_into(4, 4, 4, &a16, &b16, &mut bi16);
    bilinear_contract_schoolbook_f16_into(4, 4, 4, &a16, &b16, &mut ref16);
    assert_eq!(bi16, ref16);
}

#[test]
fn quant_gemm_bilinear_core0_pmu_1x_to_8x_expect_zero_and_negative_controls() -> TestRes {
    let p_q4 = make_plan(QuantFormat::I4, ReductionOrder::SequentialLeftToRight);
    let p_tree = make_plan(QuantFormat::I4, ReductionOrder::CanonicalBlockTree);

    let rep_fused = check_scaling(
        "quant_q4_gemv_fused_into",
        32,
        5,
        |rows| QuantFixture::new(&p_q4, rows, 256, 211),
        |fx| {
            let mut o = fx.out.borrow_mut();
            quant_gemv_fused_into(&p_q4, &fx.operand(), &fx.x, &mut o);
            black_box(o.first().copied().unwrap_or(0.0).to_bits())
        },
    )?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep_fused.metric, WorkMetric::RetiredInstructions);
    }
    rep_fused.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        rep_fused.work_ratio <= 9.0,
        "ratio={}",
        rep_fused.work_ratio
    );
    rep_fused.assert_bytes(BytesExpectation::ExpectZero)?;

    let rep_unfused = check_scaling(
        "quant_q4_gemv_unfused_ref",
        32,
        5,
        |rows| QuantFixture::new(&p_q4, rows, 256, 211),
        |fx| {
            let out = quant_gemv_reference(&p_q4, &fx.operand(), &fx.x);
            black_box(out.first().copied().unwrap_or(0.0).to_bits())
        },
    )?;
    rep_unfused.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_fused.work_large < rep_unfused.work_large);

    let rep_tree = check_scaling(
        "quant_q4_canonical_tree_zero_alloc",
        32,
        5,
        |rows| QuantFixture::new(&p_tree, rows, 256, 227),
        |fx| {
            let mut o = fx.out.borrow_mut();
            quant_gemv_fused_into(&p_tree, &fx.operand(), &fx.x, &mut o);
            black_box(o.first().copied().unwrap_or(0.0).to_bits())
        },
    )?;
    rep_tree.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep_tree.work_ratio <= 9.0, "ratio={}", rep_tree.work_ratio);
    rep_tree.assert_bytes(BytesExpectation::ExpectZero)?;

    let rep_f16 = check_scaling(
        "f16_gemv_fused_zero_alloc",
        32,
        5,
        |rows| {
            let cols = 256;
            let w: Vec<u16> = synth_f64(rows * cols, 233)
                .into_iter()
                .map(|v| f32_to_f16(v as f32))
                .collect();
            let x: Vec<f32> = synth_f64(cols, 239).into_iter().map(|v| v as f32).collect();
            (rows, cols, w, x, RefCell::new(vec![0.0f32; rows]))
        },
        |(rows, cols, w, x, out)| {
            let mut o = out.borrow_mut();
            f16_gemv_fused_into(w, *rows, *cols, x, &mut o);
            black_box(o.first().copied().unwrap_or(0.0).to_bits() as u64)
        },
    )?;
    rep_f16.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep_f16.work_ratio <= 9.0, "ratio={}", rep_f16.work_ratio);
    rep_f16.assert_bytes(BytesExpectation::ExpectZero)?;

    // Fail-closed negative controls: O(n^2), O(1) LCG, and unexpected heap allocation.
    let neg_quad = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(neg_quad.is_err());

    let neg_sub = check_scaling(
        "neg_sub",
        2_048,
        5,
        |n| n as u64,
        |&seed| {
            let mut x = seed.wrapping_add(1);
            for _ in 0..64 {
                x = x
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
            }
            black_box(x)
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 1.5 })
            .is_err()
    );

    let neg_alloc = check_scaling(
        "neg_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    neg_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(())
}
