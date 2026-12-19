//! Wave 6 adversarial 4-way SMT differential generator for Family 8
//! (`SpecFanoutGate` multi-dispatch specialization `#86` + zero-alloc ML pushdown `#87`),
//! plus Core-0 hardware-PMU `1x -> 8x` scaling and fail-closed negative controls.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{BenchError, BytesExpectation, check_scaling, check_scaling_fresh};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{CompileConfig, compile_source_with_mode};
use zed_intern::SymId;
use zed_opt::ad_opt::plan_revolve;
use zed_opt::online_reduce_fuse::{
    AttnOperands, EpilogueOperands, attention_fused, attention_reference, epilogue_norm_fused,
    epilogue_norm_reference,
};
use zed_opt::quant_gemm_fuse::{QuantOperand, quant_gemv_fused, quant_gemv_reference};
use zed_opt::vmap_batch_lift::{
    batched_contract_lifted, batched_contract_reference, scan_vjp_checkpointed, scan_vjp_full_tape,
};
use zed_rt::OwnedWord;
use zed_zir::ml_kernel::{
    BatchLiftPlan, KernelShape, LiftDecision, QuantFormat, QuantKernelPlan, ReduceChainKind,
    ReduceFusionPlan, ReduceSchedule, ReductionOrder,
};
use zed_zir::{NodeId, ValueId};

use super::prng::{
    FamilySummary, LINEAR_WORK_CAP, RtFixture, SeededRng, TestRes, assert_4way_program,
    assert_elf_and_zero_leaks, assert_pmu,
};

fn build_fanout_dispatch(rng: &mut SeededRng) -> String {
    let n = 12 + rng.gen_range(24);
    let k0 = 1 + rng.gen_range(7);
    let k1 = 2 + rng.gen_range(7);
    let k2 = 3 + rng.gen_range(7);
    format!(
        "dispatch_op(mode: int, x: int, y: int) -> int = match mode {{\n\
         \x20 0 -> x + y + {k0},\n\
         \x20 1 -> x * 2 - y + {k1},\n\
         \x20 2 -> (x + y * 3) mod 997 + {k2},\n\
         \x20 3 -> if x > y then x - y else y - x,\n\
         \x20 4 -> (x * y + {k0}) mod 1009,\n\
         \x20 _ -> (x + {k1}) mod 503,\n\
         }};\n\
         pipeline(n: int) -> int = loop i {{\n\
         \x20 initial .acc = 1;\n\
         \x20 while i < n;\n\
         \x20 a = dispatch_op(i mod 6, acc, i + 1);\n\
         \x20 b = dispatch_op((i + 1) mod 6, a, i + 2);\n\
         \x20 c = dispatch_op((i + 2) mod 6, b, i + 3);\n\
         \x20 acc' = (acc + a + b + c) mod 100003;\n\
         }}.acc;\n\
         main() -> int = pipeline({n});\n"
    )
}

fn build_ml_pushdown_zed(rng: &mut SeededRng) -> String {
    let n = 8 + rng.gen_range(24);
    let s_mul = 11 + rng.gen_range(13);
    let v_mul = 5 + rng.gen_range(9);
    let h_mul = 2 + rng.gen_range(5);
    format!(
        "online_softmax_dot(n: int[1..=65536]) -> int {{\n\
         \x20 st = loop i {{\n\
         \x20   initial .m = -1000000;\n\
         \x20   initial .wsum = 0;\n\
         \x20   initial .acc = 0;\n\
         \x20   while i < n;\n\
         \x20   s = (i * {s_mul} + 3) mod 29;\n\
         \x20   v = (i * {v_mul} + 5) mod 13;\n\
         \x20   nm = if s > m then s else m;\n\
         \x20   w = 1 + (s - nm + 32);\n\
         \x20   m' = nm;\n\
         \x20   wsum' = wsum + w;\n\
         \x20   acc' = acc + w * v;\n\
         \x20 }};\n\
         \x20 st.acc div (if st.wsum == 0 then 1 else st.wsum) else #divByZero -> 0\n\
         }}\n\
         quant_i4_gemv(n: int[1..=65536]) -> int = loop i {{\n\
         \x20 initial .acc = 0;\n\
         \x20 while i < n;\n\
         \x20 word = (i * 31 + 7) mod 256;\n\
         \x20 scale = 1 + ((i div 8) mod 5);\n\
         \x20 q0 = bitAnd(word, 15) - 8;\n\
         \x20 q1 = bitAnd(shr(word, 4), 15) - 8;\n\
         \x20 x0 = (i * 3 + 1) mod 11;\n\
         \x20 x1 = (i * 5 + 2) mod 11;\n\
         \x20 acc' = acc + scale * (q0 * x0 + q1 * x1);\n\
         }}.acc;\n\
         vmap_scan(n: int[1..=65536]) -> int = loop i {{\n\
         \x20 initial .h = 1;\n\
         \x20 initial .tot = 0;\n\
         \x20 while i < n;\n\
         \x20 x = (i * 13 + 7) mod 19;\n\
         \x20 nh = (h * {h_mul} + x * 2) mod 10007;\n\
         \x20 h' = nh;\n\
         \x20 tot' = tot + nh;\n\
         }}.tot;\n\
         main() -> int = online_softmax_dot({n}) + quant_i4_gemv({n}) + vmap_scan({n});\n"
    )
}

fn check_online_reduce_trial(rng: &mut SeededRng, trial: usize) {
    let nq = 1 + rng.gen_range(3);
    let n = 8 + rng.gen_range(24);
    let d = 4 + rng.gen_range(8);
    let q: Vec<f64> = (0..nq * d)
        .map(|_| (rng.gen_range(11) as f64 - 5.0) * 0.1)
        .collect();
    let k: Vec<f64> = (0..n * d)
        .map(|_| (rng.gen_range(11) as f64 - 5.0) * 0.1)
        .collect();
    let v: Vec<f64> = (0..n * d)
        .map(|_| (rng.gen_range(11) as f64 - 5.0) * 0.1)
        .collect();
    let op = AttnOperands {
        q: &q,
        k: &k,
        v: &v,
        nq,
        n,
        d,
    };
    let plan = ReduceFusionPlan {
        buffer: ValueId(0),
        producer: Some(NodeId(1)),
        consumers: vec![NodeId(2), NodeId(3), NodeId(4)],
        levels: vec![0, 1, 1],
        kind: ReduceChainKind::SoftmaxWeighted,
        schedule: ReduceSchedule::LeveledRemat,
        passes_before: 4,
        passes_after: 2,
        buffer_eliminated: true,
        tile: 64,
        nest_depth: 1,
    };
    assert_eq!(
        attention_fused(&plan, &op, &f64::exp),
        attention_reference(&op, &f64::exp),
        "online_reduce_fuse attention mismatch trial {trial}"
    );
    let rows = 8 + rng.gen_range(16);
    let cols = 4 + rng.gen_range(8);
    let w: Vec<f64> = (0..rows * cols)
        .map(|_| (rng.gen_range(9) as f64 - 4.0) * 0.25)
        .collect();
    let b: Vec<f64> = (0..rows).map(|i| (i as f64) * 0.05).collect();
    let x: Vec<f64> = (0..cols).map(|i| (i as f64) * 0.1 + 0.5).collect();
    let ep = EpilogueOperands {
        w: &w,
        b: &b,
        x: &x,
        rows,
        cols,
        eps: 1e-5,
    };
    assert_eq!(
        epilogue_norm_fused(&ep, &|z| z.max(0.0)),
        epilogue_norm_reference(&ep, &|z| z.max(0.0)),
        "epilogue_norm_fused mismatch trial {trial}"
    );
}

fn check_quant_and_vmap_trial(rng: &mut SeededRng, trial: usize) -> TestRes {
    let qplan = QuantKernelPlan {
        theta: NodeId(0),
        update: NodeId(1),
        format: QuantFormat::I4,
        codec: QuantFormat::I4.canonical_codec(),
        shape: KernelShape::Gemv,
        block: QuantFormat::I4.canonical_block(),
        super_block: 0,
        lanes: 8,
        order: ReductionOrder::SequentialLeftToRight,
        row_parallel: true,
    };
    let words: Vec<i64> = (0..32).map(|_| rng.next_u64() as i64).collect();
    let scales: Vec<f64> = (0..32).map(|i| 0.0625 * ((i % 4) + 1) as f64).collect();
    let xq: Vec<f64> = (0..16).map(|i| (i as f64 - 7.5) * 0.1).collect();
    let qop = QuantOperand {
        words: &words,
        scales: &scales,
        super_scales: &[],
        lut: &[],
        rows: 16,
        cols: 16,
    };
    assert_eq!(
        quant_gemv_fused(&qplan, &qop, &xq, 1),
        quant_gemv_reference(&qplan, &qop, &xq),
        "quant_gemv_fused mismatch trial {trial}"
    );
    let bplan = BatchLiftPlan {
        outer: NodeId(0),
        inner: NodeId(1),
        batch_stride: 1,
        inner_stride: 0,
        decision: LiftDecision::LiftInward,
        lanes: 8,
    };
    let xb: Vec<f64> = (0..8 * 16).map(|i| (i as f64) * 0.05).collect();
    let wb: Vec<f64> = (0..8).map(|i| (i as f64) * 0.1 - 0.3).collect();
    assert_eq!(
        batched_contract_lifted(&bplan, &xb, &wb, 16, &|z| z * z),
        batched_contract_reference(&xb, &wb, 16, &|z| z * z),
        "vmap_batch_lift mismatch trial {trial}"
    );
    let xs_s: Vec<f64> = (0..24).map(|i| (i as f64) * 0.1).collect();
    let rplan = plan_revolve(24, 5)?;
    assert_eq!(
        scan_vjp_checkpointed(&rplan, 0.9, 0.5, 1.0, 0.25, &xs_s),
        Some(scan_vjp_full_tape(0.9, 0.5, 1.0, 0.25, &xs_s)),
        "scan_vjp_checkpointed mismatch trial {trial}"
    );
    Ok(())
}

/// Family 8: 20 `SpecFanoutGate` + ML pushdown 4-way programs + direct ML kernel parity.
pub fn run_family_8_fanout_ml() -> Result<FamilySummary, Box<dyn Error>> {
    let mut rng = SeededRng::new(0xFA08_8008_0008);
    for trial in 0..8usize {
        check_online_reduce_trial(&mut rng, trial);
        check_quant_and_vmap_trial(&mut rng, trial)?;
    }
    let mut summary = FamilySummary::default();
    for idx in 0..20usize {
        let src = if idx % 2 == 0 {
            build_fanout_dispatch(&mut rng)
        } else {
            build_ml_pushdown_zed(&mut rng)
        };
        let tag = format!("w6_f8_fanout_ml_{idx:02}");
        let rep = assert_4way_program(&tag, &src)?;
        summary.record(rep.aot_size_bytes);
        if idx % 7 == 0 {
            let _ = assert_elf_and_zero_leaks(&format!("{tag}_elf"), &src)?;
        }
    }
    Ok(summary)
}

fn compile_speed_jit_sym(
    tag: &str,
    src: &str,
    fn_name: &str,
) -> Result<(JitModule, SymId), Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors(), "{tag}: compile errors");
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("{tag}: missing symbol `{fn_name}`"))?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, sym))
}

fn call_jit_int(jit: &JitModule, sym: SymId, fx: &RtFixture) -> i64 {
    let mut ctx = fx.ctx.borrow_mut();
    let arg = OwnedWord::int(fx.n);
    let out_res = jit.call_by_name_owned(sym, &mut ctx, &[&arg]);
    assert!(out_res.is_ok(), "jit call failed");
    let mut val = 0i64;
    if let Ok(out) = out_res {
        let r = out.as_ref(&ctx.heap);
        assert!(r.is_ok(), "jit output ref failed");
        if let Ok(r_ok) = r {
            let iv = r_ok.as_word().as_int();
            assert!(iv.is_some(), "jit output not int");
            if let Some(v) = iv {
                val = v;
            }
        }
        assert!(ctx.heap.release(out).is_ok(), "jit output release failed");
    }
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in JIT PMU call");
    val
}

fn run_negative_controls() -> TestRes {
    // 1. Quadratic work must fail check_scaling_fresh with WorkLimitExceeded.
    let quad = check_scaling_fresh(
        "neg_quadratic_work",
        64,
        3,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 7) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "negative control failed: O(n^2) passed Linear work check"
    );

    // 2. Allocating closure must fail ExpectZero.
    let alloc_rep = check_scaling_fresh(
        "neg_alloc_under_expect_zero",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "negative control failed: allocating closure passed ExpectZero"
    );

    // 3. Zero-alloc closure must fail MustAllocate.
    let zero_rep = check_scaling_fresh(
        "neg_zero_under_must_allocate",
        64,
        3,
        |n| n,
        |n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(i);
            }
            black_box(s);
        },
    )?;
    assert!(
        zero_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "negative control failed: zero-alloc closure passed MustAllocate"
    );
    Ok(())
}

fn run_pmu_sroa_and_ml() -> TestRes {
    // 1. UMP-3A loop-carried record SROA: 0 -> 0 B heap allocation, linear 1x -> 8x.
    let sroa_src = "\
type Rec4 = { a: int, b: int, c: int, d: int };
run_sroa(n: int) -> int {
  st = loop i {
    initial .r: Rec4 = { .a = 1; .b = 2; .c = 3; .d = 4; };
    while i < n;
    r' = r with {
      a = (r.a + i) mod 100003,
      b = (r.b + r.a) mod 100003,
      c = (r.c + r.b) mod 100003,
      d = (r.d + r.c + 1) mod 100003,
    };
  }.r;
  st.a + st.b + st.c + st.d
}
main() -> int = run_sroa(16);
";
    let (sroa_jit, sroa_sym) = compile_speed_jit_sym("w6_pmu_sroa", sroa_src, "run_sroa")?;
    let sroa_rep = check_scaling("w6_pmu_sroa_zero_alloc", 2_000, 3, RtFixture::new, |fx| {
        black_box(call_jit_int(&sroa_jit, sroa_sym, fx));
    })?;
    assert_pmu(&sroa_rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;

    // 2. ML pushdown fused scalar kernel: 0 -> 0 B heap allocation, linear 1x -> 8x.
    let ml_src = "\
quant_i4_gemv(n: int[1..=65536]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  word = (i * 31 + 7) mod 256;
  scale = 1 + ((i div 8) mod 5);
  q0 = bitAnd(word, 15) - 8;
  q1 = bitAnd(shr(word, 4), 15) - 8;
  x0 = (i * 3 + 1) mod 11;
  x1 = (i * 5 + 2) mod 11;
  acc' = acc + scale * (q0 * x0 + q1 * x1);
}.acc;
main() -> int = quant_i4_gemv(16);
";
    let (ml_jit, ml_sym) = compile_speed_jit_sym("w6_pmu_ml", ml_src, "quant_i4_gemv")?;
    let ml_rep = check_scaling(
        "w6_pmu_ml_quant_gemv_zero_alloc",
        2_000,
        3,
        RtFixture::new,
        |fx| {
            black_box(call_jit_int(&ml_jit, ml_sym, fx));
        },
    )?;
    assert_pmu(&ml_rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)
}

fn run_pmu_alloc_and_o1() -> TestRes {
    // 3. Escaping array build: MustAllocate, linear 1x -> 8x.
    let alloc_src = "\
build_sum(n: int) -> int {
  xs = loop i {
    initial .arr: [int] = [];
    while i < n;
    arr' = arr.push(i * 3 + 1);
  }.arr;
  xs.len
}
main() -> int = build_sum(8);
";
    let (alloc_jit, alloc_sym) = compile_speed_jit_sym("w6_pmu_alloc", alloc_src, "build_sum")?;
    let alloc_rep = check_scaling(
        "w6_pmu_escaping_array_must_alloc",
        1_000,
        3,
        RtFixture::new,
        |fx| {
            black_box(call_jit_int(&alloc_jit, alloc_sym, fx));
        },
    )?;
    assert_pmu(&alloc_rep, BytesExpectation::MustAllocate, LINEAR_WORK_CAP)?;

    // 4. O(1) constant-work guard: <= 1.5x work ratio, ExpectZero.
    let const_rep = check_scaling_fresh(
        "w6_pmu_const_o1_guard",
        1_000,
        3,
        |n| n,
        |n| {
            let mut x = (n as u64).wrapping_mul(0x9E37_79B9);
            for _ in 0..512 {
                x = x.rotate_left(7) ^ 0xA5A5_5A5A;
            }
            black_box(x);
        },
    )?;
    assert_pmu(&const_rep, BytesExpectation::ExpectZero, 1.5)
}

/// Core-0 hardware-PMU `1x -> 8x` scaling across Wave 6 passes + 3 fail-closed negative controls.
pub fn run_wave6_pmu_and_negative_controls() -> TestRes {
    run_pmu_sroa_and_ml()?;
    run_pmu_alloc_and_o1()?;
    run_negative_controls()
}
