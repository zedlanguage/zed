#![forbid(unsafe_code)]
//! Step 9B compiler-pushdown ML parity suite:
//! 1. All three pushdown passes (`quant_gemm_fuse`, `online_reduce_fuse`,
//!    `vmap_batch_lift`) trigger on real compiled Zed programs, and each
//!    lowered plan's fused executor is bit-identical to both the unfused scalar
//!    reference and the JIT-compiled source program (`1-core == N-core`).
//! 2. Negative controls: perturbed programs do not trigger.
//! 3. The thin `zed/lib/ml/` libraries compile with zero diagnostics, trigger
//!    the passes, and pass 4-way differential parity (`zed-kernel == Pre-PE JIT
//!    == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//!    `live_objects() == 0`).

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r10_compiler_pushdown_ml/helpers.rs"]
mod helpers;
#[path = "r10_compiler_pushdown_ml/programs.rs"]
mod programs;

use helpers::{Program, QUANT_SRC, TestRes, arr_f, arr_i, bits, f64s, flat_rows, fv, iv, rand_f};
use zed_num::Rat;
use zed_opt::online_reduce_fuse::{
    AttnOperands, EpilogueOperands, ReduceFuseConfig, attention_fused, attention_reference,
    epilogue_norm_fused, epilogue_norm_reference, plan_reduce_fusion,
};
use zed_opt::quant_gemm_fuse::{
    QuantFuseConfig, QuantOperand, plan_quant_kernels, quant_gemv_fused, quant_gemv_reference,
};
use zed_opt::vmap_batch_lift::{
    BatchLiftConfig, ScanUnits, batched_contract_lifted, batched_contract_reference,
    plan_batch_lifts, plan_scan_checkpoints,
};
use zed_zir::ml_kernel::{
    KernelShape, LiftDecision, PhysDim, QuantFormat, ReduceChainKind, ReduceSchedule,
};

fn q4_words(codes: &[i64]) -> Vec<i64> {
    codes
        .chunks(2)
        .map(|c| (c[0] + 8) | ((c[1] + 8) << 4))
        .collect()
}

#[test]
fn quant_gemm_fuse_triggers_and_is_bit_identical() -> TestRes {
    let prog = Program::compile("r10_quant.zed", QUANT_SRC)?;
    let rep = plan_quant_kernels(prog.module()?, &QuantFuseConfig::default())?;
    let mut by_fn = Vec::new();
    for k in &rep.kernels {
        by_fn.push((prog.func_of(k.plan.theta)?, k.plan));
    }
    let q4 = by_fn
        .iter()
        .find(|(f, _)| f == "q4_gemv")
        .map(|x| x.1)
        .ok_or("q4 not fused")?;
    let q8 = by_fn
        .iter()
        .find(|(f, _)| f == "q8_gemv")
        .map(|x| x.1)
        .ok_or("q8 not fused")?;
    assert_eq!(
        (q4.format, q4.shape, q4.block, q4.codec.codes_per_word),
        (QuantFormat::I4, KernelShape::Gemv, 32, 2)
    );
    assert_eq!(
        (q8.format, q8.shape, q8.block, q8.codec.codes_per_word),
        (QuantFormat::Q80, KernelShape::Gemv, 32, 1)
    );
    assert!(q4.row_parallel && q4.lanes == 8 && q4.validate().is_ok());

    let (rows, cols) = (6usize, 64usize);
    let x = rand_f(7, cols);
    let scales: Vec<f64> = rand_f(11, rows * cols / 32)
        .iter()
        .map(|s| s * 0.25)
        .collect();
    let codes: Vec<i64> = rand_f(13, rows * cols)
        .iter()
        .map(|r| ((r + 1.0) * 7.99) as i64 - 8)
        .collect();
    let words = q4_words(&codes);
    let op = QuantOperand {
        words: &words,
        scales: &scales,
        super_scales: &[],
        lut: &[],
        rows,
        cols,
    };
    let reference = quant_gemv_reference(&q4, &op, &x);
    let fused1 = quant_gemv_fused(&q4, &op, &x, 1);
    let fused4 = quant_gemv_fused(&q4, &op, &x, 4);
    let ri = |n: usize| iv(i64::try_from(n).unwrap_or(0));
    let jit = f64s(&prog.call(
        "q4_gemv",
        &[arr_i(&words), arr_f(&scales), arr_f(&x), ri(rows), ri(cols)],
    )?)?;
    assert_eq!(
        bits(&reference),
        bits(&fused1),
        "fused != unfused reference"
    );
    assert_eq!(bits(&fused1), bits(&fused4), "1-core != N-core");
    assert_eq!(
        bits(&jit),
        bits(&fused1),
        "compiled program != fused kernel"
    );

    let q8_codes: Vec<i64> = rand_f(17, rows * cols)
        .iter()
        .map(|r| (r * 127.0) as i64)
        .collect();
    let op8 = QuantOperand {
        words: &q8_codes,
        ..op
    };
    let jit8 = f64s(&prog.call(
        "q8_gemv",
        &[
            arr_i(&q8_codes),
            arr_f(&scales),
            arr_f(&x),
            ri(rows),
            ri(cols),
        ],
    )?)?;
    assert_eq!(bits(&jit8), bits(&quant_gemv_fused(&q8, &op8, &x, 3)));
    assert_eq!(bits(&jit8), bits(&quant_gemv_reference(&q8, &op8, &x)));
    Ok(())
}

#[test]
fn quant_gemm_fuse_negative_controls() -> TestRes {
    let bad_mask = QUANT_SRC.replace("15) - 8", "7) - 8");
    let bad_assoc = QUANT_SRC.replace("sc * f64(q) * xv", "sc * (f64(q) * xv)");
    for (tag, src) in [("mask", bad_mask), ("assoc", bad_assoc)] {
        let prog = Program::compile(&format!("r10_quant_neg_{tag}.zed"), &src)?;
        let rep = plan_quant_kernels(prog.module()?, &QuantFuseConfig::default())?;
        let names: Vec<String> = rep
            .kernels
            .iter()
            .map(|k| prog.func_of(k.plan.theta))
            .collect::<Result<_, _>>()?;
        assert!(
            !names.iter().any(|n| n == "q4_gemv"),
            "{tag}: perturbed q4 must not fuse"
        );
    }
    Ok(())
}

#[test]
fn online_reduce_fuse_attention_eliminates_score_matrix() -> TestRes {
    let prog = Program::compile("r10_attn.zed", programs::ATTN_SRC)?;
    let rep = plan_reduce_fusion(
        prog.module()?,
        Some(&prog.unit.interner),
        &ReduceFuseConfig::default(),
    )?;
    let mut attn = None;
    for p in &rep.plans {
        if prog.func_of(p.consumers[0])? == "attend_head" {
            attn = Some(p.clone());
        }
    }
    let plan = attn.ok_or("attention chain not fused")?;
    assert_eq!(plan.kind, ReduceChainKind::SoftmaxWeighted);
    assert_eq!(plan.schedule, ReduceSchedule::LeveledRemat);
    assert_eq!((plan.passes_before, plan.passes_after), (4, 2));
    assert!(plan.buffer_eliminated && plan.nest_depth >= 1 && plan.producer.is_some());

    let (n, d) = (7usize, 4usize);
    let (q, k, v) = (rand_f(3, n * d), rand_f(5, n * d), rand_f(9, n * d));
    let op = AttnOperands {
        q: &q,
        k: &k,
        v: &v,
        nq: n,
        n,
        d,
    };
    let exp = |x: f64| prog.call_f("exp_probe", x).unwrap_or(f64::NAN);
    let reference = attention_reference(&op, &exp);
    let fused = attention_fused(&plan, &op, &exp);
    let ri = |x: usize| iv(i64::try_from(x).unwrap_or(0));
    let jit = flat_rows(&prog.call(
        "attend_head",
        &[arr_f(&q), arr_f(&k), arr_f(&v), ri(n), ri(d)],
    )?)?;
    assert_eq!(
        bits(&reference),
        bits(&fused),
        "fused attention != unfused reference"
    );
    assert_eq!(
        bits(&jit),
        bits(&fused),
        "compiled attention != fused attention"
    );

    let online_cfg = ReduceFuseConfig {
        allow_online_rescale: true,
        ..ReduceFuseConfig::default()
    };
    let rep2 = plan_reduce_fusion(prog.module()?, Some(&prog.unit.interner), &online_cfg)?;
    let on = rep2
        .plans
        .iter()
        .find(|p| p.kind == ReduceChainKind::SoftmaxWeighted)
        .ok_or("no online plan")?;
    assert_eq!(
        (on.schedule, on.passes_after),
        (ReduceSchedule::OnlineRescale, 1)
    );
    let online = attention_fused(on, &op, &exp);
    for (a, b) in online.iter().zip(&reference) {
        assert!(
            (a - b).abs() <= 1e-12 * b.abs().max(1.0),
            "online rescale outside @approx bound"
        );
    }
    let strict = plan_reduce_fusion(prog.module()?, None, &online_cfg)?;
    assert!(
        strict
            .plans
            .iter()
            .all(|p| p.schedule != ReduceSchedule::OnlineRescale)
    );
    Ok(())
}

#[test]
fn online_reduce_fuse_epilogue_norm_is_bit_identical() -> TestRes {
    let prog = Program::compile("r10_epi.zed", programs::EPI_SRC)?;
    let rep = plan_reduce_fusion(
        prog.module()?,
        Some(&prog.unit.interner),
        &ReduceFuseConfig::default(),
    )?;
    let plan = rep
        .plans
        .iter()
        .find(|p| p.kind == ReduceChainKind::EpilogueNorm)
        .ok_or("epilogue not fused")?;
    assert_eq!(plan.schedule, ReduceSchedule::LeveledBuffered);
    assert!(plan.passes_after < plan.passes_before && !plan.buffer_eliminated);
    let (rows, cols) = (9usize, 5usize);
    let (w, b, x) = (rand_f(21, rows * cols), rand_f(23, rows), rand_f(29, cols));
    let op = EpilogueOperands {
        w: &w,
        b: &b,
        x: &x,
        rows,
        cols,
        eps: 0.00001,
    };
    let act = |z: f64| prog.call_f("act", z).unwrap_or(f64::NAN);
    let reference = epilogue_norm_reference(&op, &act);
    let fused = epilogue_norm_fused(&op, &act);
    let ri = |x: usize| iv(i64::try_from(x).unwrap_or(0));
    let jit = f64s(&prog.call(
        "linear_act_norm",
        &[arr_f(&w), arr_f(&b), arr_f(&x), ri(rows), ri(cols)],
    )?)?;
    assert_eq!(bits(&reference), bits(&fused));
    assert_eq!(bits(&jit), bits(&fused));
    Ok(())
}

#[test]
fn vmap_batch_lift_triggers_and_is_bit_identical() -> TestRes {
    let prog = Program::compile("r10_vmap.zed", programs::VMAP_SRC)?;
    let rep = plan_batch_lifts(prog.module()?, &BatchLiftConfig::default())?;
    let plan = rep
        .plans
        .iter()
        .find(|p| p.decision == LiftDecision::LiftInward)
        .ok_or("vmap not lifted")?;
    assert_eq!(plan.batch_stride, 1);
    assert_ne!(plan.inner_stride, 1);
    let (nb, dw) = (6usize, 11usize);
    let (x, w) = (rand_f(31, nb * dw), rand_f(37, dw));
    let sq = |v: f64| v * v;
    let reference = batched_contract_reference(&x, &w, nb, &sq);
    let lifted = batched_contract_lifted(plan, &x, &w, nb, &sq);
    let jit = f64s(&prog.call("vmap_contract", &[arr_f(&x), arr_f(&w), iv(6)])?)?;
    assert_eq!(bits(&reference), bits(&lifted));
    assert_eq!(bits(&jit), bits(&lifted));
    Ok(())
}

#[test]
fn vmap_scan_checkpoint_plan_from_ad_site() -> TestRes {
    let prog = Program::compile("r10_scan.zed", programs::SCAN_SRC)?;
    let rep = plan_scan_checkpoints(prog.module()?, &BatchLiftConfig::default(), &[])?;
    let plan = rep.plans.first().ok_or("scan vjp not planned")?;
    assert_eq!((plan.steps, plan.slots), (64, 6));
    assert!(plan.forward_steps > 64 && plan.forward_steps < 64 * 6);
    let g = prog.call("ssm_grad", &[fv(0.3)])?;
    assert!(
        matches!(g, zed_kernel::Value::Tuple(ref t) if t.len() == 2),
        "grad returned {g:?}"
    );
    Ok(())
}

#[test]
fn loop_builder_forms_trigger_like_comprehensions() -> TestRes {
    let prog = Program::compile("r10_loop_builders.zed", programs::VMAP_LOOP_SRC)?;
    let lifts = plan_batch_lifts(prog.module()?, &BatchLiftConfig::default())?;
    let plan = lifts.plans.first().ok_or("loop-builder vmap not lifted")?;
    assert_eq!(
        (plan.decision, plan.batch_stride),
        (LiftDecision::LiftInward, 1)
    );
    let (x, w) = (rand_f(43, 4 * 9), rand_f(47, 9));
    let jit = f64s(&prog.call("vmap_loop", &[arr_f(&x), arr_f(&w), iv(4)])?)?;
    let sq = |v: f64| v * v;
    assert_eq!(
        bits(&jit),
        bits(&batched_contract_lifted(plan, &x, &w, 4, &sq))
    );
    let red = plan_reduce_fusion(prog.module()?, None, &ReduceFuseConfig::default())?;
    let norm = red
        .plans
        .iter()
        .find(|p| p.kind == ReduceChainKind::EpilogueNorm)
        .ok_or("loop-builder norm")?;
    assert!(norm.producer.is_some() && norm.levels.iter().copied().max() == Some(2));
    assert_eq!((norm.passes_before, norm.passes_after), (4, 3));
    Ok(())
}

#[test]
fn quant_gemm_fuse_all_formats_shapes_and_bounds() -> TestRes {
    let prog = Program::compile("r10_quant_all.zed", programs::QUANT_FORMATS_SRC)?;
    let cfg = QuantFuseConfig {
        approx_abs_budget: Some(Rat::one()),
        ..QuantFuseConfig::default()
    };
    let rep = plan_quant_kernels(prog.module()?, &cfg)?;
    let mut got: Vec<(String, QuantFormat, KernelShape)> = Vec::new();
    for k in &rep.kernels {
        assert!(k.bound.as_ref().is_some_and(|b| b.within_budget));
        got.push((prog.func_of(k.plan.theta)?, k.plan.format, k.plan.shape));
    }
    for exp in [
        ("i2_dot", QuantFormat::I2, KernelShape::Dot),
        ("q4k_gemv", QuantFormat::Q4K, KernelShape::Gemv),
        ("i8_gemm", QuantFormat::I8, KernelShape::Gemm),
        ("fp8_dot", QuantFormat::Fp8E4M3, KernelShape::Dot),
        ("mxfp4_dot", QuantFormat::MxFp4, KernelShape::Dot),
        ("nvfp4_dot", QuantFormat::NvFp4, KernelShape::Dot),
    ] {
        assert!(
            got.iter()
                .any(|(f, fmt, sh)| f == exp.0 && *fmt == exp.1 && *sh == exp.2),
            "missing {exp:?} in {got:?}"
        );
    }
    assert!(!got.iter().any(|(f, _, _)| f == "bad_quant"));
    Ok(())
}

#[test]
fn online_reduce_fuse_independent_and_helper_producer() -> TestRes {
    let prog = Program::compile("r10_reduce_extra.zed", programs::REDUCE_EXTRA_SRC)?;
    let rep = plan_reduce_fusion(
        prog.module()?,
        Some(&prog.unit.interner),
        &ReduceFuseConfig::default(),
    )?;
    assert!(rep.plans.iter().any(|p| {
        p.kind == ReduceChainKind::Independent
            && p.schedule == ReduceSchedule::LeveledBuffered
            && p.producer.is_none()
    }));
    assert!(
        rep.plans
            .iter()
            .any(|p| p.kind == ReduceChainKind::EpilogueNorm && p.producer.is_some())
    );
    Ok(())
}

#[test]
fn vmap_stride_cases_and_scan_units_coverage() -> TestRes {
    let prog = Program::compile("r10_vmap_extra.zed", programs::VMAP_EXTRA_SRC)?;
    let lifts = plan_batch_lifts(prog.module()?, &BatchLiftConfig::default())?;
    let keeps = lifts
        .plans
        .iter()
        .filter(|p| p.decision == LiftDecision::KeepContiguous)
        .count();
    let inward = lifts
        .plans
        .iter()
        .filter(|p| p.decision == LiftDecision::LiftInward)
        .count();
    assert_eq!(
        (keeps, inward),
        (1, 4),
        "unexpected plans: {:?}",
        lifts.plans
    );

    let scan_prog = Program::compile("r10_scan_extra.zed", programs::SCAN_EXTRA_SRC)?;
    let m = scan_prog.module()?;
    let primal = m
        .ad_sites
        .iter()
        .find(|s| scan_prog.func_name(s.primal_func).ok().as_deref() == Some("static_scan"))
        .ok_or("missing static_scan AD site")?
        .primal_func;
    let good = [ScanUnits {
        func: primal,
        state_in: PhysDim::METER,
        state_out: PhysDim::METER,
        objective: PhysDim::METER,
        param: PhysDim::SECOND,
    }];
    let rep = plan_scan_checkpoints(m, &BatchLiftConfig::default(), &good)?;
    assert_eq!(rep.plans.len(), 1);
    assert_eq!((rep.plans[0].steps, rep.plans[0].slots), (32, 5));
    assert_eq!(rep.plans[0].grad_dim, PhysDim::METER.per(PhysDim::SECOND));
    let bad = [ScanUnits {
        state_out: PhysDim::SECOND,
        ..good[0]
    }];
    assert!(plan_scan_checkpoints(m, &BatchLiftConfig::default(), &bad).is_err());
    Ok(())
}

#[test]
fn invalid_module_and_edge_cases_reject_cleanly() -> TestRes {
    let mut bad = zed_zir::ZirModule::new();
    bad.node_spans.push(zed_span::Span::synthetic());
    assert!(plan_quant_kernels(&bad, &QuantFuseConfig::default()).is_err());
    assert!(plan_reduce_fusion(&bad, None, &ReduceFuseConfig::default()).is_err());
    assert!(plan_batch_lifts(&bad, &BatchLiftConfig::default()).is_err());
    assert!(plan_scan_checkpoints(&bad, &BatchLiftConfig::default(), &[]).is_err());
    let edge_src = r"
/// Plain sum + non-quantized mul + non-unit shift/add strides.
edge_misc(a: [f64], b: [f64], n: int, m: int, sh: int[0..]) -> f64 {
  s1 = loop i {
    initial acc = 0.0;
    while i < n;
    acc' = acc + (a[i] else #outOfBounds -> 0.0);
    acc'
  };
  s2 = loop i {
    initial acc = 0.0;
    while i < n;
    acc' = acc + (a[i] else #outOfBounds -> 0.0) * (b[i] else #outOfBounds -> 0.0);
    acc'
  };
  s3 = for r in 0..<m {
    loop j {
      initial acc = 0.0;
      while j < n;
      idx = shl(r, sh) + j * 2;
      acc' = acc + (a[idx] else #outOfBounds -> 0.0);
      acc'
    }
  };
  s4_rec = loop i {
    initial .acc = 0.0;
    initial .arr = a;
    while i < n;
    acc' = acc + (arr[i] else #outOfBounds -> 0.0);
  };
  s4 = s4_rec.arr;
  r1 = loop i {
    initial acc = 0.0;
    while i < n;
    q = (i / (if i == 0 then 0 else i)) else #divByZero -> 0;
    acc' = acc + (s4[i] else #outOfBounds -> 0.0) + f64(q);
    acc'
  };
  r2 = loop i { initial acc = 0.0; while i < n; acc' = acc + (s4[i] else #outOfBounds -> 0.0) * 2.0; acc' };
  s1 + s2 + (s3[0] else #outOfBounds -> 0.0) + r1 + r2 + s4_rec.acc
}
";
    let prog = Program::compile("r10_ml_edges.zed", edge_src)?;
    assert!(
        plan_quant_kernels(prog.module()?, &QuantFuseConfig::default())?
            .kernels
            .is_empty()
    );
    let _ = plan_reduce_fusion(
        prog.module()?,
        Some(&prog.unit.interner),
        &ReduceFuseConfig::default(),
    )?;
    assert!(
        plan_batch_lifts(prog.module()?, &BatchLiftConfig::default())?
            .plans
            .is_empty()
    );
    Ok(())
}
