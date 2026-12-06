//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R6-01b/inexact-lat` (`zed-check::inexact`) and `R6-01b/fixed-quant`
//! (`zed-check::quant`):
//! 1. `O(|AST| + V + E)` precision-contamination flow analysis with diamond
//!    origin joins, dead branches, and SCC propagation (`<= 9.0x`, `MustAllocate`).
//! 2. `O(|AST| + V + E)` `check_unit_fixed_quant` over `Fixed`/`Quant` aliases
//!    and guards (`<= 9.0x`, `MustAllocate`).
//! 3. `O(V + E)` `check_fixed_overflow` over `n -> 8n` fixed-point DAGs
//!    (`<= 9.0x`, `MustAllocate`).
//! 4. `O(1)` steady-state `PrecisionTable` and `QuantCheckReport` lookups
//!    (`<= 1.5x`, `ExpectZero` `0 -> 0 B`).
//! 5. Quadratic work negative control AND `ExpectZero` allocation negative control.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::inexact::analyze_unit_precision;
use zed_check::quant::{FixedExpr, check_fixed_overflow, check_unit_fixed_quant};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_num::{Int, Rat};
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_syntax::ast::ExprId;
use zed_types::quant::FixedSpec;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

fn gen_precision_flow_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(180).saturating_add(256));
    src.push_str("need_ieee(x: f64 with precision(#ieee)) -> f64 = x;\n");
    src.push_str("@approx(relErr: 1e-3)\napprox_step(x: f64) -> f64 = x + 0.5;\n");
    src.push_str("f_0(x: f64) -> f64 = if false { approx_step(x) } else { x + 0.1 };\n");
    for i in 1..n {
        let prev = i - 1;
        let _ = writeln!(
            src,
            "f_{i}(x: f64) -> f64 = if false {{ approx_step(x) }} else {{ need_ieee(f_{prev}(x) + 0.5) }};"
        );
    }
    src
}

fn gen_fixed_quant_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(190).saturating_add(384));
    src.push_str("type Audio16 = Fixed(intBits: 1, fracBits: 15);\n");
    src.push_str("type Accum32 = Fixed(intBits: 9, fracBits: 23);\n");
    src.push_str("type MxFp4 = Quant(elem: #fp4_e2m1, scale: #mx(block: 32, dtype: #e8m0));\n");
    src.push_str("type Fp8Std = Quant(elem: #fp8_e4m3);\n");
    for i in 0..n {
        match i % 3 {
            0 => {
                let _ = writeln!(src, "q_{i}(a: Audio16, b: Audio16) -> Accum32 = a * b;");
            }
            1 => {
                let _ = writeln!(
                    src,
                    "q_{i}(a: MxFp4, b: MxFp4) -> f32 = if false {{ a + b }} else {{ f32(a) + f32(b) }};"
                );
            }
            _ => {
                let _ = writeln!(src, "q_{i}(a: Fp8Std, b: Fp8Std) -> Fp8Std = a + b;");
            }
        }
    }
    src
}

#[test]
fn r6_inexact_quant_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. O(|AST| + V + E) precision-contamination flow analysis (32 -> 256).
    let prec_rep = check_scaling(
        "r6_inexact_precision_flow_32_to_256",
        32,
        3,
        |n| {
            let src = gen_precision_flow_source(n);
            let mut interner = zed_intern::Interner::new();
            let (parsed, resolved, typed) = check_module_source_with_config(
                FileId(0),
                &src,
                &mut interner,
                CheckConfig::UNIFORM_BLOCKS,
            );
            (parsed, resolved, typed, interner)
        },
        |(parsed, resolved, typed, interner)| {
            let tab =
                analyze_unit_precision(&parsed.arena, &parsed.top_decls, resolved, typed, interner);
            black_box(tab)
        },
    )?;
    assert_linear(&prec_rep, BytesExpectation::MustAllocate)?;

    // 2. O(|AST| + V + E) Fixed + Quant unit checker (32 -> 256).
    let fq_rep = check_scaling(
        "r6_fixed_quant_unit_check_32_to_256",
        32,
        3,
        |n| {
            let src = gen_fixed_quant_source(n);
            let mut interner = zed_intern::Interner::new();
            let (parsed, resolved, typed) = check_module_source_with_config(
                FileId(0),
                &src,
                &mut interner,
                CheckConfig::UNIFORM_BLOCKS,
            );
            (parsed, resolved, typed, interner)
        },
        |(parsed, resolved, typed, interner)| {
            let rep =
                check_unit_fixed_quant(&parsed.arena, &parsed.top_decls, resolved, typed, interner);
            black_box(rep)
        },
    )?;
    assert_linear(&fq_rep, BytesExpectation::MustAllocate)?;

    // 3. O(V + E) Fixed(m, n) DAG static overflow verification (128 -> 1024).
    let target = FixedSpec::signed(16, 16)?;
    let small_lo = Rat::new(Int::from(-1), Int::from(1024))?;
    let small_hi = Rat::new(Int::from(1), Int::from(1024))?;
    let dag_rep = check_scaling(
        "r6_fixed_overflow_dag_128_to_1024",
        128,
        3,
        |n| {
            let mut nodes = Vec::with_capacity(n + 1);
            nodes.push(FixedExpr::Input {
                name: "x".to_owned(),
                lo: small_lo.clone(),
                hi: small_hi.clone(),
                spec: Some(target),
            });
            for i in 1..=n {
                nodes.push(FixedExpr::Add((i - 1) as u32, 0));
            }
            nodes
        },
        |nodes| {
            let res = check_fixed_overflow(nodes, target, Span::synthetic());
            black_box(res)
        },
    )?;
    assert_linear(&dag_rep, BytesExpectation::MustAllocate)?;

    // 4. O(1) steady-state queries (`ExpectZero` 0 -> 0 B, <= 1.5x work).
    let o1_rep = check_scaling(
        "r6_inexact_quant_o1_queries_32_to_256",
        32,
        5,
        |n| {
            let src = gen_fixed_quant_source(n);
            let mut interner = zed_intern::Interner::new();
            let (parsed, resolved, typed) = check_module_source_with_config(
                FileId(0),
                &src,
                &mut interner,
                CheckConfig::UNIFORM_BLOCKS,
            );
            let ptab = analyze_unit_precision(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            );
            let qrep = check_unit_fixed_quant(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            );
            let audio_sym = interner.intern("Audio16");
            let mxfp4_sym = interner.intern("MxFp4");
            let max_expr = u32::try_from(parsed.arena.expr_count().max(1)).unwrap_or(1);
            (ptab, qrep, audio_sym, mxfp4_sym, max_expr)
        },
        |(ptab, qrep, audio_sym, mxfp4_sym, max_expr)| {
            let mut acc = 0u64;
            for i in 0..256u32 {
                let eid = ExprId(i % *max_expr);
                acc += u64::from(ptab.expr_level(eid).tier_rank());
                acc += u64::from(ptab.def_level(DefId(i % 8)).tier_rank());
                if ptab.def_summary(DefId(i % 8)).is_some() {
                    acc += 1;
                }
                if qrep.fixed_alias(*audio_sym).is_some() {
                    acc += 1;
                }
                if qrep.quant_alias(*mxfp4_sym).is_some() {
                    acc += 1;
                }
            }
            black_box(acc)
        },
    )?;
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // 5. Negative controls: prove quadratic work and unexpected allocation fail loudly.
    let quad = check_scaling(
        "r6_inexact_quant_neg_quadratic",
        64,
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
    match quad {
        Err(BenchError::WorkLimitExceeded { .. }) => {}
        other => {
            return Err(format!("expected WorkLimitExceeded, got {other:?}").into());
        }
    }

    let alloc_rep = check_scaling(
        "r6_inexact_quant_neg_unexpected_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {}
        other => {
            return Err(format!("expected UnexpectedAllocation, got {other:?}").into());
        }
    }
    Ok(())
}
