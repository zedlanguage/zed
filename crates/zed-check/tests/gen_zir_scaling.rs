//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification (`<= 9.0x`)
//! for `zed-check` -> `zed-zir` generation `Theta` elaboration, covering
//! multi-function modules AND single-loop `(G, L, K) = 16 -> 128` dependent
//! `U_1 -> ... -> U_K` checkpoint chains (`R4-01a/gen-zir`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::check_module_source;
use zed_check::elab::{build_theta_plan_from_gen, lower_gen_unit_to_zir};
use zed_intern::Interner;
use zed_span::FileId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

type CheckedModule = (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
);

fn build_checked_gen_module(fn_count: usize) -> CheckedModule {
    let mut src = String::with_capacity(fn_count * 260);
    for i in 0..fn_count {
        let _ = writeln!(
            src,
            "fn_gen_{i}(n: int) = {{\n\
               sim = loop t {{\n\
                 while t < n;\n\
                 initial x = {i};\n\
                 a = t * 2;\n\
                 if a > 100 {{ break; }};\n\
                 b = a + x;\n\
                 x' = x + b;\n\
               }};\n\
               ys = for k in 0..<n {{ while k < 8; k + 1 }};\n\
               (sim.x, ys)\n\
             }};"
        );
    }
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty());
    assert!(!typed.has_errors());
    (parsed, resolved, typed, interner)
}

/// Builds ONE SINGLE generation loop with `G = n` gen-vars, `L = 2n` step-locals,
/// and `K = n` truly dependent `U_1 -> U_2 -> ... -> U_n` break checkpoints
/// (verified via `checkpoints.len() == n`) plus `n` primed updates!
fn build_single_loop_glk_module(n: usize) -> CheckedModule {
    let mut src = String::with_capacity(n * 180 + 256);
    src.push_str("single_glk(n: int) = {\n  sim = loop t {\n    while t < n;\n");
    for i in 0..n {
        let _ = writeln!(src, "    initial g_{i} = {i};");
    }
    for i in 0..n {
        if i == 0 {
            let _ = writeln!(src, "    s_0 = g_0 + t;");
        } else {
            let prev = i - 1;
            let _ = writeln!(
                src,
                "    s_{i} = if b_{prev} {{ 0 }} else {{ g_{i} + s_{prev} }};"
            );
        }
        let _ = writeln!(src, "    b_{i} = s_{i} < 0;");
        let _ = writeln!(src, "    if b_{i} {{ break; }};");
    }
    for i in 0..n {
        let _ = writeln!(src, "    g_{i}' = g_{i} + s_{i};");
    }
    src.push_str("  };\n  sim.g_0\n};\n");
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), &src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(!typed.has_errors(), "type errors: {:?}", typed.diags);
    if let Some(gp) = typed.gen_table().loops.values().next() {
        assert_eq!(
            gp.checkpoints.checkpoints.len(),
            n,
            "expected {n} dependent U_1..U_K checkpoint levels"
        );
    }
    (parsed, resolved, typed, interner)
}

fn assert_report(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    work_exp: WorkExpectation,
) -> TestResult {
    eprintln!(
        "[gen_zir_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

#[test]
fn zed_check_gen_zir_scaling_suite() -> TestResult {
    // 1. Multi-function end-to-end elaboration (`8 -> 64` functions).
    let rep_e2e = check_scaling(
        "gen_zir_e2e_lower_8_to_64",
        8,
        3,
        build_checked_gen_module,
        |(parsed, resolved, typed, interner)| {
            let res =
                lower_gen_unit_to_zir(&parsed.arena, &parsed.top_decls, resolved, typed, interner);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_report(
        &rep_e2e,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 2. SINGLE-LOOP `(G, L, K) = 16 -> 128` plan translation (`build_theta_plan_from_gen`)!
    let rep_glk_plan = check_scaling(
        "gen_zir_single_loop_glk_plan_16_to_128",
        16,
        3,
        build_single_loop_glk_module,
        |(parsed, _resolved, typed, interner)| {
            let mut out = None;
            if let Some(gp) = typed.gen_table().loops.values().next() {
                let tp = build_theta_plan_from_gen(&parsed.arena, typed, gp, interner);
                assert!(tp.is_ok());
                out = tp.ok();
            }
            assert!(out.is_some());
            black_box(out)
        },
    )?;
    assert_report(
        &rep_glk_plan,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 3. SINGLE-LOOP `(G, L, K) = 16 -> 128` FULL end-to-end RVSDG ZIR lowering +
    //    `validate_module` + `plan_module_rc` + `verify_rc_balance` across `K = 16 -> 128`
    //    truly dependent `U_1 -> U_2 -> ... -> U_K` checkpoint barriers!
    let rep_glk_e2e = check_scaling(
        "gen_zir_single_loop_glk_e2e_16_to_128",
        16,
        3,
        build_single_loop_glk_module,
        |(parsed, resolved, typed, interner)| {
            let res =
                lower_gen_unit_to_zir(&parsed.arena, &parsed.top_decls, resolved, typed, interner);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_report(
        &rep_glk_e2e,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 4. Zero-allocation queries on extracted ThetaLoopPlan (`4096 -> 32768`).
    let rep_zero = check_scaling(
        "gen_zir_zero_alloc_queries_4096_to_32768",
        4096,
        3,
        |n| {
            let (parsed, _resolved, typed, interner) = build_checked_gen_module(1);
            let gp = typed.gen_table().loops.values().next().cloned();
            let tp = gp
                .and_then(|g| build_theta_plan_from_gen(&parsed.arena, &typed, &g, &interner).ok());
            (tp, n)
        },
        |(tp, n)| {
            let mut acc = 0u64;
            if let Some(plan) = tp {
                for _ in 0..*n {
                    acc = acc.wrapping_add(u64::from(plan.max_checkpoint_level()));
                    acc = acc.wrapping_add(u64::from(plan.has_while_guards()));
                    acc = acc.wrapping_add(u64::from(plan.may_run_zero_steps()));
                }
            }
            black_box(acc)
        },
    )?;
    assert_report(
        &rep_zero,
        BytesExpectation::ExpectZero,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 5. Quadratic negative control proving harness rejects super-linear work!
    let neg = check_scaling(
        "gen_zir_quadratic_negative_control",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i.wrapping_mul(3) ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    match neg {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("gen_zir_quadratic_negative_control: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}
