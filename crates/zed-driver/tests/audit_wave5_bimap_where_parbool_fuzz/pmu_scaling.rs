//! Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) +
//! fail-closed negative controls (`WorkLimitExceeded` and `UnexpectedAllocation`)
//! for Wave 5 (`BiMap`, `.where`/`.fold`, and `O(1)` early `&&&`/`|||` short-circuit).

use std::cell::RefCell;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{CompileConfig, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use crate::prng::TestRes;

const LINEAR_WORK_CAP: f64 = 9.0;
const O1_WORK_CAP: f64 = 1.5;

const PMU_WAVE5_SRC: &str = r#"
scan_linear(n: int) -> int =
    loop i {
        initial .acc = 0;
        while i < n;
        acc' = if (i mod 3) != 0 { acc + (i * 2 + 1) } else { acc };
    }.acc;

heavy_pred(n: int) -> bool = scan_linear(n) > 0;

o1_par_and_early(n: int) -> int =
    if (false &&& heavy_pred(n)) { 1 } else { 0 };

o1_par_or_early(n: int) -> int =
    if (true ||| heavy_pred(n)) { 1 } else { 0 };

main() -> int = scan_linear(16) + o1_par_and_early(16) + o1_par_or_early(16);
"#;

struct RtFixture {
    n: i64,
    ctx: RefCell<RtContext>,
}

impl RtFixture {
    fn new(n: usize) -> Self {
        Self {
            n: n as i64,
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
        }
    }
}

fn assert_pmu(r: &ScalingReport, bytes: BytesExpectation, cap: f64) -> TestRes {
    eprintln!(
        "[WAVE5-PMU] {} metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(r.metric, WorkMetric::RetiredInstructions);
    }
    assert!(
        r.work_ratio <= cap,
        "{} work_ratio {:.2}x > {:.2}x",
        r.name,
        r.work_ratio,
        cap
    );
    r.assert_bytes(bytes)?;
    Ok(())
}

fn run_positive_scaling() -> TestRes {
    let unit = compile_source_with_mode(
        "wave5_pmu_kernels",
        PMU_WAVE5_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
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
    let lin_sym = unit
        .interner
        .get("scan_linear")
        .ok_or("missing scan_linear")?;
    let and_sym = unit
        .interner
        .get("o1_par_and_early")
        .ok_or("missing o1_par_and_early")?;
    let or_sym = unit
        .interner
        .get("o1_par_or_early")
        .ok_or("missing o1_par_or_early")?;

    let lin_rep = check_scaling(
        "wave5_linear_scan_256_to_2048",
        256,
        5,
        RtFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let arg = OwnedWord::int(fx.n);
            let out = match jit.call_by_name_owned(lin_sym, &mut ctx, &[&arg]) {
                Ok(v) => v,
                Err(e) => {
                    assert_eq!(format!("{e}"), "", "JIT scan_linear failed");
                    return 0;
                }
            };
            let v = out.as_int().unwrap_or(-1);
            assert!(ctx.heap.release(out).is_ok());
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v as u64)
        },
    )?;
    lin_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu(&lin_rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;

    let and_rep = check_scaling(
        "wave5_o1_par_and_short_circuit_256_to_2048",
        256,
        5,
        RtFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let arg = OwnedWord::int(fx.n);
            let out = match jit.call_by_name_owned(and_sym, &mut ctx, &[&arg]) {
                Ok(v) => v,
                Err(e) => {
                    assert_eq!(format!("{e}"), "", "JIT o1_par_and_early failed");
                    return 0;
                }
            };
            let v = out.as_int().unwrap_or(-1);
            assert!(ctx.heap.release(out).is_ok());
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v as u64)
        },
    )?;
    assert_pmu(&and_rep, BytesExpectation::ExpectZero, O1_WORK_CAP)?;

    let or_rep = check_scaling(
        "wave5_o1_par_or_short_circuit_256_to_2048",
        256,
        5,
        RtFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let arg = OwnedWord::int(fx.n);
            let out = match jit.call_by_name_owned(or_sym, &mut ctx, &[&arg]) {
                Ok(v) => v,
                Err(e) => {
                    assert_eq!(format!("{e}"), "", "JIT o1_par_or_early failed");
                    return 0;
                }
            };
            let v = out.as_int().unwrap_or(-1);
            assert!(ctx.heap.release(out).is_ok());
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v as u64)
        },
    )?;
    assert_pmu(&or_rep, BytesExpectation::ExpectZero, O1_WORK_CAP)?;
    Ok(())
}

fn run_negative_controls() -> TestRes {
    let quad_res = check_scaling(
        "wave5_neg_ctrl_quadratic_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    )
    .and_then(|r| {
        r.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
        Ok(r)
    });
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail closed with WorkLimitExceeded, got {quad_res:?}"
    );
    eprintln!("[WAVE5-PMU-NEG] quadratic rejected: {:?}", quad_res);

    let alloc = check_scaling(
        "wave5_neg_ctrl_alloc_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().copied().sum::<u64>())
        },
    )?;
    let alloc_err = alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "alloc negative control must fail closed with UnexpectedAllocation, got {alloc_err:?}"
    );
    eprintln!(
        "[WAVE5-PMU-NEG] allocation rejected: bytes_large={} ({:?})",
        alloc.bytes_large, alloc_err
    );
    Ok(())
}

/// Runs positive Core-0 PMU scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_suite() -> TestRes {
    run_positive_scaling()?;
    run_negative_controls()?;
    Ok(())
}
