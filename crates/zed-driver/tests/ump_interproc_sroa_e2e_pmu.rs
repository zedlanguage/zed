//! Core-0 hardware-PMU `1x -> 8x` scaling and fail-closed negative controls for
//! `UMP-3A` certified inter-procedural SROA wired into `MiddleEndLevel::Release`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{CompileConfig, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const UMP3A_PMU_SOURCE: &str = r#"
local make_pair_rec(a: int, b: int) -> { x: int, y: int, z: int } {
  p0 = a * 3 + b;
  p1 = b * 5 + a;
  p2 = if p0 > p1 { p0 - p1 + 7 } else { p1 - p0 + 11 };
  p3 = p2 * 2 + (a + b);
  p4 = if p3 > 50 { p3 - 13 } else { p3 + 17 };
  p5 = p4 + p0 + p1;
  p6 = if p5 > 90 { p5 - 29 } else { p5 + 31 };
  p7 = p6 * 3 + p4 - p2;
  p8 = if p7 > 140 { p7 - 37 } else { p7 + 41 };
  p9 = p8 + p6 + p3;
  p10 = if p9 > 200 { p9 - 43 } else { p9 + 47 };
  p11 = p10 + p7 + p5;
  { .x = p11; .y = p10; .z = p8; }
}

local consume_rec(r: { x: int, y: int, z: int }, k: int) -> int {
  a0 = r.x + k;
  a1 = r.y * 2 + r.z;
  a2 = if a0 > a1 { a0 - a1 + 3 } else { a1 - a0 + 5 };
  a3 = a2 + r.x + r.y;
  a4 = if a3 > 100 { a3 - 19 } else { a3 + 23 };
  a5 = a4 * 2 + r.z + k;
  a6 = if a5 > 180 { a5 - 29 } else { a5 + 31 };
  a7 = a6 + a3 + r.x;
  a8 = if a7 > 260 { a7 - 37 } else { a7 + 41 };
  a9 = a8 + a5 + r.y * 2;
  a10 = if a9 > 340 { a9 - 43 } else { a9 + 47 };
  a10 + r.z * 3 + k
}

local consume_tuple(t: (int, int, int), k: int) -> int {
  (t0, t1, t2) = t;
  u0 = t0 + t1 + k;
  u1 = t1 * 3 + t2;
  u2 = if u0 > u1 { u0 - u1 + 4 } else { u1 - u0 + 6 };
  u3 = u2 + t0 * 2 + t2;
  u4 = if u3 > 80 { u3 - 9 } else { u3 + 13 };
  u5 = u4 * 2 + t1 + k;
  u6 = if u5 > 150 { u5 - 17 } else { u5 + 19 };
  u7 = u6 + u3 + t0;
  u8 = if u7 > 220 { u7 - 23 } else { u7 + 29 };
  u9 = u8 + u5 + t2 * 2;
  u10 = if u9 > 300 { u9 - 31 } else { u9 + 37 };
  u10 + u1
}

hot_sroa_loop(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  rec = make_pair_rec(i + 1, i + 2);
  c1 = consume_rec(rec, i);
  t = (i + 2, i + 5, i + 7);
  c2 = consume_tuple(t, i);
  acc' = acc + c1 + c2;
}.acc;

main() -> int {
  hot_sroa_loop(8)
}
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

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[ump3a_e2e_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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
        r.work_ratio <= work_cap,
        "{} work_ratio {:.2}x > {:.2}x",
        r.name,
        r.work_ratio,
        work_cap
    );
    r.assert_bytes(bytes)?;
    Ok(())
}

#[test]
fn pmu_e2e_sroa_hot_loop_linear_work_and_zero_heap_alloc() -> TestRes {
    let unit = compile_source_with_mode(
        "ump3a_pmu_e2e",
        UMP3A_PMU_SOURCE,
        CompileConfig::default(),
        DotAssign,
    )?;
    let me = unit
        .middle_end
        .as_ref()
        .ok_or("missing middle_end report")?;
    assert!(
        me.ump_sroa_aggregates_eliminated >= 1,
        "expected UMP-3A to eliminate >= 1 aggregate before PMU run, got {me:?}"
    );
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
    let sym = unit
        .interner
        .get("hot_sroa_loop")
        .ok_or("missing hot_sroa_loop symbol")?;

    let report = check_scaling(
        "e2e_ump3a_hot_loop_0B_64_to_512",
        64,
        5,
        RtFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let arg = OwnedWord::int(fx.n);
            let out = match jit.call_by_name_owned(sym, &mut ctx, &[&arg]) {
                Ok(v) => v,
                Err(e) => {
                    assert_eq!(format!("{e}"), "", "JIT call failed");
                    return 0;
                }
            };
            let val = out
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-1);
            assert!(ctx.heap.release(out).is_ok());
            assert_eq!(ctx.heap.live_objects(), 0, "heap leak during PMU scaling");
            assert!(val > 0, "unexpected non-positive sum {val}");
            black_box(val as u64)
        },
    )?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu_report(&report, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;
    Ok(())
}

#[test]
fn pmu_e2e_fail_closed_quadratic_and_unexpected_alloc_controls() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            acc
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[ump3a_e2e_pmu] neg_ctrl_quadratic: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {
            eprintln!("[ump3a_e2e_pmu] neg_ctrl_unexpected_alloc: rejected UnexpectedAllocation");
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    Ok(())
}
