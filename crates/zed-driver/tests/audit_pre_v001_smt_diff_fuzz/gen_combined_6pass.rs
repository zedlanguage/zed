//! Family F (12 mega-interaction programs combining ALL 6 optimization waves simultaneously)
//! and Core-0 Hardware-PMU `1x -> 8x` scaling (`O(n)` linear + `O(1)` `ExpectZero`) with
//! fail-closed negative controls (`WorkLimitExceeded` and `UnexpectedAllocation`).

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{CompileConfig, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

use super::prng::{FamilySummary, TestRes, assert_4way_program, assert_elf_and_zero_leaks};

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const IEEE_SEEDS: [&str; 6] = ["0.0", "-0.0", "1.0", "-1.0", "(0.0 / 0.0)", "(1.0 / 0.0)"];

fn generate_combined_6pass_case(idx: usize) -> String {
    let div = [3, 7, 10, 127, 255, 65537][idx % 6];
    let ieee = IEEE_SEEDS[idx % IEEE_SEEDS.len()];
    let pay = if idx.is_multiple_of(2) {
        "0123456789abcd" // len == 14 (SmallBytes)
    } else {
        "0123456789abcde" // len == 15 (heap BytesBuf)
    };
    format!(
        r#"
struct Pkt grammar {{
  bytes(0x5A, 0x36)
  id: u16 with endian(#big)
  val: i32 with endian(#little)
}}

type OptBox = #ok((int, [int], Utf8String)) | #empty;

local ad_poly(x: f64) -> f64 {{
  loop i {{
    initial .a = x;
    initial .b = 1.0;
    while i < 4;
    a' = a * x + b * 0.5;
    b' = b + a * 0.25;
  }}.a
}}

@cryptosafe
ct_tag(v: int) -> int {{
  bitXor(v, bitAnd(v, -v))
}}

local mega_step(x: int) -> (int, int, int, int) {{
  if (x mod {div}) > 1 {{
    if (x mod 3) == 0 {{ (x + 1, x mod {div}, bitAnd(shr(x, 1), 255), x * 2) }}
    else {{ (x + 2, x mod 7, bitAnd(shl(x, 1), 255), x * 3) }}
  }} else {{
    (x + 3, x mod 10, bitAnd(x, 255), x + 5)
  }}
}}

main() -> (int, f64) {{
  (g0, g1, g2, g3) = mega_step({x_in});
  buf0 = [1, 2, 3, 4];
  buf1 = buf0.set(0, bitAnd(g0, 255)) else #outOfBounds -> buf0;
  buf2 = buf1.set(1, bitAnd(shr(g1, 1), 255)) else #outOfBounds -> buf1;
  cow_orig = buf0[0] else #outOfBounds -> 0;
  cow_new = buf2[0] else #outOfBounds -> 0;

  raw = Pkt(id: {pkt_id}, val: g2 + g3).serializeBytes;
  p = Pkt.parseBytes(raw) else #syntaxError(_) -> Pkt(id: 0, val: 0);
  bs = "{pay}".bytes();
  b0 = bs[0] else #outOfBounds -> 0;
  b_oob = bs[99] else #outOfBounds -> 5;

  u: OptBox = if (g0 mod 2) == 0 {{ #ok((p.id, [g0, g1], "heap_drop_residual_payload")) }} else {{ #empty }};
  u_v = match u {{ #ok((tid, _a, _s)) -> tid, #empty -> 11 }};
  df = grad(ad_poly, {ieee});
  ct = bitAnd(ct_tag(g0 + 16), 255);
  (g0 + g1 + cow_orig + cow_new + p.val + bs.len + b0 + b_oob + u_v + ct, df)
}}
"#,
        x_in = 17 + (idx as i64) * 29,
        pkt_id = 100 + idx
    )
}

pub fn run_family_f() -> Result<FamilySummary, Box<dyn Error>> {
    let mut summary = FamilySummary::default();
    for i in 0..12 {
        let tag = format!("fam_f_combined_6pass_{i:02}");
        let src = generate_combined_6pass_case(i);
        let rep = assert_4way_program(&tag, &src)?;
        if i == 0 || i == 11 {
            let bytes = assert_elf_and_zero_leaks(&tag, &src)?;
            summary.record(bytes);
        } else {
            summary.record(rep.aot_size_bytes);
        }
    }
    Ok(summary)
}

const PMU_6PASS_SRC: &str = r#"
local step_gamma_fastmod(x: int) -> (int, int, int, int) {
  if (x mod 7) > 2 {
    if (x mod 3) == 0 { (x + 1, x mod 127, bitAnd(shr(x, 2), 255), x mod 10) }
    else { (x + 2, x mod 255, bitAnd(shl(x, 1), 255), x mod 7) }
  } else {
    (x + 3, x mod 65537, bitXor(x, bitAnd(x, -x)), x mod 3)
  }
}

linear_6pass_kernel(n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    (a, b, c, d) = step_gamma_fastmod(i + 1);
    acc' = acc + a + b + bitAnd(c, 255) + d;
  }.acc
}

o1_6pass_guard(n: int) -> int {
  (a, b, c, d) = step_gamma_fastmod(n);
  a + b + bitAnd(c, 255) + d
}

main() -> int = linear_6pass_kernel(16) + o1_6pass_guard(42);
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
        "[pre_v001_6pass_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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

fn run_pmu_positive_scaling() -> TestRes {
    let unit = compile_source_with_mode(
        "pre_v001_6pass_pmu",
        PMU_6PASS_SRC,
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
        .get("linear_6pass_kernel")
        .ok_or("missing linear sym")?;
    let o1_sym = unit
        .interner
        .get("o1_6pass_guard")
        .ok_or("missing o1 sym")?;

    let lin_rep = check_scaling(
        "linear_6pass_0B_256_to_2048",
        256,
        5,
        RtFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let arg = OwnedWord::int(fx.n);
            let out = match jit.call_by_name_owned(lin_sym, &mut ctx, &[&arg]) {
                Ok(v) => v,
                Err(e) => {
                    assert_eq!(format!("{e}"), "", "JIT linear_6pass_kernel failed");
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

    let o1_rep = check_scaling(
        "o1_6pass_guard_0B_256_to_2048",
        256,
        5,
        RtFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let arg = OwnedWord::int(fx.n);
            let out = match jit.call_by_name_owned(o1_sym, &mut ctx, &[&arg]) {
                Ok(v) => v,
                Err(e) => {
                    assert_eq!(format!("{e}"), "", "JIT o1_6pass_guard failed");
                    return 0;
                }
            };
            let v = out.as_int().unwrap_or(-1);
            assert!(ctx.heap.release(out).is_ok());
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v as u64)
        },
    )?;
    assert_pmu(&o1_rep, BytesExpectation::ExpectZero, 1.5)?;
    Ok(())
}

fn run_pmu_negative_controls() -> TestRes {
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
            eprintln!("[pre_v001_6pass_pmu] neg_ctrl_quadratic: rejected at {ratio:.2}x");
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
            eprintln!(
                "[pre_v001_6pass_pmu] neg_ctrl_unexpected_alloc: rejected UnexpectedAllocation"
            );
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    Ok(())
}

pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    run_pmu_positive_scaling()?;
    run_pmu_negative_controls()
}
