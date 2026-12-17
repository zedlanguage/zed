//! Core-0 hardware-PMU `1x -> 8x` scaling and fail-closed negative controls for `UMP-1B`
//! Static Perceus Partial-Evaluation Lowering across all three Pure-Zed backends (`x64_full`,
//! `arm64_full`, `wasm_full`).

#![forbid(unsafe_code)]

mod ump_pure_zed_backends_support;

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use ump_pure_zed_backends_support::{link_and_compile_dot, stage_backend_driver};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::CompiledUnit;
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct JitBench {
    unit: CompiledUnit,
    jit: JitModule,
}

impl JitBench {
    fn build(backend_subpath: &str, tag: &str, driver_src: &str) -> Result<Self, Box<dyn Error>> {
        let (_tmp, entry) = stage_backend_driver(backend_subpath, tag, driver_src)?;
        let (_linked, unit) = link_and_compile_dot(tag, &entry)?;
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
        Ok(Self { unit, jit })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`").into())
    }
}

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

fn call_jit_i64(jit: &JitModule, sym: SymId, fx: &RtFixture, arg: i64) -> u64 {
    let mut ctx = fx.ctx.borrow_mut();
    let w = OwnedWord::int(arg);
    let out = match jit.call_by_name_owned(sym, &mut ctx, &[&w]) {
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
    assert!(val >= 0, "unexpected negative result {val}");
    val as u64
}

fn assert_pmu_report(
    r: &ScalingReport,
    bytes: BytesExpectation,
    work_cap: f64,
    bytes_cap: f64,
) -> TestRes {
    eprintln!(
        "[ump_pure_zed_backends_parity] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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
        "[{}] work ratio {:.2}x > {:.2}x",
        r.name,
        r.work_ratio,
        work_cap
    );
    r.assert_bytes(bytes)?;
    if let Some(br) = r.bytes_ratio {
        assert!(
            br <= bytes_cap,
            "[{}] bytes ratio {:.2}x > {:.2}x",
            r.name,
            br,
            bytes_cap
        );
    }
    Ok(())
}

#[test]
fn ump_pure_zed_backends_pmu_scaling_and_negative_controls() -> TestRes {
    let x64_be = JitBench::build(
        "zed/backend/x64_full",
        "ump_x64_scale",
        r#"
import inst.{REG_RBX, REG_RDI};
import ump_elide.{
  RELOC_SYM_DROP_UNIQUE, UMP_DROP_SHARED, UMP_DROP_UNIQUE,
  emit_x64_drop, ump_emit_empty, ump_reloc_sym_name,
};
run_x64_batch(n: int) -> int = loop i {
  initial .o = ump_emit_empty();
  while i < n;
  kind = if (i mod 2) == 0 then UMP_DROP_UNIQUE else UMP_DROP_SHARED;
  reg = if (i mod 2) == 0 then REG_RBX else REG_RDI;
  o' = emit_x64_drop(o, reg, kind, false, false);
}.o.buf.len;
run_x64_o1(k: int) -> int = if ump_reloc_sym_name(RELOC_SYM_DROP_UNIQUE) == "zed_rt_drop_unique" {
  k + 1
} else { 0 };
main() -> int = run_x64_batch(4);
"#,
    )?;
    let arm_be = JitBench::build(
        "zed/backend/arm64_full",
        "ump_arm64_scale",
        r#"
import consts.{A64_REG_X0, A64_REG_X1};
import ump_elide.{UMP_DROP_SHARED, UMP_DROP_UNIQUE, emit_arm64_drop, ump_arm64_empty};
run_arm64_batch(n: int) -> int = loop i {
  initial .o = ump_arm64_empty();
  while i < n;
  kind = if (i mod 2) == 0 then UMP_DROP_UNIQUE else UMP_DROP_SHARED;
  reg = if (i mod 2) == 0 then A64_REG_X0 else A64_REG_X1;
  o' = emit_arm64_drop(o, reg, kind, false, false);
}.o.words.len;
main() -> int = run_arm64_batch(4);
"#,
    )?;
    let wasm_be = JitBench::build(
        "zed/backend/wasm_full",
        "ump_wasm_scale",
        r#"
import ump_elide.{UMP_DROP_SHARED, UMP_DROP_UNIQUE, emit_wasm_drop, ump_wasm_empty};
run_wasm_batch(n: int) -> int = loop i {
  initial .o = ump_wasm_empty();
  while i < n;
  kind = if (i mod 2) == 0 then UMP_DROP_UNIQUE else UMP_DROP_SHARED;
  o' = emit_wasm_drop(o, 0, 3, kind, false, false);
}.o.buf.len;
main() -> int = run_wasm_batch(4);
"#,
    )?;

    let sym_x64 = x64_be.sym("run_x64_batch")?;
    let sym_x64_o1 = x64_be.sym("run_x64_o1")?;
    let sym_arm = arm_be.sym("run_arm64_batch")?;
    let sym_wasm = wasm_be.sym("run_wasm_batch")?;

    let r_x64 = check_scaling("ump_x64_batch_64_to_512", 64, 3, RtFixture::new, |fx| {
        black_box(call_jit_i64(&x64_be.jit, sym_x64, fx, fx.n))
    })?;
    r_x64.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu_report(
        &r_x64,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        HARD_LIMIT_RATIO,
    )?;

    let r_arm = check_scaling("ump_arm64_batch_64_to_512", 64, 3, RtFixture::new, |fx| {
        black_box(call_jit_i64(&arm_be.jit, sym_arm, fx, fx.n))
    })?;
    r_arm.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu_report(
        &r_arm,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        HARD_LIMIT_RATIO,
    )?;

    let r_wasm = check_scaling("ump_wasm_batch_64_to_512", 64, 3, RtFixture::new, |fx| {
        black_box(call_jit_i64(&wasm_be.jit, sym_wasm, fx, fx.n))
    })?;
    r_wasm.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu_report(
        &r_wasm,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        HARD_LIMIT_RATIO,
    )?;

    let r_o1 = check_scaling(
        "ump_x64_o1_sym_lookup_1050_to_8400",
        1_050,
        3,
        RtFixture::new,
        |fx| {
            let mut acc = 0u64;
            for _ in 0..128 {
                acc = acc.wrapping_add(call_jit_i64(&x64_be.jit, sym_x64_o1, fx, 7));
            }
            black_box(acc)
        },
    )?;
    assert_pmu_report(&r_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // Fail-closed negative controls: quadratic work and unexpected allocation must be rejected.
    let quad_err = check_scaling(
        "ump_neg_ctrl_quadratic",
        96,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(black_box(a).wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad_err {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(ratio > HARD_LIMIT_RATIO, "expected > hard cap, got {ratio}");
            eprintln!(
                "[ump_pure_zed_backends_parity] negative_control_quadratic rejected: {ratio:.2}x"
            );
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let r_alloc = check_scaling(
        "ump_neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(
        r_alloc.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "expected ExpectZero negative control to fail on allocating closure"
    );
    Ok(())
}
