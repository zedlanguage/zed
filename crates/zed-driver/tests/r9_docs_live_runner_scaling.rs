//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for the Pure-Zed Reactive
//! Playground Engine (`R9-01c/docs-live-runner`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const SUBLINEAR_CAP: f64 = 2.0;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct CompiledPlaygroundJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledPlaygroundJit {
    fn compile() -> Result<Self, Box<dyn Error>> {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        let strip_main = |s: &str| -> String {
            s.lines()
                .filter(|l| !l.trim_start().starts_with("main()"))
                .collect::<Vec<_>>()
                .join("\n")
        };
        let prof = strip_main(&fs::read_to_string(
            root.join("zed/tooling/reactive_playground/profiles.zed"),
        )?);
        let pg = strip_main(&fs::read_to_string(
            root.join("zed/tooling/reactive_playground.zed"),
        )?);
        let src = format!("{prof}\n\n{pg}\n\nmain() -> int = pg_self_check();\n");
        let unit = compile_source_with_mode(
            "r9_docs_live_runner_scaling.zed",
            &src,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(!unit.has_errors(), "compile errors in reactive_playground");
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let cfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
        Ok(Self { unit, jit })
    }

    fn sym(&self, fn_name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing symbol `{fn_name}`").into())
    }
}

struct ScalarFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl ScalarFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

struct WaveFixture {
    ctx: RefCell<RtContext>,
    state: Option<OwnedWord>,
    new_val: OwnedWord,
    base_live: u64,
}

impl WaveFixture {
    fn build(jit: &JitModule, build_sym: SymId, n: usize, new_val: i64) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let n_arg = OwnedWord::int(n as i64);
        let p_arg = OwnedWord::int(3);
        let state = jit.call_by_name_owned(build_sym, &mut ctx, &[&n_arg, &p_arg]);
        assert!(state.is_ok(), "failed building PgState fixture");
        let st = state.ok();
        let base_live = ctx.heap.live_objects();
        Self {
            ctx: RefCell::new(ctx),
            state: st,
            new_val: OwnedWord::int(new_val),
            base_live,
        }
    }
}

impl Drop for WaveFixture {
    fn drop(&mut self) {
        if let Some(st) = self.state.take() {
            let mut ctx = self.ctx.borrow_mut();
            let rel = ctx.heap.release(st);
            assert!(rel.is_ok(), "failed releasing PgState fixture");
            assert_eq!(ctx.heap.live_objects(), 0, "PgState fixture heap leak");
        }
    }
}

fn call_scalar(jit: &JitModule, sym: SymId, fx: &ScalarFixture) -> u64 {
    let mut ctx = fx.ctx.borrow_mut();
    let res = jit.call_by_name_owned(sym, &mut ctx, &[&fx.arg]);
    assert!(res.is_ok(), "JIT scalar call failed");
    if let Ok(out) = res {
        let tag = out.as_ref(&ctx.heap).map_or(u64::MAX, |w| w.tag());
        let rel = ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        let live = ctx.heap.live_objects();
        assert_eq!(live, 0, "heap leak during scalar PMU scaling");
        black_box(tag ^ live)
    } else {
        u64::MAX
    }
}

fn call_wave(jit: &JitModule, wave_sym: SymId, fx: &WaveFixture) -> u64 {
    let mut ctx = fx.ctx.borrow_mut();
    let Some(st) = fx.state.as_ref() else {
        return u64::MAX;
    };
    let res = jit.call_by_name_owned(wave_sym, &mut ctx, &[st, &fx.new_val]);
    assert!(res.is_ok(), "JIT wave call failed");
    if let Ok(out) = res {
        let val = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|w| w.as_word().as_int())
            .unwrap_or(-1) as u64;
        let rel = ctx.heap.release(out);
        assert!(rel.is_ok(), "wave output release failed");
        assert_eq!(
            ctx.heap.live_objects(),
            fx.base_live,
            "heap leak during incremental wave PMU scaling"
        );
        black_box(val)
    } else {
        u64::MAX
    }
}

fn assert_report(
    report: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_docs_live_runner_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x in `{}`",
        report.work_ratio,
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x in `{}`",
            br,
            report.name
        );
    }
    Ok(())
}

#[test]
fn r9_docs_live_runner_pmu_scaling_and_negative_controls() -> TestRes {
    let compiled = CompiledPlaygroundJit::compile()?;
    let sym_build = compiled.sym("pg_build_scaling_state")?;
    let sym_wave = compiled.sym("pg_bench_wave_step")?;
    let sym_plan = compiled.sym("pg_bench_plan")?;
    let sym_o1 = compiled.sym("prof_o1_lookup")?;

    // 1. Sublinear `<= 2.0x` incremental edit wave on an 8x larger DAG (256 -> 2048 nodes, full 10-node hot-path cone).
    let r_wave_hot = check_scaling(
        "r9_pg_incremental_wave_hot_256_to_2048",
        256,
        3,
        |n| WaveFixture::build(&compiled.jit, sym_build, n, 75),
        |fx| {
            let mut acc = 0u64;
            for _ in 0..16 {
                acc = acc.wrapping_add(call_wave(&compiled.jit, sym_wave, fx));
            }
            black_box(acc)
        },
    )?;
    r_wave_hot.assert_work(WorkExpectation::Sublinear {
        max_ratio: SUBLINEAR_CAP,
    })?;
    assert_report(
        &r_wave_hot,
        BytesExpectation::MustAllocate,
        SUBLINEAR_CAP,
        SUBLINEAR_CAP,
    )?;

    // 2. Sublinear `<= 2.0x` Adapton early-cutoff wave on an 8x larger DAG (256 -> 2048 nodes, same bucket -> 2 evals).
    let r_wave_cut = check_scaling(
        "r9_pg_incremental_wave_cutoff_256_to_2048",
        256,
        3,
        |n| WaveFixture::build(&compiled.jit, sym_build, n, 45),
        |fx| {
            let mut acc = 0u64;
            for _ in 0..32 {
                acc = acc.wrapping_add(call_wave(&compiled.jit, sym_wave, fx));
            }
            black_box(acc)
        },
    )?;
    r_wave_cut.assert_work(WorkExpectation::Sublinear {
        max_ratio: SUBLINEAR_CAP,
    })?;
    assert_report(
        &r_wave_cut,
        BytesExpectation::MustAllocate,
        SUBLINEAR_CAP,
        SUBLINEAR_CAP,
    )?;

    // 3. O(N) initial ChangeStratum partitioning, CSR build, and 5-rule budget planning (`128 -> 1024`).
    let r_plan = check_scaling(
        "r9_pg_initial_stratum_plan_128_to_1024",
        128,
        3,
        ScalarFixture::new,
        |fx| call_scalar(&compiled.jit, sym_plan, fx),
    )?;
    r_plan.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_plan,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 4. O(1) zero-alloc `InitOnce` & `ReactivityProfile` lookup (`1024 -> 8192`, `ExpectZero`, `<= 1.5x`).
    let r_o1 = check_scaling(
        "r9_pg_profile_o1_lookup_1024_to_8192",
        1_024,
        3,
        ScalarFixture::new,
        |fx| {
            let mut acc = 0u64;
            for _ in 0..256 {
                acc = acc.wrapping_add(call_scalar(&compiled.jit, sym_o1, fx));
            }
            black_box(acc)
        },
    )?;
    assert_report(&r_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 5. All three negative controls: Quadratic, ExpectZero, and Sublinear.
    let quad_err = check_scaling(
        "r9_pg_neg_ctrl_quadratic",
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
            assert!(ratio >= HARD_LIMIT_RATIO);
            eprintln!(
                "[r9_docs_live_runner_scaling] negative_control_quadratic rejected: {ratio:.2}x"
            );
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    assert!(
        matches!(
            r_plan.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating planning workload must fail ExpectZero"
    );
    assert!(
        matches!(
            r_plan.assert_work(WorkExpectation::Sublinear {
                max_ratio: SUBLINEAR_CAP,
            }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "linear planning workload must fail Sublinear expectation"
    );
    Ok(())
}
