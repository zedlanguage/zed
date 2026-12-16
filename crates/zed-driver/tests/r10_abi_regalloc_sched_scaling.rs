//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions` and
//! `CountingAllocator`) and negative controls for `zed/backend/abi/` (Wimmer-Franz `O(N log N)`
//! SSA Register Allocator, `ArchSchedModel` `O(N log N)` List Instruction Scheduler, and `O(1)`
//! zero-allocation `AbiSpec` profile probe).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_abi_scale_{tag}_{}_{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct AbiBenchJit {
    unit: CompiledUnit,
    jit: JitModule,
}

const BENCH_DRIVER_SRC: &str = r#"
import bench.{
  bench_build_ra_workload, bench_build_sched_workload, bench_run_ra_workload,
  bench_run_sched_workload,
};
import reg_model.{arch_reg_model_from_abi};
import regalloc.{RaProgram};
import regalloc_coalesce.{ra_move_hints_empty};
import regalloc_opt.{verify_ra_opt_result, wimmer_franz_alloc_opt};
import regalloc_split.{RaSpillPolicy};
import sched_model.{SchedBlock};
import spec.{abi_o1_profile_probe, abi_spec_for_target};

make_ra(n: int) -> RaProgram = bench_build_ra_workload(n);
run_ra(prog: RaProgram, tid: int) -> int = bench_run_ra_workload(prog, tid);
run_ra_opt(prog: RaProgram, tid: int) -> int = match abi_spec_for_target(tid) {
  #invalidTarget -> -1,
  sp -> {
    m = arch_reg_model_from_abi(sp);
    n = prog.num_vregs;
    depths = loop i { initial .o: [int] = []; while i < n; o' = o.push(bitAnd(i, 3)); }.o;
    remats = loop i { initial .o: [int] = []; while i < n; o' = o.push(if bitAnd(i, 7) == 0 then 1 else 0); }.o;
    pol = RaSpillPolicy(loop_depth: depths, is_remat: remats, enable_call_split: true);
    match wimmer_franz_alloc_opt(m, prog, ra_move_hints_empty(n), pol) {
      #reservedRegViolation -> -2,
      opt -> if verify_ra_opt_result(m, pol, opt) then opt.effective_prog.num_vregs else -3,
    }
  },
};
make_sched(n: int, cs: int) -> SchedBlock = bench_build_sched_workload(n, cs != 0);
run_sched(blk: SchedBlock, tid: int) -> int = bench_run_sched_workload(blk, tid);
run_o1_abi(n: int) -> int = abi_o1_profile_probe(n, bitAnd(n, 1) == 1);
main() -> int = run_ra(make_ra(16), 2) + run_ra_opt(make_ra(16), 2) + run_sched(make_sched(16, 0), 4) + run_o1_abi(4);
"#;

impl AbiBenchJit {
    fn compile() -> Result<Self, Box<dyn Error>> {
        let src_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/backend/abi");
        let tmp = TempDirGuard::new("driver")?;
        fs::copy(
            src_dir.join("zed.manifest"),
            tmp.path().join("zed.manifest"),
        )?;
        let mut files = Vec::new();
        for entry in fs::read_dir(&src_dir)? {
            let p = entry?.path();
            if p.extension().is_some_and(|e| e == "zed") {
                files.push(p);
            }
        }
        files.sort();
        for p in files {
            let name = p.file_name().ok_or("missing file name")?;
            fs::copy(&p, tmp.path().join(name))?;
        }
        let entry = tmp.path().join("_bench_entry.zed");
        fs::write(&entry, BENCH_DRIVER_SRC)?;
        let ws = load_workspace_from_file(
            &entry,
            &PackageConfig {
                syntax_mode: DotAssign,
                ..PackageConfig::default()
            },
        )?;
        assert!(
            !ws.has_errors(),
            "workspace errors:\n{}",
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
        );
        let linked = link_workspace_to_source(&ws);
        let unit = compile_source_with_mode(
            "r10_abi_scaling.zed",
            &linked,
            CompileConfig::default(),
            DotAssign,
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.warning_count() == 0,
            "compile diagnostics:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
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
        Ok(Self { unit, jit })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`").into())
    }
}

struct PrebuiltFixture {
    ctx: RefCell<RtContext>,
    val: Option<OwnedWord>,
    arg_tid: OwnedWord,
    base_live: u64,
}

impl PrebuiltFixture {
    fn build(jit: &JitModule, build_sym: SymId, build_args: &[OwnedWord], tid: i64) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let refs: Vec<&OwnedWord> = build_args.iter().collect();
        let res = jit.call_by_name_owned(build_sym, &mut ctx, &refs);
        assert!(res.is_ok(), "JIT fixture builder failed");
        let val = res.ok();
        let base_live = ctx.heap.live_objects();
        Self {
            ctx: RefCell::new(ctx),
            val,
            arg_tid: OwnedWord::int(tid),
            base_live,
        }
    }
}

impl Drop for PrebuiltFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        if let Some(v) = self.val.take() {
            let _ = ctx.heap.release(v);
        }
        assert_eq!(ctx.heap.live_objects(), 0, "PrebuiltFixture heap leak");
    }
}

struct IntFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl IntFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

impl Drop for IntFixture {
    fn drop(&mut self) {
        assert_eq!(self.ctx.get_mut().heap.live_objects(), 0, "IntFixture leak");
    }
}

fn invoke_prebuilt(jit: &JitModule, sym: SymId, fx: &PrebuiltFixture, min_val: i64) -> u64 {
    let mut ctx = fx.ctx.borrow_mut();
    let Some(ref prebuilt) = fx.val else {
        return u64::MAX;
    };
    let refs = [prebuilt, &fx.arg_tid];
    let res = jit.call_by_name_owned(sym, &mut ctx, &refs);
    assert!(res.is_ok(), "JIT benchmark invocation failed");
    if let Ok(out) = res {
        let val = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|w| w.as_word().as_int())
            .unwrap_or(i64::MIN);
        assert!(val >= min_val, "unexpected bench return {val} < {min_val}");
        let rel = ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        let live = ctx.heap.live_objects();
        assert_eq!(live, fx.base_live, "heap leak inside measured closure");
        black_box(val as u64 ^ live)
    } else {
        u64::MAX
    }
}

fn assert_scaling_report(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r10_abi_regalloc_sched_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)?;
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x in `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x in `{}`",
            br,
            rep.name
        );
    }
    Ok(())
}

#[test]
fn wimmer_franz_regalloc_win64_and_apple_arm64_pmu_scaling() -> BenchRes {
    let b = AbiBenchJit::compile()?;
    let make_ra = b.sym("make_ra")?;
    let run_ra = b.sym("run_ra")?;

    // Win64 x64 (2-addr, 32 B shadow, xmm6..15 callee-saved): `128 -> 1024` intervals.
    let rep_w64 = check_scaling(
        "abi_regalloc_win64_x64_128_to_1024",
        128,
        5,
        |n| PrebuiltFixture::build(&b.jit, make_ra, &[OwnedWord::int(n as i64)], 2),
        |fx| invoke_prebuilt(&b.jit, run_ra, fx, 128),
    )?;
    rep_w64.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_scaling_report(
        &rep_w64,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // Apple ARM64 (3-addr, x18 reserved, d8..15 callee-saved): `128 -> 1024` intervals.
    let rep_a64 = check_scaling(
        "abi_regalloc_apple_arm64_128_to_1024",
        128,
        5,
        |n| PrebuiltFixture::build(&b.jit, make_ra, &[OwnedWord::int(n as i64)], 4),
        |fx| invoke_prebuilt(&b.jit, run_ra, fx, 128),
    )?;
    rep_a64.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_scaling_report(
        &rep_a64,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // Wave O29 weighted + rematerializing + call-splitting allocator: `128 -> 1024` intervals.
    let run_ra_opt = b.sym("run_ra_opt")?;
    let rep_opt = check_scaling(
        "abi_regalloc_opt_win64_x64_128_to_1024",
        128,
        5,
        |n| PrebuiltFixture::build(&b.jit, make_ra, &[OwnedWord::int(n as i64)], 2),
        |fx| invoke_prebuilt(&b.jit, run_ra_opt, fx, 128),
    )?;
    rep_opt.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_scaling_report(
        &rep_opt,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn arch_sched_model_list_scheduler_normal_and_cryptosafe_pmu_scaling() -> BenchRes {
    let b = AbiBenchJit::compile()?;
    let make_sched = b.sym("make_sched")?;
    let run_sched = b.sym("run_sched")?;

    // Normal Apple ARM64 block (critical-path + pressure throttle + cmp/b.cc fusion + ldp/stp pairing).
    let rep_norm = check_scaling(
        "abi_sched_apple_arm64_128_to_1024",
        128,
        5,
        |n| {
            PrebuiltFixture::build(
                &b.jit,
                make_sched,
                &[OwnedWord::int(n as i64), OwnedWord::int(0)],
                4,
            )
        },
        |fx| invoke_prebuilt(&b.jit, run_sched, fx, 128),
    )?;
    rep_norm.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_scaling_report(
        &rep_norm,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // `@cryptosafe` block with DOIT/DIT barriers and `select_spectre_guard` adjacency (`128 -> 1024`).
    let rep_cs = check_scaling(
        "abi_sched_cryptosafe_barriers_128_to_1024",
        128,
        5,
        |n| {
            PrebuiltFixture::build(
                &b.jit,
                make_sched,
                &[OwnedWord::int(n as i64), OwnedWord::int(1)],
                4,
            )
        },
        |fx| invoke_prebuilt(&b.jit, run_sched, fx, 128),
    )?;
    rep_cs.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_scaling_report(
        &rep_cs,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

fn assert_scaling_negative_controls(rep_o1: &ScalingReport) -> BenchRes {
    let quad = check_scaling(
        "abi_neg_ctrl_quadratic",
        96,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &c in xs {
                    acc = acc.wrapping_add(black_box(a).wrapping_mul(black_box(c)));
                }
            }
            black_box(acc)
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(
                ratio >= HARD_LIMIT_RATIO,
                "expected >= {HARD_LIMIT_RATIO}x, got {ratio:.2}x"
            );
            eprintln!("[r10_abi_regalloc_sched_scaling] neg_ctrl_quadratic caught: {ratio:.2}x");
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc_rep = check_scaling(
        "abi_neg_ctrl_alloc",
        32,
        5,
        |n| n,
        |&n| {
            let v = vec![black_box(11u64); n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        rep_o1.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));

    let lin_rep = check_scaling(
        "abi_neg_ctrl_sublinear",
        512,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..(n as u64) {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn abi_o1_profile_probe_zero_alloc_and_negative_controls() -> BenchRes {
    let b = AbiBenchJit::compile()?;
    let run_o1 = b.sym("run_o1_abi")?;

    let rep_o1 = check_scaling(
        "abi_o1_profile_probe_1024_to_8192",
        1_024,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let mut acc = 0_u64;
            for _ in 0..256 {
                let res = b.jit.call_by_name_owned(run_o1, &mut ctx, &[&fx.arg]);
                assert!(res.is_ok(), "O(1) probe call failed");
                if let Ok(out) = res {
                    let v = out
                        .as_ref(&ctx.heap)
                        .ok()
                        .and_then(|w| w.as_word().as_int())
                        .unwrap_or(0);
                    let _ = ctx.heap.release(out);
                    acc = acc.wrapping_add(v as u64);
                }
            }
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(acc)
        },
    )?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_scaling_report(&rep_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;
    assert_scaling_negative_controls(&rep_o1)
}
