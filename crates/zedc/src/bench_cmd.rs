//! Native `zedc bench` and `zedc test --bench [--require-pmu]` execution driver
//! backed directly by `zed-rt`'s hardware PMU and heap-allocation port
//! (`R9-05/pmu-bench-cli`).

#![forbid(unsafe_code)]

use std::path::PathBuf;
use std::time::Instant;

use anyhow::{Context, Result, ensure};
use clap::Args;
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompiledUnit, DEFAULT_STACK_LIMIT, MiddleEndLevel, PackageConfig, compile_workspace_file,
    format_word_surface,
};
use zed_intern::SymId;
use zed_rt::{OwnedWord, PmuError, PortCaps, RtContext, ScriptedPmuPlan, StdPortHost};
use zed_types::TypeNode;

use crate::bench_eval::{
    BENCH_FACTOR, BenchBytesPolicy, BenchCaseReport, BenchFailReason, BenchMetric,
    BenchSuiteReport, BenchVerdictStatus, ScalingClass, check_zero_live_objects,
    classify_bench_name, env_require_pmu, evaluate_bench_scaling, render_bench_report,
};

/// CLI arguments for `zedc bench`.
#[derive(Debug, Args)]
pub(crate) struct BenchArgs {
    /// Path to the `.zed` source file containing `bench*(n: int)` functions.
    pub(crate) file: PathBuf,
    /// Fail closed if Linux hardware PMU instruction counters are unavailable or multiplexed.
    #[arg(long)]
    pub(crate) require_pmu: bool,
    /// Base small input size `n` (compared against `8 * n`).
    #[arg(long, default_value_t = 64)]
    pub(crate) size: usize,
    /// Number of measured repetitions per size (minimum work sample chosen).
    #[arg(long, default_value_t = 5)]
    pub(crate) runs: usize,
    /// Maximum recursion call depth per benchmark invocation.
    #[arg(long, default_value_t = DEFAULT_STACK_LIMIT)]
    pub(crate) stack_limit: u32,
    /// Run only benchmarks whose name contains this substring.
    #[arg(long)]
    pub(crate) only: Option<String>,
    /// Skip benchmarks whose name contains this substring.
    #[arg(long)]
    pub(crate) skip: Option<String>,
    /// Emit deterministic JSON (`zedc.bench.v1`) instead of plain text.
    #[arg(long)]
    pub(crate) json: bool,
    /// Parse using `SyntaxMode::DotAssign`.
    #[arg(long)]
    pub(crate) dot_assign: bool,
}

/// Optional scaling-benchmark flags attached to `zedc test`.
#[derive(Clone, Copy, Debug, Args)]
pub(crate) struct TestBenchOptions {
    /// Run `1x -> 8x` hardware-PMU and heap-allocation scaling benchmarks (`bench_*`).
    #[arg(long)]
    pub(crate) bench: bool,
    /// Fail closed if hardware PMU instruction counters are unavailable or multiplexed.
    #[arg(long)]
    pub(crate) require_pmu: bool,
    /// Base small input size `n` for `--bench` (compared against `8 * n`).
    #[arg(long, default_value_t = 64)]
    pub(crate) bench_size: usize,
    /// Measured repetitions per size for `--bench`.
    #[arg(long, default_value_t = 5)]
    pub(crate) bench_runs: usize,
}

impl Default for TestBenchOptions {
    fn default() -> Self {
        Self {
            bench: false,
            require_pmu: false,
            bench_size: 64,
            bench_runs: 5,
        }
    }
}

/// Executes `zedc bench [--require-pmu] <file.zed>`.
pub(crate) fn cmd_bench(args: BenchArgs) -> Result<String> {
    let report = run_bench_file(&args, None)?;
    render_bench_report(&report, args.json)
}

pub(crate) fn run_bench_file(
    args: &BenchArgs,
    scripted: Option<&ScriptedPmuPlan>,
) -> Result<BenchSuiteReport> {
    ensure!(args.size > 0, "--size must be positive");
    let large_n = args
        .size
        .checked_mul(BENCH_FACTOR)
        .filter(|&n| i64::try_from(n).is_ok())
        .context("--size overflowed 8x scaling factor")?;
    let mode = crate::syntax_mode_flag(args.dot_assign);
    let ws = compile_workspace_file(
        &args.file,
        PackageConfig {
            syntax_mode: mode,
            middle_end: MiddleEndLevel::Release,
            ..PackageConfig::default()
        },
    )?;
    ws.require_compiled()?;
    let unit = ws.compiled.context("incomplete checked benchmark unit")?;
    run_bench_unit(&unit, args, large_n, scripted)
}

pub(crate) fn run_bench_unit(
    unit: &CompiledUnit,
    args: &BenchArgs,
    large_n: usize,
    scripted: Option<&ScriptedPmuPlan>,
) -> Result<BenchSuiteReport> {
    let targets = discover_bench_functions(unit, args.only.as_deref(), args.skip.as_deref())?;
    let res = unit.residual().context("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let require_pmu = args.require_pmu || env_require_pmu();
    let reps = args.runs.max(1);
    let mut cases = Vec::with_capacity(targets.len());
    for (name, sym) in targets {
        let (class, bytes_policy) = classify_bench_name(&name);
        let case = measure_bench_case(
            unit,
            &jit,
            &BenchCaseSpec {
                name,
                sym,
                class,
                bytes_policy,
                small_n: args.size,
                large_n,
                reps,
                stack_limit: args.stack_limit,
                require_pmu,
            },
            scripted,
        )?;
        cases.push(case);
    }
    let passed = cases.iter().filter(|c| c.status.is_pass()).count();
    let failed = cases.len() - passed;
    Ok(BenchSuiteReport {
        passed,
        failed,
        cases,
    })
}

fn matches_filter(name: &str, only: Option<&str>, skip: Option<&str>) -> bool {
    let pass_only = match only {
        Some(p) => name.contains(p),
        None => true,
    };
    let pass_skip = match skip {
        Some(p) => !name.contains(p),
        None => true,
    };
    pass_only && pass_skip
}

fn discover_bench_functions(
    unit: &CompiledUnit,
    only: Option<&str>,
    skip: Option<&str>,
) -> Result<Vec<(String, SymId)>> {
    let elab = unit.elaborated().context("missing elaborated unit")?;
    let typed = &unit.staged.typed;
    let mut found = Vec::new();
    let mut fallback = None;
    for &(sym, def, _) in &elab.kernel.functions {
        let name = unit.interner.resolve_or_empty(sym);
        let is_one_int = typed
            .def_type(def)
            .and_then(|t| typed.arena.get(t))
            .is_some_and(|node| {
                matches!(node, TypeNode::Fn { params, .. } if params.len() == 1
                    && matches!(typed.arena.get(params[0]), Some(TypeNode::Int(_))))
            });
        if !is_one_int {
            continue;
        }
        if name == "bench" {
            fallback = Some((name.to_owned(), sym));
        }
        if name.starts_with("bench_") && matches_filter(name, only, skip) {
            found.push((name.to_owned(), sym));
        }
    }
    if found.is_empty()
        && let Some((n, s)) = fallback
        && matches_filter(&n, only, skip)
    {
        found.push((n, s));
    }
    ensure!(
        !found.is_empty(),
        "no benchmark functions found (expected `bench_*(n: int) -> T` or `bench(n: int) -> T`)"
    );
    found.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(found)
}

struct BenchCaseSpec {
    name: String,
    sym: SymId,
    class: ScalingClass,
    bytes_policy: BenchBytesPolicy,
    small_n: usize,
    large_n: usize,
    reps: usize,
    stack_limit: u32,
    require_pmu: bool,
}

fn measure_bench_case(
    unit: &CompiledUnit,
    jit: &JitModule,
    spec: &BenchCaseSpec,
    scripted: Option<&ScriptedPmuPlan>,
) -> Result<BenchCaseReport> {
    let fid = jit
        .func_by_name(spec.sym)
        .context("compiled module missing benchmark function")?;
    let mut rt = RtContext::new(spec.stack_limit).with_ports(Box::new(StdPortHost::new(
        PortCaps::deny_all().with_pmu(true),
    )));
    if let Some(plan) = scripted {
        rt.pmu.set_scripted(plan.clone());
    }
    let pmu_handle = match rt.pmu_open() {
        Ok(h) => Some(h),
        Err(PmuError::Unavailable) if spec.require_pmu => {
            return Ok(fail_case(
                spec,
                BenchMetric::RetiredInstructions,
                BenchFailReason::PmuUnavailable,
            ));
        }
        Err(_) => None,
    };
    let metric = if pmu_handle.is_some() {
        BenchMetric::RetiredInstructions
    } else {
        BenchMetric::WallNanos
    };
    let samples = match sample_size(unit, jit, fid, &mut rt, pmu_handle, spec.small_n, spec.reps) {
        Ok(s) => match sample_size(unit, jit, fid, &mut rt, pmu_handle, spec.large_n, spec.reps) {
            Ok(l) => Ok((s, l)),
            Err(reason) => Err(reason),
        },
        Err(reason) => Err(reason),
    };
    if let Some(h) = pmu_handle {
        let _ = rt.pmu_close(h);
    }
    match samples {
        Ok((s, l)) => {
            let (work_ratio, bytes_ratio, status) =
                evaluate_bench_scaling(s, l, spec.class, spec.bytes_policy);
            Ok(BenchCaseReport {
                name: spec.name.clone(),
                class: spec.class,
                metric,
                small_n: spec.small_n,
                large_n: spec.large_n,
                work_small: s.0,
                work_large: l.0,
                work_ratio,
                bytes_small: s.1,
                bytes_large: l.1,
                bytes_ratio,
                status,
            })
        }
        Err(reason) => Ok(fail_case(spec, metric, reason)),
    }
}

fn fail_case(
    spec: &BenchCaseSpec,
    metric: BenchMetric,
    reason: BenchFailReason,
) -> BenchCaseReport {
    BenchCaseReport {
        name: spec.name.clone(),
        class: spec.class,
        metric,
        small_n: spec.small_n,
        large_n: spec.large_n,
        work_small: 0,
        work_large: 0,
        work_ratio: 0.0,
        bytes_small: 0,
        bytes_large: 0,
        bytes_ratio: None,
        status: BenchVerdictStatus::Fail(reason),
    }
}

fn sample_size(
    unit: &CompiledUnit,
    jit: &JitModule,
    fid: zed_zir::FuncId,
    rt: &mut RtContext,
    pmu_handle: Option<i64>,
    size: usize,
    reps: usize,
) -> std::result::Result<(u64, u64), BenchFailReason> {
    let arg = OwnedWord::int(size as i64);
    if reps >= 2 {
        let warm = invoke_bench_fn(jit, fid, rt, &arg)?;
        check_and_release_word(unit, rt, warm)?;
    }
    let mut best: Option<(u64, u64)> = None;
    for _ in 0..reps {
        let sample = measure_one_rep(unit, jit, fid, rt, pmu_handle, &arg)?;
        if best.is_none_or(|(prev, _)| sample.0 < prev) {
            best = Some(sample);
        }
    }
    Ok(best.unwrap_or((0, 0)))
}

fn invoke_bench_fn(
    jit: &JitModule,
    fid: zed_zir::FuncId,
    rt: &mut RtContext,
    arg: &OwnedWord,
) -> std::result::Result<OwnedWord, BenchFailReason> {
    match std::hint::black_box(jit.call_func_owned(fid, rt, &[arg])) {
        Ok(word) => Ok(word),
        Err(err) => Err(BenchFailReason::RuntimeFailure {
            atom: err.to_string(),
        }),
    }
}

fn measure_one_rep(
    unit: &CompiledUnit,
    jit: &JitModule,
    fid: zed_zir::FuncId,
    rt: &mut RtContext,
    pmu_handle: Option<i64>,
    arg: &OwnedWord,
) -> std::result::Result<(u64, u64), BenchFailReason> {
    let bytes_before = rt.heap.total_alloc_bytes();
    if let Some(h) = pmu_handle {
        rt.pmu_start(h)
            .map_err(|_| BenchFailReason::PmuUnavailable)?;
    }
    let t0 = Instant::now();
    let out = invoke_bench_fn(jit, fid, rt, arg)?;
    let nanos = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
    let work = match pmu_handle {
        Some(h) => match rt.pmu_stop_read(h) {
            Ok(reading) => reading.count,
            Err(PmuError::Multiplexed) => {
                let _ = rt.heap.release(out);
                return Err(BenchFailReason::PmuMultiplexed);
            }
            Err(_) => {
                let _ = rt.heap.release(out);
                return Err(BenchFailReason::PmuUnavailable);
            }
        },
        None => nanos,
    };
    let delta_bytes = rt.heap.total_alloc_bytes().saturating_sub(bytes_before);
    check_and_release_word(unit, rt, out)?;
    Ok((work, delta_bytes))
}

fn check_and_release_word(
    unit: &CompiledUnit,
    rt: &mut RtContext,
    word: OwnedWord,
) -> std::result::Result<(), BenchFailReason> {
    let failure_atom = word.as_ref(&rt.heap).ok().and_then(|r| {
        zed_codegen::rt_owned::user_atom_id_of_ref(rt, r)
            .filter(|&id| crate::repl::native::is_runtime_failure(&unit.atoms, id))
            .map(|_| format_word_surface(rt, r, &unit.interner))
    });
    let _ = rt.heap.release(word);
    if let Some(atom) = failure_atom {
        return Err(BenchFailReason::RuntimeFailure { atom });
    }
    check_zero_live_objects(rt.heap.live_objects())
}

#[cfg(test)]
#[path = "bench_cmd_tests.rs"]
mod tests;
