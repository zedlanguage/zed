#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling tests for the pure-Zed formatter and comment reflow
//! (`zed/selfhost/syntax/format/**`), run through Cranelift JIT on `zed/selfhost/syntax/tests/format_bench.zed`.
//! Inputs are pre-built in Rust outside the measured closure, and every measured run is verified against live
//! Rust `zed-syntax`:
//! 1. `format_source_canonical_with_mode` (`DotAssign`) on `n` copies of real self-hosted `.zed` sources
//!    (`O(n)`, `<= 9.0x`, `MustAllocate`);
//! 2. `format_module_with_mode` (`DotAssign`) standard formatter on `n` copies of real self-hosted `.zed` sources
//!    (`O(n)`, `<= 9.0x`, `MustAllocate`);
//! 3. `reflow_comment_block` on `n` copies of Markdown doc-comment blocks (`O(n)`, `<= 9.0x`, `MustAllocate`);
//! 4. Negative controls: a quadratic workload repeating the reflow pass `n` times must fail the work limit, an
//!    allocating pass must fail `ExpectZero`, and a linear pass must fail an `O(1)` (`Sublinear`) bound.
//!
//! Run pinned: `taskset -c 12-15,28-31` with `ZED_BENCH_REQUIRE_PMU=1` and `--test-threads=1`.

use std::cell::RefCell;
use std::error::Error;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock, mpsc};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, PackageConfig, SyntaxMode, kernel_to_word, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format::{
    format_module_with_mode, format_source_canonical_with_mode, reflow_comment_block,
};
use zed_syntax::parse_module_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const BENCH_PATH: &str = "zed/selfhost/syntax/tests/format_bench.zed";

const REAL_UNIT_FILE: &str = "zed/selfhost/span/types.zed";

struct BenchJit {
    jit: JitModule,
    canon_dot: SymId,
    std_dot: SymId,
    reflow: SymId,
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn compile_bench() -> Result<BenchJit, Box<dyn Error>> {
    let config = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&repo_root().join(BENCH_PATH), &config)?;
    if ws.has_errors() {
        let diags = ws.diagnostics.as_slice();
        return Err(render_diagnostics(diags, &ws.sources, DiagFormat::Plain).into());
    }
    let linked = link_workspace_to_source(&ws);
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (parsed, resolved, typed) = zed_check::check_module_source_with_config(
        FileId(0),
        &linked,
        &mut interner,
        zed_check::CheckConfig::DOT_ASSIGN,
    );
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "resolve: {:?}", resolved.errors);
    assert!(
        typed.diags.error_count() == 0 && typed.diags.warning_count() == 0,
        "typecheck: {:?}",
        typed.diags
    );
    let mut roots = Vec::with_capacity(3);
    let mut syms = Vec::with_capacity(3);
    for want in [
        "bench_format_canonical_dot",
        "bench_format_module_std",
        "bench_reflow_comment_block",
    ] {
        let suffix = format!("_pub_{want}");
        let (id, sym) = resolved
            .defs
            .iter_enumerated()
            .find(|(_, d)| {
                d.is_top && {
                    let raw = interner.resolve_or_empty(d.name);
                    raw == want || (raw.starts_with("__zed_u") && raw.ends_with(&suffix))
                }
            })
            .map(|(id, d)| (id, d.name))
            .ok_or_else(|| format!("missing JIT symbol `{want}`"))?;
        roots.push(id);
        syms.push(sym);
    }
    let elab = elaborate_unit_checked_with_roots(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &[],
        &ElabReachRoots::Explicit(roots),
        &interner,
    )?;
    let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &interner)?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Fast,
            atoms,
            ..JitConfig::default()
        },
    )?;
    Ok(BenchJit {
        jit,
        canon_dot: syms[0],
        std_dot: syms[1],
        reflow: syms[2],
    })
}

fn real_source_copies(n: usize) -> String {
    let raw = std::fs::read_to_string(repo_root().join(REAL_UNIT_FILE)).unwrap_or_default();
    assert!(raw.len() > 2_000, "real source too small: {} B", raw.len());
    // Take the first 78 non-`//!` lines (6 real declarations with doc comments, nested loops,
    // structs, and methods) so `1x -> 8x` retires ~75M..5.6B instructions cleanly in both
    // `bench-test` and `dev` profiles.
    let body: String = raw
        .lines()
        .filter(|l| !l.starts_with("//!"))
        .take(78)
        .map(|l| format!("{l}\n"))
        .collect();
    assert!(body.len() > 1_500, "real source slice too small");
    body.repeat(n)
}

fn comment_block_copies(n: usize) -> String {
    let unit = "This is a representative Markdown documentation paragraph describing an invariant \
                with `inline_code_span` and [symbol_link](https://example.org/spec) that wraps cleanly.\n\
                - First list item carrying extra explanation text across columns for hanging indent wrapping.\n\
                - Second list item carrying more text.\n\
                > Quoted commentary explaining why linear-time reflow avoids backtracking.\n";
    unit.repeat(n)
}

#[derive(Clone, Copy)]
enum Oracle {
    CanonDot,
    StdDot,
    Reflow,
}

fn oracle(kind: Oracle, src: &str) -> i64 {
    let to_i64 = |n: usize| i64::try_from(n).unwrap_or(i64::MAX);
    match kind {
        Oracle::CanonDot => {
            match format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign) {
                Ok(out) => to_i64(out.formatted.len()) * 10 + i64::from(out.changed),
                Err(_) => -1,
            }
        }
        Oracle::StdDot => {
            let mut it = Interner::new();
            let parsed = parse_module_with_mode(FileId(0), src, &mut it, SyntaxMode::DotAssign);
            to_i64(
                format_module_with_mode(
                    &parsed.arena,
                    &it,
                    &parsed.top_decls,
                    SyntaxMode::DotAssign,
                )
                .len(),
            )
        }
        Oracle::Reflow => {
            let bodies: Vec<&str> = src.split('\n').collect();
            let lines = reflow_comment_block("///", &bodies, 0, 110);
            let total: usize = lines.iter().map(String::len).sum();
            to_i64(lines.len()) * 100_000 + to_i64(total)
        }
    }
}

struct SourceFixture {
    ctx: RefCell<RtContext>,
    src: Option<OwnedWord>,
    items: usize,
    expected: i64,
}

impl Drop for SourceFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        if let Some(w) = self.src.take() {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(
            ctx.heap.live_objects(),
            0,
            "SourceFixture leaked RtHeap objects"
        );
    }
}

fn make_source(text: String, items: usize, kind: Oracle) -> SourceFixture {
    let mut ctx = RtContext::default();
    let expected = oracle(kind, &text);
    let src = kernel_to_word(&mut ctx, &Value::Str(text)).ok();
    assert!(src.is_some(), "fixture encoding failed for {items} items");
    SourceFixture {
        ctx: RefCell::new(ctx),
        src,
        items,
        expected,
    }
}

fn call_on_source(bench: &BenchJit, entry: SymId, fx: &SourceFixture) -> i64 {
    let Some(src) = fx.src.as_ref() else {
        return -1;
    };
    let mut ctx = fx.ctx.borrow_mut();
    let Ok(out) = bench.jit.call_by_name_owned(entry, &mut ctx, &[src]) else {
        return -1;
    };
    let val = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_int())
        .unwrap_or(-1);
    let _ = ctx.heap.release(out);
    val
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r8_selfhost_port_syntax_format_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_linear(rep: &ScalingReport) -> TestRes {
    log_report(rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!("{}: work {:.2}x", rep.name, rep.work_ratio).into());
    }
    if rep.above_preferred || rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} exceeded preferred {PREFERRED_RATIO:.1}x: {:.2}x",
            rep.name, rep.work_ratio
        )
        .into());
    }
    if !rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO) {
        return Err(format!(
            "{} bytes ratio exceeded preferred {PREFERRED_RATIO:.1}x: {:?}",
            rep.name, rep.bytes_ratio
        )
        .into());
    }
    Ok(())
}

type BenchFn = Box<dyn FnOnce(&BenchJit) -> Result<(), String> + Send>;
type BenchJob = (BenchFn, mpsc::SyncSender<Result<(), String>>);

fn with_bench(f: impl FnOnce(&BenchJit) -> TestRes + Send + 'static) -> TestRes {
    static WORKER: OnceLock<Result<Mutex<mpsc::Sender<BenchJob>>, String>> = OnceLock::new();
    let tx = WORKER.get_or_init(|| {
        let (tx, rx) = mpsc::channel::<BenchJob>();
        let (init_tx, init_rx) = mpsc::sync_channel::<Result<(), String>>(1);
        std::thread::Builder::new()
            .name("syntax-format-bench".to_owned())
            .stack_size(64 * 1024 * 1024)
            .spawn(move || {
                let bench = match compile_bench() {
                    Ok(b) => {
                        let _ = init_tx.send(Ok(()));
                        b
                    }
                    Err(e) => {
                        let _ = init_tx.send(Err(e.to_string()));
                        return;
                    }
                };
                while let Ok((job, reply)) = rx.recv() {
                    let _ = reply.send(job(&bench));
                }
            })
            .map_err(|e| e.to_string())?;
        init_rx
            .recv()
            .map_err(|_| "bench worker init closed".to_owned())??;
        Ok(Mutex::new(tx))
    });
    let lock = tx.as_ref().map_err(|e| e.clone())?;
    let (rtx, rrx) = mpsc::sync_channel(1);
    let job: BenchFn = Box::new(move |b| f(b).map_err(|e| e.to_string()));
    let guard = lock.lock().map_err(|_| "bench worker lock poisoned")?;
    guard.send((job, rtx)).map_err(|_| "bench worker exited")?;
    drop(guard);
    rrx.recv()
        .map_err(|_| "bench worker dropped reply")?
        .map_err(Into::into)
}

#[test]
fn scaling_format_canonical_dot_assign_linear() -> TestRes {
    with_bench(|bench| {
        let rep = check_scaling(
            "zed_format_canonical_dot",
            1,
            8,
            |n| make_source(real_source_copies(n), n, Oracle::CanonDot),
            |fx| {
                let got = call_on_source(bench, bench.canon_dot, fx);
                assert_eq!(got, fx.expected, "canon_dot mismatch at n={}", fx.items);
                black_box(got);
            },
        )?;
        assert_linear(&rep)
    })
}

#[test]
fn scaling_format_module_std_linear() -> TestRes {
    with_bench(|bench| {
        let rep = check_scaling(
            "zed_format_module_std",
            1,
            8,
            |n| make_source(real_source_copies(n), n, Oracle::StdDot),
            |fx| {
                let got = call_on_source(bench, bench.std_dot, fx);
                assert_eq!(got, fx.expected, "std_dot mismatch at n={}", fx.items);
                black_box(got);
            },
        )?;
        assert_linear(&rep)
    })
}

#[test]
fn scaling_reflow_comment_block_linear() -> TestRes {
    with_bench(|bench| {
        let rep = check_scaling(
            "zed_reflow_comment_block",
            2,
            16,
            |n| make_source(comment_block_copies(n), n, Oracle::Reflow),
            |fx| {
                let got = call_on_source(bench, bench.reflow, fx);
                assert_eq!(got, fx.expected, "reflow mismatch at n={}", fx.items);
                black_box(got);
            },
        )?;
        assert_linear(&rep)
    })
}

#[test]
fn negative_control_quadratic_repeat_fails_work_limit() -> TestRes {
    with_bench(|bench| {
        let res = check_scaling(
            "zed_reflow_quadratic_negative_control",
            1,
            8,
            |n| make_source(comment_block_copies(n), n, Oracle::Reflow),
            |fx| {
                let mut acc = 0i64;
                for _ in 0..fx.items {
                    acc = acc.wrapping_add(call_on_source(bench, bench.reflow, fx));
                }
                black_box(acc);
            },
        );
        match res {
            Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
                eprintln!(
                    "[r8_selfhost_port_syntax_format_scaling] quadratic negative control rejected as expected: work={ratio:.2}x >= {HARD_LIMIT_RATIO:.1}x"
                );
                Ok(())
            }
            other => Err(format!(
                "quadratic negative control must fail WorkLimitExceeded, got {other:?}"
            )
            .into()),
        }
    })
}

#[test]
fn negative_control_allocating_formatter_fails_expect_zero() -> TestRes {
    with_bench(|bench| {
        let rep = check_scaling(
            "zed_reflow_expect_zero_negative_control",
            1,
            8,
            |n| make_source(comment_block_copies(n), n, Oracle::Reflow),
            |fx| {
                black_box(call_on_source(bench, bench.reflow, fx));
            },
        )?;
        match rep.assert_bytes(BytesExpectation::ExpectZero) {
            Err(BenchError::UnexpectedAllocation { .. }) => Ok(()),
            other => Err(format!("allocating pass must fail ExpectZero, got {other:?}").into()),
        }
    })
}

#[test]
fn negative_control_linear_formatter_fails_sublinear_o1_bound() -> TestRes {
    with_bench(|bench| {
        let rep = check_scaling(
            "zed_reflow_o1_negative_control",
            1,
            8,
            |n| make_source(comment_block_copies(n), n, Oracle::Reflow),
            |fx| {
                black_box(call_on_source(bench, bench.reflow, fx));
            },
        )?;
        match rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }) {
            Err(BenchError::SublinearLimitExceeded { work_ratio, .. }) => {
                eprintln!(
                    "[r8_selfhost_port_syntax_format_scaling] O(1) negative control rejected linear work as expected: work={work_ratio:.2}x > 1.5x"
                );
                Ok(())
            }
            other => Err(format!(
                "linear pass must fail SublinearLimitExceeded(1.5), got {other:?}"
            )
            .into()),
        }
    })
}
