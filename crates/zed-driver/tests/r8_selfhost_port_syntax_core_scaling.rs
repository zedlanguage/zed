#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling tests for the self-hosted syntax core
//! (`zed/selfhost/syntax/**`), run through the JIT on the entries in
//! `zed/selfhost/syntax/tests/bench.zed`. Inputs are built in Rust outside the measured closure, and every
//! measured run is checked against the live Rust `zed-syntax` result for the same text:
//! 1. the recovering lexer on `n` copies of real self-hosted `.zed` files (`O(n)`, `<= 9.0x`,
//!    `MustAllocate`);
//! 2. the `DotAssign` module parser on the same real sources (`O(n)`, `<= 9.0x`, `MustAllocate`);
//! 3. the legacy module parser on a program with three syntax errors per item, so error recovery runs in
//!    every item (`O(n)`, `<= 9.0x`, `MustAllocate`);
//! 4. negative controls: a JIT workload that repeats the lexer `n` times must fail the work limit, the lexer
//!    must fail `ExpectZero`, and a linear workload must fail an `O(1)` bound.
//!
//! Run pinned: `taskset -c 12-15,28-31` with `ZED_BENCH_REQUIRE_PMU=1` and `--test-threads=1`.

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock, mpsc};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode, kernel_to_word,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

/// Entry file whose functions the tests call.
const BENCH_PATH: &str = "zed/selfhost/syntax/tests/bench.zed";

/// Real self-hosted sources (sealed lower layers, about 30 KB together) that one copy of the real program
/// concatenates.
const REAL_FILES: &[&str] = &[
    "zed/selfhost/intern/interner.zed",
    "zed/selfhost/span/line_index.zed",
];

struct BenchJit {
    jit: JitModule,
    lex: SymId,
    parse: SymId,
    parse_dot: SymId,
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
    let unit = compile_source_with_mode(
        "syntax_bench",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "bench compile failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let sym = |name: &str| -> Result<SymId, Box<dyn Error>> {
        unit.interner
            .get(name)
            .ok_or_else(|| format!("missing JIT symbol `{name}`").into())
    };
    Ok(BenchJit {
        jit,
        lex: sym("bench_lex_recovering")?,
        parse: sym("bench_parse")?,
        parse_dot: sym("bench_parse_dot")?,
    })
}

/// `n` copies of the concatenated [`REAL_FILES`].
fn real_program(n: usize) -> String {
    let unit: String = REAL_FILES
        .iter()
        .map(|rel| std::fs::read_to_string(repo_root().join(rel)).unwrap_or_default())
        .collect();
    assert!(
        unit.len() > 28_000,
        "real sources missing: {} bytes",
        unit.len()
    );
    unit.repeat(n)
}

/// `n` items with three syntax errors each; the same text as `generate_broken_program` in
/// `crates/zed-syntax/tests/scaling.rs`.
fn broken_program(n: usize) -> String {
    let mut out = String::with_capacity(n * 160);
    for i in 0..n {
        let _ = writeln!(
            out,
            "broken_{i} = foo(1, +, {i});\n\
             struct S{i} {{ a: +, b: int }}\n\
             m_{i} = match x {{ 1 -> +, 2 -> {i} }};\n\
             ok_{i}(x: int) -> int = x + {i};"
        );
    }
    out
}

/// The Rust value each bench entry must return for `src`.
#[derive(Clone, Copy)]
enum Oracle {
    Lex,
    ParseLegacy,
    ParseDot,
}

fn oracle(kind: Oracle, src: &str) -> i64 {
    let mut it = Interner::new();
    let count = |n: usize| i64::try_from(n).unwrap_or(i64::MAX);
    let (major, minor) = match kind {
        Oracle::Lex => {
            let lexed = zed_syntax::lex_recovering(FileId(0), src, &mut it);
            (lexed.tokens.len(), lexed.errors.len())
        }
        Oracle::ParseLegacy | Oracle::ParseDot => {
            let mode = if matches!(kind, Oracle::ParseDot) {
                SyntaxMode::DotAssign
            } else {
                SyntaxMode::Legacy
            };
            let out = zed_syntax::parse_module_with_mode(FileId(0), src, &mut it, mode);
            (out.top_decls.len(), out.errors.len())
        }
    };
    count(major) * 1000 + count(minor)
}

/// One input string held in its own runtime heap, with the Rust result for it; dropping it checks the
/// heap is empty.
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

/// Calls an `int`-returning entry on the fixture source; `-1` stands for a failed call.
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
        "[r8_selfhost_port_syntax_core_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

/// Checks a linear report against the preferred `9.0x` limit on work and bytes.
fn assert_linear(rep: &ScalingReport) -> TestRes {
    log_report(rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "{}: work {:.2}x",
        rep.name,
        rep.work_ratio
    );
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED_RATIO,
        "{} exceeded preferred {PREFERRED_RATIO:.1}x: {:.2}x",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "{} bytes ratio exceeded preferred {PREFERRED_RATIO:.1}x: {:?}",
        rep.name,
        rep.bytes_ratio
    );
    Ok(())
}

type BenchFn = Box<dyn FnOnce(&BenchJit) -> Result<(), String> + Send>;
type BenchJob = (BenchFn, mpsc::SyncSender<Result<(), String>>);

/// Runs `f` on a single dedicated worker thread that compiles `bench.zed` once per test binary,
/// so `check_scaling` measures directly on the thread executing the JIT with zero channel overhead.
fn with_bench(f: impl FnOnce(&BenchJit) -> TestRes + Send + 'static) -> TestRes {
    static WORKER: OnceLock<Result<Mutex<mpsc::Sender<BenchJob>>, String>> = OnceLock::new();
    let tx = WORKER.get_or_init(|| {
        let (tx, rx) = mpsc::channel::<BenchJob>();
        let (init_tx, init_rx) = mpsc::sync_channel::<Result<(), String>>(1);
        std::thread::Builder::new()
            .name("syntax-core-bench".to_owned())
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

/// `n` copies of one real self-hosted source file (~12 KB) for quadratic negative controls.
fn small_real_program(n: usize) -> String {
    let unit = std::fs::read_to_string(repo_root().join(REAL_FILES[0])).unwrap_or_default();
    assert!(
        unit.len() > 10_000,
        "real source missing: {} bytes",
        unit.len()
    );
    unit.repeat(n)
}

/// Runs `entry` on fixtures from `text(n)` and checks every run against the Rust oracle.
fn scale(
    name: &'static str,
    n: usize,
    text: fn(usize) -> String,
    entry: fn(&BenchJit) -> SymId,
    kind: Oracle,
) -> TestRes {
    with_bench(move |bench| {
        let rep = check_scaling(
            name,
            n,
            3,
            |n| make_source(text(n), n, kind),
            |fx| {
                let v = call_on_source(bench, entry(bench), fx);
                assert_eq!(
                    v, fx.expected,
                    "{name}: Zed result differs from Rust for {} items",
                    fx.items
                );
                black_box(v)
            },
        )?;
        assert_linear(&rep)
    })
}

#[test]
fn scaling_selfhost_lexer_real_sources_linear() -> TestRes {
    scale(
        "selfhost_syntax_lex_real",
        1,
        real_program,
        |b| b.lex,
        Oracle::Lex,
    )
}

#[test]
fn scaling_selfhost_parser_real_sources_linear() -> TestRes {
    scale(
        "selfhost_syntax_parse_real",
        1,
        real_program,
        |b| b.parse_dot,
        Oracle::ParseDot,
    )
}

#[test]
fn scaling_selfhost_parser_recovery_linear() -> TestRes {
    scale(
        "selfhost_syntax_parse_recovery",
        32,
        broken_program,
        |b| b.parse,
        Oracle::ParseLegacy,
    )
}

#[test]
fn scaling_selfhost_negative_controls_fail_closed() -> TestRes {
    with_bench(|bench| {
        // 1. Lexing an `n`-copy program `n` times is quadratic and must exceed the work limit.
        let quad = check_scaling(
            "neg_ctrl_selfhost_lex_quadratic",
            1,
            3,
            |n| make_source(small_real_program(n), n, Oracle::Lex),
            |fx| {
                let mut acc = 0i64;
                for _ in 0..fx.items {
                    acc = acc.wrapping_add(call_on_source(bench, bench.lex, fx));
                }
                black_box(acc)
            },
        );
        assert!(
            matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
            "quadratic control did not fail: {quad:?}"
        );
        // 2. The lexer allocates, so `ExpectZero` must reject it.
        let lex = check_scaling(
            "neg_ctrl_selfhost_lex_alloc",
            1,
            3,
            |n| make_source(small_real_program(n), n, Oracle::Lex),
            |fx| black_box(call_on_source(bench, bench.lex, fx)),
        )?;
        assert!(matches!(
            lex.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ));
        // 3. The linear lexer must fail an `O(1)` bound.
        assert!(matches!(
            lex.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ));
        Ok(())
    })
}
