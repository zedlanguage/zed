//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for the compiled pure-Zed
//! `zed/tooling/repl/session.zed` and `zed/tooling/repl/parse.zed` modules
//! (`R9-01b/repl-script`).
//!
//! Benchmarks:
//! 1. `O(1)` (`<= 1.5x`, `ExpectZero` `0 -> 0 B`): `CompileDag` query-cache hit
//!    and unrelated-cell cached lookup across `N = 128 -> 1,024` live REPL cells
//!    (session built strictly outside the timed window).
//! 2. `O(N)` (`<= 9.0x`, `MustAllocate`): Incremental REPL session replay
//!    committing `N = 64 -> 512` cells into a fresh flat-arena `RsessState`.
//! 3. `O(N)` (`<= 9.0x`, `ExpectZero` `0 -> 0 B`): Linear script tokenization
//!    and alpha-hashing over pre-built `N = 256 -> 2,048` statement buffers
//!    (buffer built strictly outside the timed window).
//! 4. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`,
//!    and `SublinearLimitExceeded` all fail when invariants are violated.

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
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct CompiledUnitJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledUnitJit {
    fn compile_many_with_extra(rels: &[&str], extra: &str) -> Result<Self, Box<dyn Error>> {
        let mut src = String::new();
        for &rel in rels {
            let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../..")
                .join(rel);
            src.push_str(&fs::read_to_string(path)?);
            src.push('\n');
        }
        if !extra.is_empty() {
            src.push('\n');
            src.push_str(extra);
        }
        let label = rels.first().copied().unwrap_or("repl_script.zed");
        let unit =
            compile_source_with_mode(label, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(!unit.has_errors(), "compile errors in `{label}`");
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let cfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
        Ok(Self { unit, jit })
    }

    fn compile_with_extra(rel: &str, extra: &str) -> Result<Self, Box<dyn Error>> {
        Self::compile_many_with_extra(&[rel], extra)
    }

    fn compile_many(rels: &[&str]) -> Result<Self, Box<dyn Error>> {
        Self::compile_many_with_extra(rels, "")
    }

    fn sym(&self, fn_name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing symbol `{fn_name}`").into())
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

/// Pre-built `RsessState` fixture created strictly outside the timed closure
/// so the measured loop tests ONLY `O(1)` zero-alloc cache-hit lookups.
struct PrebuiltSessionFixture {
    ctx: RefCell<RtContext>,
    session: Option<OwnedWord>,
    target_cell: OwnedWord,
    reps: OwnedWord,
    baseline_live: u64,
}

impl PrebuiltSessionFixture {
    fn new(jit: &JitModule, build_sym: SymId, n: usize, reps: i64) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let n_word = OwnedWord::int(n as i64);
        let built = jit.call_by_name_owned(build_sym, &mut ctx, &[&n_word]);
        assert!(built.is_ok(), "failed to build sized REPL session");
        let session = built.ok();
        let baseline_live = ctx.heap.live_objects();
        assert!(baseline_live > 0, "expected live heap objects in session");
        Self {
            ctx: RefCell::new(ctx),
            session,
            target_cell: OwnedWord::int((n / 2) as i64),
            reps: OwnedWord::int(reps),
            baseline_live,
        }
    }
}

impl Drop for PrebuiltSessionFixture {
    fn drop(&mut self) {
        if let Some(word) = self.session.take() {
            let mut ctx = self.ctx.borrow_mut();
            let rel = ctx.heap.release(word);
            assert!(rel.is_ok(), "failed to release prebuilt session");
            assert_eq!(
                ctx.heap.live_objects(),
                0,
                "leaked objects after releasing prebuilt session"
            );
        }
    }
}

/// Pre-built `Vec(int)` script byte buffer created strictly outside the timed
/// closure so the measured loop tests ONLY linear script tokenization/hashing.
struct PrebuiltScriptFixture {
    ctx: RefCell<RtContext>,
    buf: Option<OwnedWord>,
    baseline_live: u64,
}

impl PrebuiltScriptFixture {
    fn new(jit: &JitModule, build_sym: SymId, n: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let n_word = OwnedWord::int(n as i64);
        let built = jit.call_by_name_owned(build_sym, &mut ctx, &[&n_word]);
        assert!(built.is_ok(), "failed to build script buffer");
        let buf = built.ok();
        let baseline_live = ctx.heap.live_objects();
        assert!(
            baseline_live > 0,
            "expected live heap objects in script buf"
        );
        Self {
            ctx: RefCell::new(ctx),
            buf,
            baseline_live,
        }
    }
}

impl Drop for PrebuiltScriptFixture {
    fn drop(&mut self) {
        if let Some(word) = self.buf.take() {
            let mut ctx = self.ctx.borrow_mut();
            let rel = ctx.heap.release(word);
            assert!(rel.is_ok(), "failed to release prebuilt script buf");
            assert_eq!(
                ctx.heap.live_objects(),
                0,
                "leaked objects after releasing prebuilt script buf"
            );
        }
    }
}

fn invoke_and_release_exact(
    jit: &JitModule,
    sym: SymId,
    ctx_cell: &RefCell<RtContext>,
    args: &[&OwnedWord],
    expected_live: u64,
) -> u64 {
    let mut ctx = ctx_cell.borrow_mut();
    let res = jit.call_by_name_owned(sym, &mut ctx, args);
    assert!(res.is_ok(), "JIT bench call failed");
    if let Ok(out) = res {
        let val = out.as_ref(&ctx.heap).ok().and_then(|w| w.as_int());
        assert!(
            val.is_some_and(|v| v > 0),
            "JIT bench call must return positive int, got {val:?}"
        );
        let rel = ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        let live = ctx.heap.live_objects();
        assert_eq!(live, expected_live, "heap leak during PMU scaling");
        black_box(val.map_or(0, |v| v as u64) ^ live)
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
        "[r9_repl_script_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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

struct PrebuiltBytesFixture {
    ctx: RefCell<RtContext>,
    buf: Option<OwnedWord>,
    baseline_live: u64,
}

impl PrebuiltBytesFixture {
    fn new(raw: &[u8]) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let buf = ctx.heap.alloc_bytes_owned(raw).ok();
        let baseline_live = ctx.heap.live_objects();
        assert!(buf.is_some() && baseline_live > 0);
        Self {
            ctx: RefCell::new(ctx),
            buf,
            baseline_live,
        }
    }
}

impl Drop for PrebuiltBytesFixture {
    fn drop(&mut self) {
        if let Some(word) = self.buf.take() {
            let mut ctx = self.ctx.borrow_mut();
            let rel = ctx.heap.release(word);
            assert!(rel.is_ok(), "failed to release prebuilt bytes buf");
            assert_eq!(ctx.heap.live_objects(), 0);
        }
    }
}

const INTERP_BENCH_EXTRA: &str = r#"
rparse_bench_interp_cell(bs: Bytes) -> int =
    match rparse_cell_bytes(bs, 0) {
        #unclosedComment -> -1,
        #unclosedString -> -2,
        #invalidScript -> -3,
        info -> info.token_count * 1000 + (info.alpha_hash mod 997) + 1,
    };
"#;

fn make_interp_cell_bytes(n: usize) -> Vec<u8> {
    let mut s = String::with_capacity(n * 16 + 16);
    s.push_str("s = \"${a(\"x\")}\"");
    for _ in 1..n {
        s.push_str(" + \"${a(\"x\")}\"");
    }
    s.push(';');
    s.into_bytes()
}

fn bench_interp_depth_tracking(parse: &CompiledUnitJit) -> TestRes {
    let sym_interp = parse.sym("rparse_bench_interp_cell")?;
    let r_interp = check_scaling(
        "r9_script_interp_depth_64_to_512",
        64,
        3,
        |n| PrebuiltBytesFixture::new(&make_interp_cell_bytes(n)),
        |fx| {
            let Some(buf_word) = fx.buf.as_ref() else {
                return u64::MAX;
            };
            invoke_and_release_exact(
                &parse.jit,
                sym_interp,
                &fx.ctx,
                &[buf_word],
                fx.baseline_live,
            )
        },
    )?;
    r_interp.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_interp,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn r9_repl_script_pmu_scaling_and_negative_controls() -> TestRes {
    let session = CompiledUnitJit::compile_many(&[
        "zed/tooling/repl/session.zed",
        "zed/tooling/repl/session_commit.zed",
    ])?;
    let parse =
        CompiledUnitJit::compile_with_extra("zed/tooling/repl/parse.zed", INTERP_BENCH_EXTRA)?;

    // 1. O(1) <= 1.5x, ExpectZero (0 -> 0 B): CompileDag cache hit & unrelated cached eval.
    let sym_build_sess = session.sym("rsess_build_sized_session")?;
    let sym_cache_o1 = session.sym("rsess_bench_cache_hit_o1")?;
    let r_cache_o1 = check_scaling(
        "r9_repl_cache_hit_o1_128_to_1024",
        128,
        3,
        |n| PrebuiltSessionFixture::new(&session.jit, sym_build_sess, n, 256),
        |fx| {
            let Some(sess_word) = fx.session.as_ref() else {
                return u64::MAX;
            };
            invoke_and_release_exact(
                &session.jit,
                sym_cache_o1,
                &fx.ctx,
                &[sess_word, &fx.target_cell, &fx.reps],
                fx.baseline_live,
            )
        },
    )?;
    assert_report(&r_cache_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 2. O(N) <= 9.0x, MustAllocate: Incremental REPL session replay (64 -> 512 cells).
    let sym_replay = session.sym("rsess_bench_session_replay")?;
    let r_replay = check_scaling(
        "r9_repl_session_replay_64_to_512",
        64,
        3,
        IntFixture::new,
        |fx| invoke_and_release_exact(&session.jit, sym_replay, &fx.ctx, &[&fx.arg], 0),
    )?;
    r_replay.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_replay,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 3. O(N) <= 9.0x, ExpectZero (0 -> 0 B): Pre-built script tokenization/alpha-hashing.
    let sym_build_script = parse.sym("rparse_build_script_buf")?;
    let sym_scan_script = parse.sym("rparse_scan_script_buf")?;
    let r_scan = check_scaling(
        "r9_script_scan_linear_256_to_2048",
        256,
        3,
        |n| PrebuiltScriptFixture::new(&parse.jit, sym_build_script, n),
        |fx| {
            let Some(buf_word) = fx.buf.as_ref() else {
                return u64::MAX;
            };
            invoke_and_release_exact(
                &parse.jit,
                sym_scan_script,
                &fx.ctx,
                &[buf_word],
                fx.baseline_live,
            )
        },
    )?;
    r_scan.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_scan,
        BytesExpectation::ExpectZero,
        LINEAR_WORK_CAP,
        O1_CAP,
    )?;
    bench_interp_depth_tracking(&parse)?;

    // 4. Negative controls: prove quadratic work, unexpected allocation, and sublinear checks fail.
    let quad_err = check_scaling(
        "r9_repl_neg_ctrl_quadratic",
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
            assert!(
                ratio >= HARD_LIMIT_RATIO,
                "expected >= {HARD_LIMIT_RATIO}x, got {ratio:.2}x"
            );
            eprintln!("[r9_repl_script_scaling] negative_control_quadratic rejected: {ratio:.2}x");
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc_rep = check_scaling(
        "r9_repl_neg_ctrl_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v = black_box(vec![1u8; n]);
            black_box(v.len() as u64)
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating closure must fail ExpectZero"
    );
    assert!(
        matches!(
            r_replay.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating REPL replay must fail ExpectZero"
    );
    assert!(
        matches!(
            r_scan.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "linear script scan must fail Sublinear(2.0x)"
    );
    Ok(())
}
