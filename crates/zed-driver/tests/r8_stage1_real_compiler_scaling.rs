//! Pinned hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions` and
//! `CountingAllocator`) and fail-closed negative controls for the real Pure-Zed `stage1` compiler
//! driver (`zed/selfhost/stage1_driver/`, bridging `zed/selfhost/` -> `zed/backend/x64_full/`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;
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
    kernel_to_word, link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_intern::SymId;
use zed_kernel::Value;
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

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "s1_scale_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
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

fn copy_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let path = entry?.path();
        let target = dst.join(path.file_name().ok_or("missing file name")?);
        if path.is_dir() {
            copy_tree(&path, &target)?;
        } else {
            fs::copy(&path, &target)?;
        }
    }
    Ok(())
}

struct CompiledStage1Jit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledStage1Jit {
    fn build() -> Result<Self, Box<dyn Error>> {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        let selfhost = root.join("zed/selfhost");
        let x64_full = root.join("zed/backend/x64_full");
        let tmp = TempDirGuard::new("ws")?;
        fs::copy(
            selfhost.join("stage1_driver/zed.manifest"),
            tmp.path().join("zed.manifest"),
        )?;
        for pkg in ["span", "intern", "hash", "ds", "syntax", "stage1_driver"] {
            copy_tree(&selfhost.join(pkg), &tmp.path().join(pkg))?;
        }
        let _ = fs::remove_file(tmp.path().join("stage1_driver/zed.manifest"));
        for entry in fs::read_dir(&x64_full)? {
            let p = entry?.path();
            if p.extension().is_some_and(|e| e == "zed") {
                let name = p.file_name().ok_or("missing x64_full filename")?;
                fs::copy(&p, tmp.path().join(name))?;
            }
        }
        let entry = tmp.path().join("_s1_scale_entry.zed");
        fs::write(
            &entry,
            r#"
import stage1_driver.classify.{bench_o1_classify_probe};
import stage1_driver.compiler.{bench_compile_source_elf_len};

run_compile_elf(src: Utf8String) -> int = bench_compile_source_elf_len(src);
run_o1_classify(k: int) -> int = bench_o1_classify_probe(k);
main() -> int = run_compile_elf("f0(x: int) -> int = x + 1;\n") + run_o1_classify(7);
"#,
        )?;
        let pkg_cfg = PackageConfig {
            syntax_mode: DotAssign,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&entry, &pkg_cfg)?;
        assert!(
            !ws.has_errors(),
            "workspace errors:\n{}",
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
        );
        let linked = link_workspace_to_source(&ws);
        let unit =
            compile_source_with_mode("s1_scale.zed", &linked, CompileConfig::default(), DotAssign)?;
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

    fn sym(&self, fn_name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing symbol `{fn_name}`").into())
    }
}

/// Builds a synthetic valid `DotAssign` `.zed` program with exactly `n` real functions (arithmetic,
/// `if`/`else`, `while` loop, and helper calls) strictly outside measured benchmark closures.
fn synth_n_fn_zed_source(n: usize) -> String {
    let mut out = String::with_capacity(n * 192);
    for i in 0..n {
        let _ = writeln!(
            out,
            "fn_{i}(x: int, y: int) -> int {{\n  base = if x > y then x * 3 + {i} else y * 2 + 1;\n  acc = loop {{\n    initial k = 0;\n    initial s = base;\n    while k < 4;\n    s' = s + k + 1;\n    k' = k + 1;\n    s\n  }};\n  acc + x - y\n}}\n"
        );
    }
    out
}

struct StrBenchFixture {
    ctx: RefCell<RtContext>,
    arg: RefCell<Option<OwnedWord>>,
    baseline_live: u64,
}

impl StrBenchFixture {
    fn new(n_fns: usize) -> Self {
        let src = synth_n_fn_zed_source(n_fns);
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let word = kernel_to_word(&mut ctx, &Value::Str(src)).ok();
        assert!(word.is_some(), "alloc source word failed");
        let baseline_live = ctx.heap.live_objects();
        Self {
            ctx: RefCell::new(ctx),
            arg: RefCell::new(word),
            baseline_live,
        }
    }
}

impl Drop for StrBenchFixture {
    fn drop(&mut self) {
        if let Some(w) = self.arg.borrow_mut().take() {
            let mut ctx = self.ctx.borrow_mut();
            let _ = ctx.heap.release(w);
            assert_eq!(
                ctx.heap.live_objects(),
                0,
                "StrBenchFixture leaked heap objects on drop"
            );
        }
    }
}

struct IntBenchFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl IntBenchFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

fn invoke_str_to_int(jit: &JitModule, sym: SymId, fx: &StrBenchFixture, min_val: i64) -> u64 {
    let mut ctx = fx.ctx.borrow_mut();
    let arg_guard = fx.arg.borrow();
    let Some(arg_w) = arg_guard.as_ref() else {
        return u64::MAX;
    };
    let refs = [arg_w];
    let res = jit.call_by_name_owned(sym, &mut ctx, &refs);
    assert!(res.is_ok(), "JIT stage1 compile call failed");
    if let Ok(out) = res {
        let val = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|w| w.as_word().as_int())
            .unwrap_or(i64::MIN);
        assert!(val >= min_val, "unexpected ELF length {val} < {min_val}");
        let rel = ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        let live = ctx.heap.live_objects();
        assert_eq!(
            live, fx.baseline_live,
            "heap leak during PMU scaling: live={live} != baseline={}",
            fx.baseline_live
        );
        black_box(val as u64 ^ live)
    } else {
        u64::MAX
    }
}

fn invoke_int(jit: &JitModule, sym: SymId, fx: &IntBenchFixture) -> u64 {
    let mut ctx = fx.ctx.borrow_mut();
    let refs = [&fx.arg];
    let res = jit.call_by_name_owned(sym, &mut ctx, &refs);
    assert!(res.is_ok(), "JIT O(1) probe failed");
    if let Ok(out) = res {
        let val = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|w| w.as_word().as_int())
            .unwrap_or(i64::MIN);
        assert!(val >= 0, "unexpected probe return {val}");
        let rel = ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        let live = ctx.heap.live_objects();
        assert_eq!(live, 0, "heap leak during O(1) PMU scaling");
        black_box(val as u64)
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
        "[r8_stage1_real_compiler_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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
fn r8_stage1_real_compiler_pmu_scaling_and_negative_controls() -> TestRes {
    let s1 = CompiledStage1Jit::build()?;

    // (a) Full end-to-end pure-Zed compile pipeline: `8 -> 64` functions (`.zed` -> lexer -> AstArena ->
    //     check -> Low-ZIR -> regalloc -> x86-64 codegen -> mop_verify -> ELF64 `.o`), `O(N)` linear!
    let sym_compile = s1.sym("run_compile_elf")?;
    let r_compile = check_scaling(
        "stage1_compile_source_to_elf64_8_to_64_fns",
        8,
        3,
        StrBenchFixture::new,
        |fx| invoke_str_to_int(&s1.jit, sym_compile, fx, 512),
    )?;
    r_compile.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_compile,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // (b) O(1) zero-allocation keyword + Low-ZIR opcode property lookup (`64 -> 512`, 256 calls/sample).
    let sym_o1 = s1.sym("run_o1_classify")?;
    let r_o1 = check_scaling(
        "stage1_o1_keyword_opcode_classify_64_to_512",
        64,
        3,
        IntBenchFixture::new,
        |fx| {
            let mut acc = 0u64;
            for _ in 0..256 {
                acc = acc.wrapping_add(invoke_int(&s1.jit, sym_o1, fx));
            }
            black_box(acc)
        },
    )?;
    assert_report(&r_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // (c) Fail-closed negative controls:
    //     1. `WorkLimitExceeded` on quadratic O(n^2) loop;
    //     2. `UnexpectedAllocation` on allocating compile report under `ExpectZero`;
    //     3. `SublinearLimitExceeded` on linear compile report under `Sublinear { max_ratio: 2.0 }`.
    let quad_err = check_scaling(
        "stage1_neg_ctrl_quadratic",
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
            eprintln!(
                "[r8_stage1_real_compiler_scaling] neg_ctrl WorkLimitExceeded caught: {ratio:.2}x"
            );
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    assert!(
        matches!(
            r_compile.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating stage1 compile workload must fail ExpectZero"
    );
    assert!(
        matches!(
            r_compile.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "linear stage1 compile workload must fail Sublinear(2.0)"
    );
    Ok(())
}
