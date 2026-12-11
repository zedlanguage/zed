//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for the compiled self-hosted
//! `zed/rt/libzed.zed` and `zed/compiler/clif_shim.zed` modules (`R8-01/zed-rt-port`).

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
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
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

struct CompiledUnitJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledUnitJit {
    fn compile(rel: &str) -> Result<Self, Box<dyn Error>> {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(rel);
        let src = fs::read_to_string(&path)?;
        let (linked, mode) = if src.contains("import libzed.") {
            let ws = load_workspace_from_file(&path, &PackageConfig::default())?;
            assert!(
                !ws.has_errors(),
                "workspace load errors in `{rel}`:\n{}",
                render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
            );
            let mut linked = link_workspace_to_source(&ws);
            if ws.syntax_mode == SyntaxMode::DotAssign {
                linked = linked
                    .replace("initial sum = 0;", "initial .sum = 0;")
                    .replace("initial digest = 17;", "initial .digest = 17;");
            }
            (linked, ws.syntax_mode)
        } else {
            let mode = if rel == "zed/rt/libzed.zed" {
                SyntaxMode::DotAssign
            } else {
                SyntaxMode::Legacy
            };
            (src, mode)
        };
        let unit = compile_source_with_mode(rel, &linked, CompileConfig::default(), mode)?;
        assert!(!unit.has_errors(), "compile errors in `{rel}`");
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

struct BenchFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl BenchFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

fn invoke_and_release(jit: &JitModule, sym: SymId, fx: &BenchFixture) -> u64 {
    let mut ctx = fx.ctx.borrow_mut();
    let refs = [&fx.arg];
    let res = jit.call_by_name_owned(sym, &mut ctx, &refs);
    assert!(res.is_ok(), "JIT bench call failed");
    if let Ok(out) = res {
        let tag = out.as_ref(&ctx.heap).map_or(u64::MAX, |w| w.tag());
        let rel = ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        let live = ctx.heap.live_objects();
        assert_eq!(live, 0, "heap leak during PMU scaling");
        black_box(tag ^ live)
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
        "[r8_zed_rt_port_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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
fn r8_zed_rt_port_pmu_scaling_and_negative_controls() -> TestRes {
    let libzed = CompiledUnitJit::compile("zed/rt/libzed.zed")?;
    let clif = CompiledUnitJit::compile("zed/compiler/clif_shim.zed")?;

    // 1. Self-hosted `libzed.zed`: O(N) Word/RC/rope/pvec/Z-set/cancel simulation (`MustAllocate`).
    let sym_lib_lin = libzed.sym("libzed_bench_sim_linear")?;
    let r_lib_lin = check_scaling(
        "r8_libzed_sim_linear_512_to_4096",
        512,
        3,
        BenchFixture::new,
        |fx| invoke_and_release(&libzed.jit, sym_lib_lin, fx),
    )?;
    r_lib_lin.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_lib_lin,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 2. Self-hosted `libzed.zed`: O(N) allocating `RtWord` batch construction (`MustAllocate`).
    let sym_lib_alloc = libzed.sym("libzed_bench_word_batch")?;
    let r_lib_alloc = check_scaling(
        "r8_libzed_word_batch_256_to_2048",
        256,
        3,
        BenchFixture::new,
        |fx| invoke_and_release(&libzed.jit, sym_lib_alloc, fx),
    )?;
    r_lib_alloc.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_lib_alloc,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 3. Self-hosted `libzed.zed`: O(1) zero-alloc runtime tag/tail/PAM check (`ExpectZero`).
    let sym_lib_o1 = libzed.sym("libzed_bench_o1_check")?;
    let r_lib_o1 = check_scaling(
        "r8_libzed_o1_check_1024_to_8192",
        1_024,
        3,
        BenchFixture::new,
        |fx| {
            let mut acc = 0u64;
            for _ in 0..256 {
                acc = acc.wrapping_add(invoke_and_release(&libzed.jit, sym_lib_o1, fx));
            }
            black_box(acc)
        },
    )?;
    assert_report(&r_lib_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 4. Self-hosted `clif_shim.zed`: O(N) CLIF command stream serializer (`MustAllocate`).
    let sym_clif_lin = clif.sym("clif_bench_serialize_linear")?;
    let r_clif_lin = check_scaling(
        "r8_clif_serialize_linear_512_to_4096",
        512,
        3,
        BenchFixture::new,
        |fx| invoke_and_release(&clif.jit, sym_clif_lin, fx),
    )?;
    r_clif_lin.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_clif_lin,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 5. Self-hosted `clif_shim.zed`: O(N) allocating `[ClifCmd]` command buffer (`MustAllocate`).
    let sym_clif_alloc = clif.sym("clif_bench_cmd_buffer")?;
    let r_clif_alloc = check_scaling(
        "r8_clif_cmd_buffer_256_to_2048",
        256,
        3,
        BenchFixture::new,
        |fx| invoke_and_release(&clif.jit, sym_clif_alloc, fx),
    )?;
    r_clif_alloc.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_clif_alloc,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 6. Self-hosted `clif_shim.zed`: O(1) zero-alloc ABI & `zed_rt_*` manifest lookup (`ExpectZero`).
    //    Uses multiple of 20 (`1000 -> 8000`) so both endpoints exercise the same manifest dispatch branch.
    let sym_clif_o1 = clif.sym("clif_bench_o1_manifest_lookup")?;
    let r_clif_o1 = check_scaling(
        "r8_clif_o1_manifest_lookup_1000_to_8000",
        1_000,
        3,
        BenchFixture::new,
        |fx| {
            let mut acc = 0u64;
            for _ in 0..256 {
                acc = acc.wrapping_add(invoke_and_release(&clif.jit, sym_clif_o1, fx));
            }
            black_box(acc)
        },
    )?;
    assert_report(&r_clif_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 7. Negative controls: prove both quadratic work and unexpected allocation are caught.
    let quad_err = check_scaling(
        "r8_rt_port_neg_ctrl_quadratic",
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
            eprintln!("[r8_zed_rt_port_scaling] negative_control_quadratic rejected: {ratio:.2}x");
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    assert!(
        matches!(
            r_clif_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating workload must fail ExpectZero"
    );
    Ok(())
}
