//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions` and
//! `CountingAllocator`) and negative controls for the Full Pure-Zed ARM64 Native Backend
//! (`zed/backend/arm64_full/`, `R9-02c/pure-zed-be`).
//!
//! Pre-compiles JIT modules and pre-builds CFG fixtures strictly outside measured closures
//! (`live_objects() == 0`) and verifies:
//! 1. Computed ARMv8-A instruction encoding + exact decoding round-trip (`1x -> 8x`, `<= 9.0x`).
//! 2. Full Wimmer–Franz regalloc + 2-pass CFG lowering + `MOp` `Meets` + ELF64 & Mach-O 64
//!    object emission (`1x -> 8x`, `<= 9.0x` work and bytes, proving `<= O(n log n)`).
//! 3. `O(1)` zero-allocation ISA tier & `@cryptosafe` ARMv8.4-DIT whitelist probe
//!    (`<= 1.5x`, `ExpectZero` `0 -> 0 B`).
//! 4. Negative controls (`black_box`-guarded quadratic workload -> `WorkLimitExceeded`,
//!    allocating closure on `ExpectZero` -> `UnexpectedAllocation`, linear on `Sublinear`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;

struct Arm64BenchJit {
    jit: JitModule,
    sym_enc_dec: SymId,
    sym_build_cfg: SymId,
    sym_build_dia: SymId,
    sym_build_comb: SymId,
    sym_val_dag: SymId,
    sym_lower_emit: SymId,
    sym_o1_dit: SymId,
}

fn compile_bench_jit() -> Result<Arm64BenchJit, Box<dyn Error>> {
    let entry = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("zed/backend/arm64_full/lib.zed");
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(
        "r9_arm64_full_scaling.zed",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "bench JIT compile failed:\n{}",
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
    let sym = |name: &str| -> Result<SymId, Box<dyn Error>> {
        unit.interner
            .get(name)
            .ok_or_else(|| format!("missing JIT symbol `{name}`").into())
    };
    Ok(Arm64BenchJit {
        jit,
        sym_enc_dec: sym("bench_encode_decode")?,
        sym_build_cfg: sym("bench_build_cfg")?,
        sym_build_dia: sym("bench_build_diamond_cfg")?,
        sym_build_comb: sym("bench_build_comb_cfg")?,
        sym_val_dag: sym("bench_validate_dag_cfg")?,
        sym_lower_emit: sym("bench_lower_and_emit")?,
        sym_o1_dit: sym("bench_o1_isa_dit")?,
    })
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

struct CfgFixture {
    ctx: RefCell<RtContext>,
    fn_word: Option<OwnedWord>,
    n: usize,
}

impl Drop for CfgFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        if let Some(w) = self.fn_word.take() {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(ctx.heap.live_objects(), 0, "CfgFixture leak");
    }
}

fn call_i64(jit: &JitModule, sym: SymId, ctx: &mut RtContext, args: &[&OwnedWord]) -> i64 {
    let Ok(out) = jit.call_by_name_owned(sym, ctx, args) else {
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

fn verify_report(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_pure_zed_be_arm64_full_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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
fn arm64_full_encode_decode_linear_pmu_scaling() -> BenchRes {
    let b = compile_bench_jit()?;
    let rep = check_scaling(
        "arm64_full_encode_decode_128_to_1024",
        128,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let v = call_i64(&b.jit, b.sym_enc_dec, &mut ctx, &[&fx.arg]);
            assert!(v >= 128, "unexpected roundtrip count {v}");
            black_box(v)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    verify_report(
        &rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn arm64_full_regalloc_lower_and_dual_obj_emit_pmu_scaling() -> BenchRes {
    let b = compile_bench_jit()?;
    let rep = check_scaling(
        "arm64_full_cfg_lower_meets_elf_macho_48_to_384",
        48,
        3,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let nw = OwnedWord::int(n as i64);
            let fn_word = b
                .jit
                .call_by_name_owned(b.sym_build_cfg, &mut ctx, &[&nw])
                .ok();
            assert!(fn_word.is_some());
            CfgFixture {
                ctx: RefCell::new(ctx),
                fn_word,
                n,
            }
        },
        |fx| {
            if let Some(fw) = fx.fn_word.as_ref() {
                let mut ctx = fx.ctx.borrow_mut();
                let sz = call_i64(&b.jit, b.sym_lower_emit, &mut ctx, &[fw]);
                assert!(sz > (fx.n as i64) * 8, "unexpected emitted size {sz}");
                black_box(sz);
            }
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    verify_report(
        &rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

fn run_dom_dag_bench(b: &Arm64BenchJit, name: &str, build_sym: SymId, min_blocks: i64) -> BenchRes {
    let rep = check_scaling(
        name,
        64,
        3,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let nw = OwnedWord::int(n as i64);
            let fn_word = b.jit.call_by_name_owned(build_sym, &mut ctx, &[&nw]).ok();
            assert!(fn_word.is_some());
            CfgFixture {
                ctx: RefCell::new(ctx),
                fn_word,
                n,
            }
        },
        |fx| {
            if let Some(fw) = fx.fn_word.as_ref() {
                let mut ctx = fx.ctx.borrow_mut();
                let nb = call_i64(&b.jit, b.sym_val_dag, &mut ctx, &[fw]);
                assert!(nb >= min_blocks, "unexpected dom DAG blocks {nb}");
                black_box(nb);
            }
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    // O((B + E) log B) Lengauer-Tarjan dominators stay strictly below HARD_LIMIT_RATIO (< 10.5x)
    // on worst-case diamond-ladder and comb DAGs where Cooper-Harvey-Kennedy blows up to ~40x.
    verify_report(
        &rep,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn arm64_full_lengauer_tarjan_diamond_and_comb_dag_pmu_scaling() -> BenchRes {
    let b = compile_bench_jit()?;
    run_dom_dag_bench(
        &b,
        "arm64_full_ir_dom_diamond_ladder_64_to_512",
        b.sym_build_dia,
        195,
    )?;
    run_dom_dag_bench(
        &b,
        "arm64_full_ir_dom_comb_dag_64_to_512",
        b.sym_build_comb,
        130,
    )
}

#[test]
fn arm64_full_o1_isa_tier_and_dit_whitelist_zero_alloc_scaling() -> BenchRes {
    let b = compile_bench_jit()?;
    let rep = check_scaling(
        "arm64_full_o1_isa_dit_probe_1520_to_12160",
        1_520,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let mut acc = 0_i64;
            for _ in 0..256 {
                acc = acc.wrapping_add(call_i64(&b.jit, b.sym_o1_dit, &mut ctx, &[&fx.arg]));
            }
            black_box(acc)
        },
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    verify_report(&rep, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)
}

#[test]
fn arm64_full_scaling_negative_controls_fail_closed() -> BenchRes {
    // 1. Quadratic `O(n^2)` workload must fail with `WorkLimitExceeded`.
    let quad = check_scaling(
        "arm64_full_neg_ctrl_quadratic",
        96,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(black_box(a).wrapping_mul(black_box(b)));
                }
            }
            black_box(acc)
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(ratio >= HARD_LIMIT_RATIO, "expected >= {HARD_LIMIT_RATIO}x");
            eprintln!("[r9_pure_zed_be_arm64_full_scaling] neg_ctrl_quadratic caught: {ratio:.2}x");
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // 2. Allocating closure must fail `BytesExpectation::ExpectZero`.
    let alloc_rep = check_scaling(
        "arm64_full_neg_ctrl_alloc",
        32,
        5,
        |n| n,
        |&n| {
            let v = vec![black_box(7u64); n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Linear workload must fail `WorkExpectation::Sublinear`.
    let lin_rep = check_scaling(
        "arm64_full_neg_ctrl_sublinear",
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
