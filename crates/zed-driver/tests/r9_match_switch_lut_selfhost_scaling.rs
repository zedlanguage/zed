#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for `R9-04b/match-switch-lut-selfhost`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Pre-compiles JIT modules and fixtures outside measured closures (`live_objects() == 0`)
//! and proves:
//! 1. `O(1)` (`<= 1.5x`, `0 -> 0 B` `ExpectZero`) dense `.rodata` LUT & jump-table dispatch
//!    (`K = 32 -> 256` arms, last arm).
//! 2. `O(log K)` (`<= 2.0x`, `0 -> 0 B` `ExpectZero`) iterative balanced sparse binary
//!    search (`K = 32 -> 256` arms, `k = i * 100_000`, last arm).
//! 3. Linear `O(K)` (`<= 9.0x` preferred work & bytes, `MustAllocate`) end-to-end pure-Zed
//!    switch planning + x86-64/Wasm encoding (`K = 64 -> 512` arms).
//! 4. All `3/3` negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`,
//!    `SublinearLimitExceeded`).

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const DISPATCH_ITERS: usize = 64;

struct CompiledSwitchJit {
    jit: JitModule,
    be_jit: JitModule,
    build_lut_in: SymId,
    plan_dense_lut: SymId,
    plan_dense_jt: SymId,
    plan_sparse_bs: SymId,
    probe_plan_ok: SymId,
    probe_lut_o1: SymId,
    probe_jt_o1: SymId,
    probe_bs_ologk: SymId,
    build_lut_tbl: SymId,
    probe_emit_3backends: SymId,
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn detect_external_mode(src: &str) -> SyntaxMode {
    let mut i = Interner::new();
    let p = parse_module_with_mode(FileId(0), src, &mut i, SyntaxMode::DotAssign);
    if p.errors.is_empty() && !src.contains("\n    local ") && !src.contains("\n  local ") {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    }
}

fn compile_switch_bench_jit() -> Result<CompiledSwitchJit, Box<dyn Error>> {
    let entry = repo_root().join("zed/compiler/match_switch.zed");
    let ext_mode = detect_external_mode(&fs::read_to_string(&entry)?);
    let ws = load_workspace_from_file(
        &entry,
        &PackageConfig {
            syntax_mode: ext_mode,
            ..PackageConfig::default()
        },
    )?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    let comp_src = format!("{}\n\nmain() -> int = 0;\n", link_workspace_to_source(&ws));
    let unit = compile_source_with_mode(
        "ms_bench_jit_comp",
        &comp_src,
        CompileConfig::default(),
        ws.syntax_mode,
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
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let x64_src = fs::read_to_string(repo_root().join("zed/backend/x64/switch_lut.zed"))?;
    let arm64_src = fs::read_to_string(repo_root().join("zed/backend/arm64/switch_lut.zed"))?;
    let wasm_src = fs::read_to_string(repo_root().join("zed/backend/wasm/switch_br_table.zed"))?;
    let suffix = r#"
ms_bench_build_lut_table(k: int) -> [int] =
    loop i { while i < k; initial .o: [int] = []; o' = o.push(i * 7 + 3); }.o;
ms_probe_emit_3backends(tbl: [int]) -> int = {
    x = x64_emit_rodata_lut_fn(0, tbl, -1, -1);
    a = arm64_emit_rodata_lut_fn(0, tbl, -1, -1);
    w = wasm_emit_rodata_lut_module(0, tbl, [], -1, -1);
    x.len + a.len + w.len
};
main() -> int = 0;
"#;
    let be_combined = format!("{x64_src}\n\n{arm64_src}\n\n{wasm_src}\n\n{suffix}");
    let be_unit = compile_source_with_mode(
        "ms_bench_jit_be",
        &be_combined,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !be_unit.has_errors(),
        "bench backend JIT compile failed:\n{}",
        be_unit.render_diagnostics(DiagFormat::Plain)
    );
    let be_res = be_unit.residual().ok_or("missing backend residual ZIR")?;
    let be_jit = JitModule::compile(
        &be_res.residual_module,
        &be_res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: be_unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let sym = |name: &str| -> Result<SymId, Box<dyn Error>> {
        unit.interner
            .get(name)
            .ok_or_else(|| format!("missing JIT symbol `{name}`").into())
    };
    let be_sym = |name: &str| -> Result<SymId, Box<dyn Error>> {
        be_unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing backend JIT symbol `{name}`").into())
    };
    Ok(CompiledSwitchJit {
        jit,
        be_jit,
        build_lut_in: sym("ms_bench_build_dense_lut_input")?,
        plan_dense_lut: sym("ms_bench_plan_dense_lut")?,
        plan_dense_jt: sym("ms_bench_plan_dense_jt")?,
        plan_sparse_bs: sym("ms_bench_plan_sparse_bsearch")?,
        probe_plan_ok: sym("ms_probe_plan_ok")?,
        probe_lut_o1: sym("ms_probe_lut_o1")?,
        probe_jt_o1: sym("ms_probe_jt_o1")?,
        probe_bs_ologk: sym("ms_probe_bsearch_ologk")?,
        build_lut_tbl: be_sym("ms_bench_build_lut_table")?,
        probe_emit_3backends: be_sym("ms_probe_emit_3backends")?,
    })
}

struct PlanFixture {
    ctx: RefCell<RtContext>,
    plan_word: Option<OwnedWord>,
    key_word: OwnedWord,
    expected: i64,
}

impl Drop for PlanFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        if let Some(w) = self.plan_word.take() {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(ctx.heap.live_objects(), 0, "PlanFixture leaked RtHeap");
    }
}

struct InputFixture {
    ctx: RefCell<RtContext>,
    input_word: Option<OwnedWord>,
}

impl Drop for InputFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        if let Some(w) = self.input_word.take() {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(ctx.heap.live_objects(), 0, "InputFixture leaked RtHeap");
    }
}

fn call_i64(jit: &JitModule, sym: SymId, ctx: &mut RtContext, args: &[&OwnedWord]) -> i64 {
    let Ok(out) = jit.call_by_name_owned(sym, ctx, args) else {
        return -999;
    };
    let val = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_int())
        .unwrap_or(-999);
    let _ = ctx.heap.release(out);
    val
}

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[r9_match_switch_lut_selfhost_scaling] {}: metric={:?} work={:.2}x ({}->{}) \
         bytes={:?} ({:?}->{:?})",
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

#[test]
fn scaling_selfhost_rodata_lut_and_jt_dispatch_o1_zero_alloc() -> BenchRes {
    let bench = compile_switch_bench_jit()?;
    for (name, build_sym, probe_sym, expect_fn) in [
        (
            "r9_selfhost_rodata_lut_o1_32_to_256",
            bench.plan_dense_lut,
            bench.probe_lut_o1,
            (|n: usize| ((n - 1) * 7 + 3) as i64) as fn(usize) -> i64,
        ),
        (
            "r9_selfhost_jump_table_o1_32_to_256",
            bench.plan_dense_jt,
            bench.probe_jt_o1,
            (|n: usize| (n - 1) as i64) as fn(usize) -> i64,
        ),
    ] {
        let rep = check_scaling(
            name,
            32,
            7,
            |n| {
                let mut ctx = RtContext::default();
                let nw = OwnedWord::int(n as i64);
                let plan_word = bench
                    .jit
                    .call_by_name_owned(build_sym, &mut ctx, &[&nw])
                    .ok();
                assert!(plan_word.is_some());
                PlanFixture {
                    ctx: RefCell::new(ctx),
                    plan_word,
                    key_word: OwnedWord::int((n - 1) as i64),
                    expected: expect_fn(n),
                }
            },
            |fx| {
                if let Some(pw) = fx.plan_word.as_ref() {
                    let mut ctx = fx.ctx.borrow_mut();
                    let mut acc = 0i64;
                    for _ in 0..DISPATCH_ITERS {
                        let v = call_i64(&bench.jit, probe_sym, &mut ctx, &[pw, &fx.key_word]);
                        assert_eq!(v, fx.expected);
                        acc = acc.wrapping_add(v);
                    }
                    black_box(acc);
                }
            },
        )?;
        log_rep(&rep);
        rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
    }
    Ok(())
}

#[test]
fn scaling_selfhost_sparse_bsearch_ologk_zero_alloc() -> BenchRes {
    let bench = compile_switch_bench_jit()?;
    let rep = check_scaling(
        "r9_selfhost_sparse_bsearch_ologk_32_to_256",
        32,
        7,
        |n| {
            let mut ctx = RtContext::default();
            let nw = OwnedWord::int(n as i64);
            let plan_word = bench
                .jit
                .call_by_name_owned(bench.plan_sparse_bs, &mut ctx, &[&nw])
                .ok();
            assert!(plan_word.is_some());
            PlanFixture {
                ctx: RefCell::new(ctx),
                plan_word,
                key_word: OwnedWord::int(((n - 1) as i64) * 100_000),
                expected: (n - 1) as i64,
            }
        },
        |fx| {
            if let Some(pw) = fx.plan_word.as_ref() {
                let mut ctx = fx.ctx.borrow_mut();
                let mut acc = 0i64;
                for _ in 0..DISPATCH_ITERS {
                    let v = call_i64(
                        &bench.jit,
                        bench.probe_bs_ologk,
                        &mut ctx,
                        &[pw, &fx.key_word],
                    );
                    assert_eq!(v, fx.expected);
                    acc = acc.wrapping_add(v);
                }
                black_box(acc);
            }
        },
    )?;
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn scaling_selfhost_plan_and_emit_linear() -> BenchRes {
    let bench = compile_switch_bench_jit()?;
    for (name, jit, build_sym, probe_sym) in [
        (
            "r9_selfhost_switch_plan_linear_64_to_512",
            &bench.jit,
            bench.build_lut_in,
            bench.probe_plan_ok,
        ),
        (
            "r9_selfhost_switch_emit_3backends_linear_64_to_512",
            &bench.be_jit,
            bench.build_lut_tbl,
            bench.probe_emit_3backends,
        ),
    ] {
        let rep = check_scaling(
            name,
            64,
            5,
            |n| {
                let mut ctx = RtContext::default();
                let nw = OwnedWord::int(n as i64);
                let input_word = jit.call_by_name_owned(build_sym, &mut ctx, &[&nw]).ok();
                assert!(input_word.is_some());
                InputFixture {
                    ctx: RefCell::new(ctx),
                    input_word,
                }
            },
            |fx| {
                if let Some(iw) = fx.input_word.as_ref() {
                    let mut ctx = fx.ctx.borrow_mut();
                    let v = call_i64(jit, probe_sym, &mut ctx, &[iw]);
                    assert!(v > 0);
                    black_box(v);
                }
            },
        )?;
        log_rep(&rep);
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(
            !rep.above_preferred && rep.work_ratio <= PREFERRED_RATIO,
            "{name} work exceeded {PREFERRED_RATIO:.1}x: {:.2}x",
            rep.work_ratio
        );
        assert!(
            rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
            "{name} bytes exceeded {PREFERRED_RATIO:.1}x: {:?}",
            rep.bytes_ratio
        );
    }
    Ok(())
}

#[test]
fn scaling_selfhost_switch_negative_controls() -> BenchRes {
    // 1. Quadratic `O(N^2)` work MUST fail `check_scaling` (`WorkLimitExceeded`).
    let quad = check_scaling(
        "neg_ctrl_ms_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(sum)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 2. Unexpected heap allocation MUST fail `BytesExpectation::ExpectZero`.
    let alloc = check_scaling(
        "neg_ctrl_ms_alloc",
        16,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Linear scan MUST fail `O(1)` (`<= 1.5x`) and `O(log K)` (`<= 2.0x`).
    let lin = check_scaling(
        "neg_ctrl_ms_linear_on_sublinear",
        512,
        3,
        |n| vec![1u64; n],
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                acc = acc.wrapping_add(x);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    assert!(matches!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
