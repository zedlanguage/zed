#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for the self-hosted pure-Zed
//! default-local / dot-exposed compiler mirror
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Pre-compiles JIT modules and fixtures outside measured closures (`live_objects() == 0`)
//! and proves:
//! 1. `O(1)` (`<= 1.5x`, `0 -> 0 B` `ExpectZero`) diagnostic metadata lookup
//!    (`da_diag_meta_o1`, `N = 16 -> 128`).
//! 2. Linear `O(N)` (`<= 9.0x` preferred work & bytes, `MustAllocate`) end-to-end
//!    parse + check + canonical format on `N = 16 -> 128` dot-exposed block statements.
//! 3. Linear `O(N)` (`<= 9.0x` preferred work & bytes, `MustAllocate`) parse + check
//!    + format on `N = 16 -> 128` brace-less `if..then..else` chains.
//! 4. Linear `O(N)` (`<= 9.0x` preferred work & bytes, `MustAllocate`) `N = 16 -> 128`
//!    loop single-mutation lattice & `N = 32 -> 256` iterative `W_UNUSED_VALUE` pass.
//! 5. All `3/3` negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`,
//!    `SublinearLimitExceeded`).

use std::cell::RefCell;
use std::error::Error;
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
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct CompiledDaBenchJit {
    jit: JitModule,
    build_block: SymId,
    build_if_chain: SymId,
    build_loop: SymId,
    build_unused: SymId,
    probe_block: SymId,
    probe_if: SymId,
    probe_loop: SymId,
    probe_unused: SymId,
    probe_meta_o1: SymId,
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn compile_bench_jit() -> Result<CompiledDaBenchJit, Box<dyn Error>> {
    let entry = repo_root().join("zed/compiler/dot_assign.zed");
    let dot_pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &dot_pkg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    let suffix = r#"
da_probe_block(src: [int]) -> int = {
    c = da_compile_and_check(src, true);
    f = da_format_source(src);
    c.exposed_count + f.out.len
};
da_probe_if(src: [int]) -> int = {
    c = da_compile_and_check(src, true);
    f = da_format_source(src);
    c.error_count + f.out.len
};
da_probe_loop(src: [int]) -> int = {
    c = da_compile_and_check(src, true);
    c.error_count + c.warn_count
};
da_probe_unused(src: [int]) -> int = da_compile_and_check(src, false).warn_count;
da_probe_meta_o1(code: int) -> int = da_diag_meta_o1(code);
main() -> int = 0;
"#;
    let combined = format!("{}\n\n{suffix}", link_workspace_to_source(&ws));
    let unit = compile_source_with_mode(
        "da_bench_jit",
        &combined,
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
    Ok(CompiledDaBenchJit {
        jit,
        build_block: sym("da_bench_build_block_src")?,
        build_if_chain: sym("da_bench_build_if_chain_src")?,
        build_loop: sym("da_bench_build_loop_src")?,
        build_unused: sym("da_bench_build_unused_src")?,
        probe_block: sym("da_probe_block")?,
        probe_if: sym("da_probe_if")?,
        probe_loop: sym("da_probe_loop")?,
        probe_unused: sym("da_probe_unused")?,
        probe_meta_o1: sym("da_probe_meta_o1")?,
    })
}

struct SrcFixture {
    ctx: RefCell<RtContext>,
    src_word: Option<OwnedWord>,
    n: usize,
}

impl Drop for SrcFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        if let Some(w) = self.src_word.take() {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(ctx.heap.live_objects(), 0, "SrcFixture leaked RtHeap");
    }
}

struct MetaFixture {
    ctx: RefCell<RtContext>,
    key_word: OwnedWord,
}

impl Drop for MetaFixture {
    fn drop(&mut self) {
        assert_eq!(
            self.ctx.get_mut().heap.live_objects(),
            0,
            "MetaFixture leaked RtHeap"
        );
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
        "[r9_dot_assign_selfhost_scaling] {}: metric={:?} work={:.2}x ({}->{}) \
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

fn run_linear_probe(
    jit: &JitModule,
    name: &str,
    base_n: usize,
    build_sym: SymId,
    probe_sym: SymId,
    check_val: fn(i64, usize) -> bool,
) -> BenchRes {
    let rep = check_scaling(
        name,
        base_n,
        5,
        |n| {
            let mut ctx = RtContext::default();
            let nw = OwnedWord::int(n as i64);
            let src_word = jit.call_by_name_owned(build_sym, &mut ctx, &[&nw]).ok();
            assert!(src_word.is_some());
            SrcFixture {
                ctx: RefCell::new(ctx),
                src_word,
                n,
            }
        },
        |fx| {
            if let Some(sw) = fx.src_word.as_ref() {
                let mut ctx = fx.ctx.borrow_mut();
                let v = call_i64(jit, probe_sym, &mut ctx, &[sw]);
                assert!(
                    check_val(v, fx.n),
                    "[{name}] unexpected probe result {v} for n={}",
                    fx.n
                );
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
    Ok(())
}

#[test]
fn selfhost_dot_assign_o1_diag_lookup_zero_alloc() -> BenchRes {
    let b = compile_bench_jit()?;
    let rep = check_scaling(
        "da_selfhost_diag_meta_o1_16_to_128",
        16,
        7,
        |n| MetaFixture {
            ctx: RefCell::new(RtContext::default()),
            key_word: OwnedWord::int(((n % 20) + 1) as i64),
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let mut acc = 0_i64;
            for _ in 0..64 {
                acc =
                    acc.wrapping_add(call_i64(&b.jit, b.probe_meta_o1, &mut ctx, &[&fx.key_word]));
            }
            black_box(acc);
        },
    )?;
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn selfhost_dot_assign_block_if_loop_and_unused_linear() -> BenchRes {
    let b = compile_bench_jit()?;
    run_linear_probe(
        &b.jit,
        "da_selfhost_block_parse_check_format_16_to_128",
        16,
        b.build_block,
        b.probe_block,
        |v, n| v > n as i64,
    )?;
    run_linear_probe(
        &b.jit,
        "da_selfhost_if_then_else_chain_16_to_128",
        16,
        b.build_if_chain,
        b.probe_if,
        |v, _| v > 0,
    )?;
    run_linear_probe(
        &b.jit,
        "da_selfhost_loop_single_write_lattice_16_to_128",
        16,
        b.build_loop,
        b.probe_loop,
        |v, _| v == 0,
    )?;
    run_linear_probe(
        &b.jit,
        "da_selfhost_unused_value_pass_32_to_256",
        32,
        b.build_unused,
        b.probe_unused,
        |v, n| v == n as i64,
    )
}

#[test]
fn selfhost_dot_assign_negative_controls_prove_checks_fail() -> BenchRes {
    let quad = check_scaling(
        "neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let unexp = check_scaling(
        "neg_unexpected_alloc",
        32,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = vec![1; n];
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        unexp.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let sub = check_scaling(
        "neg_sublinear_violation",
        512,
        5,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..(n as u64) {
                s = s.wrapping_add(black_box(i));
            }
            black_box(s);
        },
    )?;
    assert!(matches!(
        sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
