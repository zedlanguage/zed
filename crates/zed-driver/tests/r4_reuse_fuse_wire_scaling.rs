//! Hardware-PMU `1x -> 8x` scaling verification and negative controls for the
//! wired `R4-02b` middle-end pass (`reuse-opt`, Value-Hole TRMC, `rec-fuse`)
//! and `iter-drop` (`EXIT-nofree` + zero-alloc intrusive `DropQueue`).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features -p zed-driver --test r4_reuse_fuse_wire_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel, rt_cli::finish_owned_exit_reclaim};
use zed_driver::middle_end::reuse_fuse_pass::run_reuse_fuse_pass;
use zed_driver::{
    CompileConfig, DiagFormat, ExitReclaimPolicy, MiddleEndLevel, SyntaxMode,
    compile_source_with_mode,
};
use zed_intern::Interner;
use zed_rt::{OwnedWord, ResourceFinalizerRegistry, RtContext};
use zed_zir::{FuncId, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_WORK_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct PreparedModule {
    module: ZirModule,
    interner: Interner,
}

fn build_scaled_reuse_fuse_program(n: usize) -> String {
    let mut src = String::with_capacity(n * 220 + 512);
    src.push_str(
        "type IntList = #nil | (int, IntList);\n\
         build_list(n: int) -> IntList = if n <= 0 { #nil } else { (n, build_list(n - 1)) };\n\
         map_list(xs: IntList) -> IntList = match xs { #nil -> #nil, (hd, tl) -> (hd * 3 + 1, map_list(tl)) };\n\
         sum_list(xs: IntList, acc: int) -> int = match xs { #nil -> acc, (hd, tl) -> sum_list(tl, acc + hd) };\n",
    );
    for i in 0..n {
        let _ = writeln!(
            src,
            "pipe_{i}(k: int) -> int = {{ local xs = build_list(k); sum_list(xs, {i}) }};"
        );
    }
    src.push_str("main() -> int = pipe_0(4);\n");
    src
}

fn prepare_unopt_module(n: usize) -> Result<PreparedModule, Box<dyn Error>> {
    let src = build_scaled_reuse_fuse_program(n);
    let unit = compile_source_with_mode(
        "r4_rf_bench.zed",
        &src,
        CompileConfig::at(MiddleEndLevel::Off),
        SyntaxMode::Legacy,
    )?;
    assert!(
        !unit.has_errors(),
        "bench compile error:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let mut module = unit
        .residual()
        .ok_or("missing residual module")?
        .residual_module
        .clone();
    module.ddg_ranks.clear();
    Ok(PreparedModule {
        module,
        interner: unit.interner,
    })
}

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r4_reuse_fuse_wire_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn r4_reuse_fuse_pass_16_to_128_funcs_pmu_scaling() -> BenchRes {
    let small = prepare_unopt_module(16)?;
    let large = prepare_unopt_module(128)?;

    let out_s = run_reuse_fuse_pass(&small.module, &small.interner)?;
    let out_l = run_reuse_fuse_pass(&large.module, &large.interner)?;
    assert!(
        out_s.stats.rec_fusions_verified >= 16 && out_l.stats.rec_fusions_verified >= 128,
        "expected linear rec_fusions_verified scaling: {:?} -> {:?}",
        out_s.stats,
        out_l.stats
    );
    assert!(out_s.stats.trmc_lowered >= 2 && out_l.stats.trmc_lowered >= 2);

    let rep = check_scaling(
        "r4_reuse_fuse_pass_16_to_128_funcs",
        16,
        3,
        |n| n == 128,
        |&is_large| {
            let p = if is_large { &large } else { &small };
            let res = run_reuse_fuse_pass(black_box(&p.module), &p.interner);
            assert!(res.is_ok(), "run_reuse_fuse_pass failed");
            black_box(res)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn r4_reuse_fuse_cryptosafe_isolation_fast_path_o1_zero_alloc() -> BenchRes {
    let mut small = prepare_unopt_module(16)?;
    let mut large = prepare_unopt_module(128)?;
    small.module.cryptosafe_funcs.push(FuncId(0));
    large.module.cryptosafe_funcs.push(FuncId(0));

    let rep = check_scaling(
        "r4_reuse_fuse_cryptosafe_skip_o1",
        16,
        7,
        |n| n == 128,
        |&is_large| {
            let p = if is_large { &large } else { &small };
            let out = run_reuse_fuse_pass(black_box(&p.module), &p.interner);
            assert!(
                out.as_ref()
                    .is_ok_and(|o| o.stats.skipped_isolated && o.replaced.is_none()),
                "expected O(1) @cryptosafe skip"
            );
            black_box(out)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )
}

struct ReuseLoopFixture {
    n: i64,
    ctx: RtContext,
    produced: Vec<OwnedWord>,
}

impl Drop for ReuseLoopFixture {
    fn drop(&mut self) {
        for w in self.produced.drain(..) {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

#[test]
fn r4_reuse_fuse_inplace_tuple_loop_o1_heap_bytes_pmu_scaling() -> BenchRes {
    let src = r#"
step_pair(t: int, n: int, acc: (int, int)) -> (int, int) =
    if t < n {
        step_pair(t + 1, n, (acc[0] + 1, acc[1] + acc[0]))
    } else {
        acc
    };

run_pair(n: int) -> (int, int) = step_pair(0, n, (0, 1));

main() -> (int, int) = run_pair(4);
"#;
    let unit = compile_source_with_mode(
        "r4_reuse_loop.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::Legacy,
    )?;
    assert!(!unit.has_errors());
    assert!(
        unit.middle_end.ok_or("missing report")?.reuse_tokens_paired >= 1,
        "expected Perceus TryReuse pairing on run_pair"
    );
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let sym = unit.interner.get("run_pair").ok_or("missing run_pair")?;

    let rep = check_scaling(
        "r4_reuse_fuse_inplace_tuple_loop_1k_to_8k",
        1_000,
        3,
        |n| {
            RefCell::new(ReuseLoopFixture {
                n: n as i64,
                ctx: RtContext::default(),
                produced: Vec::with_capacity(8),
            })
        },
        |cell| {
            let mut g = cell.borrow_mut();
            let ReuseLoopFixture { n, ctx, produced } = &mut *g;
            let arg = OwnedWord::int(black_box(*n));
            let out = jit
                .call_by_name_owned(sym, ctx, &[&arg])
                .expect("run_pair JIT call");
            assert!(ctx.heap.stats().total_reuses >= (*n as u64).saturating_sub(2));
            produced.push(out);
            black_box(produced.len())
        },
    )?;
    // 1x -> 8x iterations run in linear work (`<= 9.0x`), while heap allocation stays O(1)
    // constant (`~1.00x <= 1.5x`) because every iteration reuses the unique tuple in place!
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        O1_WORK_CAP,
    )
}

struct ChainExitFixture {
    ctx: RtContext,
    roots: Vec<OwnedWord>,
    reg: ResourceFinalizerRegistry<()>,
}

impl ChainExitFixture {
    fn build(n: usize) -> Self {
        let mut ctx = RtContext::default();
        let mut root = OwnedWord::atom(0);
        for i in 1..=(n as i64) {
            let val = OwnedWord::int(i);
            let Ok(next) = ctx.heap.alloc_tuple_owned(&[&val, &root]) else {
                unreachable!("alloc chain tuple failed");
            };
            assert!(ctx.heap.release(root).is_ok());
            root = next;
        }
        assert_eq!(ctx.heap.live_objects(), n as u64);
        Self {
            ctx,
            roots: vec![root],
            reg: ResourceFinalizerRegistry::new(),
        }
    }
}

impl Drop for ChainExitFixture {
    fn drop(&mut self) {
        for w in self.roots.drain(..) {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

#[test]
fn r4_reuse_fuse_exit_nofree_o1_and_100k_intrusive_drop_zero_alloc_pmu_scaling() -> BenchRes {
    // 1. `ExitReclaimPolicy::ExitNoFreePure` skips pure heap walking in O(1) work (`<= 1.5x`)
    //    and `0 -> 0 B` (`ExpectZero`) across `1_000 -> 8_000` live objects!
    let rep_nofree = check_scaling_fresh(
        "r4_reuse_fuse_exit_nofree_1k_to_8k_o1",
        1_000,
        5,
        ChainExitFixture::build,
        |mut fix| {
            let out = finish_owned_exit_reclaim(
                &mut fix.ctx,
                &mut fix.roots,
                &mut fix.reg,
                &mut (),
                ExitReclaimPolicy::ExitNoFreePure,
            )
            .expect("exit_nofree reclaim");
            assert_eq!(out.freed_objects, 0);
            assert!(out.skipped_pure_objects >= 1_000);
            black_box((fix, out))
        },
    )?;
    assert_report(
        &rep_nofree,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )?;

    // 2. `ExitReclaimPolicy::FullTeardownVerify` drops `12_500 -> 100_000` linked nodes via
    //    zero-allocation `IntrusiveDropQueue` in `<= 9.0x` work and `0 -> 0 B` (`ExpectZero`)!
    let rep_full = check_scaling_fresh(
        "r4_reuse_fuse_100k_full_teardown_verify_zero_alloc",
        12_500,
        3,
        ChainExitFixture::build,
        |mut fix| {
            let out = finish_owned_exit_reclaim(
                &mut fix.ctx,
                &mut fix.roots,
                &mut fix.reg,
                &mut (),
                ExitReclaimPolicy::FullTeardownVerify,
            )
            .expect("full teardown verify");
            assert_eq!(fix.ctx.heap.live_objects(), 0);
            black_box((fix, out))
        },
    )?;
    assert_report(
        &rep_full,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::ExpectZero,
        LINEAR_WORK_CAP,
        1.0,
    )
}

#[test]
fn r4_reuse_fuse_scaling_negative_controls_fail_closed() -> BenchRes {
    // 1. Quadratic O(n^2) loop MUST fail with `BenchError::WorkLimitExceeded`.
    let quad = check_scaling(
        "r4_reuse_fuse_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((black_box(i) ^ black_box(j)) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // 2. Allocating closure MUST fail `BytesExpectation::ExpectZero` with `UnexpectedAllocation`.
    let alloc_rep = check_scaling(
        "r4_reuse_fuse_neg_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Linear loop MUST fail `WorkExpectation::Sublinear` with `SublinearLimitExceeded`.
    let lin_rep = check_scaling(
        "r4_reuse_fuse_neg_linear_under_sublinear",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 1;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) ^ 0x9e37_79b9_7f4a_7c15);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
