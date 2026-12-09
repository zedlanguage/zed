//! Pinned hardware-PMU `1x -> 8x` scaling suite for `R9-04b/interval-sets-rust`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Pre-compiles all JIT modules and pre-builds runtime `IntervalSet` fixtures
//! strictly outside measured closures (`live_objects() == 0`) and proves:
//! 1. Static `.rodata` compact bitset membership (`K = 8 -> 64` intervals in `0..=4095`):
//!    `O(1)` (`<= 1.5x` `RetiredInstructions`, `BytesExpectation::ExpectZero`).
//! 2. Static sparse `K = 32 -> 256` (`8x` intervals) membership:
//!    `O(log K)` (`<= 2.0x` `RetiredInstructions`, `BytesExpectation::ExpectZero`).
//! 3. Dynamic runtime `RtHeap` `IntervalSet` sparse `K = 32 -> 256` (`8x`) lookup:
//!    `O(log K)` (`<= 2.0x` `RetiredInstructions`, `BytesExpectation::ExpectZero`).
//! 4. Dynamic merge-pass `.union`/`.intersect`/`.diff` (`K = 512 -> 4096`, `8x`)
//!    and `RtHeap` `IntervalSet` allocation (`K = 512 -> 4096`, `8x`):
//!    linear (`<= 9.0x` `RetiredInstructions` & bytes, `MustAllocate`).
//! 5. Negative controls proving `WorkLimitExceeded`, `SublinearLimitExceeded`,
//!    and `UnexpectedAllocation` all fail loudly.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_driver::{CompileConfig, compile_source};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const BITSET_LOAD: &str = "load.i8 notrap aligned readonly";
const JIT_ITERS: usize = 256;
const RT_LOOKUP_ITERS: usize = 4096;

struct CompiledTest {
    jit: JitModule,
    fid: FuncId,
    probe: OwnedWord,
    expect_hit: bool,
}

fn compile_interval_fn(
    src: &str,
    probe: i64,
    expect_hit: bool,
    expect_bitset: bool,
) -> Result<CompiledTest, Box<dyn Error>> {
    let unit = compile_source("is_bench.zed", src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "compile errors: {}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert_eq!(clif.contains(BITSET_LOAD), expect_bitset, "CLIF:\n{clif}");
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            ..Default::default()
        },
    )?;
    let fid = res.residual_module.entry.ok_or("missing entry")?;
    Ok(CompiledTest {
        jit,
        fid,
        probe: OwnedWord::int(probe),
        expect_hit,
    })
}

fn run_jit_probes(c: &CompiledTest, rt: &mut RtContext) -> usize {
    let mut hits = 0usize;
    for _ in 0..JIT_ITERS {
        let hit = c
            .jit
            .call_func_owned(c.fid, rt, &[&c.probe])
            .ok()
            .and_then(|w| w.as_ref(&rt.heap).ok().and_then(|r| r.as_bool()))
            .unwrap_or(false);
        debug_assert_eq!(hit, c.expect_hit);
        hits = hits.wrapping_add(usize::from(hit));
    }
    assert_eq!(hits, if c.expect_hit { JIT_ITERS } else { 0 });
    assert_eq!(rt.heap.live_objects(), 0);
    black_box(hits)
}

fn gen_dense_bitset_src(k: usize) -> (String, i64) {
    let mut s = String::from("main(x: int) -> bool = x is int[");
    let mut last_hit = 0_i64;
    for i in 0..k {
        if i > 0 {
            s.push_str(", ");
        }
        let lo = (i as i64) * 32;
        let hi = lo + 10;
        last_hit = hi - 1;
        let _ = write!(s, "{lo}..={hi}");
    }
    s.push_str("];\n");
    (s, last_hit)
}

fn gen_sparse_bsearch_src(k: usize) -> (String, i64) {
    let mut s = String::from("main(x: int) -> bool = x is int[");
    let mut last_hit = 0_i64;
    for i in 0..k {
        if i > 0 {
            s.push_str(", ");
        }
        let lo = (i as i64) * 100_000;
        let hi = lo + 5;
        last_hit = lo + 2;
        let _ = write!(s, "{lo}..={hi}");
    }
    s.push_str("];\n");
    (s, last_hit)
}

struct RtLookupFixture {
    rt: RtContext,
    set: OwnedWord,
    probes: Vec<i64>,
}

impl RtLookupFixture {
    fn new(k: usize) -> Result<Self, Box<dyn Error>> {
        let mut rt = RtContext::default();
        let pairs: Vec<(i64, i64)> = (0..k)
            .map(|i| {
                let lo = (i as i64) * 100;
                (lo, lo + 20)
            })
            .collect();
        let set = rt.heap.alloc_interval_set_owned(&pairs)?;
        let probes: Vec<i64> = (0..RT_LOOKUP_ITERS)
            .map(|i| (((i * 17) % k) as i64) * 100 + 10)
            .collect();
        Ok(Self { rt, set, probes })
    }

    fn run_lookups(&self) -> usize {
        let Ok(wref) = self.set.as_ref(&self.rt.heap) else {
            return 0;
        };
        let mut hits = 0usize;
        for &x in &self.probes {
            hits += usize::from(
                self.rt
                    .heap
                    .interval_set_contains_ref(wref, x)
                    .unwrap_or(false),
            );
        }
        assert_eq!(hits, RT_LOOKUP_ITERS);
        black_box(hits)
    }

    fn release(mut self) -> BenchRes {
        self.rt.heap.release(self.set)?;
        assert_eq!(self.rt.heap.live_objects(), 0);
        Ok(())
    }
}

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[r9_interval_sets_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn mk_pairs(k: usize, off: i64) -> Vec<(i64, i64)> {
    (0..k)
        .map(|i| ((i as i64) * 100 + off, (i as i64) * 100 + off + 30))
        .collect()
}

#[test]
fn static_rodata_bitset_membership_scales_o1_expect_zero() -> BenchRes {
    let (src_s, probe_s) = gen_dense_bitset_src(8);
    let (src_l, probe_l) = gen_dense_bitset_src(64);
    let small = compile_interval_fn(&src_s, probe_s, true, true)?;
    let large = compile_interval_fn(&src_l, probe_l, true, true)?;
    let mut rt = RtContext::default();
    let rep = check_scaling(
        "r9_is_static_rodata_bitset_o1_8_to_64",
        8,
        8,
        |n| if n == 8 { &small } else { &large },
        |c| run_jit_probes(c, &mut rt),
    )?;
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn static_and_dynamic_sparse_membership_scale_ologk_expect_zero() -> BenchRes {
    let (src_s, probe_s) = gen_sparse_bsearch_src(32);
    let (src_l, probe_l) = gen_sparse_bsearch_src(256);
    let small = compile_interval_fn(&src_s, probe_s, true, false)?;
    let large = compile_interval_fn(&src_l, probe_l, true, false)?;
    let mut rt = RtContext::default();
    let rep_static = check_scaling(
        "r9_is_static_sparse_bsearch_ologk_32_to_256",
        32,
        8,
        |n| if n == 32 { &small } else { &large },
        |c| run_jit_probes(c, &mut rt),
    )?;
    log_rep(&rep_static);
    rep_static.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    rep_static.assert_bytes(BytesExpectation::ExpectZero)?;

    let rt_small = RtLookupFixture::new(32)?;
    let rt_large = RtLookupFixture::new(256)?;
    let rep_dyn = check_scaling(
        "r9_is_dynamic_rt_sparse_bsearch_ologk_32_to_256",
        32,
        8,
        |n| if n == 32 { &rt_small } else { &rt_large },
        |f| f.run_lookups(),
    )?;
    log_rep(&rep_dyn);
    rep_dyn.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    rep_dyn.assert_bytes(BytesExpectation::ExpectZero)?;
    rt_small.release()?;
    rt_large.release()?;
    Ok(())
}

#[test]
fn dynamic_merge_algebra_and_alloc_scale_linearly() -> BenchRes {
    let pa_s = mk_pairs(512, 0);
    let pb_s = mk_pairs(512, 20);
    let pa_l = mk_pairs(4096, 0);
    let pb_l = mk_pairs(4096, 20);
    let rep_alg = check_scaling_fresh(
        "r9_is_merge_algebra_linear_512_to_4096",
        512,
        8,
        |n| {
            if n == 512 {
                (pa_s.clone(), pb_s.clone())
            } else {
                (pa_l.clone(), pb_l.clone())
            }
        },
        |(a, b)| {
            let u = zed_kernel::interval_set::kernel_intervals_union(&a, &b);
            let i = zed_kernel::interval_set::kernel_intervals_intersect(&a, &b);
            let d = zed_kernel::interval_set::kernel_intervals_diff(&a, &b);
            black_box((u, i, d))
        },
    )?;
    log_rep(&rep_alg);
    rep_alg.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_alg.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_alg.work_ratio <= 9.0,
        "expected <= 9.0x: {:.2}x",
        rep_alg.work_ratio
    );

    let rep_rt = check_scaling_fresh(
        "r9_is_rt_heap_alloc_linear_512_to_4096",
        512,
        8,
        |n| {
            (
                RtContext::default(),
                if n == 512 { pa_s.clone() } else { pa_l.clone() },
            )
        },
        |(mut ctx, pairs)| {
            let set = ctx
                .heap
                .alloc_interval_set_owned(&pairs)
                .unwrap_or_else(|_| OwnedWord::unit());
            black_box((ctx, set))
        },
    )?;
    log_rep(&rep_rt);
    rep_rt.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_rt.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn negative_controls_reject_quadratic_sublinear_and_unexpected_alloc() -> BenchRes {
    let quad = check_scaling(
        "r9_is_neg_ctrl_quadratic",
        128,
        8,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..*n as u64 {
                for j in 0..*n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_lin = check_scaling(
        "r9_is_neg_ctrl_linear_as_o1",
        1024,
        8,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..*n as u64 {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    let rep_alloc = check_scaling(
        "r9_is_neg_ctrl_unexpected_alloc",
        64,
        8,
        |n| n,
        |n| black_box(vec![1u64; *n]),
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
