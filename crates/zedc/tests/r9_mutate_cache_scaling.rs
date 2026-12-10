//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zedc test --mutate`
//! mutant-verdict caching (`R9-01b/doc-cover`):
//! 1. Linear `O(N)` α-ZIR mutant/suite verdict indexing (`N = 32 -> 256`,
//!    `WorkExpectation::Linear`, `BytesExpectation::MustAllocate`, `<= 9.0x`).
//! 2. Constant `O(1)` on-disk `verdict::Cache` lookup across `N = 32 -> 256`
//!    persisted mutant records (`WorkExpectation::Sublinear { max_ratio: 1.5 }`,
//!    constant heap bytes).
//! 3. Constant `O(1)` zero-allocation in-memory mutant-verdict cache hit across
//!    `N = 64 -> 512` cached mutant keys (`WorkExpectation::Sublinear { max_ratio: 1.5 }`,
//!    `BytesExpectation::ExpectZero`).
//! 4. Negative controls proving quadratic work fails `WorkLimitExceeded` and
//!    unexpected allocation fails `UnexpectedAllocation`.

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use anyhow::Result;
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_driver::{CompiledUnit, compile_source};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn build_mutant_suite_unit(fn_count: usize) -> Result<CompiledUnit> {
    let mut src = String::with_capacity(fn_count * 72);
    for i in 0..fn_count {
        let _ = writeln!(
            src,
            "m{i}(x: int) -> int = if x > {i} {{ x + 1 }} else {{ x - 1 }};"
        );
    }
    Ok(compile_source("mut_scale.zed", &src, Default::default())?)
}

fn build_mem_verdict_table(count: usize) -> (FastHashMap<Digest, u8>, Vec<Digest>) {
    let mut map = FastHashMap::default();
    map.reserve(count);
    let mut probes = Vec::with_capacity(64);
    for i in 0..count {
        let mut h = Hasher::new(Domain::Cert);
        h.write_str("zedc.mutate.verdict.v1");
        h.write_u64(i as u64);
        let key = h.finish();
        map.insert(key, (i % 3) as u8);
        if i < 64 {
            probes.push(key);
        }
    }
    (map, probes)
}

#[test]
fn mutate_cache_linear_index_and_o1_lookups_scale() -> Result<()> {
    // 1. O(N) α-ZIR mutant/suite index hashing (1x -> 8x).
    let index_rep = check_scaling(
        "mutate_alpha_zir_verdict_index",
        32,
        4,
        |n| build_mutant_suite_unit(n).unwrap(),
        |unit| black_box(zedc::bench_verdict_index(black_box(unit)).unwrap()),
    )?;
    eprintln!(
        "[{}] work={:.2}x ({} -> {} {:?}), bytes={} -> {}",
        index_rep.name,
        index_rep.work_ratio,
        index_rep.work_small,
        index_rep.work_large,
        index_rep.metric,
        index_rep.bytes_small,
        index_rep.bytes_large
    );
    index_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    index_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        index_rep.work_ratio <= PREFERRED_RATIO,
        "alpha-ZIR verdict index ratio {:.2}x > {PREFERRED_RATIO}x",
        index_rep.work_ratio
    );

    // 2. O(1) on-disk verdict::Cache lookup across 1x -> 8x persisted mutant records.
    let dir = std::env::temp_dir().join(format!("zedc-mutate-pmu-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let disk_res = check_scaling(
        "mutate_disk_verdict_cache_o1",
        32,
        7,
        |n| zedc::bench_verdict_lookup(dir.join(format!("{n:04}")), n).unwrap(),
        |lookup| black_box(lookup().unwrap()),
    );
    let _ = std::fs::remove_dir_all(&dir);
    let disk_rep = disk_res?;
    eprintln!(
        "[{}] work={:.2}x ({} -> {} {:?}), bytes={} -> {}",
        disk_rep.name,
        disk_rep.work_ratio,
        disk_rep.work_small,
        disk_rep.work_large,
        disk_rep.metric,
        disk_rep.bytes_small,
        disk_rep.bytes_large
    );
    assert_eq!(disk_rep.bytes_small, disk_rep.bytes_large);
    disk_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 3. O(1) zero-allocation in-memory mutant-verdict cache hit (ExpectZero).
    let mem_rep = check_scaling(
        "mutate_mem_verdict_cache_o1_zero_alloc",
        64,
        7,
        build_mem_verdict_table,
        |(map, probes)| {
            let mut acc = 0u64;
            for key in probes {
                if let Some(&v) = map.get(black_box(key)) {
                    acc = acc.wrapping_add(u64::from(v));
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[{}] work={:.2}x ({} -> {} {:?}), bytes={} -> {}",
        mem_rep.name,
        mem_rep.work_ratio,
        mem_rep.work_small,
        mem_rep.work_large,
        mem_rep.metric,
        mem_rep.bytes_small,
        mem_rep.bytes_large
    );
    mem_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    mem_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn mutate_cache_scaling_negative_controls() -> Result<()> {
    // Negative control A: quadratic mutant re-scan must fail WorkLimitExceeded.
    let quad = check_scaling(
        "neg_ctrl_mutate_quadratic",
        64,
        4,
        |n| n,
        |&n| {
            let mut sum = 0usize;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(sum)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic control to fail WorkLimitExceeded, got: {quad:?}"
    );

    // Negative control B: unexpected heap allocation inside ExpectZero must fail.
    let alloc = check_scaling(
        "neg_ctrl_mutate_expect_zero",
        64,
        4,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(
        matches!(
            alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected ExpectZero control to fail UnexpectedAllocation"
    );
    Ok(())
}
