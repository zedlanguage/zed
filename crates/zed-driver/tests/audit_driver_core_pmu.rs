//! Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`) and
//! fail-closed negative controls for `crates/zed-driver/src/*` core pipeline,
//! formatter, JSON emitter, and incremental dirty-cone verification.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_driver::{
    CompileConfig, ConeEdgeSpec, ConeNodeId, ConeNodeSpec, JsonWriter, NodeMode,
    check_all_ranks_consistent, compile_source, format_source,
};
use zed_rt::FactAddr;
use zed_zir::VersionRank;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[audit_driver_core_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

fn gen_format_source(n: usize) -> String {
    let mut s = String::with_capacity(n * 48 + 32);
    for i in 0..n {
        let _ = writeln!(s, "f_{i}(x: int) -> int = x + {i};");
    }
    s.push_str("main() -> int = f_0(1);\n");
    s
}

fn addr_for(tag: u64) -> FactAddr {
    let mut bytes = [0u8; 32];
    bytes[..8].copy_from_slice(&tag.to_le_bytes());
    FactAddr::from_bytes(bytes)
}

fn build_dirty_cone_chain(n: usize) -> (Vec<ConeNodeSpec>, Vec<ConeEdgeSpec>) {
    let mut nodes = Vec::with_capacity(n);
    let mut edges = Vec::with_capacity(n.saturating_sub(1));
    for i in 0..n {
        nodes.push(ConeNodeSpec {
            id: ConeNodeId(i as u32),
            fact_addr: addr_for(i as u64),
            rank: VersionRank::new(i as u64, 0),
            mode: NodeMode::Monotone,
            zir_value: None,
        });
        if i > 0 {
            edges.push(ConeEdgeSpec {
                src: ConeNodeId((i - 1) as u32),
                dst: ConeNodeId(i as u32),
            });
        }
    }
    (nodes, edges)
}

#[test]
fn zed_driver_core_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Canonical formatter `format_source` over N functions (O(N), MustAllocate).
    let r_fmt = check_scaling_allocating(
        "driver_format_source_linear",
        64,
        3,
        gen_format_source,
        |src| {
            let out = format_source("bench.zed", black_box(src));
            let len = out.map_or(0, |o| o.formatted.len());
            let _ = black_box(len);
        },
    )?;
    assert_scaling(
        &r_fmt,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 2. `JsonWriter` escaping over N fields (O(N), MustAllocate).
    let r_json = check_scaling_allocating(
        "driver_json_writer_linear",
        256,
        3,
        |n| {
            (0..n)
                .map(|i| format!("val_{i}_\"quote\"_\\slash_\n"))
                .collect::<Vec<_>>()
        },
        |items| {
            let mut w = JsonWriter::with_capacity(items.len() * 32);
            w.begin_arr();
            for s in items {
                w.str_val(black_box(s));
            }
            w.end_arr();
            let _ = black_box(w.finish().len());
        },
    )?;
    assert_scaling(
        &r_json,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 3. `check_all_ranks_consistent` over N dirty-cone edges (O(N), ExpectZero).
    let r_cone = check_scaling(
        "driver_dirty_cone_rank_check_zero_alloc",
        512,
        3,
        build_dirty_cone_chain,
        |(nodes, edges)| {
            let ok = check_all_ranks_consistent(black_box(nodes), black_box(edges));
            let _ = black_box(ok);
        },
    )?;
    assert_scaling(
        &r_cone,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 4. `compile_source` over N independent functions (O(N log N), MustAllocate).
    let r_comp = check_scaling_allocating(
        "driver_compile_source_linear",
        16,
        3,
        gen_format_source,
        |src| {
            let res = compile_source("bench.zed", black_box(src), CompileConfig::default());
            let n_fns = res
                .ok()
                .and_then(|u| u.residual().map(|r| r.residual_module.nodes.len()))
                .unwrap_or(0);
            let _ = black_box(n_fns);
        },
    )?;
    assert_scaling(
        &r_comp,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 5. Negative control #1: O(N^2) workload MUST fail closed with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "neg_control_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg_quad:?}"
    );

    // 6. Negative control #2: Allocating closure MUST fail ExpectZero assertion.
    let neg_alloc = check_scaling_allocating(
        "neg_control_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u8; n * 64];
            keep(&v);
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocation negative control must fail ExpectZero, got {:?}",
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero)
    );

    Ok(())
}
