//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed_opt::symbolic`
//! (`R6-02b/sym-expr`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Runs sequentially in a single test entry point so [`CountingAllocator`] has
//! zero cross-thread contamination, keeps all setup/teardown outside measured
//! closures, verifies:
//! 1. Hash-consed `SymArena` construction + `nnf` (`256 -> 2,048` nodes, `<= 9.0x`),
//! 2. Sparse polynomial `expand` + graded-lex normalization + `derivative`
//!    (`64 -> 512` terms, `<= 9.0x`),
//! 3. Steady-state hash-consed `SymId` canonical digest & lookup cache hit
//!    (`1,024 -> 8,192` probes, `ExpectZero` `0 -> 0 B`).
//!
//! Includes quadratic (`WorkLimitExceeded`) and `ExpectZero`
//! (`UnexpectedAllocation`) negative controls proving every check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_opt::symbolic::{
    AlgebraLaws, BinderAssumptions, SymArena, SymCarrier, SymId, SymNode, WorkBudget, derivative,
    expand, nnf, to_zir_region,
};
use zed_span::Span;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    println!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

struct PolyFixture {
    arena: SymArena,
    root: SymId,
}

fn build_sparse_poly_fixture(n: usize) -> PolyFixture {
    let mut arena = SymArena::with_capacity(n * 6 + 16);
    let two = arena.rat(Rat::from_int(Int::from(2)));
    let mut acc: Option<SymId> = None;
    for i in 0..n {
        let idx = u32::try_from(i).unwrap_or(u32::MAX);
        let v = arena.var(idx, SymCarrier::Rat);
        let c = arena.rat(Rat::from_int(Int::from(i as i64 + 1)));
        let sq = arena.pow(v, two);
        let term = arena.mul(c, sq);
        acc = Some(match acc {
            None => term,
            Some(prev) => arena.add(prev, term),
        });
    }
    let root = acc.unwrap_or_else(|| arena.rat(Rat::zero()));
    PolyFixture { arena, root }
}

struct SteadyLookupFixture {
    arena: SymArena,
    ids: Vec<SymId>,
    nodes: Vec<SymNode>,
}

fn build_steady_lookup_fixture(n: usize) -> SteadyLookupFixture {
    let mut arena = SymArena::with_capacity(n * 2 + 4);
    let c1 = arena.i64(1);
    let mut ids = Vec::with_capacity(n);
    let mut nodes = Vec::with_capacity(n);
    for i in 0..n {
        let v = arena.var(u32::try_from(i).unwrap_or(u32::MAX), SymCarrier::Int);
        let node = SymNode::Add(v, c1);
        let id = arena.intern(node.clone());
        ids.push(id);
        nodes.push(node);
    }
    SteadyLookupFixture { arena, ids, nodes }
}

struct ZirLowerFixture {
    arena: SymArena,
    root: SymId,
    fn_name: zed_intern::SymId,
}

fn build_zir_lower_fixture(n: usize) -> ZirLowerFixture {
    let mut arena = SymArena::with_capacity(n * 2 + 4);
    let mut acc = arena.var(0, SymCarrier::Int);
    for i in 1..n {
        let v = arena.var(u32::try_from(i).unwrap_or(u32::MAX), SymCarrier::Int);
        acc = arena.add(acc, v);
    }
    let mut interner = Interner::new();
    let fn_name = interner.intern("sum_n");
    ZirLowerFixture {
        arena,
        root: acc,
        fn_name,
    }
}

#[test]
fn symbolic_pmu_scaling_suite_and_negative_controls() -> BenchRes {
    // 1. Hash-consed `SymArena` construction + `nnf` (`256 -> 2,048` nodes, `<= 9.0x`).
    let r_nnf = check_scaling(
        "symbolic_arena_build_and_nnf_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut arena = SymArena::with_capacity(n * 4);
            let mut cur = arena.var(0, SymCarrier::Bool);
            for i in 1..n {
                let v = arena.var(u32::try_from(i).unwrap_or(u32::MAX), SymCarrier::Bool);
                let combined = if (i & 1) == 0 {
                    arena.and(cur, v)
                } else {
                    arena.or(cur, v)
                };
                cur = arena.not(combined);
            }
            let res = nnf(&mut arena, cur, WorkBudget::new(n * 8));
            black_box(res.map(|r| r.trace.final_digest))
        },
    )?;
    assert_linear(&r_nnf, BytesExpectation::MustAllocate)?;

    // 2. Sparse polynomial `expand` + graded-lex normalization + `derivative` (`64 -> 512` terms).
    let r_poly = check_scaling(
        "symbolic_sparse_poly_expand_grlex_deriv_64_to_512",
        64,
        3,
        build_sparse_poly_fixture,
        |fix| {
            let mut arena = fix.arena.clone();
            let exp_res = expand(
                &mut arena,
                fix.root,
                AlgebraLaws::StrictIeee,
                WorkBudget::new(4_096),
            );
            let deriv_res = derivative(
                &mut arena,
                fix.root,
                0,
                AlgebraLaws::StrictIeee,
                WorkBudget::new(4_096),
            );
            black_box((
                exp_res.map(|(p, r)| (p.terms().len(), r.trace.final_digest)),
                deriv_res.map(|r| r.trace.final_digest),
            ))
        },
    )?;
    assert_linear(&r_poly, BytesExpectation::MustAllocate)?;

    // 3. Steady-state hash-consed `SymId` canonical digest + cache-hit lookup (`ExpectZero` `0 -> 0 B`).
    let r_steady = check_scaling(
        "symbolic_steady_digest_and_lookup_zero_alloc_1024_to_8192",
        1_024,
        3,
        build_steady_lookup_fixture,
        |fix| {
            let mut acc = 0u64;
            for (id, node) in fix.ids.iter().zip(&fix.nodes) {
                if let Some(d) = fix.arena.digest(*id) {
                    acc ^= u64::from(d.as_bytes()[0]);
                }
                if let Some(hit) = fix.arena.lookup(node) {
                    acc = acc.wrapping_add(u64::from(hit.0));
                }
            }
            black_box(acc)
        },
    )?;
    assert_linear(&r_steady, BytesExpectation::ExpectZero)?;

    // 4. `to_zir_region` linear lowering across `256 -> 2,048` variables with empty assumptions.
    let r_zir = check_scaling(
        "symbolic_to_zir_region_empty_assumptions_256_to_2048",
        256,
        3,
        build_zir_lower_fixture,
        |fix| {
            let empty = BinderAssumptions::new();
            let res = to_zir_region(&fix.arena, fix.root, &empty, fix.fn_name, Span::synthetic());
            black_box(res.map(|m| m.nodes.len()))
        },
    )?;
    assert_linear(&r_zir, BytesExpectation::MustAllocate)?;

    // 5. Negative control A: quadratic workload MUST fail with `WorkLimitExceeded`.
    let neg_quad = check_scaling(
        "symbolic_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must be rejected: {neg_quad:?}"
    );

    // 5. Negative control B: allocating closure under `ExpectZero` MUST fail `UnexpectedAllocation`.
    let neg_alloc = check_scaling(
        "symbolic_neg_ctrl_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control must reject heap allocation"
    );
    Ok(())
}
