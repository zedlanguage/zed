//! Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`:
//! `RetiredInstructions` and heap bytes `<= 9.0x`) for generation-checker
//! multi-dimensional boundary sweeps and symbolic disjointness:
//! 1. `O(B log^d B)` multi-dimensional boundary box collision sweep (both
//!    shared-axis `dp[-1][0..B]` slices and 2D grids with spanning borders),
//! 2. End-to-end 2D `IndexedDef` checking with `B = 256 -> 2048` `with` clauses,
//! 3. Threshold-free `O(w log w)` cross-arm symbolic split disjointness,
//! 4. Quadratic `O(B^2)` negative control proving `BenchError::WorkLimitExceeded`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::gen_check::boundary::{MultiDimBoundary, check_multi_dim_boundary_collisions};
use zed_check::gen_check::disjoint::{
    DisjointnessProof, ExclusiveArm, PiecewiseDomain, check_piecewise_disjointness,
};
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_intern::{Interner, SymId};
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_preferred_scaling(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    work_exp: WorkExpectation,
) -> TestRes {
    eprintln!(
        "[t4_gen_check_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x > preferred {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > preferred {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn sp(i: usize) -> Span {
    let u = u32::try_from(i).unwrap_or(u32::MAX - 1);
    Span::new(FileId(0), BytePos(u), BytePos(u + 1))
}

fn build_shared_axis_boxes(n: usize) -> Vec<MultiDimBoundary> {
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let perm = ((i.wrapping_mul(11_400_714_819_323_198_485)) % n) as i64;
        out.push(MultiDimBoundary {
            box_bounds: vec![(-1, -1), (perm * 2, perm * 2 + 1)],
            span: sp(i),
        });
    }
    out
}

fn build_grid_boxes(n: usize) -> Vec<MultiDimBoundary> {
    let cols = n.isqrt().max(1);
    let mut out = Vec::with_capacity(n + 2);
    for i in 0..n {
        let r = (i / cols) as i64;
        let c = (i % cols) as i64;
        out.push(MultiDimBoundary {
            box_bounds: vec![(r * 2, r * 2), (c * 2, c * 2)],
            span: sp(i),
        });
    }
    // Add disjoint wide border strips above/left so internal segment-tree nodes also carry span_ids.
    out.push(MultiDimBoundary {
        box_bounds: vec![(-2, -2), (0, (cols as i64) * 2)],
        span: sp(n),
    });
    out.push(MultiDimBoundary {
        box_bounds: vec![(0, (n.div_ceil(cols) as i64) * 2), (-2, -2)],
        span: sp(n + 1),
    });
    out
}

struct PreparedE2eBoxes {
    src: String,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn build_e2e_md_indexed_fixture(b: usize) -> PreparedE2eBoxes {
    let mut src = String::with_capacity(b * 36 + 160);
    let _ = write!(
        src,
        "solve_dp(n: int) = {{\n\tdp[i in 0..<n][j in 0..<{b}] = dp[i - 1][j] with "
    );
    for j in 0..b {
        if j > 0 {
            src.push_str(", ");
        }
        let _ = write!(src, "dp[-1][{j}] = {j}");
    }
    src.push_str(";\n\tdp\n};\n");

    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    PreparedE2eBoxes {
        src,
        parsed,
        resolved,
        interner,
    }
}

fn build_symbolic_split_fixture(w: usize) -> Vec<PiecewiseDomain> {
    let mut out = Vec::with_capacity(w);
    let half = w / 2;
    let s1 = Some(SymId(10));
    let s2 = Some(SymId(20));
    for i in 0..half {
        let perm = ((i.wrapping_mul(2_654_435_761)) % half) as i64;
        let base = perm * 4;
        out.push(PiecewiseDomain::SymbolicSplit {
            lo_sym: s1,
            lo_off: base,
            hi_sym: s1,
            hi_off: base + 2,
            span: sp(i),
            arm: None,
        });
    }
    for i in half..w {
        let arm_idx = u32::try_from(i - half).unwrap_or(0);
        out.push(PiecewiseDomain::SymbolicSplit {
            lo_sym: s1,
            lo_off: (half as i64) * 4,
            hi_sym: s2,
            hi_off: -1,
            span: sp(i),
            arm: Some(ExclusiveArm {
                branch_id: 42,
                arm_idx,
            }),
        });
    }
    out
}

#[test]
fn t4_multidim_box_collisions_shared_axis_scaling() -> TestRes {
    let r1 = check_scaling(
        "t4_multidim_box_collisions_shared_axis_256_to_2048",
        256,
        3,
        build_shared_axis_boxes,
        |boxes| {
            let cols = check_multi_dim_boundary_collisions(boxes);
            assert!(cols.is_empty());
            cols
        },
    )?;
    assert_preferred_scaling(
        &r1,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.0 },
    )
}

#[test]
fn t4_multidim_box_collisions_grid_scaling() -> TestRes {
    let r2 = check_scaling(
        "t4_multidim_box_collisions_grid_256_to_2048",
        256,
        3,
        build_grid_boxes,
        |boxes| {
            let cols = check_multi_dim_boundary_collisions(boxes);
            assert!(cols.is_empty());
            cols
        },
    )?;
    assert_preferred_scaling(
        &r2,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.0 },
    )
}

#[test]
fn t4_e2e_multidim_indexed_def_scaling() -> TestRes {
    let r3 = check_scaling_fresh(
        "t4_e2e_multidim_indexed_def_256_to_2048",
        256,
        3,
        build_e2e_md_indexed_fixture,
        |mut fx| {
            let typed = check_unit(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &mut fx.interner,
                Some(&fx.src),
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags);
            (fx, typed)
        },
    )?;
    assert_preferred_scaling(
        &r3,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.0 },
    )
}

#[test]
fn t4_disjoint_cross_symbolic_splits_scaling() -> TestRes {
    let r4 = check_scaling(
        "t4_disjoint_cross_symbolic_splits_256_to_2048",
        256,
        3,
        build_symbolic_split_fixture,
        |pieces| {
            let proof = check_piecewise_disjointness(pieces, false);
            assert_eq!(proof, DisjointnessProof::Disjoint);
            proof
        },
    )?;
    assert_preferred_scaling(
        &r4,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.0 },
    )
}

#[test]
fn t4_scaling_negative_control_quadratic_box_pairs() {
    let neg = check_scaling(
        "t4_scaling_negative_control_quadratic_box_pairs",
        128,
        3,
        build_shared_axis_boxes,
        |boxes| {
            let mut overlaps = 0u64;
            for (i, a) in boxes.iter().enumerate() {
                for b in boxes.iter().skip(i + 1) {
                    if a.box_bounds[0].0 <= b.box_bounds[0].1
                        && b.box_bounds[0].0 <= a.box_bounds[0].1
                        && a.box_bounds[1].0 <= b.box_bounds[1].1
                        && b.box_bounds[1].0 <= a.box_bounds[1].1
                    {
                        overlaps = overlaps.wrapping_add(1);
                    }
                }
            }
            black_box(overlaps)
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "expected BenchError::WorkLimitExceeded on quadratic negative control, got {neg:?}"
    );
}
