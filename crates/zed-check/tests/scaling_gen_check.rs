//! Strict `O(n log n)` / `O(b + e)` 1x-vs-8x hardware-PMU scaling benchmarks
//! (`ZED_BENCH_REQUIRE_PMU=1`: `RetiredInstructions` AND heap bytes `<= 9.0x`)
//! for `R4-01a/gen-check`:
//! 1. 1D boundary coverage `check_1d_boundary_coverage` (`O((R + B) log B)`),
//! 2. `U_k` break-checkpoint DAG `compute_break_checkpoints` (`O(b + v + e)`),
//! 3. Piecewise/push disjointness `check_piecewise_disjointness` (`O(w log w)`),
//! 4. End-to-end `check_unit` over generation loops + `for` stops + `IndexedDef`,
//! 5. Zero-allocation (`BytesExpectation::ExpectZero`) checkpoint/retention query pass,
//! 6. Quadratic negative control proving `BenchError::WorkLimitExceeded`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::gen_check::boundary::{
    Boundary1D, BoundaryReadReason, SelfRead1D, check_1d_boundary_coverage,
};
use zed_check::gen_check::checkpoint::{
    BindingNodeInput, BreakDagInput, BreakNodeInput, compute_break_checkpoints,
};
use zed_check::gen_check::disjoint::{
    DisjointnessProof, PiecewiseDomain, check_piecewise_disjointness,
};
use zed_check::gen_check::retention::RetentionWindow;
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_intern::{Interner, SymId};
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::StmtId;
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
        "[scaling_gen_check] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

struct BoundaryFixture {
    boundaries: Vec<Boundary1D>,
    reads: Vec<SelfRead1D>,
}

fn build_boundary_fixture(n: usize) -> BoundaryFixture {
    let mut boundaries = Vec::with_capacity(n);
    let mut reads = Vec::with_capacity(n);
    for i in 0..n {
        let base = -((i as i64 + 1) * 4);
        let sp = Span::new(FileId(0), BytePos(i as u32), BytePos((i + 1) as u32));
        // Emit out of order with a 1-step gap so sort, merge, and binary search are all exercised.
        let idx = (i.wrapping_mul(2654435761) % n) as i64;
        let lo = -((idx + 1) * 4);
        boundaries.push(Boundary1D::range(lo, lo + 2, sp));
        reads.push(SelfRead1D {
            lo: base,
            hi: base + 2,
            span: sp,
            reason: BoundaryReadReason::ExplicitRead,
        });
    }
    BoundaryFixture { boundaries, reads }
}

fn build_break_dag_fixture(n: usize) -> BreakDagInput {
    let mut bindings = Vec::with_capacity(n);
    let mut breaks = Vec::with_capacity(n);
    for i in 0..n {
        let u = u32::try_from(i).unwrap_or(u32::MAX);
        let deps = if i > 0 { vec![u - 1] } else { Vec::new() };
        bindings.push(BindingNodeInput {
            name: SymId(u + 1),
            stmt: StmtId(u),
            deps,
            reads_gen_or_frames: i % 4 == 0,
            reads_primed: false,
        });
        // Deep break chain via `cond_bindings` + explicit `direct_break_deps` every 8 steps
        // so both hub propagation and break-level bucketing scale linearly without O(b^2) blowup.
        let direct_break_deps = if i > 0 && i % 8 == 0 {
            vec![u - 1]
        } else {
            Vec::new()
        };
        let cond_bindings = if i % 2 == 0 { vec![u] } else { Vec::new() };
        breaks.push(BreakNodeInput {
            stmt: StmtId(u + u32::try_from(n).unwrap_or(0)),
            span: Span::new(FileId(0), BytePos(u), BytePos(u + 1)),
            direct_reach_bindings: vec![u],
            direct_break_deps,
            cond_bindings,
            direct_reads_primed: false,
        });
    }
    BreakDagInput { breaks, bindings }
}

fn build_piecewise_fixture(n: usize) -> Vec<PiecewiseDomain> {
    let mut pieces = Vec::with_capacity(n);
    let half = n / 2;
    for i in 0..half {
        // Permuted disjoint concrete intervals.
        let perm = (i.wrapping_mul(11400714819323198485usize) % half) as i64;
        let lo = perm * 4;
        pieces.push(PiecewiseDomain::Interval {
            lo,
            hi: lo + 2,
            span: Span::new(FileId(0), BytePos(i as u32), BytePos((i + 1) as u32)),
            arm: None,
        });
    }
    let residue_base = (half as i64) * 4;
    for i in half..n {
        let k = (i - half) as i64;
        let modulus = 8;
        let rem = k % modulus;
        let band = residue_base + (k / modulus) * 16;
        pieces.push(PiecewiseDomain::Residue {
            modulus,
            rem,
            lo: Some(band),
            hi: Some(band + 15),
            span: Span::new(FileId(0), BytePos(i as u32), BytePos((i + 1) as u32)),
            arm: None,
        });
    }
    pieces
}

struct PreparedModule {
    src: String,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn build_e2e_module_fixture(n: usize) -> PreparedModule {
    let mut src = String::with_capacity(n * 360);
    for i in 0..n {
        let _ = writeln!(
            src,
            "gen_fn_{i}(xs: [int], lim: int) = {{\n\
             \tlocal walk = loop t {{\n\
             \t\tinitial s = 0;\n\
             \t\tinitial walk::frames[-2].s = 0;\n\
             \t\twhile t < lim;\n\
             \t\ta = xs[t] else #outOfBounds -> 0;\n\
             \t\tneg = a < 0;\n\
             \t\tif neg {{ break; }};\n\
             \t\tq = if neg {{ 0 }} else {{ a + t }};\n\
             \t\tif q > 100 {{ break; }};\n\
             \t\tp2 = walk::frames[t - 2].s;\n\
             \t\ts' = s + q + p2;\n\
             \t}};\n\
             \tlocal loc[k in 0..<4] = loc[k - 1] + k with loc[-1] = 0;\n\
             \t(walk.s, walk::len, loc)\n\
             }};"
        );
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    PreparedModule {
        src,
        parsed,
        resolved,
        interner,
    }
}

#[test]
fn zed_check_gen_check_scaling_suite() -> TestRes {
    scaling_1d_boundary_coverage_o_r_plus_b_log_b()?;
    scaling_break_checkpoint_dag_o_b_plus_e()?;
    scaling_piecewise_disjointness_o_w_log_w()?;
    scaling_end_to_end_gen_check_module_1x_to_8x()?;
    scaling_zero_alloc_checkpoint_and_retention_queries()?;
    scaling_negative_control_rejects_quadratic_boundary_scan();
    Ok(())
}

fn scaling_1d_boundary_coverage_o_r_plus_b_log_b() -> TestRes {
    let rep = check_scaling(
        "gen_check_1d_boundary_coverage_2048_to_16384",
        2_048,
        3,
        build_boundary_fixture,
        |fx| {
            let cov = check_1d_boundary_coverage(&fx.boundaries, &fx.reads);
            assert!(cov.uncovered.is_empty());
            cov
        },
    )?;
    assert_preferred_scaling(
        &rep,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )
}

fn scaling_break_checkpoint_dag_o_b_plus_e() -> TestRes {
    let rep = check_scaling(
        "gen_check_break_checkpoints_1024_to_8192",
        1_024,
        3,
        build_break_dag_fixture,
        |dag| {
            let plan = compute_break_checkpoints(dag);
            assert!(plan.acyclic);
            assert!(!plan.primed_in_decision_closure);
            plan
        },
    )?;
    assert_preferred_scaling(
        &rep,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )
}

fn scaling_piecewise_disjointness_o_w_log_w() -> TestRes {
    let rep = check_scaling(
        "gen_check_piecewise_disjointness_2048_to_16384",
        2_048,
        3,
        build_piecewise_fixture,
        |pieces| {
            let proof = check_piecewise_disjointness(pieces, false);
            assert_eq!(proof, DisjointnessProof::Disjoint);
            proof
        },
    )?;
    assert_preferred_scaling(
        &rep,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )
}

fn scaling_end_to_end_gen_check_module_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "gen_check_e2e_module_16_to_128",
        16,
        3,
        build_e2e_module_fixture,
        |fx| {
            let mut interner = fx.interner.clone();
            let typed = check_unit(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &mut interner,
                Some(&fx.src),
            );
            assert!(!typed.has_errors(), "unexpected errors: {:?}", typed.diags);
            typed
        },
    )?;
    assert_preferred_scaling(
        &rep,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )
}

fn scaling_zero_alloc_checkpoint_and_retention_queries() -> TestRes {
    let rep = check_scaling(
        "gen_check_zero_alloc_queries_4096_to_32768",
        4_096,
        3,
        |n| {
            let dag = build_break_dag_fixture(n);
            compute_break_checkpoints(&dag)
        },
        |plan| {
            let mut acc = 0u64;
            let mut win = RetentionWindow::InPlaceZero;
            for i in 0..plan.binding_min_level.len() {
                if plan.in_checkpoint(i, 4) {
                    acc = acc.wrapping_add(1);
                }
                win = win.max_frames((i % 8) as u64);
                acc = acc.wrapping_add(win.frames());
            }
            black_box(acc)
        },
    )?;
    assert_preferred_scaling(
        &rep,
        BytesExpectation::ExpectZero,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )
}

fn scaling_negative_control_rejects_quadratic_boundary_scan() {
    let err = check_scaling(
        "gen_check_negative_control_quadratic",
        256,
        3,
        build_boundary_fixture,
        |fx| {
            // Deliberately O(R * B) nested scan proving benchkit catches quadratic regressions.
            let mut hits = 0u64;
            for r in &fx.reads {
                for b in &fx.boundaries {
                    if r.lo >= b.lo && r.hi <= b.hi {
                        hits = hits.wrapping_add(1);
                    }
                }
            }
            black_box(hits)
        },
    );
    if let Err(BenchError::WorkLimitExceeded { ratio, .. }) = &err {
        eprintln!("gen_check_negative_control_quadratic: rejected at {ratio:.2}x");
    }
    assert!(
        matches!(err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected BenchError::WorkLimitExceeded for quadratic negative control, got {err:?}"
    );
}
