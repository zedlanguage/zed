//! Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`:
//! `RetiredInstructions` and heap bytes `<= 9.0x` preferred / `< 10.5x` hard cap)
//! for `R5-03/ddg-static-gen-a` (`F-01`–`F-08`):
//! 1. `F-01` value-cycle partitioning + `F-02` pure-statement local ordering (`128 -> 1,024` decls),
//! 2. `F-04` `d`-D hyperplane wavefront solver (`128 -> 1,024` rays) & `F-05` ancestor branch-path
//!    disjointness (`128 -> 1,024` writers),
//! 3. `F-06` algebraic injectivity `*.` keyed-mutation scan (`128 -> 1,024` sites),
//! 4. Zero-allocation `branch_paths_exclusive` scaling (`ExpectZero`) + explicit negative controls
//!    proving quadratic `WorkLimitExceeded` and `ExpectZero` `UnexpectedAllocation` both reject.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::elab::lower_unit_to_zir;
use zed_check::gen_check::boundary::hyperplane::{HyperplaneOutcome, solve_hyperplane_wavefront};
use zed_check::gen_check::disjoint::{
    DisjointnessProof, ExclusiveArm, PiecewiseDomain, PiecewiseWriter, branch_paths_exclusive,
    check_piecewise_disjointness_paths,
};
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_preferred(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    work_exp: WorkExpectation,
) -> TestRes {
    eprintln!(
        "[ddg_static_gen_a_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

struct ParsedFixture {
    src: String,
    interner: Interner,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
}

fn parse_and_resolve(src: String) -> ParsedFixture {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "resolve errors: {:?}",
        resolved.errors
    );
    ParsedFixture {
        src,
        interner,
        parsed,
        resolved,
    }
}

fn build_value_and_local_order_fixture(n: usize) -> ParsedFixture {
    let mut src = String::with_capacity(n * 96 + 256);
    for i in 0..n {
        if i == 0 {
            let _ = writeln!(src, "v0 = 1;");
        } else {
            let _ = writeln!(src, "v{i} = v{} + 1;", i - 1);
        }
    }
    src.push_str("main() -> int = {\n    local k = 7;\n");
    for i in 0..n {
        let _ = writeln!(src, "    local b{i} = {i};");
        if i == 0 {
            let _ = writeln!(src, "    local f0(x: int) -> int = x + k + b0;");
        } else {
            let _ = writeln!(
                src,
                "    local f{i}(x: int) -> int = f{}(x) + k + b{i};",
                i - 1
            );
        }
    }
    let _ = writeln!(src, "    f{}(v{})\n}};", n - 1, n - 1);
    parse_and_resolve(src)
}

fn build_injective_mut_scan_fixture(n: usize) -> ParsedFixture {
    let mut src = String::with_capacity(n * 52 + 128);
    src.push_str("f(grid: [int]) = for i in 0..<16 {\n");
    for k in 0..n {
        let _ = writeln!(src, "    _ = grid[2 * i + {k}]*.relax();");
    }
    src.push_str("};\n");
    parse_and_resolve(src)
}

fn build_pointed_2d_rays(n: usize) -> Vec<Vec<i64>> {
    (0..n)
        .map(|i| vec![(i as i64) + 1, (n as i64) - (i as i64)])
        .collect()
}

struct AncestorBranchFixture {
    paths: Vec<Vec<ExclusiveArm>>,
    domains: Vec<PiecewiseDomain>,
}

fn build_ancestor_branch_fixture(n: usize) -> AncestorBranchFixture {
    let mut paths = Vec::with_capacity(n);
    let mut domains = Vec::with_capacity(n);
    for i in 0..n {
        let mut path = Vec::with_capacity(10);
        for bit in 0..10u32 {
            path.push(ExclusiveArm {
                branch_id: bit + 1,
                arm_idx: ((i >> bit) & 1) as u32,
            });
        }
        paths.push(path);
        domains.push(PiecewiseDomain::Interval {
            lo: 0,
            hi: 100,
            span: sp(i),
            arm: None,
        });
    }
    AncestorBranchFixture { paths, domains }
}

#[test]
fn ddg_gen_a_f01_f02_value_cycle_and_local_order_scaling_128_to_1024() -> TestRes {
    let rep = check_scaling_fresh(
        "f01_f02_value_cycle_and_local_order_128_1024",
        128,
        3,
        build_value_and_local_order_fixture,
        |mut fx| {
            let typed = check_unit(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &mut fx.interner,
                Some(&fx.src),
            );
            assert!(!typed.has_errors(), "diags: {:?}", typed.diags.as_slice());
            let zir = lower_unit_to_zir(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &typed,
                &fx.interner,
            );
            assert!(zir.is_ok(), "zir err: {:?}", zir.err());
            black_box((fx, typed, zir))
        },
    )?;
    assert_preferred(
        &rep,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.0 },
    )
}

#[test]
fn ddg_gen_a_f04_f05_hyperplane_and_ancestor_branch_disjointness_scaling() -> TestRes {
    let rep_hp = check_scaling(
        "f04_hyperplane_2d_cone_128_1024",
        128,
        3,
        build_pointed_2d_rays,
        |rays| {
            let out = solve_hyperplane_wavefront(2, rays);
            assert!(matches!(out, HyperplaneOutcome::Acyclic(_)));
            black_box(out)
        },
    )?;
    assert_preferred(
        &rep_hp,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.0 },
    )?;

    let rep_disj = check_scaling(
        "f05_ancestor_branch_disjointness_128_1024",
        128,
        3,
        build_ancestor_branch_fixture,
        |fx| {
            let writers: Vec<PiecewiseWriter<'_>> = fx
                .domains
                .iter()
                .zip(&fx.paths)
                .map(|(&domain, path)| PiecewiseWriter {
                    domain,
                    branch_path: path.as_slice(),
                })
                .collect();
            let proof = check_piecewise_disjointness_paths(&writers, false);
            assert_eq!(proof, DisjointnessProof::Disjoint);
            black_box(proof)
        },
    )?;
    assert_preferred(
        &rep_disj,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.0 },
    )
}

#[test]
fn ddg_gen_a_f06_algebraic_injectivity_mut_scan_scaling_128_to_1024() -> TestRes {
    let rep = check_scaling_fresh(
        "f06_algebraic_injectivity_mut_scan_128_1024",
        128,
        3,
        build_injective_mut_scan_fixture,
        |mut fx| {
            let typed = check_unit(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &mut fx.interner,
                Some(&fx.src),
            );
            assert!(!typed.has_errors(), "diags: {:?}", typed.diags.as_slice());
            black_box((fx, typed))
        },
    )?;
    assert_preferred(
        &rep,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 4.0 },
    )
}

#[test]
fn ddg_gen_a_zero_alloc_branch_exclusivity_and_negative_controls() -> TestRes {
    let rep_zero = check_scaling(
        "f05_branch_paths_exclusive_zero_alloc_1k_8k",
        1_024,
        3,
        |n| {
            let lhs = vec![
                ExclusiveArm {
                    branch_id: 1,
                    arm_idx: 0,
                },
                ExclusiveArm {
                    branch_id: 2,
                    arm_idx: 0,
                },
                ExclusiveArm {
                    branch_id: 3,
                    arm_idx: 1,
                },
            ];
            let rhs = vec![
                ExclusiveArm {
                    branch_id: 1,
                    arm_idx: 0,
                },
                ExclusiveArm {
                    branch_id: 2,
                    arm_idx: 1,
                },
                ExclusiveArm {
                    branch_id: 9,
                    arm_idx: 0,
                },
            ];
            (n, lhs, rhs)
        },
        |(n, lhs, rhs)| {
            let mut acc = 0u64;
            for _ in 0..*n {
                acc += u64::from(branch_paths_exclusive(black_box(lhs), black_box(rhs)));
            }
            black_box(acc)
        },
    )?;
    assert_preferred(
        &rep_zero,
        BytesExpectation::ExpectZero,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // Negative control 1: `O(n^2)` loop MUST trigger `BenchError::WorkLimitExceeded`.
    let quad = check_scaling(
        "ddg_gen_a_negative_control_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must trigger WorkLimitExceeded, got {quad:?}"
    );

    // Negative control 2: allocating closure MUST trigger `BenchError::UnexpectedAllocation`.
    let alloc_rep = check_scaling(
        "ddg_gen_a_negative_control_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control must reject heap allocation"
    );
    Ok(())
}
