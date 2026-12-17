//! Hardware-PMU `1x -> 8x` scaling & fail-closed negative-control suite for
//! `ports_consume/facets.rs` (`::frames with bound(0)` disambiguation) and
//! block-local method checking/elaboration.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling_fresh,
};
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};
use zed_types::{TypeArena, TypeId};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct PreparedParsed {
    src: String,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn prepare_parsed(src: String) -> PreparedParsed {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse failed: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    PreparedParsed {
        src,
        parsed,
        resolved,
        interner,
    }
}

fn build_frames_bound0_and_local_methods_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 220 + 256);
    src.push_str("struct Pt { v: int }\n");
    src.push_str("run_all(seed: int) -> int {\n");
    src.push_str("    Pt.bump(d: int) -> int = this.v + d;\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "    lp_{i} = loop t {{ while t < 3; initial .k = seed + {i}; k' = k + 1; }};"
        );
        let _ = writeln!(
            src,
            "    z_{i} = (lp_{i}::frames with bound(0))[0] else #notFound -> ({{ k: {i} }});"
        );
        let _ = writeln!(
            src,
            "    b_{i} = (lp_{i}::frames with bound(2))[1] else #outOfBounds -> ({{ k: {i} }});"
        );
    }
    src.push_str("    acc = Pt(v: seed).bump(1);\n");
    for i in 0..n {
        let _ = writeln!(src, "    s_{i} = z_{i}.k + b_{i}.k;");
    }
    let last = n.saturating_sub(1);
    let _ = writeln!(src, "    acc + s_{last}\n}}\n");
    src
}

fn assert_linear(rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[pmu-scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "{} work {:.2}x >= hard limit {:.1}x",
        rep.name,
        rep.work_ratio,
        HARD_LIMIT_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br < HARD_LIMIT_RATIO,
            "{} bytes {:.2}x >= hard limit {:.1}x",
            rep.name,
            br,
            HARD_LIMIT_RATIO
        );
        if br > PREFERRED_RATIO {
            eprintln!(
                "[pmu-scaling-warn] {} bytes {:.2}x > preferred {:.1}x",
                rep.name, br, PREFERRED_RATIO
            );
        }
    }
    Ok(())
}

#[test]
fn pmu_frames_bound0_and_local_method_check_scaling_8_to_64() -> TestRes {
    let rep = check_scaling_fresh(
        "fix6_frames_bound0_check_8_to_64",
        8,
        3,
        |n| prepare_parsed(build_frames_bound0_and_local_methods_src(n)),
        |mut prep| {
            let typed = check_unit(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &mut prep.interner,
                Some(&prep.src),
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
            black_box(typed.expr_types.len())
        },
    )?;
    assert_linear(&rep)
}

#[test]
fn pmu_o1_expect_zero_and_fail_closed_negative_controls() -> TestRes {
    struct TypeLookupPrep {
        arena: TypeArena,
        target: TypeId,
    }
    let o1_rep = check_scaling_fresh(
        "fix6_o1_type_arena_lookup_64_to_512",
        64,
        3,
        |n| {
            let mut arena = TypeArena::new();
            let mut target = arena.any;
            for _ in 0..n {
                target = arena.array(target);
            }
            TypeLookupPrep { arena, target }
        },
        |prep| {
            let mut acc = 0usize;
            for _ in 0..2048 {
                if prep.arena.get(black_box(prep.target)).is_some() {
                    acc = acc.wrapping_add(1);
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[pmu-o1] {}: work={:.2}x bytes={:?}",
        o1_rep.name, o1_rep.work_ratio, o1_rep.bytes_large
    );
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // Negative control 1: quadratic workload must fail with WorkLimitExceeded.
    let quad = check_scaling_fresh(
        "fix6_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio >= HARD_LIMIT_RATIO),
        "quadratic negative control must fail with WorkLimitExceeded (>= {HARD_LIMIT_RATIO:.1}x), got {quad:?}"
    );

    // Negative control 2: unexpected allocation under ExpectZero must fail with UnexpectedAllocation.
    let alloc_rep = check_scaling_fresh(
        "fix6_neg_ctrl_unexpected_alloc",
        32,
        3,
        |n| n,
        |n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let zero_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(zero_err, Err(BenchError::UnexpectedAllocation { .. })),
        "allocating workload must fail ExpectZero with UnexpectedAllocation, got {zero_err:?}"
    );
    Ok(())
}
