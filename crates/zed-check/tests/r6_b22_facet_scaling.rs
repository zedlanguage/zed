//! Hardware-PMU `1x -> 8x` scaling benchmark and active negative controls for
//! `PB22` W5 (`apply_reductions_linear`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, assert_bytes_ratio, assert_work_expectation, black_box, check_scaling,
};
use zed_check::facet::apply_reductions;
use zed_hash::FastHashMap;
use zed_span::Span;
use zed_types::{
    FacetDef, FacetDefInput, FacetId, FacetKind, FacetRegistry, FacetTarget, FiniteLattice,
    PrintedForm, ReductionDef, ReductionDefInput, TransferClass, TypeChangeKind,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    assert_work_expectation(rep, WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_bytes_ratio(rep, bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

struct ReductionFixture {
    reg: FacetRegistry,
    initial: FastHashMap<FacetId, u16>,
}

fn build_reduction_fixture(n: usize) -> ReductionFixture {
    let mut reg = FacetRegistry::empty();
    let mut initial: FastHashMap<FacetId, u16> = FastHashMap::default();
    let mut fids = Vec::with_capacity(n);
    for i in 0..n {
        if let Ok(lat) = FiniteLattice::chain(vec!["bot".into(), "mid".into(), "top".into()])
            && let Ok(def) = FacetDef::new(FacetDefInput {
                name: format!("facet_{i}"),
                kind: FacetKind::Hint,
                transfer_class: TransferClass::EvidenceHint,
                lattice: lat,
                has_holds: false,
                printed_form: PrintedForm::With,
                targets: FacetTarget::VALUE,
                type_change: TypeChangeKind::Identity,
                removable: false,
                repeatable: false,
            })
            && let Ok(fid) = reg.register_facet(def)
        {
            initial.insert(fid, if i % 2 == 0 { 0 } else { 2 });
            fids.push(fid);
        }
    }
    // `n / 2` independent pairwise reductions so CPU work and allocations scale linearly 1x -> 8x.
    for pair in fids.as_chunks::<2>().0 {
        if let Ok(red) = ReductionDef::new(ReductionDefInput {
            name: format!("red_{}_{}", pair[1], pair[0]),
            of: pair[1],
            from: pair[0],
            of_len: 3,
            from_len: 3,
            // Monotone and reductive: when `from == 0`, refines `of` down by 1 step.
            table: vec![0, 0, 0, 0, 1, 1, 1, 2, 2],
        }) {
            let _ = reg.register_reduction(red);
        }
    }
    ReductionFixture { reg, initial }
}

#[test]
fn b22_apply_reductions_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "b22_apply_reductions_128_to_1024_facts",
        128,
        3,
        build_reduction_fixture,
        |fx| {
            let res = apply_reductions(&fx.reg, &fx.initial, Span::synthetic());
            black_box(res.is_ok());
        },
    )?;
    println!("[scaling] {rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn b22_facet_scaling_negative_controls_must_fail() -> TestRes {
    let rep_quad = check_scaling(
        "b22_facet_neg_ctrl_quadratic",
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
            black_box(acc);
        },
    );
    assert!(
        matches!(rep_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail WorkLimitExceeded check: {rep_quad:?}"
    );

    let rep_alloc = check_scaling(
        "b22_facet_neg_ctrl_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u16> = (0..n as u16).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            assert_bytes_ratio(&rep_alloc, BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating negative control must fail ExpectZero check: {rep_alloc:?}"
    );
    Ok(())
}
