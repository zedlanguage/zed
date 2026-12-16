//! Hardware-PMU & allocation `1x -> 8x` scaling verification (`<= 9.0x`) for
//! ZIR tupled scan lowering, Blelloch affine prefix scan evaluation, and
//! `ScanFSM` transition-table evaluation (`R3-02b2`).

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_intern::Interner;
use zed_zir::{
    AffineElem, AssociativeCombiner, AtomicCombiner, ExtInt, FsmMap, ScanAlgebraicProof,
    ScanCombineSlot, ScanDirection, ScanExecutionStrategy, ScanIdentity, ScanMonoidOp, ScanPlan,
    ScanScalarCarrier, ScanSemiring, affine_identity, blelloch_scan_monoid, compose_affine,
    compose_fsm, fsm_identity, lower_scan_plan_to_zir,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

fn assert_scaling(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        rep.assert_bytes(zed_benchkit::BytesExpectation::MustAllocate)
            .is_ok()
    );
    assert!(rep.bytes_ratio.is_some());
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
}

fn build_tupled_plan(slot_count: usize) -> ScanPlan {
    let mut slots = Vec::with_capacity(slot_count);
    let mut ids = Vec::with_capacity(slot_count);
    for idx in 0..slot_count {
        let (comb, id) = if idx % 2 == 0 {
            (
                AtomicCombiner::DirectMonoid {
                    op: ScanMonoidOp::Add,
                    carrier: ScanScalarCarrier::Int,
                },
                ScanIdentity::IntZero,
            )
        } else {
            (
                AtomicCombiner::AffineLinear {
                    semiring: ScanSemiring::MaxAdd,
                    carrier: ScanScalarCarrier::Int,
                },
                ScanIdentity::AffineIdentity(ScanSemiring::MaxAdd),
            )
        };
        ids.push(id.clone());
        slots.push(ScanCombineSlot {
            slot_index: idx as u32,
            carrier: ScanScalarCarrier::Int,
            combiner: comb,
            identity: id,
            depends_on_slots: if idx > 0 {
                vec![(idx - 1) as u32]
            } else {
                Vec::new()
            },
        });
    }
    ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Tupled(slots),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::Tuple(ids),
        ScanAlgebraicProof {
            associative: true,
            commutative: false,
            idempotent: false,
            has_identity: true,
            monotone_non_decreasing: false,
            strictly_increasing: false,
        },
    )
}

#[test]
fn zir_scan_lowering_and_eval_scale_linearly_1x_to_8x() -> TestResult {
    let rep_lower = check_scaling(
        "zir_scan_tupled_lower_1x_8x",
        24,
        3,
        build_tupled_plan,
        |plan| {
            let mut interner = Interner::new();
            let ir = lower_scan_plan_to_zir(plan, &mut interner);
            assert!(ir.as_ref().is_ok_and(|x| x.verify_digest(&interner)));
            black_box(ir.ok().map(|x| x.digest));
        },
    )?;
    assert_scaling(&rep_lower);

    let rep_aff = check_scaling(
        "zir_scan_blelloch_affine_1x_8x",
        512,
        3,
        |n| {
            (0..n)
                .map(|i| {
                    AffineElem::new(
                        ExtInt::finite((i % 5) as i64 - 2),
                        ExtInt::finite((i % 7) as i64 - 3),
                    )
                })
                .collect::<Vec<_>>()
        },
        |elems| {
            let id = affine_identity(ScanSemiring::MaxAdd);
            let res = blelloch_scan_monoid(ScanDirection::Inclusive, elems, id, |l, r| {
                compose_affine(ScanSemiring::MaxAdd, l, r)
            });
            black_box(res.0.len());
        },
    )?;
    assert_scaling(&rep_aff);

    let rep_fsm = check_scaling(
        "zir_scan_blelloch_fsm_1x_8x",
        256,
        3,
        |n| {
            (0..n)
                .map(|i| FsmMap {
                    table: vec![
                        ((i + 1) % 8) as u32,
                        ((i + 3) % 8) as u32,
                        ((i + 5) % 8) as u32,
                        ((i + 7) % 8) as u32,
                        ((i + 2) % 8) as u32,
                        ((i + 4) % 8) as u32,
                        ((i + 6) % 8) as u32,
                        (i % 8) as u32,
                    ],
                })
                .collect::<Vec<_>>()
        },
        |elems| {
            let res = blelloch_scan_monoid(
                ScanDirection::Exclusive,
                elems,
                fsm_identity(8),
                compose_fsm,
            );
            black_box(res.1.table.len());
        },
    )?;
    assert_scaling(&rep_fsm);
    Ok(())
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    use zed_benchkit::{BenchError, BytesExpectation, black_box, check_scaling};
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc",
        64,
        2,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
