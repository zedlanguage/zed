//! Hardware-PMU `1x -> 8x` scaling benchmarks for [`zed_verify::cost_cert`]
//! (`R6-03/cost-plan`):
//! 1. `O(|cert|)` canonical binary decode + independent verification (`256 -> 2,048` certs,
//!    `BytesExpectation::MustAllocate`, `<= 9.0x` preferred).
//! 2. `O(1)` steady-state zero-allocation dominance check (`1,024 -> 8,192` table size,
//!    fixed query count, `BytesExpectation::ExpectZero` `0 -> 0 B`, `<= 1.5x`).
//! 3. Quadratic `O(n^2)` and allocating `ExpectZero` negative controls proving
//!    every scaling and zero-allocation check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, WorkExpectation,
    check_scaling,
};
use zed_hash::Digest;
use zed_verify::{
    CostBoundsSummary, CostCert, CostClaim, CostClaimKind, CostExpr, Grade, MemoryContract,
    SizeVar, check_claim_dominates_zero_alloc, decode_cost_cert, encode_cost_cert,
    verify_cost_cert,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn make_cert(idx: u16) -> CostCert {
    let n = CostExpr::var(SizeVar::Param(idx % 4));
    let lg = CostExpr::log_var(SizeVar::Param(idx % 4));
    let n_lg = n.mul(&lg);
    let mut bytes = [0u8; 32];
    bytes[0] = (idx & 0xFF) as u8;
    bytes[1] = (idx >> 8) as u8;
    CostCert {
        subject_digest: Digest::from_bytes(bytes),
        unit_cost_required: true,
        summary: CostBoundsSummary {
            work_lb: CostExpr::constant(1),
            work_ub: CostExpr::constant(3).mul(&n_lg).add(&CostExpr::constant(4)),
            depth_ub: lg.add(&CostExpr::constant(2)),
            alloc_bytes_ub: CostExpr::zero(),
            stack_bytes_ub: 128,
            fused: true,
            preallocated_bytes: None,
        },
        work_claim: Some(CostClaim {
            kind: CostClaimKind::BigO,
            bound: n_lg,
        }),
        depth_claim: Some(CostClaim {
            kind: CostClaimKind::BigO,
            bound: lg,
        }),
        super_linearithmic_reason: None,
        memory_contract: MemoryContract {
            noalloc: true,
            preallocated_bytes: None,
            fused: true,
            stack_bytes_limit: Some(512),
        },
    }
}

#[test]
fn cost_cert_pmu_scaling_and_negative_controls() -> BenchRes {
    // 1. O(|cert|) decode + verify batch (`MustAllocate`, linear work & bytes <= 9.0x)
    let decode_verify = check_scaling(
        "cost_cert_decode_and_verify",
        256,
        3,
        |n| {
            (0..n)
                .map(|i| encode_cost_cert(&make_cert((i % 1024) as u16)))
                .collect::<Vec<Vec<u8>>>()
        },
        |payloads| {
            let mut proved = 0usize;
            for raw in payloads {
                if let Ok(cert) = decode_cost_cert(raw)
                    && let Ok(rep) = verify_cost_cert(&cert)
                    && rep.grade == Grade::Proved
                {
                    proved += 1;
                }
            }
            assert_eq!(proved, payloads.len());
            black_box(proved)
        },
    )?;
    eprintln!(
        "[cost_cert_decode_and_verify] work={:.2}x ({} -> {} {:?}), bytes={:?} ({} -> {} B)",
        decode_verify.work_ratio,
        decode_verify.work_small,
        decode_verify.work_large,
        decode_verify.metric,
        decode_verify.bytes_ratio,
        decode_verify.bytes_small,
        decode_verify.bytes_large,
    );
    decode_verify.assert_bytes(BytesExpectation::MustAllocate)?;
    decode_verify.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        decode_verify.work_ratio <= PREFERRED_RATIO,
        "work_ratio {:.2}x exceeded preferred {PREFERRED_RATIO:.1}x",
        decode_verify.work_ratio
    );
    if let Some(br) = decode_verify.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "bytes_ratio {br:.2}x exceeded preferred {PREFERRED_RATIO:.1}x"
        );
    }

    // 2. O(1) steady-state zero-alloc dominance check (`ExpectZero`, <= 1.5x)
    let o1_dom = check_scaling(
        "cost_cert_dominance_zero_alloc_o1",
        1_024,
        3,
        |n| {
            (0..n)
                .map(|i| make_cert((i % 64) as u16))
                .collect::<Vec<CostCert>>()
        },
        |certs| {
            let len = certs.len();
            let mut ok_count = 0usize;
            for step in 0..4_096usize {
                let c = &certs[(step * 17) % len];
                if let Some(cl) = &c.work_claim
                    && check_claim_dominates_zero_alloc(&cl.bound, cl.kind, &c.summary.work_ub)
                {
                    ok_count += 1;
                }
            }
            assert_eq!(ok_count, 4_096);
            black_box(ok_count)
        },
    )?;
    eprintln!(
        "[cost_cert_dominance_zero_alloc_o1] work={:.2}x ({} -> {} {:?}), bytes={} -> {} B",
        o1_dom.work_ratio,
        o1_dom.work_small,
        o1_dom.work_large,
        o1_dom.metric,
        o1_dom.bytes_small,
        o1_dom.bytes_large,
    );
    o1_dom.assert_bytes(BytesExpectation::ExpectZero)?;
    o1_dom.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    assert_eq!(o1_dom.bytes_small, 0);
    assert_eq!(o1_dom.bytes_large, 0);

    // 3. Negative controls: quadratic work must fail; allocating closure under ExpectZero must fail
    let quad = check_scaling(
        "neg_ctrl_quadratic_cost_cert",
        160,
        3,
        |n| vec![1u64; n],
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad {
        Err(err) => eprintln!("[neg_ctrl_quadratic_cost_cert] rejected as expected: {err}"),
        Ok(rep) => {
            assert!(
                rep.work_ratio > HARD_LIMIT_RATIO,
                "quadratic control must exceed hard cap {HARD_LIMIT_RATIO:.1}x, got {:.2}x",
                rep.work_ratio
            );
        }
    }

    let alloc_ctrl = check_scaling(
        "neg_ctrl_expect_zero_cost_cert",
        128,
        3,
        |n| n,
        |&n| black_box(vec![1u8; n]),
    )?;
    assert!(
        alloc_ctrl
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "ExpectZero negative control MUST reject heap allocation"
    );
    Ok(())
}
