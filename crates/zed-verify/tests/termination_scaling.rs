#![forbid(unsafe_code)]
//! Hardware-PMU `1x`-vs-`8x` scaling benchmarks for `zed_verify::termination`:
//! 1. BKN07 mutual-SCC lexicographic ranking verification (`O(n)`, `MustAllocate`).
//! 2. `TerminationCert` encode + decode + Farkas `ExplicitMeasure` verification (`O(n)`, `MustAllocate`).
//! 3. Quadratic `O(n^2)` negative control proving `check_scaling` rejects superlinear blowup.

use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    check_scaling,
};
use zed_num::Int;
use zed_verify::{
    AffineMeasure, Grade, LexLevelSpec, MeasureCallWitness, TermCallEdge, TermEdgeOrigin,
    TermSizeEdge, TermSizeRel, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, build_measure_decrease_witness, build_measure_floor_witness,
    decode_termination_cert, encode_termination_cert, verify_termination_cert,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn build_lex_ring_cert(n: usize) -> TerminationCert {
    let mut members = Vec::with_capacity(n);
    let mut call_edges = Vec::with_capacity(n);
    let mut slots = Vec::with_capacity(n);
    for i in 0..n {
        members.push(TerminationMemberSpec {
            name: format!("ring_fn_{i}"),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        });
        let next = ((i + 1) % n) as u32;
        let rel = if i + 1 == n {
            TermSizeRel::Strict
        } else {
            TermSizeRel::Weak
        };
        call_edges.push(TermCallEdge {
            caller: i as u32,
            callee: next,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel,
                origin: TermEdgeOrigin::StructuralSubterm,
            }],
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        });
        slots.push(Some(0));
    }
    TerminationCert::new(TerminationSccCert {
        scc_id: 1,
        members,
        call_edges,
        proof: TerminationProofWitness::LexicographicRank {
            levels: vec![LexLevelSpec::ParamTuple { slots }],
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    })
}

fn build_measure_ring_cert(n: usize) -> TerminationCert {
    let mut members = Vec::with_capacity(n);
    let mut call_edges = Vec::with_capacity(n);
    let mut member_measures = Vec::with_capacity(n);
    let mut call_witnesses = Vec::with_capacity(n);
    let aff = AffineMeasure {
        terms: vec![(0, Int::one())],
        constant: Int::zero(),
    };
    let floor = build_measure_floor_witness(&aff, 1);
    let dec = build_measure_decrease_witness(&aff, 1, &aff, 1);

    for i in 0..n {
        members.push(TerminationMemberSpec {
            name: format!("meas_fn_{i}"),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        });
        member_measures.push(aff.clone());
        call_edges.push(TermCallEdge {
            caller: i as u32,
            callee: ((i + 1) % n) as u32,
            edges: Vec::new(),
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        });
        call_witnesses.push(MeasureCallWitness {
            call_edge_idx: i as u32,
            floor: floor.clone(),
            decrease: dec.clone(),
        });
    }
    TerminationCert::new(TerminationSccCert {
        scc_id: 2,
        members,
        call_edges,
        proof: TerminationProofWitness::ExplicitMeasure {
            member_measures,
            call_witnesses,
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    })
}

fn assert_linear_scaling(report: &ScalingReport) {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({:?} -> {:?}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    assert!(
        !report.above_preferred && report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must observe heap allocations",
        report.name,
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes_ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO,
        );
    }
}

#[test]
fn termination_verify_linear_scaling_and_negative_control() -> Result<(), Box<dyn std::error::Error>>
{
    let lex_rep = check_scaling(
        "term_verify_bkn07_lex_ring",
        200,
        3,
        build_lex_ring_cert,
        |cert| {
            let rep = verify_termination_cert(cert);
            assert!(
                rep.as_ref()
                    .is_ok_and(|r| r.grade == Grade::Proved && r.verified_preallocated)
            );
            black_box(rep)
        },
    )?;
    assert_linear_scaling(&lex_rep);

    let codec_meas_rep = check_scaling(
        "term_cert_codec_and_measure_verify",
        100,
        3,
        build_measure_ring_cert,
        |cert| {
            let bytes = encode_termination_cert(cert);
            let dec = decode_termination_cert(&bytes);
            assert!(dec.is_ok());
            let rep = dec.as_ref().ok().map(verify_termination_cert);
            assert!(rep.as_ref().is_some_and(Result::is_ok));
            black_box((bytes, dec, rep))
        },
    )?;
    assert_linear_scaling(&codec_meas_rep);

    // Explicit quadratic negative control: verifies check_scaling rejects O(n^2) (~64x).
    let quad_res = check_scaling(
        "term_verify_quadratic_negative_control",
        120,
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
    match quad_res {
        Err(err) => {
            eprintln!("quadratic negative control rejected as expected: {err}");
        }
        Ok(rep) => {
            assert!(
                rep.work_ratio > HARD_LIMIT_RATIO,
                "expected quadratic negative control to exceed hard cap {:.1}x, got {:.2}x",
                HARD_LIMIT_RATIO,
                rep.work_ratio,
            );
        }
    }
    Ok(())
}
