#![forbid(unsafe_code)]
//! Hardware-PMU `1x`-vs-`8x` scaling benchmarks for `zed_verify::termination`:
//! 1. BKN07 mutual-SCC lexicographic ranking verification (`O(n)`, `MustAllocate`).
//! 2. `TerminationCert` encode + decode + Farkas `ExplicitMeasure` verification (`O(n)`, `MustAllocate`).
//! 3. `BytesExpectation::ExpectZero` negative control & positive zero-alloc check.
//! 4. Quadratic `O(n^2)` negative control proving `check_scaling` rejects superlinear blowup.

use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::termination::verify_termination_cert_against_zir;
use zed_verify::{
    AffineMeasure, FarkasCert, FarkasStep, Grade, LexLevelSpec, LinearIneq,
    LinearObligationWitness, LinearProblem, MeasureCallWitness, TermCallEdge, TermEdgeOrigin,
    TermSizeEdge, TermSizeRel, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, VarDomain, decode_termination_cert, encode_termination_cert,
    verify_termination_cert, verify_termination_certs_against_zir,
};
use zed_zir::{ApplyTarget, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirModule, ZirType};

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
    let floor = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq::from_pairs(&[(0, -1)], -1)],
            goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    };
    let dec = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int, VarDomain::Int],
            premises: vec![
                LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1),
                LinearIneq::from_pairs(&[(0, 1), (1, -1)], 1),
            ],
            goal: Some(LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    };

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

fn build_zir_ring_fixture(n: usize) -> (TerminationCert, ZirModule, Interner) {
    let cert = build_lex_ring_cert(n);
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let mut funcs = Vec::with_capacity(n);
    for i in 0..n {
        let sym = interner.intern(&format!("ring_fn_{i}"));
        let res = b.begin_function(sym, &[ParamSpec::new(any_f.clone())], true, sp);
        assert!(res.is_ok());
        if let Ok(entry) = res {
            funcs.push(entry);
        }
    }
    for i in 0..n {
        let (_, body, ref ps) = funcs[i];
        let next_fid = funcs[(i + 1) % n].0;
        let arg = if i + 1 == n {
            let sub = b.emit_prim(body, PrimOp::AtomPayload, &[ps[0]], any_f.clone(), sp);
            assert!(sub.is_ok());
            sub.map_or(ps[0], |(_, v)| v)
        } else {
            ps[0]
        };
        let app = b.emit_apply(
            body,
            ApplyTarget::Direct(next_fid),
            &[arg],
            std::slice::from_ref(&any_f),
            sp,
        );
        assert!(app.is_ok());
        if let Ok((_, outs)) = app {
            assert!(b.set_region_results(body, &outs).is_ok());
        }
    }
    (cert, b.finish(), interner)
}

fn build_singleton_scc_batch_fixture(n: usize) -> (Vec<TerminationCert>, ZirModule, Interner) {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut certs = Vec::with_capacity(n);
    for i in 0..n {
        let name = format!("id_scc_{i}");
        let sym = interner.intern(&name);
        let res = b.begin_function(sym, &[ParamSpec::new(int_f.clone())], true, sp);
        assert!(res.is_ok());
        if let Ok((_, body, ps)) = res {
            assert!(b.set_region_results(body, &ps).is_ok());
        }
        certs.push(TerminationCert::new(TerminationSccCert {
            scc_id: i as u32,
            members: vec![TerminationMemberSpec {
                name,
                param_count: 1,
                own_frame_bytes: 32,
                has_heap_alloc: false,
                has_combinator_alloc: false,
                has_negative_mu_call: false,
                has_indirect_call: false,
                external_callees: Vec::new(),
            }],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: true,
            claimed_static_bytes: Some(32),
        }));
    }
    (certs, b.finish(), interner)
}

fn build_wide_affine_sum_fixture(n: usize) -> (TerminationCert, ZirModule, Interner) {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let specs = vec![ParamSpec::new(int_f.clone()); n];
    let sym = interner.intern("wide_sum");
    let res = b.begin_function(sym, &specs, true, sp);
    assert!(res.is_ok());
    if let Ok((_, body, ps)) = res {
        let mut acc = ps[0];
        for &p in &ps[1..] {
            let add_res = b.emit_prim(body, PrimOp::Add, &[acc, p], int_f.clone(), sp);
            assert!(add_res.is_ok());
            if let Ok((_, next_acc)) = add_res {
                acc = next_acc;
            }
        }
        assert!(b.set_region_results(body, &[acc]).is_ok());
    }
    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 99,
        members: vec![TerminationMemberSpec {
            name: "wide_sum".to_owned(),
            param_count: n as u32,
            own_frame_bytes: 64,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        }],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    (cert, b.finish(), interner)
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
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} failed linear work expectation (min 4.0x, got {:.2}x)",
        report.name,
        report.work_ratio,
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

    let zir_bound_rep = check_scaling(
        "term_verify_zir_bound_ring",
        64,
        3,
        build_zir_ring_fixture,
        |(cert, module, interner)| {
            let rep = verify_termination_cert_against_zir(cert, module, interner);
            assert!(rep.is_ok());
            black_box(rep)
        },
    )?;
    assert_linear_scaling(&zir_bound_rep);

    let batch_sccs_rep = check_scaling(
        "term_verify_zir_batch_singleton_sccs_64_to_512",
        64,
        3,
        build_singleton_scc_batch_fixture,
        |(certs, module, interner)| {
            let reps = verify_termination_certs_against_zir(certs, module, interner);
            assert!(reps.as_ref().is_ok_and(|r| r.len() == certs.len()));
            black_box(reps)
        },
    )?;
    assert_linear_scaling(&batch_sccs_rep);

    let wide_sum_rep = check_scaling(
        "term_verify_zir_wide_affine_sum_128_to_1024",
        128,
        3,
        build_wide_affine_sum_fixture,
        |(cert, module, interner)| {
            let rep = verify_termination_cert_against_zir(cert, module, interner);
            assert!(rep.is_ok());
            black_box(rep)
        },
    )?;
    assert_linear_scaling(&wide_sum_rep);

    // Explicit ExpectZero negative control: allocating report MUST fail ExpectZero,
    // while a genuine zero-alloc linear scan MUST pass ExpectZero!
    assert!(
        lex_rep.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "ExpectZero must reject an allocating verification benchmark"
    );
    let zero_alloc_rep = check_scaling(
        "term_verify_zero_alloc_control",
        2048,
        3,
        |n| (0..n).map(|i| i as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                acc = acc.wrapping_add(x.rotate_left(3));
            }
            black_box(acc)
        },
    )?;
    assert!(
        zero_alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_ok(),
        "zero-alloc control unexpectedly allocated bytes: {:?} -> {:?}",
        zero_alloc_rep.bytes_small,
        zero_alloc_rep.bytes_large,
    );
    assert!(
        zero_alloc_rep
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "zero-alloc control work_ratio {:.2}x failed linear bound",
        zero_alloc_rep.work_ratio,
    );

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
