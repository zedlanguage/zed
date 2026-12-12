//! Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls
//! for the adversarial audit complexity fixes across `zed-verify` and `zed-opt`
//! (see `crates/zed-types/tests/r9_audit_types_scaling.rs` for `zed-types`):
//! - V5 (`fptaylor/taylor.rs`): `verify_fptaylor_dag` `worst_case_corner` over `I` inputs
//! - V6 (`termination_zir_bounds.rs`): worklist inductive-bound GFP over `M`-member SCC
//! - O7 (`ad_opt/{cleanup,rebuild}.rs`): topological AD cleanup + rebuild on reverse-stored ZIR
//! - Negative controls: quadratic work-limit failure and `ExpectZero` allocation failure

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, keep,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_opt::ad_opt::{AdOptConfig, optimize_ad_module};
use zed_span::Span;
use zed_verify::termination::{
    build_guarded_linear_decrease_witness, verify_termination_cert_against_zir,
};
use zed_verify::{
    ErrorBudget, FpFormat, FpNode, FpOp, FpTaylorDag, LexLevelSpec, RatInterval,
    SlotNumericWitness, TermCallEdge, TermEdgeOrigin, TermSizeEdge, TermSizeRel, TerminationCert,
    TerminationMemberSpec, TerminationProofWitness, TerminationSccCert, verify_fptaylor_dag,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    Purity, RegionKind, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn assert_linear(report: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded preferred {:.1}x (hard cap {:.1}x)",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report.bytes_ratio.ok_or("expected bytes ratio")?;
    assert!(
        br <= PREFERRED_RATIO,
        "{} bytes_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        br,
        PREFERRED_RATIO,
    );
    Ok(())
}

fn sp() -> Span {
    Span::synthetic()
}

fn int_f() -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        purity: Purity::Pure,
        ..EdgeFact::default()
    }
}

fn bool_f() -> EdgeFact {
    EdgeFact {
        ty: ZirType::Bool,
        purity: Purity::Pure,
        ..EdgeFact::default()
    }
}

#[test]
fn v5_fptaylor_worst_case_corner_scales_nlogn() -> TestRes {
    let report = check_scaling(
        "v5_fptaylor_worst_case_corner",
        64,
        RUNS,
        |n| {
            let mut dag = FpTaylorDag::new();
            let dom = RatInterval::new(Rat::from_int(Int::from(-1)), Rat::from_int(Int::from(1)))
                .unwrap_or_else(|| RatInterval::point(Rat::zero()));
            let mut acc = dag.push(FpNode::new(
                FpOp::Input {
                    index: (n - 1) as u32,
                    domain: dom.clone(),
                },
                FpFormat::F32,
            ));
            for i in (0..(n - 1)).rev() {
                let inp = dag.push(FpNode::new(
                    FpOp::Input {
                        index: i as u32,
                        domain: dom.clone(),
                    },
                    FpFormat::F32,
                ));
                acc = dag.push(FpNode::new(FpOp::Add(acc, inp), FpFormat::F32));
            }
            let tiny = Rat::new(Int::one(), Int::from(1_000_000_000_000i64))
                .unwrap_or_else(|_| Rat::one());
            (dag, ErrorBudget::Abs(tiny))
        },
        |(dag, budget)| {
            let res = verify_fptaylor_dag(black_box(dag), black_box(budget));
            assert!(res.is_err());
            black_box(res)
        },
    )?;
    assert_linear(&report)
}

struct MutualSccFixture {
    interner: Interner,
    zir: ZirModule,
    cert: TerminationCert,
}

fn build_mutual_scc_fixture(m_count: usize) -> Result<MutualSccFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let mut fids = Vec::with_capacity(m_count);
    let mut bodies = Vec::with_capacity(m_count);
    let mut params = Vec::with_capacity(m_count);
    let nat = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval::at_least(
            Int::zero(),
        ))),
        purity: Purity::Pure,
        ..EdgeFact::default()
    };
    for i in 0..m_count {
        let name = interner.intern(&format!("m_{i}"));
        let (fid, body, p) =
            b.begin_function(name, &[ParamSpec::new(nat.clone())], i == 0, sp())?;
        if i == 0 {
            b.set_entry(fid);
        }
        fids.push(fid);
        bodies.push(body);
        params.push(p[0]);
    }
    for i in 0..m_count {
        let body = bodies[i];
        let p0 = params[i];
        let next_fid = fids[(i + 1) % m_count];
        let (_, z) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f(), sp())?;
        let (_, cond) = b.emit_prim(body, PrimOp::Gt, &[p0, z], bool_f(), sp())?;
        let (br_done, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])?;
        let (_, ret0) = b.emit_const(br_done, ConstVal::Int(Int::zero()), int_f(), sp())?;
        b.set_region_results(br_done, &[ret0])?;

        let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])?;
        let (_, one) = b.emit_const(br_rec, ConstVal::Int(Int::one()), int_f(), sp())?;
        let (_, dec) = b.emit_prim(br_rec, PrimOp::Sub, &[rp[0], one], int_f(), sp())?;
        let (_, call_out) = b.emit_apply(
            br_rec,
            ApplyTarget::Direct(next_fid),
            &[dec],
            &[int_f()],
            sp(),
        )?;
        b.set_region_results(br_rec, &[call_out[0]])?;

        let (_, gout) = b.emit_gamma(body, cond, &[p0], &[br_done, br_rec], &[int_f()], sp())?;
        b.set_region_results(body, &[gout[0]])?;
    }
    let zir = b.finish();
    let members: Vec<TerminationMemberSpec> = (0..m_count)
        .map(|i| TerminationMemberSpec {
            name: format!("m_{i}"),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        })
        .collect();
    let num_w = build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one());
    let call_edges: Vec<TermCallEdge> = (0..m_count)
        .map(|i| TermCallEdge {
            caller: i as u32,
            callee: ((i + 1) % m_count) as u32,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::NumericDiff,
            }],
            is_tail_call: false,
            numeric_witnesses: vec![SlotNumericWitness {
                src_param: 0,
                dst_param: 0,
                witness: num_w.clone(),
            }],
        })
        .collect();
    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 1,
        members,
        call_edges,
        proof: TerminationProofWitness::LexicographicRank {
            levels: vec![LexLevelSpec::ParamTuple {
                slots: vec![Some(0); m_count],
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    Ok(MutualSccFixture {
        interner,
        zir,
        cert,
    })
}

#[test]
fn v6_termination_mutual_scc_inductive_bounds_scales_nlogn() -> TestRes {
    let report = check_scaling(
        "v6_termination_mutual_scc_bounds",
        16,
        RUNS,
        build_mutual_scc_fixture,
        |res| {
            let fx = res.as_ref().ok()?;
            verify_termination_cert_against_zir(
                black_box(&fx.cert),
                black_box(&fx.zir),
                &fx.interner,
            )
            .ok()
        },
    )?;
    assert_linear(&report)
}

#[test]
fn o7_ad_cleanup_topo_reverse_nodes_scales_linearly() -> TestRes {
    let cfg = AdOptConfig::default();
    let report = check_scaling(
        "o7_ad_cleanup_topo_reverse",
        128,
        RUNS,
        |n| -> Result<ZirModule, Box<dyn Error>> {
            let mut interner = Interner::new();
            let mut b = ModuleBuilder::new();
            let (fid, body, ps) = b.begin_function(
                interner.intern("ad_chain"),
                &[ParamSpec::new(int_f())],
                true,
                sp(),
            )?;
            b.set_entry(fid);
            let (_, one) = b.emit_const(body, ConstVal::Int(Int::one()), int_f(), sp())?;
            let mut cur = ps[0];
            for _ in 0..n {
                let (_, next) = b.emit_prim(body, PrimOp::Add, &[cur, one], int_f(), sp())?;
                cur = next;
            }
            b.set_region_results(body, &[cur])?;
            let mut m = b.finish();
            if let Some(reg) = m.regions.get_mut(body) {
                reg.nodes.reverse();
            }
            Ok(m)
        },
        |res| {
            let m = res.as_ref().ok()?;
            optimize_ad_module(black_box(m), &cfg).ok()
        },
    )?;
    assert_linear(&report)
}

#[test]
fn negative_controls_quadratic_work_and_unexpected_alloc_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i as u64).wrapping_mul(j as u64)));
                }
            }
            keep(&acc);
            acc
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on O(n^2) loop, got {quad:?}"
    );

    let alloc_rep = check_scaling(
        "neg_ctrl_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push(black_box(i as u64));
            }
            keep(&v);
            v.len()
        },
    )?;
    let alloc_check = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_check, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation under ExpectZero, got {alloc_check:?}"
    );
    Ok(())
}
