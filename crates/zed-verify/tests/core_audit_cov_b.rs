//! Wave 2 coverage closure tests for `zed-verify`.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration test assertions"
)]

use zed_hash::Digest;
use zed_num::FloatFormat;
use zed_num::{Int, Rat};
use zed_verify::fptaylor::{
    ErrorBudget, FixedFormat, FpFormat, FpNode, FpOp, FpTaylorDag, IntContainer, RatInterval,
    certify_fptaylor, dag_digest, decode_fptaylor_cert, encode_fptaylor_cert, fixed_container_bits,
    fixed_range, fptaylor_cert_digest, is_exact_const_in_format, rat_inv_pow2, rat_pow2,
    required_int_bits, synthesize_fixed_plan, verify_fixed_dag, verify_fptaylor_cert,
    verify_fptaylor_dag,
};
use zed_verify::termination::{
    AffineMeasure, NumericEdgeWitness, build_constant_halving_witness,
    build_constant_halving_witness_with_floor, build_guarded_halving_witness,
    build_guarded_linear_decrease_witness, build_halving_as_linear_decrease_witness,
    build_linear_decrease_witness, build_measure_decrease_witness, build_measure_floor_witness,
    build_weak_non_increase_witness,
};
use zed_verify::{
    ContainerFuseSubKind, RecFuseCert, RecFuseKind, RecFuseStep, RecFuseWitness,
    compute_rec_fuse_cert_digest, decode_rec_fuse_cert, encode_rec_fuse_cert,
};
use zed_zir::{FuncId, NodeId, RegionId, ValueId};

fn r(num: i64, den: i64) -> Rat {
    Rat::new(Int::from(num), Int::from(den)).expect("ok")
}

fn witness_has_premises(w: &NumericEdgeWitness) -> bool {
    match w {
        NumericEdgeWitness::LinearDecrease {
            floor, decrease, ..
        }
        | NumericEdgeWitness::ConstantHalving {
            floor, decrease, ..
        } => !floor.problem.premises.is_empty() && !decrease.problem.premises.is_empty(),
        NumericEdgeWitness::WeakNonIncrease {
            floor,
            non_increase,
            ..
        } => !floor.problem.premises.is_empty() && !non_increase.problem.premises.is_empty(),
    }
}

#[test]
fn termination_builders_all_variants_and_edges() {
    let lb = Int::from(0i64);
    let glb = Int::from(1i64);
    let step = Int::from(2i64);

    assert!(witness_has_premises(
        &build_guarded_linear_decrease_witness(&lb, &glb, &step)
    ));
    assert!(witness_has_premises(&build_guarded_halving_witness(
        2, &lb, &glb
    )));
    assert!(witness_has_premises(&build_guarded_halving_witness(
        3,
        &Int::from(1i64),
        &Int::from(2i64),
    )));
    assert!(witness_has_premises(
        &build_halving_as_linear_decrease_witness(2, &lb)
    ));
    assert!(witness_has_premises(&build_weak_non_increase_witness(
        &lb,
        &glb,
        &Int::from(0i64)
    )));
    assert!(witness_has_premises(&build_linear_decrease_witness(
        &lb,
        &Int::from(1i64)
    )));
    assert!(witness_has_premises(&build_constant_halving_witness(2)));
    assert!(witness_has_premises(
        &build_constant_halving_witness_with_floor(4, &Int::from(2i64),)
    ));

    let m1 = AffineMeasure {
        terms: vec![(0, Int::from(1i64)), (1, Int::from(2i64))],
        constant: Int::from(3i64),
    };
    let m2 = AffineMeasure {
        terms: vec![(0, Int::from(1i64)), (1, Int::from(1i64))],
        constant: Int::from(0i64),
    };
    let wf = build_measure_floor_witness(&m1, 2);
    assert!(!wf.problem.premises.is_empty());
    let wd = build_measure_decrease_witness(&m1, 2, &m2, 2);
    assert!(!wd.problem.premises.is_empty());
}

#[test]
fn fptaylor_all_ops_formats_and_error_paths() {
    let dom = RatInterval::new(r(1, 1), r(4, 1)).expect("ok");
    let mut dag = FpTaylorDag::default();
    let n0 = dag.push(FpNode::new(
        FpOp::Input {
            index: 0,
            domain: dom.clone(),
        },
        FpFormat::F64,
    ));
    let n1 = dag.push(FpNode::new(
        FpOp::Input {
            index: 1,
            domain: dom.clone(),
        },
        FpFormat::F64,
    ));
    let n2 = dag.push(FpNode::new(FpOp::Const(r(3, 2)), FpFormat::F64));
    let n3 = dag.push(FpNode::new(FpOp::Neg(n0), FpFormat::F64));
    let n4 = dag.push(FpNode::new(FpOp::Abs(n3), FpFormat::F64));
    let n5 = dag.push(FpNode::new(FpOp::Add(n4, n1), FpFormat::F64));
    let n6 = dag.push(FpNode::new(FpOp::Sub(n5, n2), FpFormat::F32));
    let n7 = dag.push(FpNode::new(FpOp::Mul(n6, n1), FpFormat::F32));
    let n8 = dag.push(FpNode::new(FpOp::Div(n7, n0), FpFormat::F64));
    let n9 = dag.push(
        FpNode::new(FpOp::Fma(n0, n1, n2), FpFormat::F64)
            .with_extra_rel(r(1, 1_000_000))
            .with_extra_abs(r(1, 1_000_000)),
    );
    let _n10 = dag.push(FpNode::new(FpOp::Sqrt(n9), FpFormat::F64));
    let _ = n8;

    assert!(dag.nodes[0].is_rounding_free());
    assert!(dag.nodes[2].is_rounding_free());
    assert!(dag.nodes[3].is_rounding_free());
    assert!(!dag.nodes[5].is_rounding_free());
    let _ = dag_digest(&dag);

    let budget = ErrorBudget::Abs(r(1, 100));
    let rep = verify_fptaylor_dag(&dag, &budget).expect("ok");
    assert!(rep.value_interval.lo <= rep.value_interval.hi);

    let cert = certify_fptaylor(&dag, budget.clone()).expect("ok");
    let _ = fptaylor_cert_digest(&cert);
    let enc = encode_fptaylor_cert(&cert);
    let dec = decode_fptaylor_cert(&enc).expect("ok");
    assert_eq!(dec, cert);
    assert!(verify_fptaylor_cert(&dag, &dec).is_ok());
    assert!(decode_fptaylor_cert(b"BAD").is_err());

    let both = ErrorBudget::Both {
        abs: r(1, 10),
        rel: r(1, 10),
    };
    assert!(verify_fptaylor_dag(&dag, &both).is_ok());
    assert!(verify_fptaylor_dag(&dag, &ErrorBudget::Rel(r(1, 10))).is_ok());

    let tiny = ErrorBudget::Abs(r(1, 1_000_000_000_000_000_000));
    assert!(verify_fptaylor_dag(&dag, &tiny).is_err());
}

#[test]
fn fptaylor_div_zero_and_neg_sqrt_errors() {
    let dom_neg = RatInterval::new(r(-2, 1), r(2, 1)).expect("ok");
    let budget = ErrorBudget::Abs(r(1, 100));
    let div_zero_dag = FpTaylorDag {
        nodes: vec![
            FpNode::new(
                FpOp::Input {
                    index: 0,
                    domain: dom_neg.clone(),
                },
                FpFormat::F64,
            ),
            FpNode::new(FpOp::Div(0, 0), FpFormat::F64),
        ],
    };
    assert!(verify_fptaylor_dag(&div_zero_dag, &budget).is_err());

    let neg_sqrt_dag = FpTaylorDag {
        nodes: vec![
            FpNode::new(
                FpOp::Input {
                    index: 0,
                    domain: dom_neg,
                },
                FpFormat::F64,
            ),
            FpNode::new(FpOp::Sqrt(0), FpFormat::F64),
        ],
    };
    assert!(verify_fptaylor_dag(&neg_sqrt_dag, &budget).is_err());
}

#[test]
fn fptaylor_exact_const_and_fixed_synthesis() {
    let half = r(1, 2);
    let third = r(1, 3);
    assert!(is_exact_const_in_format(&r(0, 1), FpFormat::F32));
    assert!(is_exact_const_in_format(&third, FpFormat::Exact));
    assert!(!is_exact_const_in_format(&third, FpFormat::F64));
    assert!(is_exact_const_in_format(&half, FpFormat::F16));
    assert!(is_exact_const_in_format(&half, FpFormat::Bf16));
    assert!(is_exact_const_in_format(&half, FpFormat::F32));
    assert!(is_exact_const_in_format(&half, FpFormat::F64));
    let subnormal_f16 = rat_inv_pow2(20);
    assert!(is_exact_const_in_format(&subnormal_f16, FpFormat::F16));
    let huge = rat_pow2(200);
    assert!(!is_exact_const_in_format(&huge, FpFormat::F16));

    let fixed_fmt = FixedFormat {
        int_bits: 8,
        frac_bits: 4,
        signed: true,
    };
    assert!(is_exact_const_in_format(&half, FpFormat::Fixed(fixed_fmt)));
    assert!(fixed_range(fixed_fmt).is_some());
    assert_eq!(fixed_container_bits(fixed_fmt), Some(IntContainer::I16));
    assert_eq!(
        fixed_container_bits(FixedFormat {
            int_bits: 16,
            frac_bits: 8,
            signed: true
        }),
        Some(IntContainer::I32)
    );
    assert_eq!(
        fixed_container_bits(FixedFormat {
            int_bits: 32,
            frac_bits: 16,
            signed: true
        }),
        Some(IntContainer::I64)
    );
    assert_eq!(
        fixed_container_bits(FixedFormat {
            int_bits: 60,
            frac_bits: 16,
            signed: true
        }),
        Some(IntContainer::I128)
    );
    assert_eq!(
        fixed_container_bits(FixedFormat {
            int_bits: 120,
            frac_bits: 16,
            signed: true
        }),
        None
    );

    let dom = RatInterval::new(r(1, 1), r(4, 1)).expect("ok");
    assert!(required_int_bits(&dom, 4, true).is_some());
    assert!(required_int_bits(&dom, 4, false).is_some());

    let simple_dag = FpTaylorDag {
        nodes: vec![
            FpNode::new(
                FpOp::Input {
                    index: 0,
                    domain: dom,
                },
                FpFormat::F64,
            ),
            FpNode::new(FpOp::Const(r(1, 2)), FpFormat::F64),
            FpNode::new(FpOp::Add(0, 1), FpFormat::F64),
        ],
    };
    let abs_budget = r(1, 10);
    let plan = synthesize_fixed_plan(&simple_dag, &abs_budget, true).expect("ok");
    assert!(verify_fixed_dag(&simple_dag, plan.format, &abs_budget).is_ok());
}

#[test]
fn rec_fuse_cert_stream_and_reindex_codec_roundtrip() {
    let d2 = Digest::from_bytes([2u8; 32]);
    let d3 = Digest::from_bytes([3u8; 32]);
    let d4 = Digest::from_bytes([4u8; 32]);
    let w1 = RecFuseWitness::RecContainerFuse {
        sub_kind: ContainerFuseSubKind::ThetaStreamToFold,
        caller_func: FuncId(0),
        caller_region: RegionId(0),
        producer_node: NodeId(1),
        consumer_node: NodeId(2),
        intermediate_value: ValueId(3),
        aux_node: Some(NodeId(4)),
        fused_node: NodeId(5),
        is_affine_layout: true,
        uses_linear_stride: true,
        deforested_allocs: 1,
    };
    let w2 = RecFuseWitness::RecContainerFuse {
        sub_kind: ContainerFuseSubKind::ReindexMapFold,
        caller_func: FuncId(0),
        caller_region: RegionId(0),
        producer_node: NodeId(6),
        consumer_node: NodeId(7),
        intermediate_value: ValueId(8),
        aux_node: None,
        fused_node: NodeId(9),
        is_affine_layout: false,
        uses_linear_stride: false,
        deforested_allocs: 1,
    };
    assert_eq!(w1.kind(), RecFuseKind::RecContainerFuse);
    assert_eq!(w2.deforested_allocs(), 1);
    let mut cert = RecFuseCert {
        before_digest: d2,
        after_digest: d3,
        steps: vec![
            RecFuseStep {
                kind: RecFuseKind::RecContainerFuse,
                witness: w1,
                before_step_digest: d2,
                after_step_digest: d4,
            },
            RecFuseStep {
                kind: RecFuseKind::RecContainerFuse,
                witness: w2,
                before_step_digest: d4,
                after_step_digest: d3,
            },
        ],
        cert_digest: Digest::ZERO,
    };
    cert.cert_digest = compute_rec_fuse_cert_digest(&cert);
    let enc = encode_rec_fuse_cert(&cert);
    let dec = decode_rec_fuse_cert(&enc).expect("ok");
    assert_eq!(dec, cert);
    assert!(decode_rec_fuse_cert(b"BAD").is_err());
}

#[test]
fn fptaylor_ext_float_formats_and_overflow() {
    let half = r(1, 2);
    let dom = RatInterval::new(r(1, 2), r(1, 1)).expect("ok");
    let loose = ErrorBudget::Abs(r(10, 1));
    let fmts = [
        FloatFormat::F16,
        FloatFormat::Bf16,
        FloatFormat::F32,
        FloatFormat::F64,
        FloatFormat::F128,
        FloatFormat::Tf32,
        FloatFormat::F8E4M3,
        FloatFormat::F8E4M3Fn,
        FloatFormat::F8E5M2,
        FloatFormat::F6E2M3,
        FloatFormat::F6E3M2,
        FloatFormat::F4E2M1,
        FloatFormat::E8M0,
    ];
    for ff in fmts {
        let fmt = FpFormat::ExtFloat(ff);
        let _ = is_exact_const_in_format(&half, fmt);
        let dag = FpTaylorDag {
            nodes: vec![
                FpNode::new(
                    FpOp::Input {
                        index: 0,
                        domain: dom.clone(),
                    },
                    fmt,
                ),
                FpNode::new(FpOp::Const(half.clone()), fmt),
                FpNode::new(FpOp::Add(0, 1), fmt),
            ],
        };
        let _ = verify_fptaylor_dag(&dag, &loose);
    }
    let big_dom = RatInterval::new(r(50_000, 1), r(60_000, 1)).expect("ok");
    let ovf_dag = FpTaylorDag {
        nodes: vec![
            FpNode::new(
                FpOp::Input {
                    index: 0,
                    domain: big_dom,
                },
                FpFormat::F16,
            ),
            FpNode::new(FpOp::Add(0, 0), FpFormat::F16),
        ],
    };
    assert!(verify_fptaylor_dag(&ovf_dag, &loose).is_err());
}
