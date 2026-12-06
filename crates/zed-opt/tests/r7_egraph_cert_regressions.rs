//! Targeted regression tests for soundness findings `P0-1` (bounded AC leaf
//! unrolling in emitter), `P0-4` (`EndpointMismatch` on reflexive/memoized root
//! proofs in `emit_extracted_proof` and `emit_egraph_cert_nodes`), and `P0-5`
//! (nested same-op `AcMulti` single-survivor `fold.rs` `AcCanonicalize` merges),
//! plus exhaustive converter, witness, extraction, and limit-sweep coverage
//! (`R7-02a/egraph-cert`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::egraph::cert::{
    CertEmitConfig, CertEmitError, TraceOrderContext, build_trace_preservation_witness,
    emit_egraph_cert_classes, emit_egraph_cert_for_extracted, emit_egraph_cert_nodes,
    emit_egraph_cert_with_trace_order, flags_to_cert, rule_to_verified_custom,
};
use zed_opt::egraph::{
    BackoffScheduler, DefaultCostModel, EAcOp, EBinOp, EClassId, EGraph, EGraphRewriteRule, ENode,
    ENodeId, EPat, EPatNode, EUnaryOp, ExtractConfig, ExtractedDag, ExtractedId, ExtractedNode,
    MergeReason, PatId, PatVar, ProofLawFlag, ProofLawSet, RewriteSafety, RuleGuard,
    SchedulerConfig, extract_acyclic, standard_algebraic_rules,
};
use zed_span::Span;
use zed_verify::egraph_verify::{
    CertAcOp, CertBinOp, CertJustification, CertLawFlags, CertPatNode, CertUnaryOp, MAX_CERT_ARITY,
    VerifyPolicy, decode_egraph_cert, encode_egraph_cert, verify_egraph_cert,
};
use zed_verify::{Grade, TraceOrderCert};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, ValueDdgRank, ValueId, VersionRank,
    ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_simple_zir(
    interner: &mut Interner,
) -> Result<(ZirModule, TraceOrderCert, Vec<ValueId>), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_fid, body, params) = b.begin_function(
        interner.intern("opt_fn"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, v_zero) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, v_one) = b.emit_const(body, ConstVal::Int(Int::one()), int_f, sp)?;
    b.set_region_results(body, &[params[0]])?;
    let mut module = b.finish();
    module.ddg_ranks = vec![
        ValueDdgRank::new(
            params[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        ),
        ValueDdgRank::new(
            v_zero,
            Some(params[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
    ];
    let alpha = alpha_hash_module(&module, interner)?;
    let trace = TraceOrderCert::new(alpha, vec![], vec![], vec![]);
    Ok((module, trace, vec![params[0], v_zero, v_one]))
}

#[test]
fn p0_1_emitter_bounded_against_exponential_ac_dag_unrolling() -> TestRes {
    let mut eg = EGraph::new();
    let mut cur = eg.add(ENode::Var(0))?;
    for _ in 0..24 {
        cur = eg.add(ENode::AcMulti(EAcOp::Add, vec![cur, cur]))?;
    }
    let other = eg.add(ENode::Var(1))?;
    let _ = eg.union(cur, other, MergeReason::AcCanonicalize)?;
    let _ = eg.rebuild()?;
    let err = emit_egraph_cert_classes(&eg, cur, other, &[], &CertEmitConfig::default())
        .expect_err("exponential AC DAG expansion must fail closed");
    assert!(matches!(err, CertEmitError::WitnessNotFound { edge_id: 0 }));

    // Also test reverse exponential r_nid and deep unary AcMulti visits cap on both sides.
    let mut eg2 = EGraph::new();
    let x = eg2.add(ENode::Var(0))?;
    let mut cur2 = x;
    for _ in 0..24 {
        cur2 = eg2.add(ENode::AcMulti(EAcOp::Add, vec![cur2, cur2]))?;
    }
    let small = eg2.add(ENode::AcMulti(EAcOp::Add, vec![x, x]))?;
    let _ = eg2.union(small, cur2, MergeReason::AcCanonicalize)?;
    let _ = eg2.rebuild()?;
    assert!(matches!(
        emit_egraph_cert_classes(&eg2, small, cur2, &[], &CertEmitConfig::default()),
        Err(CertEmitError::WitnessNotFound { edge_id: 0 })
    ));

    let mut eg3 = EGraph::new();
    let mut chain = eg3.add(ENode::Var(0))?;
    for _ in 0..(MAX_CERT_ARITY * 2 + 2) {
        chain = eg3.add(ENode::AcMulti(EAcOp::Add, vec![chain]))?;
    }
    let v1 = eg3.add(ENode::Var(1))?;
    let _ = eg3.union(chain, v1, MergeReason::AcCanonicalize)?;
    let _ = eg3.rebuild()?;
    assert!(matches!(
        emit_egraph_cert_classes(&eg3, chain, v1, &[], &CertEmitConfig::default()),
        Err(CertEmitError::WitnessNotFound { edge_id: 0 })
    ));
    Ok(())
}

#[test]
fn p0_4_reflexive_and_memoized_root_endpoints_always_verify() -> TestRes {
    // Exact counterexample for reflexive endpoint mismatch (`P0-4`):
    let mut eg = EGraph::new();
    let c_x = eg.add(ENode::Var(0))?;
    let c_0 = eg.add(ENode::ConstInt(Int::zero()))?;
    let c_a1 = eg.add(ENode::AcMulti(EAcOp::Add, vec![c_x, c_0]))?;
    let c_a2 = eg.add(ENode::AcMulti(EAcOp::Add, vec![c_a1, c_0]))?;
    let c_neg = eg.add(ENode::Unary(EUnaryOp::Neg, c_x))?;

    let rule1 = MergeReason::Explicit {
        rule_id: 1,
        safety: RewriteSafety::SecretSafe,
    };
    let _ = eg.union(c_a1, c_a2, rule1)?;
    let _ = eg.union(c_a1, c_x, rule1)?;
    let _ = eg.rebuild()?;

    let rules = standard_algebraic_rules();
    let extracted = extract_acyclic(
        &eg,
        c_neg,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    let cert =
        emit_egraph_cert_for_extracted(&eg, c_neg, &extracted, &rules, &CertEmitConfig::default())?;
    let rep = verify_egraph_cert(&cert, &VerifyPolicy::strict_default())?;
    assert_eq!(rep.grade, Grade::Proved);
    assert_eq!(cert.initial_root, cert.final_root);
    assert!(cert.steps.is_empty());

    // Non-final root index where canonical class rep is `x0` (higher rank via `x0 == x0_dup`)
    // so `i = 0` memoizes step 0 (`x0 -> Var(0)`) BEFORE `i = 1` emits step 1 (`y0 -> Var(1)`),
    // forcing `sid + 1 != steps.len()` inside `ensure_final_endpoint`!
    let mut eg2 = EGraph::new();
    let x = eg2.add(ENode::Var(0))?;
    let y = eg2.add(ENode::Var(1))?;
    let z = eg2.add(ENode::ConstInt(Int::zero()))?;
    let x0 = eg2.add(ENode::AcMulti(EAcOp::Add, vec![x, z]))?;
    let x0_dup = eg2.add(ENode::AcMulti(EAcOp::Add, vec![x0, z]))?;
    let y0 = eg2.add(ENode::AcMulti(EAcOp::Add, vec![y, z]))?;
    let y0_dup = eg2.add(ENode::AcMulti(EAcOp::Add, vec![y0, z]))?;
    let _ = eg2.union(x0, x0_dup, rule1)?;
    let _ = eg2.union(x0, x, rule1)?;
    let _ = eg2.union(y0, y0_dup, rule1)?;
    let _ = eg2.union(y0, y, rule1)?;
    let _ = eg2.rebuild()?;

    let make_dag = |nodes, source_classes, root| ExtractedDag {
        nodes,
        source_classes,
        root: ExtractedId(root),
        total_tree_cost: 2,
        total_dag_cost: 2,
        root_is_secret: false,
        contains_wipe: false,
    };
    let non_tail_dag = make_dag(
        vec![ExtractedNode::Var(0), ExtractedNode::Var(1)],
        vec![x0, y0],
        0,
    );
    let cert3 = emit_egraph_cert_for_extracted(
        &eg2,
        x0,
        &non_tail_dag,
        &rules,
        &CertEmitConfig::default(),
    )?;
    assert!(matches!(
        cert3.steps.last().map(|s| &s.justification),
        Some(CertJustification::Chain { .. })
    ));
    assert_eq!(
        verify_egraph_cert(&cert3, &VerifyPolicy::strict_default())?.grade,
        Grade::Proved
    );

    // Hit step limit inside `ensure_final_endpoint` on BOTH the trailing Reflexivity AND Chain steps.
    for delta in [1usize, 2] {
        let tight = CertEmitConfig {
            max_steps: cert3.steps.len() - delta,
            ..CertEmitConfig::default()
        };
        assert!(matches!(
            emit_egraph_cert_for_extracted(&eg2, x0, &non_tail_dag, &rules, &tight),
            Err(CertEmitError::LimitExceeded { field: "steps", .. })
        ));
    }

    let dup_edge_dag = make_dag(
        vec![ExtractedNode::Var(0), ExtractedNode::Var(0)],
        vec![x0, x0],
        1,
    );
    let cert_dup = emit_egraph_cert_for_extracted(
        &eg2,
        x0,
        &dup_edge_dag,
        &rules,
        &CertEmitConfig::default(),
    )?;
    assert_eq!(
        verify_egraph_cert(&cert_dup, &VerifyPolicy::strict_default())?.grade,
        Grade::Proved
    );
    Ok(())
}

#[test]
fn p0_5_nested_same_op_ac_single_survivor_reduces_and_verifies() -> TestRes {
    let mut eg = EGraph::new();
    let x = eg.add(ENode::Var(0))?;
    let y = eg.add(ENode::Var(1))?;
    let zero = eg.add(ENode::ConstInt(Int::zero()))?;
    let inner_add = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, y]))?;
    let outer_add = eg.add(ENode::AcMulti(EAcOp::Add, vec![inner_add, zero, zero]))?;

    let inner_and = eg.add(ENode::AcMulti(EAcOp::And, vec![x, y]))?;
    let outer_and = eg.add(ENode::AcMulti(
        EAcOp::And,
        vec![inner_and, inner_and, inner_and],
    ))?;

    let rules = standard_algebraic_rules();
    let sched = BackoffScheduler::new(SchedulerConfig::default())?;
    let _ = sched.saturate(&mut eg, &rules)?;

    let cfg = CertEmitConfig::default();
    let policy = VerifyPolicy::strict_default();

    for root in [outer_add, outer_and] {
        let ext = extract_acyclic(
            &eg,
            root,
            &DefaultCostModel::default(),
            ExtractConfig::default(),
        )?;
        let cert = emit_egraph_cert_for_extracted(&eg, root, &ext, &rules, &cfg)?;
        let decoded = decode_egraph_cert(&encode_egraph_cert(&cert))?;
        let rep = verify_egraph_cert(&decoded, &policy)?;
        assert_eq!(rep.grade, Grade::Proved);
        assert!(rep.verified_steps > 0);
    }
    Ok(())
}

#[test]
fn convert_all_ops_flags_and_trace_witness_error_paths() -> TestRes {
    let conv = |ep: EPat| {
        rule_to_verified_custom(&EGraphRewriteRule {
            id: 900,
            name: "cov".to_owned(),
            lhs: ep.clone(),
            rhs: ep,
            safety: RewriteSafety::SecretSafe,
            guard: RuleGuard::Always,
            requires_proof_flag: None,
        })
        .lhs
    };
    for (eop, cop) in [
        (EUnaryOp::BitNot, CertUnaryOp::BitNot),
        (EUnaryOp::Exp, CertUnaryOp::Exp),
        (EUnaryOp::Log, CertUnaryOp::Log),
        (EUnaryOp::Sin, CertUnaryOp::Sin),
        (EUnaryOp::Cos, CertUnaryOp::Cos),
    ] {
        let ep = EPat::from_nodes(
            vec![EPatNode::Var(PatVar(0)), EPatNode::Unary(eop, PatId(0))],
            PatId(1),
        )?;
        let cp = conv(ep);
        assert!(matches!(cp.nodes[cp.root as usize], CertPatNode::Unary(op, _) if op == cop));
    }

    for (eop, cop) in [
        (EBinOp::Sub, CertBinOp::Sub),
        (EBinOp::Div, CertBinOp::Div),
        (EBinOp::Mod, CertBinOp::Mod),
        (EBinOp::Pow, CertBinOp::Pow),
        (EBinOp::Shl, CertBinOp::Shl),
        (EBinOp::Shr, CertBinOp::Shr),
        (EBinOp::Eq, CertBinOp::Eq),
        (EBinOp::Ne, CertBinOp::Ne),
        (EBinOp::Lt, CertBinOp::Lt),
        (EBinOp::Le, CertBinOp::Le),
        (EBinOp::Gt, CertBinOp::Gt),
        (EBinOp::Ge, CertBinOp::Ge),
    ] {
        let ep = EPat::from_nodes(
            vec![
                EPatNode::Var(PatVar(0)),
                EPatNode::Var(PatVar(1)),
                EPatNode::Binary(eop, PatId(0), PatId(1)),
            ],
            PatId(2),
        )?;
        let cp = conv(ep);
        assert!(matches!(cp.nodes[cp.root as usize], CertPatNode::Binary(op, _, _) if op == cop));
    }
    for (eop, cop) in [
        (EAcOp::Max, CertAcOp::Max),
        (EAcOp::SetUnion, CertAcOp::SetUnion),
        (EAcOp::SetInter, CertAcOp::SetInter),
    ] {
        let ep = EPat::from_nodes(
            vec![
                EPatNode::Var(PatVar(0)),
                EPatNode::Var(PatVar(1)),
                EPatNode::AcMulti(eop, vec![PatId(0), PatId(1)]),
            ],
            PatId(2),
        )?;
        let cp = conv(ep);
        assert!(matches!(cp.nodes[cp.root as usize], CertPatNode::AcMulti(op, _) if op == cop));
    }
    assert_eq!(flags_to_cert(ProofLawSet::EMPTY), CertLawFlags::EMPTY);
    assert_eq!(
        flags_to_cert(ProofLawSet::EMPTY.with(ProofLawFlag::ExactInteger)),
        CertLawFlags::EMPTY.with_bits(CertLawFlags::EXACT_INTEGER_BIT)
    );
    assert_eq!(
        flags_to_cert(ProofLawSet::EMPTY.with(ProofLawFlag::ExactBooleanBitwise)),
        CertLawFlags::EMPTY.with_bits(CertLawFlags::EXACT_BOOLEAN_BITWISE_BIT)
    );
    assert_eq!(
        flags_to_cert(ProofLawSet::EMPTY.with(ProofLawFlag::ApproxOrReals)),
        CertLawFlags::EMPTY.with_bits(CertLawFlags::APPROX_OR_REALS_BIT)
    );
    assert_eq!(
        flags_to_cert(ProofLawSet::EMPTY.with(ProofLawFlag::Distributive)),
        CertLawFlags::EMPTY.with_bits(CertLawFlags::DISTRIBUTIVE_BIT)
    );

    let mut interner = Interner::new();
    let (b_mod, b_trace, b_vals) = build_simple_zir(&mut interner)?;
    let (a_mod, a_trace, a_vals) = build_simple_zir(&mut interner)?;

    let mut bad_before = b_trace.clone();
    bad_before.cert_digest = Digest::ZERO;
    assert!(matches!(
        build_trace_preservation_witness(&b_mod, &bad_before, &a_mod, &a_trace, &[], &interner),
        Err(CertEmitError::TraceOrderFailed { side: "before", .. })
    ));

    let mut bad_after = a_trace.clone();
    bad_after.cert_digest = Digest::ZERO;
    assert!(matches!(
        build_trace_preservation_witness(&b_mod, &b_trace, &a_mod, &bad_after, &[], &interner),
        Err(CertEmitError::TraceOrderFailed { side: "after", .. })
    ));

    // Unranked before_value, unranked after_value, duplicate after_value, missing coverage.
    for prov in [
        vec![(a_vals[0], b_vals[2])],
        vec![(a_vals[2], b_vals[0])],
        vec![(a_vals[0], b_vals[0]), (a_vals[0], b_vals[0])],
        vec![(a_vals[0], b_vals[0])],
    ] {
        assert!(matches!(
            build_trace_preservation_witness(&b_mod, &b_trace, &a_mod, &a_trace, &prov, &interner),
            Err(CertEmitError::InvalidVersionProvenance { .. })
        ));
    }

    // Dirty e-graph & malformed extracted DAG errors in emit_egraph_cert_with_trace_order.
    let mut eg = EGraph::new();
    let c0 = eg.add(ENode::Var(0))?;
    let c1 = eg.add(ENode::Var(1))?;
    let _ = eg.union(c0, c1, MergeReason::Congruence)?;
    let ext_ok = ExtractedDag {
        nodes: vec![ExtractedNode::Var(0)],
        source_classes: vec![c0],
        root: ExtractedId(0),
        total_tree_cost: 1,
        total_dag_cost: 1,
        root_is_secret: false,
        contains_wipe: false,
    };
    let good_prov = [(a_vals[0], b_vals[0]), (a_vals[1], b_vals[1])];
    let ctx = TraceOrderContext {
        before_module: &b_mod,
        before_trace: &b_trace,
        after_module: &a_mod,
        after_trace: &a_trace,
        value_provenance: &good_prov,
        interner: &interner,
    };
    assert!(matches!(
        emit_egraph_cert_with_trace_order(&eg, c0, &ext_ok, &[], &CertEmitConfig::default(), &ctx),
        Err(CertEmitError::DirtyEGraph)
    ));
    let _ = eg.rebuild()?;
    let bad_ext = ExtractedDag {
        nodes: vec![],
        source_classes: vec![],
        root: ExtractedId(0),
        total_tree_cost: 0,
        total_dag_cost: 0,
        root_is_secret: false,
        contains_wipe: false,
    };
    assert!(matches!(
        emit_egraph_cert_with_trace_order(&eg, c0, &bad_ext, &[], &CertEmitConfig::default(), &ctx),
        Err(CertEmitError::MalformedExtractedDag)
    ));
    Ok(())
}

#[test]
fn witness_rule_fold_ac_anchor_subpaths_and_failures() -> TestRes {
    let policy = VerifyPolicy::strict_default()
        .allow_float_approx()
        .allow_distributive();
    let rule1 = MergeReason::Explicit {
        rule_id: 1,
        safety: RewriteSafety::SecretSafe,
    };

    let rule5 = MergeReason::Explicit {
        rule_id: 5,
        safety: RewriteSafety::SecretSafe,
    };

    // 1. Rule edge with 2-hop e_src != l_anchor, 2-hop r_anchor != e_dst, AND 2-hop child bridge!
    let mut eg_r = EGraph::new();
    let x = eg_r.add(ENode::Var(0))?;
    let z = eg_r.add(ENode::ConstInt(Int::zero()))?;
    let zn1 = eg_r.add(ENode::Unary(EUnaryOp::Neg, z))?;
    let z_a1 = eg_r.add(ENode::Unary(EUnaryOp::Neg, zn1))?;
    let zn2 = eg_r.add(ENode::Unary(EUnaryOp::Neg, z_a1))?;
    let z_a2 = eg_r.add(ENode::Unary(EUnaryOp::Neg, zn2))?;
    let xz = eg_r.add(ENode::AcMulti(EAcOp::Add, vec![x, z_a2]))?;
    let n1 = eg_r.add(ENode::Unary(EUnaryOp::Neg, xz))?;
    let zx1 = eg_r.add(ENode::Unary(EUnaryOp::Neg, n1))?;
    let n2 = eg_r.add(ENode::Unary(EUnaryOp::Neg, zx1))?;
    let zx = eg_r.add(ENode::Unary(EUnaryOp::Neg, n2))?;
    let xn1 = eg_r.add(ENode::Unary(EUnaryOp::Neg, x))?;
    let x_a1 = eg_r.add(ENode::Unary(EUnaryOp::Neg, xn1))?;
    let xn2 = eg_r.add(ENode::Unary(EUnaryOp::Neg, x_a1))?;
    let x_a2 = eg_r.add(ENode::Unary(EUnaryOp::Neg, xn2))?;
    let _ = eg_r.union(z_a1, z, rule5)?;
    let _ = eg_r.union(z_a2, z_a1, rule5)?;
    let _ = eg_r.union(zx1, xz, rule5)?;
    let _ = eg_r.union(zx, zx1, rule5)?;
    let _ = eg_r.union(x_a1, x, rule5)?;
    let _ = eg_r.union(x_a2, x_a1, rule5)?;
    let _ = eg_r.union(zx, x_a2, rule1)?;
    let _ = eg_r.rebuild()?;
    let cert_r = emit_egraph_cert_classes(&eg_r, zx, x_a2, &[], &CertEmitConfig::default())?;
    assert_eq!(verify_egraph_cert(&cert_r, &policy)?.grade, Grade::Proved);

    // 2. Fold edge with 2-hop e_src != l_anchor, 2-hop r_anchor != e_dst, AND 2-hop child bridge!
    let mut eg_f = EGraph::new();
    let c2 = eg_f.add(ENode::ConstInt(Int::from(2)))?;
    let c3 = eg_f.add(ENode::ConstInt(Int::from(3)))?;
    let c5 = eg_f.add(ENode::ConstInt(Int::from(5)))?;
    let c2n1 = eg_f.add(ENode::Unary(EUnaryOp::Neg, c2))?;
    let c2_a1 = eg_f.add(ENode::Unary(EUnaryOp::Neg, c2n1))?;
    let c2n2 = eg_f.add(ENode::Unary(EUnaryOp::Neg, c2_a1))?;
    let c2_a2 = eg_f.add(ENode::Unary(EUnaryOp::Neg, c2n2))?;
    let sum23 = eg_f.add(ENode::AcMulti(EAcOp::Add, vec![c2_a2, c3]))?;
    let fn1 = eg_f.add(ENode::Unary(EUnaryOp::Neg, sum23))?;
    let sum_a1 = eg_f.add(ENode::Unary(EUnaryOp::Neg, fn1))?;
    let fn2 = eg_f.add(ENode::Unary(EUnaryOp::Neg, sum_a1))?;
    let sum32 = eg_f.add(ENode::Unary(EUnaryOp::Neg, fn2))?;
    let d5n1 = eg_f.add(ENode::Unary(EUnaryOp::Neg, c5))?;
    let d5_a1 = eg_f.add(ENode::Unary(EUnaryOp::Neg, d5n1))?;
    let d5n2 = eg_f.add(ENode::Unary(EUnaryOp::Neg, d5_a1))?;
    let sum50 = eg_f.add(ENode::Unary(EUnaryOp::Neg, d5n2))?;
    let _ = eg_f.union(c2_a1, c2, rule5)?;
    let _ = eg_f.union(c2_a2, c2_a1, rule5)?;
    let _ = eg_f.union(sum_a1, sum23, rule5)?;
    let _ = eg_f.union(sum32, sum_a1, rule5)?;
    let _ = eg_f.union(d5_a1, c5, rule5)?;
    let _ = eg_f.union(sum50, d5_a1, rule5)?;
    let _ = eg_f.union(
        sum32,
        sum50,
        MergeReason::ConstantFold {
            safety: RewriteSafety::SecretSafe,
        },
    )?;
    let _ = eg_f.rebuild()?;
    let cert_f = emit_egraph_cert_classes(&eg_f, sum32, sum50, &[], &CertEmitConfig::default())?;
    assert_eq!(verify_egraph_cert(&cert_f, &policy)?.grade, Grade::Proved);

    // 3. Direct AC edge with 2-hop e_src != l_anchor, 2-hop r_anchor != e_dst (2-arg Add(ax, ay)
    //    behind --(--Add(ax, ay)) so r_anchor != e_dst is guaranteed!), AND 2-hop child bridge!
    let mut eg_a = EGraph::new();
    let ax = eg_a.add(ENode::Var(0))?;
    let ay = eg_a.add(ENode::Var(1))?;
    let a0 = eg_a.add(ENode::ConstInt(Int::zero()))?;
    let a0_mid = eg_a.add(ENode::AcMulti(EAcOp::Add, vec![a0, a0]))?;
    let a0_n = eg_a.add(ENode::Unary(EUnaryOp::Neg, a0_mid))?;
    let a0_alias = eg_a.add(ENode::Unary(EUnaryOp::Neg, a0_n))?;
    let src_ac = eg_a.add(ENode::AcMulti(EAcOp::Add, vec![ax, ay, a0_alias, a0]))?;
    let an1 = eg_a.add(ENode::Unary(EUnaryOp::Neg, src_ac))?;
    let src_a1 = eg_a.add(ENode::Unary(EUnaryOp::Neg, an1))?;
    let an2 = eg_a.add(ENode::Unary(EUnaryOp::Neg, src_a1))?;
    let src_alias = eg_a.add(ENode::Unary(EUnaryOp::Neg, an2))?;
    let dst_ac = eg_a.add(ENode::AcMulti(EAcOp::Add, vec![ax, ay]))?;
    let dn1 = eg_a.add(ENode::Unary(EUnaryOp::Neg, dst_ac))?;
    let dst_a1 = eg_a.add(ENode::Unary(EUnaryOp::Neg, dn1))?;
    let dn2 = eg_a.add(ENode::Unary(EUnaryOp::Neg, dst_a1))?;
    let dst_alias = eg_a.add(ENode::Unary(EUnaryOp::Neg, dn2))?;
    let _ = eg_a.union(
        a0_mid,
        a0,
        MergeReason::ConstantFold {
            safety: RewriteSafety::SecretSafe,
        },
    )?;
    let _ = eg_a.union(a0_alias, a0_mid, rule5)?;
    let _ = eg_a.union(src_a1, src_ac, rule5)?;
    let _ = eg_a.union(src_alias, src_a1, rule5)?;
    let _ = eg_a.union(dst_a1, dst_ac, rule5)?;
    let _ = eg_a.union(dst_alias, dst_a1, rule5)?;
    let _ = eg_a.union(src_alias, dst_alias, MergeReason::AcCanonicalize)?;
    let bt = eg_a.add(ENode::ConstBool(true))?;
    let bf = eg_a.add(ENode::ConstBool(false))?;
    let and_id = eg_a.add(ENode::AcMulti(EAcOp::And, vec![ax, bt, bt]))?;
    let or_id = eg_a.add(ENode::AcMulti(EAcOp::Or, vec![ax, bf, bf]))?;
    let _ = eg_a.union(and_id, ax, MergeReason::AcCanonicalize)?;
    let _ = eg_a.union(or_id, ax, MergeReason::AcCanonicalize)?;
    let _ = eg_a.rebuild()?;
    for (u, v) in [(src_alias, dst_alias), (and_id, ax), (or_id, ax)] {
        let cert = emit_egraph_cert_classes(&eg_a, u, v, &[], &CertEmitConfig::default())?;
        assert_eq!(verify_egraph_cert(&cert, &policy)?.grade, Grade::Proved);
    }

    // 4. Nested AC flatten with 2-hop leaf bridge (`raw_node != target_node`)!
    let mut eg_n = EGraph::new();
    let nx = eg_n.add(ENode::Var(0))?;
    let ny = eg_n.add(ENode::Var(1))?;
    let nz = eg_n.add(ENode::Var(2))?;
    let nn1 = eg_n.add(ENode::Unary(EUnaryOp::Neg, nx))?;
    let nx_a1 = eg_n.add(ENode::Unary(EUnaryOp::Neg, nn1))?;
    let nn2 = eg_n.add(ENode::Unary(EUnaryOp::Neg, nx_a1))?;
    let nx0 = eg_n.add(ENode::Unary(EUnaryOp::Neg, nn2))?;
    let inner = eg_n.add(ENode::AcMulti(EAcOp::Add, vec![nx0, ny]))?;
    let outer = eg_n.add(ENode::AcMulti(EAcOp::Add, vec![inner, nz]))?;
    let flat = eg_n.add(ENode::AcMulti(EAcOp::Add, vec![nx, ny, nz]))?;
    let _ = eg_n.union(nx_a1, nx, rule5)?;
    let _ = eg_n.union(nx0, nx_a1, rule5)?;
    let _ = eg_n.union(outer, flat, MergeReason::AcCanonicalize)?;
    let _ = eg_n.rebuild()?;
    let cert_n = emit_egraph_cert_classes(&eg_n, outer, flat, &[], &CertEmitConfig::default())?;
    assert_eq!(verify_egraph_cert(&cert_n, &policy)?.grade, Grade::Proved);

    // 5. Congruence across Binary, CtSelect, Op, same-order AcMulti + 3-arg AC custom rule!
    let mut eg_c = EGraph::new();
    let cx = eg_c.add(ENode::Var(0))?;
    let cy = eg_c.add(ENode::Var(1))?;
    let cz = eg_c.add(ENode::Var(2))?;
    let c0 = eg_c.add(ENode::ConstInt(Int::zero()))?;
    let cx0 = eg_c.add(ENode::AcMulti(EAcOp::Add, vec![cx, c0]))?;
    let sub1 = eg_c.add(ENode::Binary(EBinOp::Sub, cx0, cy))?;
    let sub2 = eg_c.add(ENode::Binary(EBinOp::Sub, cx, cy))?;
    let sel1 = eg_c.add(ENode::CtSelect {
        cond: cz,
        then_val: cx0,
        else_val: cy,
    })?;
    let sel2 = eg_c.add(ENode::CtSelect {
        cond: cz,
        then_val: cx,
        else_val: cy,
    })?;
    let op1 = eg_c.add(ENode::Op {
        tag: 55,
        args: vec![cx0, cy],
    })?;
    let op2 = eg_c.add(ENode::Op {
        tag: 55,
        args: vec![cx, cy],
    })?;
    let ac1 = eg_c.add(ENode::AcMulti(EAcOp::Add, vec![cx0, cy]))?;
    let ac2 = eg_c.add(ENode::AcMulti(EAcOp::Add, vec![cx, cy]))?;
    let ac3 = eg_c.add(ENode::AcMulti(EAcOp::Add, vec![cx, cy, cz]))?;
    let op3 = eg_c.add(ENode::Op {
        tag: 77,
        args: vec![cx, cy, cz],
    })?;
    let _ = eg_c.union(cx0, cx, rule1)?;
    let custom3 = EGraphRewriteRule {
        id: 777,
        name: "ac3_to_op".to_owned(),
        lhs: EPat::from_nodes(
            vec![
                EPatNode::Var(PatVar(0)),
                EPatNode::Var(PatVar(1)),
                EPatNode::Var(PatVar(2)),
                EPatNode::AcMulti(EAcOp::Add, vec![PatId(0), PatId(1), PatId(2)]),
            ],
            PatId(3),
        )?,
        rhs: EPat::from_nodes(
            vec![
                EPatNode::Var(PatVar(0)),
                EPatNode::Var(PatVar(1)),
                EPatNode::Var(PatVar(2)),
                EPatNode::Op {
                    tag: 77,
                    args: vec![PatId(0), PatId(1), PatId(2)],
                },
            ],
            PatId(3),
        )?,
        safety: RewriteSafety::SecretSafe,
        guard: RuleGuard::Always,
        requires_proof_flag: None,
    };
    let _ = eg_c.union(sub1, sub2, MergeReason::Congruence)?;
    let _ = eg_c.union(sel1, sel2, MergeReason::Congruence)?;
    let _ = eg_c.union(op1, op2, MergeReason::Congruence)?;
    let _ = eg_c.union(ac1, ac2, MergeReason::Congruence)?;
    let _ = eg_c.union(
        ac3,
        op3,
        MergeReason::Explicit {
            rule_id: 777,
            safety: RewriteSafety::SecretSafe,
        },
    )?;
    let _ = eg_c.rebuild()?;
    let pol_custom = VerifyPolicy::strict_default()
        .allow_float_approx()
        .allow_distributive()
        .with_custom_rules(vec![rule_to_verified_custom(&custom3)]);
    for (u, v) in [
        (sub1, sub2),
        (sel1, sel2),
        (op1, op2),
        (ac1, ac2),
        (ac3, op3),
    ] {
        let cert = emit_egraph_cert_classes(
            &eg_c,
            u,
            v,
            std::slice::from_ref(&custom3),
            &CertEmitConfig::default(),
        )?;
        assert_eq!(verify_egraph_cert(&cert, &pol_custom)?.grade, Grade::Proved);
    }

    // 6. Unfoldable ConstantFold & invalid Congruence witnesses fail closed with WitnessNotFound.
    let mut eg_bad = EGraph::new();
    let bx = eg_bad.add(ENode::Var(0))?;
    let by = eg_bad.add(ENode::Var(1))?;
    let b0 = eg_bad.add(ENode::ConstInt(Int::zero()))?;
    let b2 = eg_bad.add(ENode::ConstInt(Int::from(2)))?;
    let btrue = eg_bad.add(ENode::ConstBool(true))?;
    let bfalse = eg_bad.add(ENode::ConstBool(false))?;
    let bad_fold_pairs = [
        (eg_bad.add(ENode::Unary(EUnaryOp::Neg, bx))?, b0),
        (eg_bad.add(ENode::Unary(EUnaryOp::Abs, bx))?, b0),
        (eg_bad.add(ENode::Unary(EUnaryOp::Not, bx))?, bfalse),
        (eg_bad.add(ENode::Binary(EBinOp::Sub, bx, b2))?, b0),
        (eg_bad.add(ENode::Binary(EBinOp::Sub, b2, bx))?, b0),
        (eg_bad.add(ENode::AcMulti(EAcOp::Add, vec![bx, b2]))?, b0),
        (eg_bad.add(ENode::AcMulti(EAcOp::Mul, vec![bx, b2]))?, b0),
        (
            eg_bad.add(ENode::AcMulti(EAcOp::And, vec![bx, btrue]))?,
            bfalse,
        ),
        (bx, b0),
    ];
    for &(u, v) in &bad_fold_pairs {
        let mut eg_one = eg_bad.clone();
        let _ = eg_one.union(
            u,
            v,
            MergeReason::ConstantFold {
                safety: RewriteSafety::SecretSafe,
            },
        )?;
        let _ = eg_one.rebuild()?;
        assert!(matches!(
            emit_egraph_cert_classes(&eg_one, u, v, &[], &CertEmitConfig::default()),
            Err(CertEmitError::WitnessNotFound { .. })
        ));
    }

    // Invalid Congruence: AC op mismatch, AC child unaligned, non-AC head mismatch, non-AC child unaligned.
    let bad_cong_cases = [
        (
            ENode::AcMulti(EAcOp::Add, vec![bx, by]),
            ENode::AcMulti(EAcOp::Mul, vec![bx, by]),
        ),
        (
            ENode::AcMulti(EAcOp::Add, vec![bx, by]),
            ENode::AcMulti(EAcOp::Add, vec![bx, b2]),
        ),
        (
            ENode::Unary(EUnaryOp::Neg, bx),
            ENode::Unary(EUnaryOp::Abs, bx),
        ),
        (
            ENode::Unary(EUnaryOp::Neg, bx),
            ENode::Unary(EUnaryOp::Neg, by),
        ),
    ];
    for (na, nb) in bad_cong_cases {
        let mut eg_one = eg_bad.clone();
        let ca = eg_one.add(na)?;
        let cb = eg_one.add(nb)?;
        let _ = eg_one.union(ca, cb, MergeReason::Congruence)?;
        let _ = eg_one.rebuild()?;
        assert!(matches!(
            emit_egraph_cert_classes(&eg_one, ca, cb, &[], &CertEmitConfig::default()),
            Err(CertEmitError::WitnessNotFound { .. })
        ));
    }

    // Unmatched nested AC leaves fail closed cleanly.
    let mut eg_nm = EGraph::new();
    let ux = eg_nm.add(ENode::Var(0))?;
    let uy = eg_nm.add(ENode::Var(1))?;
    let uz = eg_nm.add(ENode::Var(2))?;
    let l = eg_nm.add(ENode::AcMulti(EAcOp::Add, vec![ux, uy]))?;
    let r = eg_nm.add(ENode::AcMulti(EAcOp::Add, vec![ux, uz]))?;
    let _ = eg_nm.union(l, r, MergeReason::AcCanonicalize)?;
    let _ = eg_nm.rebuild()?;
    assert!(matches!(
        emit_egraph_cert_classes(&eg_nm, l, r, &[], &CertEmitConfig::default()),
        Err(CertEmitError::WitnessNotFound { .. })
    ));

    // AC-reordered Congruence with 2-hop child subpath (hits finish_congruence ac_reordered limit branches).
    let mut eg_ac_cong = EGraph::new();
    let rx = eg_ac_cong.add(ENode::Var(0))?;
    let ry = eg_ac_cong.add(ENode::Var(1))?;
    let rn1 = eg_ac_cong.add(ENode::Unary(EUnaryOp::Neg, rx))?;
    let rx_a1 = eg_ac_cong.add(ENode::Unary(EUnaryOp::Neg, rn1))?;
    let rn2 = eg_ac_cong.add(ENode::Unary(EUnaryOp::Neg, rx_a1))?;
    let rx_a2 = eg_ac_cong.add(ENode::Unary(EUnaryOp::Neg, rn2))?;
    // Create Add(rx, ry) (`rx < ry`) and Add(ry, rx_a2) (`ry < rx_a2` so children are reordered!).
    let ac_l = eg_ac_cong.add(ENode::AcMulti(EAcOp::Add, vec![rx, ry]))?;
    let ac_r = eg_ac_cong.add(ENode::AcMulti(EAcOp::Add, vec![ry, rx_a2]))?;
    let _ = eg_ac_cong.union(rx_a1, rx, rule5)?;
    let _ = eg_ac_cong.union(rx_a2, rx_a1, rule5)?;
    let _ = eg_ac_cong.union(ac_l, ac_r, MergeReason::Congruence)?;
    let _ = eg_ac_cong.rebuild()?;

    // Limit sweeps across Rule/Fold/AcCanon/NestedAC/Congruence/AC-reordered-Congruence.
    for (eg_ref, u, v) in [
        (&eg_r, zx, x_a2),
        (&eg_f, sum32, sum50),
        (&eg_a, src_alias, dst_alias),
        (&eg_n, outer, flat),
        (&eg_c, sub1, sub2),
        (&eg_ac_cong, ac_l, ac_r),
    ] {
        for max_steps in 0..=16 {
            let cfg = CertEmitConfig {
                max_steps,
                ..CertEmitConfig::default()
            };
            let res = emit_egraph_cert_classes(eg_ref, u, v, &[], &cfg);
            assert!(
                max_steps > 0 && res.is_ok()
                    || matches!(
                        res,
                        Err(CertEmitError::LimitExceeded { field: "steps", .. })
                    )
            );
        }
        for max_terms in 0..=24 {
            let cfg = CertEmitConfig {
                max_terms,
                ..CertEmitConfig::default()
            };
            let res = emit_egraph_cert_classes(eg_ref, u, v, &[], &cfg);
            assert!(
                max_terms > 0 && res.is_ok()
                    || matches!(
                        res,
                        Err(CertEmitError::LimitExceeded { field: "terms", .. })
                    )
            );
        }
    }
    Ok(())
}

#[test]
fn emit_entry_errors_extracted_ac_swap_and_limit_sweeps() -> TestRes {
    let rule1 = MergeReason::Explicit {
        rule_id: 1,
        safety: RewriteSafety::SecretSafe,
    };
    let mut eg = EGraph::new();
    let x = eg.add(ENode::Var(0))?;
    let y = eg.add(ENode::Var(1))?;
    let z = eg.add(ENode::ConstInt(Int::zero()))?;
    let x0 = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, z]))?;
    let y0 = eg.add(ENode::AcMulti(EAcOp::Add, vec![y, z]))?;
    let sum_xy = eg.add(ENode::AcMulti(EAcOp::Add, vec![x0, y0]))?;
    let sub_xy = eg.add(ENode::Binary(EBinOp::Sub, x0, y0))?;
    let _ = eg.union(x0, x, rule1)?;
    let _ = eg.union(y0, y, rule1)?;

    // Dirty e-graph rejected on nodes and extracted entry points.
    assert!(matches!(
        emit_egraph_cert_nodes(&eg, ENodeId(0), ENodeId(0), &[], &CertEmitConfig::default()),
        Err(CertEmitError::DirtyEGraph)
    ));
    let dummy_dag = ExtractedDag {
        nodes: vec![ExtractedNode::Var(0)],
        source_classes: vec![x],
        root: ExtractedId(0),
        total_tree_cost: 1,
        total_dag_cost: 1,
        root_is_secret: false,
        contains_wipe: false,
    };
    assert!(matches!(
        emit_egraph_cert_for_extracted(&eg, x, &dummy_dag, &[], &CertEmitConfig::default()),
        Err(CertEmitError::DirtyEGraph)
    ));
    let _ = eg.rebuild()?;

    // Entry validation errors: bad dst node, disconnected nodes, bad src/dst class, bad extracted classes.
    assert!(
        emit_egraph_cert_nodes(
            &eg,
            ENodeId(0),
            ENodeId(999),
            &[],
            &CertEmitConfig::default()
        )
        .is_err()
    );
    assert!(matches!(
        emit_egraph_cert_nodes(&eg, ENodeId(0), ENodeId(1), &[], &CertEmitConfig::default()),
        Err(CertEmitError::NotEquivalent)
    ));
    assert!(
        emit_egraph_cert_classes(&eg, EClassId(999), x, &[], &CertEmitConfig::default()).is_err()
    );
    assert!(
        emit_egraph_cert_classes(&eg, x, EClassId(999), &[], &CertEmitConfig::default()).is_err()
    );
    assert!(
        emit_egraph_cert_for_extracted(
            &eg,
            EClassId(999),
            &dummy_dag,
            &[],
            &CertEmitConfig::default()
        )
        .is_err()
    );

    let bad_root_cls_dag = ExtractedDag {
        nodes: vec![ExtractedNode::Var(0)],
        source_classes: vec![EClassId(999)],
        root: ExtractedId(0),
        total_tree_cost: 1,
        total_dag_cost: 1,
        root_is_secret: false,
        contains_wipe: false,
    };
    assert!(
        emit_egraph_cert_for_extracted(&eg, x, &bad_root_cls_dag, &[], &CertEmitConfig::default())
            .is_err()
    );

    let bad_child_cls_dag = ExtractedDag {
        nodes: vec![ExtractedNode::Var(1), ExtractedNode::Var(0)],
        source_classes: vec![EClassId(999), x],
        root: ExtractedId(1),
        total_tree_cost: 2,
        total_dag_cost: 2,
        root_is_secret: false,
        contains_wipe: false,
    };
    assert!(
        emit_egraph_cert_for_extracted(&eg, x, &bad_child_cls_dag, &[], &CertEmitConfig::default())
            .is_err()
    );

    // Extracted AcMulti with SWAPPED children relative to chosen raw_args -> hits mid_tid != ext_tid!
    let swapped_ac_dag = ExtractedDag {
        nodes: vec![
            ExtractedNode::Var(1),
            ExtractedNode::Var(0),
            ExtractedNode::AcMulti(EAcOp::Add, vec![ExtractedId(0), ExtractedId(1)]),
        ],
        source_classes: vec![y0, x0, sum_xy],
        root: ExtractedId(2),
        total_tree_cost: 3,
        total_dag_cost: 3,
        root_is_secret: false,
        contains_wipe: false,
    };
    let cert_swap = emit_egraph_cert_for_extracted(
        &eg,
        sum_xy,
        &swapped_ac_dag,
        &[],
        &CertEmitConfig::default(),
    )?;
    assert_eq!(
        verify_egraph_cert(&cert_swap, &VerifyPolicy::strict_default())?.grade,
        Grade::Proved
    );

    // Extracted Binary(Sub, x, y) + shared proof edge memoization (two nodes using same edge).
    let sub_dag = ExtractedDag {
        nodes: vec![
            ExtractedNode::Var(0),
            ExtractedNode::Var(1),
            ExtractedNode::Binary(EBinOp::Sub, ExtractedId(0), ExtractedId(1)),
        ],
        source_classes: vec![x0, y0, sub_xy],
        root: ExtractedId(2),
        total_tree_cost: 3,
        total_dag_cost: 3,
        root_is_secret: false,
        contains_wipe: false,
    };
    let cert_sub =
        emit_egraph_cert_for_extracted(&eg, sub_xy, &sub_dag, &[], &CertEmitConfig::default())?;
    assert_eq!(
        verify_egraph_cert(&cert_sub, &VerifyPolicy::strict_default())?.grade,
        Grade::Proved
    );

    // Tight max_terms & max_steps sweeps across both extracted DAGs.
    for (root_cls, dag) in [(sum_xy, &swapped_ac_dag), (sub_xy, &sub_dag)] {
        for max_terms in 0..=8 {
            let cfg = CertEmitConfig {
                max_terms,
                ..CertEmitConfig::default()
            };
            let res = emit_egraph_cert_for_extracted(&eg, root_cls, dag, &[], &cfg);
            assert!(matches!(
                res,
                Ok(_) | Err(CertEmitError::LimitExceeded { field: "terms", .. })
            ));
        }
        for max_steps in 0..=8 {
            let cfg = CertEmitConfig {
                max_steps,
                ..CertEmitConfig::default()
            };
            let res = emit_egraph_cert_for_extracted(&eg, root_cls, dag, &[], &cfg);
            assert!(matches!(
                res,
                Ok(_) | Err(CertEmitError::LimitExceeded { field: "steps", .. })
            ));
        }
    }

    // Diamond dependency in ensure_edge_proved (same dep pushed twice -> hits line 322 & 314).
    let mut eg_d = EGraph::new();
    let dx = eg_d.add(ENode::Var(0))?;
    let d0 = eg_d.add(ENode::ConstInt(Int::zero()))?;
    let dx0 = eg_d.add(ENode::AcMulti(EAcOp::Add, vec![dx, d0]))?;
    let d_pair1 = eg_d.add(ENode::Binary(EBinOp::Sub, dx0, dx0))?;
    let d_pair2 = eg_d.add(ENode::Binary(EBinOp::Sub, dx, dx))?;
    let _ = eg_d.union(dx0, dx, rule1)?;
    let _ = eg_d.union(d_pair1, d_pair2, MergeReason::Congruence)?;
    let _ = eg_d.rebuild()?;
    let cert_d =
        emit_egraph_cert_classes(&eg_d, d_pair1, d_pair2, &[], &CertEmitConfig::default())?;
    assert_eq!(
        verify_egraph_cert(&cert_d, &VerifyPolicy::strict_default())?.grade,
        Grade::Proved
    );
    Ok(())
}
