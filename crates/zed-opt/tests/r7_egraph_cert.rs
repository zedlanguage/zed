//! End-to-end `EGraph` -> `BackoffScheduler` -> `extract_acyclic`/`extract_dag_aware`
//! -> `emit_egraph_cert*` -> canonical binary codec -> independent tiny-TCB
//! `zed_verify::egraph_verify` replay & `TraceOrderCert` preservation tests
//! (`R7-02a/egraph-cert`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_opt::egraph::cert::{
    CertEmitConfig, CertEmitError, ProofTreeIndex, TraceOrderContext, emit_egraph_cert_classes,
    emit_egraph_cert_for_extracted, emit_egraph_cert_nodes, emit_egraph_cert_with_trace_order,
    rules_to_verified_custom,
};
use zed_opt::egraph::{
    BackoffScheduler, DefaultCostModel, EAcOp, EBinOp, EGraph, EGraphLimits, EGraphRewriteRule,
    ENode, ENodeId, EPatBuilder, EUnaryOp, ExtractConfig, ExtractedDag, ExtractedId, ExtractedNode,
    MergeReason, ProofLawFlag, ProofLawSet, RewriteSafety, RuleGuard, SchedulerConfig,
    distributive_rule, extract_acyclic, extract_dag_aware, standard_algebraic_rules,
};
use zed_span::Span;
use zed_verify::egraph_verify::{
    CertLawFlags, EGraphVerifyError, VerifyPolicy, decode_egraph_cert, encode_egraph_cert,
    verify_egraph_cert, verify_egraph_cert_with_trace_order,
};
use zed_verify::{Grade, TraceOrderCert};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ValueDdgRank, ValueId,
    VersionRank, ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn roundtrip_and_verify(
    cert: &zed_verify::egraph_verify::EGraphCert,
    policy: &VerifyPolicy,
) -> Result<zed_verify::egraph_verify::EGraphVerifyReport, Box<dyn Error>> {
    let bytes = encode_egraph_cert(cert);
    let decoded = decode_egraph_cert(&bytes)?;
    assert_eq!(decoded, *cert);
    let rep = verify_egraph_cert(&decoded, policy)?;
    assert_eq!(rep.grade, Grade::Proved);
    Ok(rep)
}

#[test]
fn end_to_end_saturate_extract_emit_verify_integer_ring_and_factoring() -> TestRes {
    let mut eg = EGraph::new();
    let a = eg.add(ENode::Var(0))?;
    let b = eg.add(ENode::Var(1))?;
    let c = eg.add(ENode::Var(2))?;
    let zero = eg.add(ENode::ConstInt(Int::zero()))?;
    let one = eg.add(ENode::ConstInt(Int::one()))?;

    // Build (((a * 1) + 0) * b) + (a * (c + (b - b))) -> factors to a * (b + c).
    let a1 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![a, one]))?;
    let a1_0 = eg.add(ENode::AcMulti(EAcOp::Add, vec![a1, zero]))?;
    let ab = eg.add(ENode::AcMulti(EAcOp::Mul, vec![a1_0, b]))?;
    let b_sub_b = eg.add(ENode::Binary(EBinOp::Sub, b, b))?;
    let c_plus_0 = eg.add(ENode::AcMulti(EAcOp::Add, vec![c, b_sub_b]))?;
    let ac = eg.add(ENode::AcMulti(EAcOp::Mul, vec![a, c_plus_0]))?;
    let root = eg.add(ENode::AcMulti(EAcOp::Add, vec![ab, ac]))?;

    let rules = standard_algebraic_rules();
    let sched = BackoffScheduler::new(SchedulerConfig::default())?;
    let _ = sched.saturate(&mut eg, &rules)?;

    let ext = extract_dag_aware(
        &eg,
        root,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    let cfg = CertEmitConfig::from_law_set(ProofLawSet::EXACT_DEFAULT);
    let cert = emit_egraph_cert_for_extracted(&eg, root, &ext, &rules, &cfg)?;
    let rep = roundtrip_and_verify(&cert, &VerifyPolicy::strict_default())?;
    assert!(!rep.root_is_secret);
    assert!(!rep.root_has_wipe);
    assert!(!rep.root_is_float);
    assert!(rep.verified_steps > 0);
    Ok(())
}

#[test]
fn end_to_end_bitwise_boolean_ctselect_and_distributive_rules() -> TestRes {
    let mut eg = EGraph::new();
    let x = eg.add(ENode::Var(0))?;
    let y = eg.add(ENode::Var(1))?;
    let cond = eg.add(ENode::Var(2))?;
    let tr = eg.add(ENode::ConstBool(true))?;
    let fl = eg.add(ENode::ConstBool(false))?;

    let not1 = eg.add(ENode::Unary(EUnaryOp::Not, tr))?;
    let not2 = eg.add(ENode::Unary(EUnaryOp::Not, not1))?;
    let sel_t = eg.add(ENode::CtSelect {
        cond: not2,
        then_val: x,
        else_val: y,
    })?;
    let sel_f = eg.add(ENode::CtSelect {
        cond: fl,
        then_val: y,
        else_val: x,
    })?;
    let sel_same = eg.add(ENode::CtSelect {
        cond,
        then_val: sel_t,
        else_val: sel_f,
    })?;
    let band = eg.add(ENode::AcMulti(EAcOp::BitAnd, vec![sel_same, x]))?;
    let bor = eg.add(ENode::AcMulti(EAcOp::BitOr, vec![band, x]))?;
    let neg1 = eg.add(ENode::Unary(EUnaryOp::Neg, bor))?;
    let neg2 = eg.add(ENode::Unary(EUnaryOp::Neg, neg1))?;
    let abs1 = eg.add(ENode::Unary(EUnaryOp::Abs, neg2))?;
    let abs2 = eg.add(ENode::Unary(EUnaryOp::Abs, abs1))?;

    let mut rules = standard_algebraic_rules();
    rules.push(distributive_rule());
    let laws = ProofLawSet::EXACT_DEFAULT.with(ProofLawFlag::Distributive);
    let scfg = SchedulerConfig {
        active_flags: laws,
        ..SchedulerConfig::default()
    };
    let sched = BackoffScheduler::new(scfg)?;
    let _ = sched.saturate(&mut eg, &rules)?;

    let ext = extract_acyclic(
        &eg,
        abs2,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    let cfg = CertEmitConfig::from_law_set(laws);
    let cert = emit_egraph_cert_for_extracted(&eg, abs2, &ext, &rules, &cfg)?;
    let _ = roundtrip_and_verify(&cert, &VerifyPolicy::strict_default().allow_distributive())?;

    // Also test add_self_double + bitxor_self + and_false + mul_zero directly.
    let mut eg2 = EGraph::new();
    let v = eg2.add(ENode::Var(0))?;
    let b0 = eg2.add(ENode::ConstBool(false))?;
    let vx = eg2.add(ENode::AcMulti(EAcOp::BitXor, vec![v, v]))?;
    let mul0 = eg2.add(ENode::AcMulti(EAcOp::Mul, vec![v, vx]))?;
    let and0 = eg2.add(ENode::AcMulti(EAcOp::And, vec![v, b0]))?;
    let dbl = eg2.add(ENode::AcMulti(EAcOp::Add, vec![v, v]))?;
    let _ = sched.saturate(&mut eg2, &rules)?;
    for root in [mul0, and0, dbl] {
        let ex = extract_acyclic(
            &eg2,
            root,
            &DefaultCostModel::default(),
            ExtractConfig::default(),
        )?;
        let c = emit_egraph_cert_for_extracted(&eg2, root, &ex, &rules, &cfg)?;
        let _ = roundtrip_and_verify(&c, &VerifyPolicy::strict_default().allow_distributive())?;
    }
    Ok(())
}

#[test]
fn constant_folding_and_nary_ac_reductions_and_nested_flattening() -> TestRes {
    let mut eg = EGraph::new();
    let x = eg.add(ENode::Var(0))?;
    let y = eg.add(ENode::Var(1))?;
    let c0 = eg.add(ENode::ConstInt(Int::zero()))?;
    let c1 = eg.add(ENode::ConstInt(Int::one()))?;
    let c2 = eg.add(ENode::ConstInt(Int::from(2)))?;
    let c3 = eg.add(ENode::ConstInt(Int::from(3)))?;
    let c_neg = eg.add(ENode::Unary(EUnaryOp::Neg, c3))?;
    let c_abs = eg.add(ENode::Unary(EUnaryOp::Abs, c_neg))?;
    let c_sub = eg.add(ENode::Binary(EBinOp::Sub, c_abs, c2))?; // folds to 1
    let c_sum = eg.add(ENode::AcMulti(EAcOp::Add, vec![c_sub, c2, c3]))?; // folds to 6
    let c_prod = eg.add(ENode::AcMulti(EAcOp::Mul, vec![c_sum, c2]))?; // folds to 12

    // N-ary AC identity stripping (3+ args -> 2 args and -> 1 arg) + idempotent dedup + annihilation.
    let add_id_multi = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, c0, y]))?;
    let add_id_single = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, c0, c0]))?;
    let mul_id_single = eg.add(ENode::AcMulti(EAcOp::Mul, vec![y, c1, c1]))?;
    let mul_ann = eg.add(ENode::AcMulti(EAcOp::Mul, vec![x, y, c0]))?;
    let band_dedup = eg.add(ENode::AcMulti(EAcOp::BitAnd, vec![x, x, y]))?;
    let bmin_single = eg.add(ENode::AcMulti(EAcOp::Min, vec![x, x, x]))?;

    let bt = eg.add(ENode::ConstBool(true))?;
    let bf = eg.add(ENode::ConstBool(false))?;
    let b_not = eg.add(ENode::Unary(EUnaryOp::Not, bt))?; // folds to false
    let b_and = eg.add(ENode::AcMulti(EAcOp::And, vec![x, y, b_not]))?; // annihilates to false
    let b_or = eg.add(ENode::AcMulti(EAcOp::Or, vec![x, y, bt]))?; // annihilates to true
    let b_and_const = eg.add(ENode::AcMulti(EAcOp::And, vec![bt, bf]))?;
    let b_or_const = eg.add(ENode::AcMulti(EAcOp::Or, vec![bf, bt]))?;

    let rules = standard_algebraic_rules();
    let sched = BackoffScheduler::new(SchedulerConfig::default())?;
    let _ = sched.saturate(&mut eg, &rules)?;

    let cfg = CertEmitConfig::default();
    let policy = VerifyPolicy::strict_default();
    for root in [
        c_prod,
        add_id_multi,
        add_id_single,
        mul_id_single,
        mul_ann,
        band_dedup,
        bmin_single,
        b_and,
        b_or,
        b_and_const,
        b_or_const,
    ] {
        let ext = extract_acyclic(
            &eg,
            root,
            &DefaultCostModel::default(),
            ExtractConfig::default(),
        )?;
        let cert = emit_egraph_cert_for_extracted(&eg, root, &ext, &rules, &cfg)?;
        let _ = roundtrip_and_verify(&cert, &policy)?;
    }

    // Explicit nested AC flattening `(a + b) + c == a + (b + c)` and AC congruence permutation!
    let mut eg_ac = EGraph::new();
    let a = eg_ac.add(ENode::Var(0))?;
    let b = eg_ac.add(ENode::Var(1))?;
    let c = eg_ac.add(ENode::Var(2))?;
    let ab = eg_ac.add(ENode::AcMulti(EAcOp::Add, vec![a, b]))?;
    let lhs = eg_ac.add(ENode::AcMulti(EAcOp::Add, vec![ab, c]))?;
    let bc = eg_ac.add(ENode::AcMulti(EAcOp::Add, vec![b, c]))?;
    let rhs = eg_ac.add(ENode::AcMulti(EAcOp::Add, vec![a, bc]))?;
    let _ = eg_ac.union(lhs, rhs, MergeReason::AcCanonicalize)?;
    let _ = eg_ac.rebuild()?;
    let cert_flat = emit_egraph_cert_classes(&eg_ac, lhs, rhs, &[], &cfg)?;
    let _ = roundtrip_and_verify(&cert_flat, &policy)?;

    // Reverse AcCanonicalize union + permuted AcMulti Congruence rebuild!
    let mut eg_perm = EGraph::new();
    let v0 = eg_perm.add(ENode::Var(0))?;
    let v1 = eg_perm.add(ENode::Var(1))?;
    let z = eg_perm.add(ENode::ConstInt(Int::zero()))?;
    let v0_plus_0 = eg_perm.add(ENode::AcMulti(EAcOp::Add, vec![v0, z]))?;
    let s1 = eg_perm.add(ENode::AcMulti(EAcOp::Add, vec![v0_plus_0, v1]))?;
    let s2 = eg_perm.add(ENode::AcMulti(EAcOp::Add, vec![v1, v0]))?;
    let _ = eg_perm.union(
        v0_plus_0,
        v0,
        MergeReason::Explicit {
            rule_id: 1,
            safety: RewriteSafety::SecretSafe,
        },
    )?;
    let _ = eg_perm.rebuild()?;
    let cert_perm = emit_egraph_cert_classes(&eg_perm, s1, s2, &rules, &cfg)?;
    let _ = roundtrip_and_verify(&cert_perm, &policy)?;
    Ok(())
}

#[test]
fn cryptosafe_secret_wipe_and_ieee_float_isolation_end_to_end() -> TestRes {
    // 1. Secret Var + secret non-Var literal + Wipe preservation!
    let mut eg = EGraph::new();
    let sec = eg.add_secret(ENode::Var(0))?;
    let pub_v = eg.add(ENode::Var(1))?;
    let zero = eg.add(ENode::ConstInt(Int::zero()))?;
    let one = eg.add(ENode::ConstInt(Int::one()))?;

    // Secret expression with Wipe: Wipe((sec * 1) + 0) -> Wipe(sec), while sec * 0 is BLOCKED!
    let s_mul1 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![sec, one]))?;
    let s_add0 = eg.add(ENode::AcMulti(EAcOp::Add, vec![s_mul1, zero]))?;
    let s_wipe = eg.add(ENode::Unary(EUnaryOp::Wipe, s_add0))?;
    let s_mul0 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![sec, zero]))?;
    // Public expression sharing the SAME zero class alongside Sub(sec, sec) == 0!
    let p_mul0 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![pub_v, zero]))?;
    let sec_sub_sec = eg.add(ENode::Binary(EBinOp::Sub, sec, sec))?;
    // Secret non-Var root: add_secret(ConstInt(42)) + 0 -> 42.
    let sec_lit = eg.add_secret(ENode::ConstInt(Int::from(42)))?;
    let sec_lit_add0 = eg.add(ENode::AcMulti(EAcOp::Add, vec![sec_lit, zero]))?;

    let rules = standard_algebraic_rules();
    let sched = BackoffScheduler::new(SchedulerConfig::default())?;
    let _ = sched.saturate(&mut eg, &rules)?;

    assert!(!eg.equiv(s_mul0, zero)?);
    let cfg = CertEmitConfig::default();
    let policy = VerifyPolicy::strict_default();

    let ext_wipe = extract_acyclic(
        &eg,
        s_wipe,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    let cert_wipe = emit_egraph_cert_for_extracted(&eg, s_wipe, &ext_wipe, &rules, &cfg)?;
    let rep_wipe = roundtrip_and_verify(&cert_wipe, &policy)?;
    assert!(rep_wipe.root_is_secret);
    assert!(rep_wipe.root_has_wipe);

    let ext_sub = extract_acyclic(
        &eg,
        sec_sub_sec,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    let cert_sub = emit_egraph_cert_for_extracted(&eg, sec_sub_sec, &ext_sub, &rules, &cfg)?;
    let rep_sub = roundtrip_and_verify(&cert_sub, &policy)?;
    assert!(rep_sub.root_is_secret);

    let ext_pub = extract_acyclic(
        &eg,
        p_mul0,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    let cert_pub = emit_egraph_cert_for_extracted(&eg, p_mul0, &ext_pub, &rules, &cfg)?;
    let rep_pub = roundtrip_and_verify(&cert_pub, &policy)?;
    assert!(!rep_pub.root_is_secret);

    let ext_lit = extract_acyclic(
        &eg,
        sec_lit_add0,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    let cert_lit = emit_egraph_cert_for_extracted(&eg, sec_lit_add0, &ext_lit, &rules, &cfg)?;
    let rep_lit = roundtrip_and_verify(&cert_lit, &policy)?;
    assert!(rep_lit.root_is_secret);

    // 2. IEEE float approx rule: rejected by VerifyPolicy::strict_default(), accepted with allow_float_approx()!
    let mut eg_flt = EGraph::new();
    let fx = eg_flt.add(ENode::Var(0))?;
    let f0 = eg_flt.add(ENode::ConstF64(CanonF64::new(0.0)))?;
    let f1 = eg_flt.add(ENode::ConstF64(CanonF64::new(1.0)))?;
    let f_add = eg_flt.add(ENode::AcMulti(EAcOp::Add, vec![fx, f0]))?;
    let f_mul = eg_flt.add(ENode::AcMulti(EAcOp::Mul, vec![f_add, f1]))?;
    let flt_laws = ProofLawSet::EXACT_DEFAULT.with(ProofLawFlag::ApproxOrReals);
    let fcfg = SchedulerConfig {
        active_flags: flt_laws,
        ..SchedulerConfig::default()
    };
    let fsched = BackoffScheduler::new(fcfg)?;
    let _ = fsched.saturate(&mut eg_flt, &rules)?;

    let ext_flt = extract_acyclic(
        &eg_flt,
        f_mul,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    let cert_flt = emit_egraph_cert_for_extracted(
        &eg_flt,
        f_mul,
        &ext_flt,
        &rules,
        &CertEmitConfig::from_law_set(flt_laws),
    )?;
    assert!(matches!(
        verify_egraph_cert(&cert_flt, &VerifyPolicy::strict_default()),
        Err(EGraphVerifyError::UnauthorizedLawFlags { .. })
    ));
    let rep_flt = roundtrip_and_verify(
        &cert_flt,
        &VerifyPolicy::strict_default().allow_float_approx(),
    )?;
    assert!(rep_flt.root_is_float);
    Ok(())
}

#[test]
fn custom_rule_conversion_and_deep_1500_node_iterative_chain() -> TestRes {
    // 1. Custom rule over Op + Rat + F32 + CtSelect.
    let rat = Rat::new(Int::from(1), Int::from(2))?;
    let mut lb = EPatBuilder::new();
    let px = lb.var(0);
    let pr = lb.const_rat(rat.clone());
    let pf = lb.const_f32(CanonF32::new(0.5));
    let plhs = lb.op(77, vec![px, pr, pf]);
    let lhs_pat = lb.finish(plhs)?;

    let mut rb = EPatBuilder::new();
    let rx = rb.var(0);
    let rrhs = rb.op(78, vec![rx]);
    let rhs_pat = rb.finish(rrhs)?;

    let custom_rule = EGraphRewriteRule::new(
        500,
        "custom_fold_77_78",
        lhs_pat,
        rhs_pat,
        RewriteSafety::SecretSafe,
        RuleGuard::Always,
        None,
    )?;
    let custom_rules = vec![custom_rule];

    let mut eg = EGraph::new();
    let x = eg.add(ENode::Var(0))?;
    let r = eg.add(ENode::ConstRat(rat))?;
    let f = eg.add(ENode::ConstF32(CanonF32::new(0.5)))?;
    let op77 = eg.add(ENode::Op {
        tag: 77,
        args: vec![x, r, f],
    })?;
    let sched = BackoffScheduler::new(SchedulerConfig::default())?;
    let _ = sched.saturate(&mut eg, &custom_rules)?;
    let ext = extract_acyclic(
        &eg,
        op77,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    let cert =
        emit_egraph_cert_for_extracted(&eg, op77, &ext, &custom_rules, &CertEmitConfig::default())?;
    let policy =
        VerifyPolicy::strict_default().with_custom_rules(rules_to_verified_custom(&custom_rules));
    let _ = roundtrip_and_verify(&cert, &policy)?;

    // 2. Deep 1,500-node congruence chain (proves strictly iterative emission & verification!).
    let depth = 1_500usize;
    let limits = EGraphLimits {
        max_nodes: depth * 4 + 64,
        max_classes: depth * 4 + 64,
        max_rebuild_steps: depth * 16 + 64,
        max_ac_arity: 64,
    };
    let mut eg_deep = EGraph::with_capacity(depth * 2 + 16, limits)?;
    let x0 = eg_deep.add(ENode::Var(0))?;
    let z0 = eg_deep.add(ENode::ConstInt(Int::zero()))?;
    let base_add = eg_deep.add(ENode::AcMulti(EAcOp::Add, vec![x0, z0]))?;
    let mut lhs = base_add;
    let mut rhs = x0;
    for _ in 0..depth {
        lhs = eg_deep.add(ENode::Unary(EUnaryOp::Neg, lhs))?;
        rhs = eg_deep.add(ENode::Unary(EUnaryOp::Neg, rhs))?;
    }
    let l_node = eg_deep.class_rep_node(lhs)?;
    let r_node = eg_deep.class_rep_node(rhs)?;
    let _ = eg_deep.union(
        base_add,
        x0,
        MergeReason::Explicit {
            rule_id: 1,
            safety: RewriteSafety::SecretSafe,
        },
    )?;
    let _ = eg_deep.rebuild()?;
    let idx = ProofTreeIndex::build(&eg_deep);
    assert_eq!(idx.node_count(), eg_deep.total_classes());
    assert!(idx.same_component(l_node, r_node));
    assert!(idx.depth(l_node) <= 2);

    let deep_cert =
        emit_egraph_cert_nodes(&eg_deep, l_node, r_node, &[], &CertEmitConfig::default())?;
    let rep = roundtrip_and_verify(&deep_cert, &VerifyPolicy::strict_default())?;
    assert_eq!(rep.verified_steps, depth + 1);
    Ok(())
}

struct ZirPairFixture {
    before_mod: ZirModule,
    before_trace: TraceOrderCert,
    before_vals: Vec<ValueId>,
    after_mod: ZirModule,
    after_trace: TraceOrderCert,
    after_vals: Vec<ValueId>,
}

fn build_zir_pair(interner: &mut Interner) -> Result<ZirPairFixture, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    let mut b1 = ModuleBuilder::new();
    let (_, body1, p1) = b1.begin_function(
        interner.intern("f"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, z1) = b1.emit_const(body1, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, a1) = b1.emit_prim(body1, PrimOp::Add, &[p1[0], z1], int_f.clone(), sp)?;
    b1.set_region_results(body1, &[a1])?;
    let mut m1 = b1.finish();
    m1.ddg_ranks = vec![
        ValueDdgRank::new(
            p1[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        ),
        ValueDdgRank::new(
            z1,
            Some(p1[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(
            a1,
            Some(z1),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
    ];
    let t1 = TraceOrderCert::new(alpha_hash_module(&m1, interner)?, vec![], vec![], vec![]);

    let mut b2 = ModuleBuilder::new();
    let (_, body2, p2) = b2.begin_function(
        interner.intern("f"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, z2) = b2.emit_const(body2, ConstVal::Int(Int::zero()), int_f, sp)?;
    b2.set_region_results(body2, &[p2[0]])?;
    let mut m2 = b2.finish();
    m2.ddg_ranks = vec![
        ValueDdgRank::new(
            p2[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        ),
        ValueDdgRank::new(
            z2,
            Some(p2[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
    ];
    let t2 = TraceOrderCert::new(alpha_hash_module(&m2, interner)?, vec![], vec![], vec![]);
    Ok(ZirPairFixture {
        before_mod: m1,
        before_trace: t1,
        before_vals: vec![p1[0], z1, a1],
        after_mod: m2,
        after_trace: t2,
        after_vals: vec![p2[0], z2],
    })
}

#[test]
fn emit_with_trace_order_and_all_emit_errors_fail_closed() -> TestRes {
    let mut interner = Interner::new();
    let ZirPairFixture {
        before_mod: m1,
        before_trace: t1,
        before_vals: v1,
        after_mod: m2,
        after_trace: t2,
        after_vals: v2,
    } = build_zir_pair(&mut interner)?;

    let mut eg = EGraph::new();
    let x = eg.add(ENode::Var(0))?;
    let z = eg.add(ENode::ConstInt(Int::zero()))?;
    let add = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, z]))?;
    let rules = standard_algebraic_rules();
    let sched = BackoffScheduler::new(SchedulerConfig::default())?;
    let _ = sched.saturate(&mut eg, &rules)?;
    let ext = extract_acyclic(
        &eg,
        add,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;

    let prov = vec![(v2[0], v1[0]), (v2[1], v1[1])];
    let trace_ctx = TraceOrderContext {
        before_module: &m1,
        before_trace: &t1,
        after_module: &m2,
        after_trace: &t2,
        value_provenance: &prov,
        interner: &interner,
    };
    let cert = emit_egraph_cert_with_trace_order(
        &eg,
        add,
        &ext,
        &rules,
        &CertEmitConfig::default(),
        &trace_ctx,
    )?;
    let bytes = encode_egraph_cert(&cert);
    let decoded = decode_egraph_cert(&bytes)?;
    let trep = verify_egraph_cert_with_trace_order(
        &decoded,
        &VerifyPolicy::strict_default(),
        &m1,
        &t1,
        &m2,
        &t2,
        &interner,
    )?;
    assert_eq!(trep.grade, Grade::Proved);
    assert_eq!(trep.preserved_version_count, 2);

    // Invalid provenance (mismatched rank v2[0] <- v1[1]) rejected at emission time.
    let bad_prov = vec![(v2[0], v1[1]), (v2[1], v1[1])];
    let bad_ctx = TraceOrderContext {
        value_provenance: &bad_prov,
        ..trace_ctx
    };
    assert!(matches!(
        emit_egraph_cert_with_trace_order(
            &eg,
            add,
            &ext,
            &rules,
            &CertEmitConfig::default(),
            &bad_ctx
        ),
        Err(CertEmitError::InvalidVersionProvenance { .. })
    ));

    // DirtyEGraph, NotEquivalent, UnknownRuleId, MalformedExtractedDag, ExtractedNodeNotFound, LimitExceeded.
    let mut eg_err = EGraph::new();
    let a = eg_err.add(ENode::Var(0))?;
    let b = eg_err.add(ENode::Var(1))?;
    assert!(matches!(
        emit_egraph_cert_classes(&eg_err, a, b, &[], &CertEmitConfig::default()),
        Err(CertEmitError::NotEquivalent)
    ));
    let _ = eg_err.union(
        a,
        b,
        MergeReason::Explicit {
            rule_id: 9999,
            safety: RewriteSafety::SecretSafe,
        },
    )?;
    assert!(matches!(
        emit_egraph_cert_classes(&eg_err, a, b, &[], &CertEmitConfig::default()),
        Err(CertEmitError::DirtyEGraph)
    ));
    let _ = eg_err.rebuild()?;
    assert!(matches!(
        emit_egraph_cert_classes(&eg_err, a, b, &[], &CertEmitConfig::default()),
        Err(CertEmitError::UnknownRuleId { rule_id: 9999 })
    ));

    let bad_dag = ExtractedDag {
        nodes: vec![ExtractedNode::Unary(EUnaryOp::Neg, ExtractedId(0))],
        source_classes: vec![a],
        root: ExtractedId(0),
        total_tree_cost: 1,
        total_dag_cost: 1,
        root_is_secret: false,
        contains_wipe: false,
    };
    assert!(matches!(
        emit_egraph_cert_for_extracted(&eg_err, a, &bad_dag, &[], &CertEmitConfig::default()),
        Err(CertEmitError::MalformedExtractedDag)
    ));

    let missing_dag = ExtractedDag {
        nodes: vec![ExtractedNode::ConstInt(Int::from(777))],
        source_classes: vec![a],
        root: ExtractedId(0),
        total_tree_cost: 1,
        total_dag_cost: 1,
        root_is_secret: false,
        contains_wipe: false,
    };
    assert!(matches!(
        emit_egraph_cert_for_extracted(&eg_err, a, &missing_dag, &[], &CertEmitConfig::default()),
        Err(CertEmitError::ExtractedNodeNotFound { .. })
    ));

    let tiny_cfg = CertEmitConfig {
        active_flags: CertLawFlags::EXACT_DEFAULT,
        extra_secret_vars: Vec::new(),
        max_steps: 0,
        max_terms: 100,
        ..CertEmitConfig::default()
    };
    assert!(matches!(
        emit_egraph_cert_for_extracted(&eg, add, &ext, &rules, &tiny_cfg),
        Err(CertEmitError::LimitExceeded { field: "steps", .. })
    ));

    let tiny_terms_cfg = CertEmitConfig {
        max_steps: 100,
        max_terms: 1,
        ..tiny_cfg
    };
    assert!(matches!(
        emit_egraph_cert_for_extracted(&eg, add, &ext, &rules, &tiny_terms_cfg),
        Err(CertEmitError::LimitExceeded { field: "terms", .. })
    ));

    // Also test WitnessNotFound on an invalid manually forged rule merge + ENodeId bounds error.
    let mut eg_bad = EGraph::new();
    let u0 = eg_bad.add(ENode::Var(0))?;
    let u1 = eg_bad.add(ENode::Var(1))?;
    let _ = eg_bad.union(
        u0,
        u1,
        MergeReason::Explicit {
            rule_id: 1,
            safety: RewriteSafety::SecretSafe,
        },
    )?;
    let _ = eg_bad.rebuild()?;
    assert!(matches!(
        emit_egraph_cert_classes(&eg_bad, u0, u1, &rules, &CertEmitConfig::default()),
        Err(CertEmitError::WitnessNotFound { edge_id: 0 })
    ));
    assert!(matches!(
        emit_egraph_cert_nodes(
            &eg_bad,
            ENodeId(999),
            ENodeId(0),
            &rules,
            &CertEmitConfig::default()
        ),
        Err(CertEmitError::EGraph(_))
    ));
    Ok(())
}

#[test]
fn reverse_edges_full_node_kinds_and_rule_converter_coverage() -> TestRes {
    let rules = standard_algebraic_rules();
    let cfg = CertEmitConfig::default();
    let policy = VerifyPolicy::strict_default();

    // Reverse Explicit, ConstantFold, and AcCanonicalize unions + compound Congruence (Binary/CtSelect/Op).
    let mut eg = EGraph::new();
    let x = eg.add(ENode::Var(0))?;
    let z = eg.add(ENode::ConstInt(Int::zero()))?;
    let c2 = eg.add(ENode::ConstInt(Int::from(2)))?;
    let c3 = eg.add(ENode::ConstInt(Int::from(3)))?;
    let c5 = eg.add(ENode::ConstInt(Int::from(5)))?;
    let sum23 = eg.add(ENode::AcMulti(EAcOp::Add, vec![c2, c3]))?;
    let x0 = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, z]))?;
    let x00 = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, z, z]))?;

    // Reverse unions: rhs -> lhs.
    let _ = eg.union(
        x,
        x0,
        MergeReason::Explicit {
            rule_id: 1,
            safety: RewriteSafety::SecretSafe,
        },
    )?;
    let _ = eg.union(
        c5,
        sum23,
        MergeReason::ConstantFold {
            safety: RewriteSafety::SecretSafe,
        },
    )?;
    let _ = eg.union(x, x00, MergeReason::AcCanonicalize)?;

    let b_t = eg.add(ENode::ConstBool(true))?;
    let sel_a = eg.add(ENode::CtSelect {
        cond: b_t,
        then_val: x0,
        else_val: sum23,
    })?;
    let sel_b = eg.add(ENode::CtSelect {
        cond: b_t,
        then_val: x,
        else_val: c5,
    })?;
    let op_a = eg.add(ENode::Op {
        tag: 19,
        args: vec![sel_a, x00],
    })?;
    let op_b = eg.add(ENode::Op {
        tag: 19,
        args: vec![sel_b, x],
    })?;
    let _ = eg.rebuild()?;

    for (a, b) in [(x, x0), (c5, sum23), (x, x00), (op_a, op_b)] {
        let cert = emit_egraph_cert_classes(&eg, a, b, &rules, &cfg)?;
        let _ = roundtrip_and_verify(&cert, &policy)?;
    }

    // ExtractedDag covering ConstRat, ConstF64, ConstF32, ConstBool, Unary, Binary, CtSelect, Op, AcMulti.
    let mut eg_all = EGraph::new();
    let vx = eg_all.add(ENode::Var(0))?;
    let r = eg_all.add(ENode::ConstRat(Rat::new(Int::from(1), Int::from(3))?))?;
    let f64_c = eg_all.add(ENode::ConstF64(CanonF64::new(2.0)))?;
    let f32_c = eg_all.add(ENode::ConstF32(CanonF32::new(1.0)))?;
    let bb = eg_all.add(ENode::ConstBool(true))?;
    let un = eg_all.add(ENode::Unary(EUnaryOp::Neg, vx))?;
    let bin = eg_all.add(ENode::Binary(EBinOp::Sub, un, vx))?;
    let sel = eg_all.add(ENode::CtSelect {
        cond: bb,
        then_val: bin,
        else_val: vx,
    })?;
    let root = eg_all.add(ENode::Op {
        tag: 42,
        args: vec![r, f64_c, f32_c, sel],
    })?;
    let ext = extract_acyclic(
        &eg_all,
        root,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    let cert_all = emit_egraph_cert_for_extracted(&eg_all, root, &ext, &rules, &cfg)?;
    let _ = roundtrip_and_verify(&cert_all, &policy)?;

    // Mismatched initial_root_class vs extracted.source_classes[root] -> NotEquivalent.
    assert!(matches!(
        emit_egraph_cert_for_extracted(&eg_all, vx, &ext, &rules, &cfg),
        Err(CertEmitError::NotEquivalent)
    ));

    // Bogus ConstantFold and AcCanonicalize manual merges fail closed with WitnessNotFound.
    let mut eg_bogus_fold = EGraph::new();
    let bf0 = eg_bogus_fold.add(ENode::Var(0))?;
    let bf1 = eg_bogus_fold.add(ENode::Var(1))?;
    let _ = eg_bogus_fold.union(
        bf0,
        bf1,
        MergeReason::ConstantFold {
            safety: RewriteSafety::SecretSafe,
        },
    )?;
    let _ = eg_bogus_fold.rebuild()?;
    assert!(matches!(
        emit_egraph_cert_classes(&eg_bogus_fold, bf0, bf1, &rules, &cfg),
        Err(CertEmitError::WitnessNotFound { edge_id: 0 })
    ));

    let mut eg_bogus_ac = EGraph::new();
    let ba0 = eg_bogus_ac.add(ENode::Var(0))?;
    let ba1 = eg_bogus_ac.add(ENode::Var(1))?;
    let _ = eg_bogus_ac.union(ba0, ba1, MergeReason::AcCanonicalize)?;
    let _ = eg_bogus_ac.rebuild()?;
    assert!(matches!(
        emit_egraph_cert_classes(&eg_bogus_ac, ba0, ba1, &rules, &cfg),
        Err(CertEmitError::WitnessNotFound { edge_id: 0 })
    ));

    // Cover rule_to_verified_custom across all guards, law flags, safeties, and EPatNode variants.
    let mut all_rules = standard_algebraic_rules();
    all_rules.push(distributive_rule());
    let mut b = EPatBuilder::new();
    let pv = b.var(0);
    let pb = b.const_bool(true);
    let pr = b.const_rat(Rat::new(Int::from(2), Int::from(3))?);
    let pf = b.const_f32(CanonF32::new(0.25));
    let ps = b.ct_select(pb, pv, pr);
    let po = b.op(12, vec![ps, pf]);
    let p_lhs = b.finish(po)?;
    let mut rb = EPatBuilder::new();
    let rv = rb.var(0);
    let p_rhs = rb.finish(rv)?;
    all_rules.push(EGraphRewriteRule::new(
        701,
        "wipe_elim_test",
        p_lhs,
        p_rhs,
        RewriteSafety::EliminatesWipe,
        RuleGuard::NoWipeInMatched,
        Some(ProofLawFlag::ApproxOrReals),
    )?);
    let converted = rules_to_verified_custom(&all_rules);
    assert_eq!(converted.len(), all_rules.len());
    Ok(())
}
