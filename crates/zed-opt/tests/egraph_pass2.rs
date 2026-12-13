//! Soundness, weak term-acyclicity, `@cryptosafe`, and IEEE `-0.0` negative
//! control tests for the 11 Pass 2 e-graph rules (`ids 20..=30`).

#![forbid(unsafe_code)]

use zed_num::{CanonF64, Int};
use zed_opt::{
    BackoffScheduler, DefaultCostModel, EAcOp, EBinOp, EGraph, ENode, EUnaryOp, ExtractConfig,
    ExtractedNode, MergeReason, ProofLawFlag, RewriteSafety, RuleGuard, check_weak_term_acyclicity,
    extract_acyclic, standard_algebraic_rules,
};

#[test]
fn pass2_catalog_is_weakly_term_acyclic_and_complete() {
    let rules = standard_algebraic_rules();
    assert_eq!(rules.len(), 30);
    let ids: Vec<u32> = rules.iter().map(|r| r.id).collect();
    for expected in 1..=30u32 {
        assert!(ids.contains(&expected), "missing rule id {expected}");
    }
    let report = check_weak_term_acyclicity(&rules).expect("catalog must be weakly term-acyclic");
    assert!(report.vertices > 0);
    // Verify safety and NonFloatClass guard on all 11 Pass 2 rules.
    for rule in rules.iter().filter(|r| (20..=30).contains(&r.id)) {
        assert_eq!(rule.guard, RuleGuard::NonFloatClass);
        let expected_safety = if matches!(rule.id, 22 | 25) {
            RewriteSafety::PublicOnly
        } else {
            RewriteSafety::SecretSafe
        };
        assert_eq!(rule.safety, expected_safety, "rule {}", rule.name);
        assert!(matches!(
            rule.requires_proof_flag,
            Some(ProofLawFlag::ExactInteger | ProofLawFlag::ExactBooleanBitwise)
        ));
    }
}

#[test]
fn pass2_rules_simplify_integer_bitwise_shift_and_minmax() {
    let rules = standard_algebraic_rules();
    let mut eg = EGraph::default();
    let x = eg.add(ENode::Var(0)).expect("var x");
    let zero = eg.add(ENode::ConstInt(Int::zero())).expect("const 0");
    let neg1 = eg.add(ENode::ConstInt(Int::from(-1i64))).expect("const -1");

    let sub0 = eg.add(ENode::Binary(EBinOp::Sub, x, zero)).expect("x - 0");
    let bn1 = eg.add(ENode::Unary(EUnaryOp::BitNot, x)).expect("~x");
    let bn2 = eg.add(ENode::Unary(EUnaryOp::BitNot, bn1)).expect("~~x");
    let and0 = eg
        .add(ENode::AcMulti(EAcOp::BitAnd, vec![x, zero]))
        .expect("x & 0");
    let and_m1 = eg
        .add(ENode::AcMulti(EAcOp::BitAnd, vec![x, neg1]))
        .expect("x & -1");
    let or0 = eg
        .add(ENode::AcMulti(EAcOp::BitOr, vec![x, zero]))
        .expect("x | 0");
    let or_m1 = eg
        .add(ENode::AcMulti(EAcOp::BitOr, vec![x, neg1]))
        .expect("x | -1");
    let xor0 = eg
        .add(ENode::AcMulti(EAcOp::BitXor, vec![x, zero]))
        .expect("x ^ 0");
    let shl0 = eg.add(ENode::Binary(EBinOp::Shl, x, zero)).expect("x << 0");
    let shr0 = eg.add(ENode::Binary(EBinOp::Shr, x, zero)).expect("x >> 0");
    let min_x = eg
        .add(ENode::AcMulti(EAcOp::Min, vec![x, x]))
        .expect("min(x,x)");
    let max_x = eg
        .add(ENode::AcMulti(EAcOp::Max, vec![x, x]))
        .expect("max(x,x)");

    BackoffScheduler::default()
        .saturate(&mut eg, &rules)
        .expect("saturate");

    let model = DefaultCostModel::default();
    let cfg = ExtractConfig::default();
    for id in [sub0, bn2, and_m1, or0, xor0, shl0, shr0, min_x, max_x] {
        assert_eq!(eg.find(id), eg.find(x), "expected simplification to x");
        let extracted = extract_acyclic(&eg, id, &model, cfg).expect("extract");
        assert_eq!(
            extracted.nodes[extracted.root.0 as usize],
            ExtractedNode::Var(0)
        );
    }
    assert_eq!(eg.find(and0), eg.find(zero));
    assert_eq!(eg.find(or_m1), eg.find(neg1));
}

#[test]
fn cryptosafe_blocks_bitand_zero_and_bitor_neg_one_but_allows_secret_safe() {
    let rules = standard_algebraic_rules();
    let mut eg = EGraph::default();
    let secret_x = eg.add_secret(ENode::Var(0)).expect("secret x");
    let zero = eg.add(ENode::ConstInt(Int::zero())).expect("const 0");
    let neg1 = eg.add(ENode::ConstInt(Int::from(-1i64))).expect("const -1");

    let and0 = eg
        .add(ENode::AcMulti(EAcOp::BitAnd, vec![secret_x, zero]))
        .expect("secret & 0");
    let or_m1 = eg
        .add(ENode::AcMulti(EAcOp::BitOr, vec![secret_x, neg1]))
        .expect("secret | -1");
    let xor0 = eg
        .add(ENode::AcMulti(EAcOp::BitXor, vec![secret_x, zero]))
        .expect("secret ^ 0");

    BackoffScheduler::default()
        .saturate(&mut eg, &rules)
        .expect("saturate");

    // Negative controls: PublicOnly absorbing rules MUST NOT fire on secret operands.
    assert_ne!(eg.find(and0), eg.find(zero));
    assert_ne!(eg.find(or_m1), eg.find(neg1));
    // Positive control: SecretSafe identity rule still fires and preserves secretness.
    assert_eq!(eg.find(xor0), eg.find(secret_x));
    assert!(eg.is_secret(xor0).expect("is_secret"));
}

#[test]
fn non_float_guard_blocks_sub_zero_on_float_class() {
    let rules = standard_algebraic_rules();
    let mut eg = EGraph::default();
    let fx = eg.add(ENode::Var(0)).expect("float var");
    let neg_zero = eg.add(ENode::ConstF64(CanonF64::new(-0.0))).expect("-0.0");
    let _ = eg.union(fx, neg_zero, MergeReason::Congruence);
    let zero_int = eg.add(ENode::ConstInt(Int::zero())).expect("0");
    let sub0 = eg
        .add(ENode::Binary(EBinOp::Sub, fx, zero_int))
        .expect("fx - 0");

    BackoffScheduler::default()
        .saturate(&mut eg, &rules)
        .expect("saturate");

    // Negative control: sub_zero has RuleGuard::NonFloatClass and must NOT merge float class.
    assert_ne!(eg.find(sub0), eg.find(fx));
}
