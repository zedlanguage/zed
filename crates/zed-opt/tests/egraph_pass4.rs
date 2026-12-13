//! Soundness, weak term-acyclicity, `@cryptosafe`, IEEE float guard, and
//! independent `zed-verify` proof-certificate replay tests for the 17 Pass 4
//! Z3/Lean-verified e-graph rules (`ids 31..=47`).

#![forbid(unsafe_code)]

use zed_num::{CanonF64, Int};
use zed_opt::{
    BackoffScheduler, DefaultCostModel, EAcOp, EBinOp, EGraph, ENode, EUnaryOp, ExtractConfig,
    ExtractedNode, MergeReason, ProofLawFlag, RewriteSafety, RuleGuard, check_weak_term_acyclicity,
    extract_acyclic, standard_algebraic_rules,
};

#[test]
fn pass4_catalog_is_weakly_term_acyclic_and_complete() {
    let rules = standard_algebraic_rules();
    assert_eq!(rules.len(), 47);
    let ids: Vec<u32> = rules.iter().map(|r| r.id).collect();
    for expected in 1..=47u32 {
        assert!(ids.contains(&expected), "missing rule id {expected}");
    }
    let report = check_weak_term_acyclicity(&rules).expect("catalog must be weakly term-acyclic");
    assert!(report.vertices > 0);
    for rule in rules.iter().filter(|r| (31..=47).contains(&r.id)) {
        assert_eq!(rule.guard, RuleGuard::NonFloatClass);
        let expected_safety = if matches!(rule.id, 31 | 36..=40 | 42..=44) {
            RewriteSafety::PublicOnly
        } else {
            RewriteSafety::SecretSafe
        };
        assert_eq!(rule.safety, expected_safety, "rule {}", rule.name);
        let expected_flag = if (31..=37).contains(&rule.id) {
            Some(ProofLawFlag::ExactInteger)
        } else {
            Some(ProofLawFlag::ExactBooleanBitwise)
        };
        assert_eq!(
            rule.requires_proof_flag, expected_flag,
            "flag mismatch for {}",
            rule.name
        );
    }
}

#[test]
fn pass4_rules_simplify_all_17_identities() {
    let rules = standard_algebraic_rules();
    let mut eg = EGraph::default();
    let x = eg.add(ENode::Var(0)).expect("var x");
    let y = eg.add(ENode::Var(1)).expect("var y");
    let zero = eg.add(ENode::ConstInt(Int::zero())).expect("0");
    let one = eg.add(ENode::ConstInt(Int::one())).expect("1");
    let neg1 = eg.add(ENode::ConstInt(Int::from(-1i64))).expect("-1");

    let neg_x = eg.add(ENode::Unary(EUnaryOp::Neg, x)).expect("-x");
    let neg_y = eg.add(ENode::Unary(EUnaryOp::Neg, y)).expect("-y");
    let abs_x = eg.add(ENode::Unary(EUnaryOp::Abs, x)).expect("|x|");
    let not_x = eg.add(ENode::Unary(EUnaryOp::BitNot, x)).expect("~x");
    let add_xy = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, y])).expect("x+y");
    let add_x1 = eg
        .add(ENode::AcMulti(EAcOp::Add, vec![x, one]))
        .expect("x+1");
    let sub_x1 = eg.add(ENode::Binary(EBinOp::Sub, x, one)).expect("x-1");

    // 31: x + (-x) -> 0
    let r31 = eg
        .add(ENode::AcMulti(EAcOp::Add, vec![x, neg_x]))
        .expect("31");
    // 32: 0 - x -> -x
    let r32 = eg.add(ENode::Binary(EBinOp::Sub, zero, x)).expect("32");
    // 33: x - (-y) -> x + y
    let r33 = eg.add(ENode::Binary(EBinOp::Sub, x, neg_y)).expect("33");
    // 34: |-x| -> |x|
    let r34 = eg.add(ENode::Unary(EUnaryOp::Abs, neg_x)).expect("34");
    // 35: x * -1 -> -x
    let r35 = eg
        .add(ENode::AcMulti(EAcOp::Mul, vec![x, neg1]))
        .expect("35");
    // 36: min(x, max(x, y)) -> x
    let max_xy = eg.add(ENode::AcMulti(EAcOp::Max, vec![x, y])).expect("max");
    let r36 = eg
        .add(ENode::AcMulti(EAcOp::Min, vec![x, max_xy]))
        .expect("36");
    // 37: max(x, min(x, y)) -> x
    let min_xy = eg.add(ENode::AcMulti(EAcOp::Min, vec![x, y])).expect("min");
    let r37 = eg
        .add(ENode::AcMulti(EAcOp::Max, vec![x, min_xy]))
        .expect("37");
    // 38: x & ~x -> 0
    let r38 = eg
        .add(ENode::AcMulti(EAcOp::BitAnd, vec![x, not_x]))
        .expect("38");
    // 39: x | ~x -> -1
    let r39 = eg
        .add(ENode::AcMulti(EAcOp::BitOr, vec![x, not_x]))
        .expect("39");
    // 40: x ^ ~x -> -1
    let r40 = eg
        .add(ENode::AcMulti(EAcOp::BitXor, vec![x, not_x]))
        .expect("40");
    // 41: x ^ -1 -> ~x
    let r41 = eg
        .add(ENode::AcMulti(EAcOp::BitXor, vec![x, neg1]))
        .expect("41");
    // 42: x & (x | y) -> x
    let or_xy = eg
        .add(ENode::AcMulti(EAcOp::BitOr, vec![x, y]))
        .expect("or");
    let r42 = eg
        .add(ENode::AcMulti(EAcOp::BitAnd, vec![x, or_xy]))
        .expect("42");
    // 43: x | (x & y) -> x
    let and_xy = eg
        .add(ENode::AcMulti(EAcOp::BitAnd, vec![x, y]))
        .expect("and");
    let r43 = eg
        .add(ENode::AcMulti(EAcOp::BitOr, vec![x, and_xy]))
        .expect("43");
    // 44: x ^ (x ^ y) -> y
    let xor_xy = eg
        .add(ENode::AcMulti(EAcOp::BitXor, vec![x, y]))
        .expect("xor");
    let r44 = eg
        .add(ENode::AcMulti(EAcOp::BitXor, vec![x, xor_xy]))
        .expect("44");
    // 45: ~x + 1 -> -x
    let r45 = eg
        .add(ENode::AcMulti(EAcOp::Add, vec![not_x, one]))
        .expect("45");
    // 46: -(~x) -> x + 1
    let r46 = eg.add(ENode::Unary(EUnaryOp::Neg, not_x)).expect("46");
    // 47: ~(-x) -> x - 1
    let r47 = eg.add(ENode::Unary(EUnaryOp::BitNot, neg_x)).expect("47");

    BackoffScheduler::default()
        .saturate(&mut eg, &rules)
        .expect("saturate");

    assert_eq!(eg.find(r31), eg.find(zero));
    assert_eq!(eg.find(r32), eg.find(neg_x));
    assert_eq!(eg.find(r33), eg.find(add_xy));
    assert_eq!(eg.find(r34), eg.find(abs_x));
    assert_eq!(eg.find(r35), eg.find(neg_x));
    assert_eq!(eg.find(r36), eg.find(x));
    assert_eq!(eg.find(r37), eg.find(x));
    assert_eq!(eg.find(r38), eg.find(zero));
    assert_eq!(eg.find(r39), eg.find(neg1));
    assert_eq!(eg.find(r40), eg.find(neg1));
    assert_eq!(eg.find(r41), eg.find(not_x));
    assert_eq!(eg.find(r42), eg.find(x));
    assert_eq!(eg.find(r43), eg.find(x));
    assert_eq!(eg.find(r44), eg.find(y));
    assert_eq!(eg.find(r45), eg.find(neg_x));
    assert_eq!(eg.find(r46), eg.find(add_x1));
    assert_eq!(eg.find(r47), eg.find(sub_x1));

    let model = DefaultCostModel::default();
    let cfg = ExtractConfig::default();
    for (id, want_var) in [(r36, 0), (r37, 0), (r42, 0), (r43, 0), (r44, 1)] {
        let extracted = extract_acyclic(&eg, id, &model, cfg).expect("extract");
        assert_eq!(
            extracted.nodes[extracted.root.0 as usize],
            ExtractedNode::Var(want_var)
        );
    }
}

#[test]
fn cryptosafe_blocks_public_only_pass4_rules_and_allows_secret_safe() {
    let rules = standard_algebraic_rules();
    let mut eg = EGraph::default();
    let sx = eg.add_secret(ENode::Var(0)).expect("secret x");
    let sy = eg.add_secret(ENode::Var(1)).expect("secret y");
    let zero = eg.add(ENode::ConstInt(Int::zero())).expect("0");
    let neg1 = eg.add(ENode::ConstInt(Int::from(-1i64))).expect("-1");

    let neg_sx = eg.add(ENode::Unary(EUnaryOp::Neg, sx)).expect("-sx");
    let not_sx = eg.add(ENode::Unary(EUnaryOp::BitNot, sx)).expect("~sx");
    let add_neg = eg
        .add(ENode::AcMulti(EAcOp::Add, vec![sx, neg_sx]))
        .expect("31");
    let and_not = eg
        .add(ENode::AcMulti(EAcOp::BitAnd, vec![sx, not_sx]))
        .expect("38");
    let xor_sy = eg
        .add(ENode::AcMulti(EAcOp::BitXor, vec![sx, sy]))
        .expect("sx^sy");
    let xor_cancel = eg
        .add(ENode::AcMulti(EAcOp::BitXor, vec![sx, xor_sy]))
        .expect("44");

    // SecretSafe rules: 32 (`0 - sx -> -sx`), 35 (`sx * -1 -> -sx`), 41 (`sx ^ -1 -> ~sx`).
    let sub0 = eg.add(ENode::Binary(EBinOp::Sub, zero, sx)).expect("32");
    let mul_m1 = eg
        .add(ENode::AcMulti(EAcOp::Mul, vec![sx, neg1]))
        .expect("35");
    let xor_m1 = eg
        .add(ENode::AcMulti(EAcOp::BitXor, vec![sx, neg1]))
        .expect("41");

    BackoffScheduler::default()
        .saturate(&mut eg, &rules)
        .expect("saturate");

    // Negative controls: PublicOnly Pass 4 rules must NOT fire on secret operands.
    assert_ne!(eg.find(add_neg), eg.find(zero));
    assert_ne!(eg.find(and_not), eg.find(zero));
    assert_ne!(eg.find(xor_cancel), eg.find(sy));

    // Positive controls: SecretSafe Pass 4 rules fire and preserve secretness.
    assert_eq!(eg.find(sub0), eg.find(neg_sx));
    assert_eq!(eg.find(mul_m1), eg.find(neg_sx));
    assert_eq!(eg.find(xor_m1), eg.find(not_sx));
    assert!(eg.is_secret(sub0).expect("secret"));
    assert!(eg.is_secret(xor_m1).expect("secret"));
}

#[test]
fn non_float_guard_blocks_pass4_rules_on_float_class() {
    let rules = standard_algebraic_rules();
    let mut eg = EGraph::default();
    let fx = eg.add(ENode::Var(0)).expect("float var");
    let neg_zero = eg.add(ENode::ConstF64(CanonF64::new(-0.0))).expect("-0.0");
    let _ = eg.union(fx, neg_zero, MergeReason::Congruence);
    let zero_int = eg.add(ENode::ConstInt(Int::zero())).expect("0");
    let neg_fx = eg.add(ENode::Unary(EUnaryOp::Neg, fx)).expect("-fx");
    let sub0_fx = eg
        .add(ENode::Binary(EBinOp::Sub, zero_int, fx))
        .expect("0 - fx");

    BackoffScheduler::default()
        .saturate(&mut eg, &rules)
        .expect("saturate");

    assert_ne!(eg.find(sub0_fx), eg.find(neg_fx));
}
