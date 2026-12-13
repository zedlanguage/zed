//! Independent tiny-TCB `zed-verify` proof-certificate replay tests for all 17
//! Pass 4 built-in algebraic rules (`ids 31..=47`), including negative controls
//! for `RuleMismatch`, `@cryptosafe` `SecretLeak`, and `TotalityViolation`.

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_verify::egraph_verify::{
    CertAcOp, CertBinOp, CertJustification, CertLawFlags, CertNode, CertRewriteSafety, CertSort,
    CertStep, CertTermId, CertUnaryOp, EGraphCert, EGraphVerifyError, VerifyPolicy,
    verify_egraph_cert,
};

fn build_cert(
    terms: Vec<CertNode>,
    lhs: u32,
    rhs: u32,
    rule_id: u32,
    safety: CertRewriteSafety,
    secret_vars: Vec<u32>,
) -> EGraphCert {
    let mut cert = EGraphCert::new(
        terms,
        CertTermId(lhs),
        CertTermId(rhs),
        vec![CertStep {
            lhs: CertTermId(lhs),
            rhs: CertTermId(rhs),
            justification: CertJustification::Rule {
                rule_id,
                forward: true,
                safety,
            },
        }],
    )
    .with_var_sorts(vec![(0, CertSort::Int), (1, CertSort::Int)]);
    cert.secret_vars = secret_vars;
    cert.active_flags = CertLawFlags::EXACT_DEFAULT;
    cert.restamp_digest();
    cert
}

#[test]
fn verify_all_17_pass4_builtin_rules_and_negative_controls() {
    let terms = vec![
        CertNode::Var(0),                                                         // 0: x
        CertNode::Var(1),                                                         // 1: y
        CertNode::ConstInt(Int::zero()),                                          // 2: 0
        CertNode::ConstInt(Int::one()),                                           // 3: 1
        CertNode::ConstInt(Int::from(-1i64)),                                     // 4: -1
        CertNode::Unary(CertUnaryOp::Neg, CertTermId(0)),                         // 5: -x
        CertNode::Unary(CertUnaryOp::Neg, CertTermId(1)),                         // 6: -y
        CertNode::Unary(CertUnaryOp::Abs, CertTermId(0)),                         // 7: |x|
        CertNode::Unary(CertUnaryOp::BitNot, CertTermId(0)),                      // 8: ~x
        CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(0), CertTermId(5)]),     // 9: x + -x
        CertNode::Binary(CertBinOp::Sub, CertTermId(2), CertTermId(0)),           // 10: 0 - x
        CertNode::Binary(CertBinOp::Sub, CertTermId(0), CertTermId(6)),           // 11: x - -y
        CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(0), CertTermId(1)]),     // 12: x + y
        CertNode::Unary(CertUnaryOp::Abs, CertTermId(5)),                         // 13: |-x|
        CertNode::AcMulti(CertAcOp::Mul, vec![CertTermId(0), CertTermId(4)]),     // 14: x * -1
        CertNode::AcMulti(CertAcOp::Max, vec![CertTermId(0), CertTermId(1)]),     // 15: max(x,y)
        CertNode::AcMulti(CertAcOp::Min, vec![CertTermId(0), CertTermId(15)]), // 16: min(x,max(x,y))
        CertNode::AcMulti(CertAcOp::Min, vec![CertTermId(0), CertTermId(1)]),  // 17: min(x,y)
        CertNode::AcMulti(CertAcOp::Max, vec![CertTermId(0), CertTermId(17)]), // 18: max(x,min(x,y))
        CertNode::AcMulti(CertAcOp::BitAnd, vec![CertTermId(0), CertTermId(8)]), // 19: x & ~x
        CertNode::AcMulti(CertAcOp::BitOr, vec![CertTermId(0), CertTermId(8)]), // 20: x | ~x
        CertNode::AcMulti(CertAcOp::BitXor, vec![CertTermId(0), CertTermId(8)]), // 21: x ^ ~x
        CertNode::AcMulti(CertAcOp::BitXor, vec![CertTermId(0), CertTermId(4)]), // 22: x ^ -1
        CertNode::AcMulti(CertAcOp::BitOr, vec![CertTermId(0), CertTermId(1)]), // 23: x | y
        CertNode::AcMulti(CertAcOp::BitAnd, vec![CertTermId(0), CertTermId(23)]), // 24: x & (x|y)
        CertNode::AcMulti(CertAcOp::BitAnd, vec![CertTermId(0), CertTermId(1)]), // 25: x & y
        CertNode::AcMulti(CertAcOp::BitOr, vec![CertTermId(0), CertTermId(25)]), // 26: x | (x&y)
        CertNode::AcMulti(CertAcOp::BitXor, vec![CertTermId(0), CertTermId(1)]), // 27: x ^ y
        CertNode::AcMulti(CertAcOp::BitXor, vec![CertTermId(0), CertTermId(27)]), // 28: x ^ (x^y)
        CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(8), CertTermId(3)]),  // 29: ~x + 1
        CertNode::Unary(CertUnaryOp::Neg, CertTermId(8)),                      // 30: -(~x)
        CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(0), CertTermId(3)]),  // 31: x + 1
        CertNode::Unary(CertUnaryOp::BitNot, CertTermId(5)),                   // 32: ~(-x)
        CertNode::Binary(CertBinOp::Sub, CertTermId(0), CertTermId(3)),        // 33: x - 1
    ];
    let policy = VerifyPolicy {
        permitted_flags: CertLawFlags::EXACT_DEFAULT,
        ..VerifyPolicy::default()
    };

    let cases: &[(u32, u32, u32, CertRewriteSafety)] = &[
        (31, 9, 2, CertRewriteSafety::PublicOnly),
        (32, 10, 5, CertRewriteSafety::SecretSafe),
        (33, 11, 12, CertRewriteSafety::SecretSafe),
        (34, 13, 7, CertRewriteSafety::SecretSafe),
        (35, 14, 5, CertRewriteSafety::SecretSafe),
        (36, 16, 0, CertRewriteSafety::PublicOnly),
        (37, 18, 0, CertRewriteSafety::PublicOnly),
        (38, 19, 2, CertRewriteSafety::PublicOnly),
        (39, 20, 4, CertRewriteSafety::PublicOnly),
        (40, 21, 4, CertRewriteSafety::PublicOnly),
        (41, 22, 8, CertRewriteSafety::SecretSafe),
        (42, 24, 0, CertRewriteSafety::PublicOnly),
        (43, 26, 0, CertRewriteSafety::PublicOnly),
        (44, 28, 1, CertRewriteSafety::PublicOnly),
        (45, 29, 5, CertRewriteSafety::SecretSafe),
        (46, 30, 31, CertRewriteSafety::SecretSafe),
        (47, 32, 33, CertRewriteSafety::SecretSafe),
    ];

    for &(rid, lhs, rhs, safety) in cases {
        let cert = build_cert(terms.clone(), lhs, rhs, rid, safety, vec![]);
        let res = verify_egraph_cert(&cert, &policy);
        assert!(res.is_ok(), "rule {rid} failed verification: {res:?}");

        // Negative control: wrong dst must fail with RuleMismatch.
        let wrong_dst = if rhs == 0 { 1 } else { 0 };
        let bad = build_cert(terms.clone(), lhs, wrong_dst, rid, safety, vec![]);
        assert!(
            matches!(
                verify_egraph_cert(&bad, &policy),
                Err(EGraphVerifyError::RuleMismatch { rule_id, .. }) if rule_id == rid
            ),
            "rule {rid} should reject wrong dst"
        );
    }

    // Negative control: Secret operand on PublicOnly rule 38 must fail SecretViolation.
    let cert_sec = build_cert(
        terms.clone(),
        19,
        2,
        38,
        CertRewriteSafety::PublicOnly,
        vec![0],
    );
    let sec_policy = VerifyPolicy {
        permitted_flags: CertLawFlags::EXACT_DEFAULT,
        required_secret_vars: vec![0],
        ..VerifyPolicy::default()
    };
    assert!(matches!(
        verify_egraph_cert(&cert_sec, &sec_policy),
        Err(EGraphVerifyError::SecretViolation { .. })
    ));

    // Negative control: MayFault (`Div`) discarded operand on rule 31 must fail TotalityViolation.
    let mf_terms = vec![
        CertNode::Var(0),                                                     // 0: x
        CertNode::Var(1),                                                     // 1: y
        CertNode::ConstInt(Int::zero()),                                      // 2: 0
        CertNode::Binary(CertBinOp::Div, CertTermId(0), CertTermId(1)),       // 3: x / y (MayFault)
        CertNode::Unary(CertUnaryOp::Neg, CertTermId(3)),                     // 4: -(x / y)
        CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(3), CertTermId(4)]), // 5: (x/y) + -(x/y)
    ];
    let cert_mf = build_cert(mf_terms, 5, 2, 31, CertRewriteSafety::PublicOnly, vec![]);
    assert!(matches!(
        verify_egraph_cert(&cert_mf, &policy),
        Err(EGraphVerifyError::TotalityViolation { .. })
    ));
}

#[test]
fn verify_pass4_commutative_orderings_and_structural_mismatches() {
    let terms = vec![
        CertNode::Var(0),                                                         // 0: x
        CertNode::Var(1),                                                         // 1: y
        CertNode::ConstInt(Int::zero()),                                          // 2: 0
        CertNode::ConstInt(Int::one()),                                           // 3: 1
        CertNode::ConstInt(Int::from(-1i64)),                                     // 4: -1
        CertNode::Unary(CertUnaryOp::Neg, CertTermId(0)),                         // 5: -x
        CertNode::Unary(CertUnaryOp::Neg, CertTermId(1)),                         // 6: -y
        CertNode::Unary(CertUnaryOp::BitNot, CertTermId(0)),                      // 7: ~x
        CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(5), CertTermId(0)]),     // 8: -x + x
        CertNode::Binary(CertBinOp::Sub, CertTermId(0), CertTermId(6)),           // 9: x - -y
        CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(1), CertTermId(0)]),     // 10: y + x
        CertNode::AcMulti(CertAcOp::Mul, vec![CertTermId(4), CertTermId(0)]),     // 11: -1 * x
        CertNode::AcMulti(CertAcOp::BitXor, vec![CertTermId(4), CertTermId(0)]),  // 12: -1 ^ x
        CertNode::AcMulti(CertAcOp::BitAnd, vec![CertTermId(7), CertTermId(0)]),  // 13: ~x & x
        CertNode::AcMulti(CertAcOp::BitOr, vec![CertTermId(1), CertTermId(0)]),   // 14: y | x
        CertNode::AcMulti(CertAcOp::BitAnd, vec![CertTermId(14), CertTermId(0)]), // 15: (y|x) & x
        CertNode::AcMulti(CertAcOp::BitXor, vec![CertTermId(1), CertTermId(0)]),  // 16: y ^ x
        CertNode::AcMulti(CertAcOp::BitXor, vec![CertTermId(16), CertTermId(0)]), // 17: (y^x) ^ x
        CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(3), CertTermId(7)]),     // 18: 1 + ~x
        CertNode::Unary(CertUnaryOp::Neg, CertTermId(7)),                         // 19: -(~x)
        CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(3), CertTermId(0)]),     // 20: 1 + x
        CertNode::Binary(CertBinOp::Sub, CertTermId(0), CertTermId(1)),           // 21: x - y
        CertNode::Unary(CertUnaryOp::Abs, CertTermId(0)),                         // 22: |x|
        CertNode::AcMulti(CertAcOp::BitAnd, vec![CertTermId(0), CertTermId(14)]), // 23: x & (y|x)
        CertNode::AcMulti(CertAcOp::BitAnd, vec![CertTermId(0), CertTermId(16)]), // 24: x & (y^x)
        CertNode::Unary(CertUnaryOp::BitNot, CertTermId(7)),                      // 25: ~~x
    ];
    let policy = VerifyPolicy {
        permitted_flags: CertLawFlags::EXACT_DEFAULT,
        ..VerifyPolicy::default()
    };

    // Commutative operand orderings must all verify.
    let comm_cases: &[(u32, u32, u32, CertRewriteSafety)] = &[
        (31, 8, 2, CertRewriteSafety::PublicOnly),
        (33, 9, 10, CertRewriteSafety::SecretSafe),
        (35, 11, 5, CertRewriteSafety::SecretSafe),
        (38, 13, 2, CertRewriteSafety::PublicOnly),
        (41, 12, 7, CertRewriteSafety::SecretSafe),
        (42, 15, 0, CertRewriteSafety::PublicOnly),
        (42, 23, 0, CertRewriteSafety::PublicOnly),
        (44, 17, 1, CertRewriteSafety::PublicOnly),
        (45, 18, 5, CertRewriteSafety::SecretSafe),
        (46, 19, 20, CertRewriteSafety::SecretSafe),
    ];
    for &(rid, lhs, rhs, safety) in comm_cases {
        let cert = build_cert(terms.clone(), lhs, rhs, rid, safety, vec![]);
        assert!(
            verify_egraph_cert(&cert, &policy).is_ok(),
            "commutative rule {rid} failed"
        );
    }

    // Structural mismatches covering wrong outer/inner node kinds across rules 31..=47.
    let bad_cases: &[(u32, u32, u32, CertRewriteSafety)] = &[
        (31, 0, 2, CertRewriteSafety::PublicOnly),
        (32, 0, 5, CertRewriteSafety::SecretSafe),
        (33, 0, 10, CertRewriteSafety::SecretSafe),
        (33, 21, 10, CertRewriteSafety::SecretSafe),
        (34, 0, 22, CertRewriteSafety::SecretSafe),
        (34, 22, 22, CertRewriteSafety::SecretSafe),
        (35, 0, 5, CertRewriteSafety::SecretSafe),
        (36, 0, 0, CertRewriteSafety::PublicOnly),
        (36, 24, 0, CertRewriteSafety::PublicOnly),
        (42, 24, 0, CertRewriteSafety::PublicOnly),
        (45, 0, 5, CertRewriteSafety::SecretSafe),
        (46, 0, 20, CertRewriteSafety::SecretSafe),
        (46, 5, 20, CertRewriteSafety::SecretSafe),
        (47, 0, 21, CertRewriteSafety::SecretSafe),
        (47, 25, 21, CertRewriteSafety::SecretSafe),
    ];
    for &(rid, lhs, rhs, safety) in bad_cases {
        let cert = build_cert(terms.clone(), lhs, rhs, rid, safety, vec![]);
        assert!(
            matches!(
                verify_egraph_cert(&cert, &policy),
                Err(EGraphVerifyError::RuleMismatch { rule_id, .. }) if rule_id == rid
            ),
            "structural mismatch rule {rid} ({lhs} -> {rhs}) must fail"
        );
    }
}

#[test]
fn verify_pass2_rules_20_through_30_via_cert_replay() {
    let terms = vec![
        CertNode::Var(0),                                                        // 0: x
        CertNode::ConstInt(Int::zero()),                                         // 1: 0
        CertNode::ConstInt(Int::from(-1i64)),                                    // 2: -1
        CertNode::Binary(CertBinOp::Sub, CertTermId(0), CertTermId(1)),          // 3: x - 0
        CertNode::Unary(CertUnaryOp::BitNot, CertTermId(0)),                     // 4: ~x
        CertNode::Unary(CertUnaryOp::BitNot, CertTermId(4)),                     // 5: ~~x
        CertNode::AcMulti(CertAcOp::BitAnd, vec![CertTermId(0), CertTermId(1)]), // 6: x & 0
        CertNode::AcMulti(CertAcOp::BitAnd, vec![CertTermId(0), CertTermId(2)]), // 7: x & -1
        CertNode::AcMulti(CertAcOp::BitOr, vec![CertTermId(0), CertTermId(1)]),  // 8: x | 0
        CertNode::AcMulti(CertAcOp::BitOr, vec![CertTermId(0), CertTermId(2)]),  // 9: x | -1
        CertNode::AcMulti(CertAcOp::BitXor, vec![CertTermId(0), CertTermId(1)]), // 10: x ^ 0
        CertNode::Binary(CertBinOp::Shl, CertTermId(0), CertTermId(1)),          // 11: x << 0
        CertNode::Binary(CertBinOp::Shr, CertTermId(0), CertTermId(1)),          // 12: x >> 0
        CertNode::AcMulti(CertAcOp::Min, vec![CertTermId(0), CertTermId(0)]),    // 13: min(x,x)
        CertNode::AcMulti(CertAcOp::Max, vec![CertTermId(0), CertTermId(0)]),    // 14: max(x,x)
    ];
    let policy = VerifyPolicy {
        permitted_flags: CertLawFlags::EXACT_DEFAULT,
        ..VerifyPolicy::default()
    };
    let cases: &[(u32, u32, u32, CertRewriteSafety)] = &[
        (20, 3, 0, CertRewriteSafety::SecretSafe),
        (21, 5, 0, CertRewriteSafety::SecretSafe),
        (22, 6, 1, CertRewriteSafety::PublicOnly),
        (23, 7, 0, CertRewriteSafety::SecretSafe),
        (24, 8, 0, CertRewriteSafety::SecretSafe),
        (25, 9, 2, CertRewriteSafety::PublicOnly),
        (26, 10, 0, CertRewriteSafety::SecretSafe),
        (27, 11, 0, CertRewriteSafety::SecretSafe),
        (28, 12, 0, CertRewriteSafety::SecretSafe),
        (29, 13, 0, CertRewriteSafety::SecretSafe),
        (30, 14, 0, CertRewriteSafety::SecretSafe),
    ];
    for &(rid, lhs, rhs, safety) in cases {
        let cert = build_cert(terms.clone(), lhs, rhs, rid, safety, vec![]);
        assert!(
            verify_egraph_cert(&cert, &policy).is_ok(),
            "rule {rid} failed verification"
        );
        let wrong_dst = if rhs == 0 { 1 } else { 0 };
        let bad = build_cert(terms.clone(), lhs, wrong_dst, rid, safety, vec![]);
        assert!(matches!(
            verify_egraph_cert(&bad, &policy),
            Err(EGraphVerifyError::RuleMismatch { rule_id, .. }) if rule_id == rid
        ));
    }
}
