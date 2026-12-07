//! Functional tests for `zed_verify::egraph_verify`: tag/flag metadata, all 20
//! built-in rules (forward & reverse), custom rules with iterative AC
//! backtracking & guards, exact constant folding, and AC canonicalization
//! (`R7-02a/egraph-cert`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::Id;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_verify::Grade;
use zed_verify::egraph_verify::{
    CertAcOp, CertBinOp, CertJustification, CertLawFlags, CertNode, CertPat, CertPatNode,
    CertRewriteSafety, CertRuleGuard, CertStep, CertTermId, CertUnaryOp, EGraphCert,
    EGraphVerifyError, VerifiedCustomRule, VerifyPolicy, verify_egraph_cert,
};

type TestRes = Result<(), Box<dyn Error>>;

fn t(id: u32) -> CertTermId {
    CertTermId(id)
}

fn single_rule_cert(
    terms: Vec<CertNode>,
    lhs: u32,
    rhs: u32,
    rule_id: u32,
    forward: bool,
    safety: CertRewriteSafety,
    flags: CertLawFlags,
) -> EGraphCert {
    EGraphCert::new(
        terms,
        t(lhs),
        t(rhs),
        vec![CertStep {
            lhs: t(lhs),
            rhs: t(rhs),
            justification: CertJustification::Rule {
                rule_id,
                forward,
                safety,
            },
        }],
    )
    .with_active_flags(flags)
}

#[test]
fn enum_tags_flags_and_term_metadata_roundtrip() {
    assert_eq!(CertTermId::from_u32(7).to_u32(), 7);
    assert_eq!(format!("{}", t(7)), "t7");

    for tag in 1..=9 {
        let op = CertUnaryOp::from_tag(tag).expect("valid unary tag");
        assert_eq!(op as u8, tag);
    }
    assert!(CertUnaryOp::from_tag(0).is_none());
    assert!(CertUnaryOp::from_tag(10).is_none());

    for tag in 1..=12 {
        let op = CertBinOp::from_tag(tag).expect("valid bin tag");
        assert_eq!(op as u8, tag);
    }
    assert!(CertBinOp::from_tag(0).is_none());
    assert!(CertBinOp::from_tag(13).is_none());

    for tag in 1..=11 {
        let op = CertAcOp::from_tag(tag).expect("valid ac tag");
        assert_eq!(op as u8, tag);
    }
    assert!(CertAcOp::from_tag(0).is_none());
    assert!(CertAcOp::from_tag(12).is_none());

    for tag in 0..=2 {
        let s = CertRewriteSafety::from_tag(tag).expect("valid safety tag");
        assert_eq!(s as u8, tag);
    }
    assert!(CertRewriteSafety::from_tag(3).is_none());

    assert_eq!(CertLawFlags::from_bits(0x0f), Some(CertLawFlags::ALL));
    assert!(CertLawFlags::from_bits(0x10).is_none());
    assert!(CertLawFlags::EXACT_DEFAULT.contains_bits(CertLawFlags::EXACT_INTEGER_BIT));
    assert!(!CertLawFlags::EXACT_DEFAULT.contains_bits(CertLawFlags::APPROX_OR_REALS_BIT));

    let sel = CertNode::CtSelect {
        cond: t(0),
        then_val: t(1),
        else_val: t(2),
    };
    let mut visited = Vec::new();
    sel.for_each_child(|c| visited.push(c));
    assert_eq!(visited, vec![t(0), t(1), t(2)]);
    assert_eq!(sel.arity(), 3);
    assert_eq!(CertNode::ConstInt(Int::zero()).arity(), 0);
    assert_eq!(CertNode::Unary(CertUnaryOp::Neg, t(0)).arity(), 1);
    assert_eq!(CertNode::Binary(CertBinOp::Sub, t(0), t(1)).arity(), 2);
    assert_eq!(
        CertNode::Op {
            tag: 5,
            args: vec![t(0), t(1)],
        }
        .arity(),
        2
    );
}

#[test]
fn all_twenty_builtin_rules_verify_forward_and_reverse() -> TestRes {
    let exact = CertLawFlags::EXACT_DEFAULT;
    let flt = CertLawFlags::EXACT_DEFAULT.with_bits(CertLawFlags::APPROX_OR_REALS_BIT);
    let dist = CertLawFlags::EXACT_DEFAULT.with_bits(CertLawFlags::DISTRIBUTIVE_BIT);
    let policy_all = VerifyPolicy::strict_default()
        .allow_float_approx()
        .allow_distributive();

    let v0 = CertNode::Var(0);
    let v1 = CertNode::Var(1);
    let v2 = CertNode::Var(2);
    let i0 = CertNode::ConstInt(Int::zero());
    let i1 = CertNode::ConstInt(Int::one());
    let i2 = CertNode::ConstInt(Int::from(2));
    let bt = CertNode::ConstBool(true);
    let bf = CertNode::ConstBool(false);
    let f0 = CertNode::ConstF64(CanonF64::new(0.0));
    let f1 = CertNode::ConstF64(CanonF64::new(1.0));
    let ss = CertRewriteSafety::SecretSafe;
    let po = CertRewriteSafety::PublicOnly;

    let ac2 = |op, a, b| CertNode::AcMulti(op, vec![t(a), t(b)]);
    let un = |op, a| CertNode::Unary(op, t(a));
    let bin = |op, a, b| CertNode::Binary(op, t(a), t(b));
    let sel = |c, th, el| CertNode::CtSelect {
        cond: t(c),
        then_val: t(th),
        else_val: t(el),
    };

    let cases = vec![
        (
            1,
            vec![v0.clone(), i0.clone(), ac2(CertAcOp::Add, 0, 1)],
            2,
            0,
            ss,
            exact,
        ),
        (
            2,
            vec![v0.clone(), i1.clone(), ac2(CertAcOp::Mul, 1, 0)],
            2,
            0,
            ss,
            exact,
        ),
        (
            3,
            vec![v0.clone(), i0.clone(), ac2(CertAcOp::Mul, 0, 1)],
            2,
            1,
            po,
            exact,
        ),
        (
            4,
            vec![v0.clone(), i0.clone(), bin(CertBinOp::Sub, 0, 0)],
            2,
            1,
            ss,
            exact,
        ),
        (
            5,
            vec![v0.clone(), un(CertUnaryOp::Neg, 0), un(CertUnaryOp::Neg, 1)],
            2,
            0,
            ss,
            exact,
        ),
        (
            6,
            vec![v0.clone(), un(CertUnaryOp::Abs, 0), un(CertUnaryOp::Abs, 1)],
            2,
            1,
            ss,
            exact,
        ),
        (
            7,
            vec![
                v0.clone(),
                i2,
                ac2(CertAcOp::Add, 0, 0),
                ac2(CertAcOp::Mul, 1, 0),
            ],
            2,
            3,
            ss,
            exact,
        ),
        (
            8,
            vec![v0.clone(), ac2(CertAcOp::BitAnd, 0, 0)],
            1,
            0,
            ss,
            exact,
        ),
        (
            9,
            vec![v0.clone(), ac2(CertAcOp::BitOr, 0, 0)],
            1,
            0,
            ss,
            exact,
        ),
        (
            10,
            vec![v0.clone(), i0.clone(), ac2(CertAcOp::BitXor, 0, 0)],
            2,
            1,
            ss,
            exact,
        ),
        (
            11,
            vec![v0.clone(), un(CertUnaryOp::Not, 0), un(CertUnaryOp::Not, 1)],
            2,
            0,
            ss,
            exact,
        ),
        (
            12,
            vec![v0.clone(), bf.clone(), ac2(CertAcOp::And, 0, 1)],
            2,
            1,
            po,
            exact,
        ),
        (
            13,
            vec![v0.clone(), v1.clone(), sel(0, 1, 1)],
            2,
            1,
            ss,
            exact,
        ),
        (
            14,
            vec![bt, v0.clone(), v1.clone(), sel(0, 1, 2)],
            3,
            1,
            po,
            exact,
        ),
        (
            15,
            vec![bf, v0.clone(), v1.clone(), sel(0, 1, 2)],
            3,
            2,
            po,
            exact,
        ),
        (
            16,
            vec![
                v0.clone(),
                v1.clone(),
                v2.clone(),
                ac2(CertAcOp::Mul, 0, 1),
                ac2(CertAcOp::Mul, 0, 2),
                ac2(CertAcOp::Add, 3, 4),
                ac2(CertAcOp::Add, 1, 2),
                ac2(CertAcOp::Mul, 0, 6),
            ],
            5,
            7,
            ss,
            exact,
        ),
        (
            17,
            vec![v0.clone(), f0.clone(), ac2(CertAcOp::Add, 0, 1)],
            2,
            0,
            ss,
            flt,
        ),
        (
            18,
            vec![v0.clone(), f1, ac2(CertAcOp::Mul, 0, 1)],
            2,
            0,
            ss,
            flt,
        ),
        (
            19,
            vec![v0.clone(), f0, bin(CertBinOp::Sub, 0, 0)],
            2,
            1,
            ss,
            flt,
        ),
        (
            100,
            vec![
                v0,
                v1,
                v2,
                ac2(CertAcOp::Add, 1, 2),
                ac2(CertAcOp::Mul, 0, 3),
                ac2(CertAcOp::Mul, 0, 1),
                ac2(CertAcOp::Mul, 0, 2),
                ac2(CertAcOp::Add, 6, 5),
            ],
            4,
            7,
            ss,
            dist,
        ),
    ];

    for (rule_id, terms, lhs, rhs, safety, flags) in cases {
        let fwd = single_rule_cert(terms.clone(), lhs, rhs, rule_id, true, safety, flags);
        let rep = verify_egraph_cert(&fwd, &policy_all)?;
        assert_eq!(rep.grade, Grade::Proved);
        assert_eq!(rep.verified_steps, 1);

        let rev_flags = if rule_id == 16 {
            flags.with_bits(CertLawFlags::DISTRIBUTIVE_BIT)
        } else {
            flags
        };
        let rev = single_rule_cert(terms, rhs, lhs, rule_id, false, safety, rev_flags);
        let rep_rev = verify_egraph_cert(&rev, &policy_all)?;
        assert_eq!(rep_rev.grade, Grade::Proved);
    }

    // Rule guard & mismatch rejections: NonFloatClass on float, FloatClassOnly on int, missing flag, mismatch.
    let non_flt_on_flt = single_rule_cert(
        vec![
            CertNode::ConstF64(CanonF64::new(3.0)),
            CertNode::ConstF64(CanonF64::new(0.0)),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
        ],
        2,
        0,
        1,
        true,
        ss,
        exact,
    );
    assert!(matches!(
        verify_egraph_cert(&non_flt_on_flt, &policy_all),
        Err(EGraphVerifyError::FloatTaintViolation { .. })
    ));

    let flt_on_int = single_rule_cert(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::zero()),
            CertNode::Binary(CertBinOp::Sub, t(0), t(0)),
        ],
        2,
        1,
        19,
        true,
        ss,
        flt,
    );
    assert!(matches!(
        verify_egraph_cert(&flt_on_int, &policy_all),
        Err(EGraphVerifyError::FloatTaintViolation { .. })
    ));

    let no_flag = single_rule_cert(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
        ],
        2,
        0,
        1,
        true,
        ss,
        CertLawFlags::EMPTY,
    );
    assert!(matches!(
        verify_egraph_cert(&no_flag, &policy_all),
        Err(EGraphVerifyError::UnauthorizedLawFlags { .. })
    ));

    let bad_match = single_rule_cert(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::one()),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
        ],
        2,
        0,
        1,
        true,
        ss,
        exact,
    );
    assert!(matches!(
        verify_egraph_cert(&bad_match, &policy_all),
        Err(EGraphVerifyError::RuleMismatch { rule_id: 1, .. })
    ));
    Ok(())
}

#[test]
fn custom_rule_iterative_ac_backtracking_all_pat_nodes_and_guards() -> TestRes {
    let rat = Rat::new(Int::from(3), Int::from(5))?;
    let f64_lit = CanonF64::new(1.5);
    let f32_lit = CanonF32::new(-0.25);

    // Rich custom rule 200 exercising all CertPatNode variants + symmetric 2-arg AcMulti + 3-arg AcMulti.
    let custom = VerifiedCustomRule {
        rule_id: 200,
        lhs: CertPat {
            nodes: vec![
                CertPatNode::Var(0),
                CertPatNode::ConstInt(Int::one()),
                CertPatNode::AcMulti(CertAcOp::Add, vec![0, 1]),
                CertPatNode::Var(1),
                CertPatNode::ConstBool(true),
                CertPatNode::CtSelect {
                    cond: 4,
                    then_val: 2,
                    else_val: 3,
                },
                CertPatNode::ConstRat(rat.clone()),
                CertPatNode::ConstF64(f64_lit),
                CertPatNode::ConstF32(f32_lit),
                CertPatNode::Unary(CertUnaryOp::Neg, 0),
                CertPatNode::Binary(CertBinOp::Sub, 9, 3),
                CertPatNode::AcMulti(CertAcOp::Mul, vec![0, 1, 3]),
                CertPatNode::Op {
                    tag: 7,
                    args: vec![5, 6, 7, 8, 10, 11],
                },
            ],
            root: 12,
        },
        rhs: CertPat {
            nodes: vec![
                CertPatNode::Var(0),
                CertPatNode::Var(1),
                CertPatNode::Op {
                    tag: 8,
                    args: vec![0, 1],
                },
            ],
            root: 2,
        },
        safety: CertRewriteSafety::SecretSafe,
        guard: CertRuleGuard::NoWipeInMatched,
        required_flag_bit: Some(CertLawFlags::EXACT_INTEGER_BIT),
    };
    let policy = VerifyPolicy::strict_default().with_custom_rules(vec![custom.clone()]);

    // Reversed 2-arg AcMulti (1 + Var(0)) exercises iterative backtracking.
    let terms = vec![
        CertNode::ConstInt(Int::one()),
        CertNode::Var(0),
        CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
        CertNode::Var(1),
        CertNode::ConstBool(true),
        CertNode::CtSelect {
            cond: t(4),
            then_val: t(2),
            else_val: t(3),
        },
        CertNode::ConstRat(rat),
        CertNode::ConstF64(f64_lit),
        CertNode::ConstF32(f32_lit),
        CertNode::Unary(CertUnaryOp::Neg, t(1)),
        CertNode::Binary(CertBinOp::Sub, t(9), t(3)),
        CertNode::AcMulti(CertAcOp::Mul, vec![t(1), t(0), t(3)]),
        CertNode::Op {
            tag: 7,
            args: vec![t(5), t(6), t(7), t(8), t(10), t(11)],
        },
        CertNode::Op {
            tag: 8,
            args: vec![t(1), t(3)],
        },
    ];
    let cert = single_rule_cert(
        terms,
        12,
        13,
        200,
        true,
        CertRewriteSafety::SecretSafe,
        CertLawFlags::EXACT_DEFAULT,
    );
    assert_eq!(verify_egraph_cert(&cert, &policy)?.grade, Grade::Proved);

    // Unregistered custom rule -> UnknownRule.
    let err = verify_egraph_cert(&cert, &VerifyPolicy::strict_default()).expect_err("unknown");
    assert!(matches!(
        err,
        EGraphVerifyError::UnknownRule { rule_id: 200, .. }
    ));

    // Custom rule 202 with Wipe in matched term -> WipeElisionViolation.
    let wipe_rule = VerifiedCustomRule {
        rule_id: 202,
        lhs: CertPat {
            nodes: vec![
                CertPatNode::Var(0),
                CertPatNode::Op {
                    tag: 11,
                    args: vec![0],
                },
            ],
            root: 1,
        },
        rhs: CertPat {
            nodes: vec![
                CertPatNode::Var(0),
                CertPatNode::Op {
                    tag: 12,
                    args: vec![0],
                },
            ],
            root: 1,
        },
        safety: CertRewriteSafety::SecretSafe,
        guard: CertRuleGuard::NoWipeInMatched,
        required_flag_bit: None,
    };
    let wipe_policy = VerifyPolicy::strict_default().with_custom_rules(vec![wipe_rule]);
    let wipe_cert = single_rule_cert(
        vec![
            CertNode::Var(0),
            CertNode::Unary(CertUnaryOp::Wipe, t(0)),
            CertNode::Op {
                tag: 11,
                args: vec![t(1)],
            },
            CertNode::Op {
                tag: 12,
                args: vec![t(1)],
            },
        ],
        2,
        3,
        202,
        true,
        CertRewriteSafety::SecretSafe,
        CertLawFlags::EXACT_DEFAULT,
    );
    assert!(matches!(
        verify_egraph_cert(&wipe_cert, &wipe_policy),
        Err(EGraphVerifyError::WipeElisionViolation { .. })
    ));

    // Malformed cyclic CertPats (empty, bad root, Unary/Binary/CtSelect/AcMulti) fail closed.
    let bad_pats = vec![
        CertPat {
            nodes: vec![],
            root: 0,
        },
        CertPat {
            nodes: vec![CertPatNode::Unary(CertUnaryOp::Neg, 0)],
            root: 0,
        },
        CertPat {
            nodes: vec![CertPatNode::Binary(CertBinOp::Sub, 0, 0)],
            root: 0,
        },
        CertPat {
            nodes: vec![CertPatNode::CtSelect {
                cond: 0,
                then_val: 0,
                else_val: 0,
            }],
            root: 0,
        },
        CertPat {
            nodes: vec![CertPatNode::AcMulti(CertAcOp::Add, vec![0])],
            root: 0,
        },
    ];
    for (idx, bad_lhs) in bad_pats.into_iter().enumerate() {
        let rid = 210 + idx as u32;
        let bad_custom = VerifiedCustomRule {
            rule_id: rid,
            lhs: bad_lhs,
            rhs: custom.rhs.clone(),
            safety: CertRewriteSafety::SecretSafe,
            guard: CertRuleGuard::Always,
            required_flag_bit: None,
        };
        let bp = VerifyPolicy::strict_default().with_custom_rules(vec![bad_custom]);
        let bc = single_rule_cert(
            vec![CertNode::Var(0), CertNode::Unary(CertUnaryOp::Neg, t(0))],
            1,
            0,
            rid,
            true,
            CertRewriteSafety::SecretSafe,
            CertLawFlags::EXACT_DEFAULT,
        );
        assert!(matches!(
            verify_egraph_cert(&bc, &bp),
            Err(EGraphVerifyError::RuleMismatch { .. })
        ));
    }
    Ok(())
}

#[test]
fn constant_fold_and_ac_canonicalize_cover_all_operators_and_guards() -> TestRes {
    let policy = VerifyPolicy::strict_default();
    let ss = CertRewriteSafety::SecretSafe;
    let po = CertRewriteSafety::PublicOnly;

    let fold_cases: Vec<(Vec<CertNode>, u32, u32, CertRewriteSafety)> = vec![
        (
            vec![
                CertNode::ConstInt(Int::from(5)),
                CertNode::Unary(CertUnaryOp::Neg, t(0)),
                CertNode::ConstInt(Int::from(-5)),
            ],
            1,
            2,
            ss,
        ),
        (
            vec![
                CertNode::ConstInt(Int::from(-9)),
                CertNode::Unary(CertUnaryOp::Abs, t(0)),
                CertNode::ConstInt(Int::from(9)),
            ],
            1,
            2,
            ss,
        ),
        (
            vec![
                CertNode::ConstBool(true),
                CertNode::Unary(CertUnaryOp::Not, t(0)),
                CertNode::ConstBool(false),
            ],
            1,
            2,
            ss,
        ),
        (
            vec![
                CertNode::ConstInt(Int::from(10)),
                CertNode::ConstInt(Int::from(3)),
                CertNode::Binary(CertBinOp::Sub, t(0), t(1)),
                CertNode::ConstInt(Int::from(7)),
            ],
            2,
            3,
            ss,
        ),
        (
            vec![
                CertNode::ConstInt(Int::from(2)),
                CertNode::ConstInt(Int::from(3)),
                CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
                CertNode::ConstInt(Int::from(5)),
            ],
            2,
            3,
            ss,
        ),
        (
            vec![
                CertNode::ConstInt(Int::from(3)),
                CertNode::ConstInt(Int::from(4)),
                CertNode::AcMulti(CertAcOp::Mul, vec![t(0), t(1)]),
                CertNode::ConstInt(Int::from(12)),
            ],
            2,
            3,
            ss,
        ),
        (
            vec![
                CertNode::Var(0),
                CertNode::ConstInt(Int::zero()),
                CertNode::AcMulti(CertAcOp::Mul, vec![t(0), t(1)]),
            ],
            2,
            1,
            po,
        ),
        (
            vec![
                CertNode::ConstBool(true),
                CertNode::ConstBool(false),
                CertNode::AcMulti(CertAcOp::And, vec![t(0), t(1)]),
            ],
            2,
            1,
            ss,
        ),
        (
            vec![
                CertNode::Var(0),
                CertNode::ConstBool(false),
                CertNode::AcMulti(CertAcOp::And, vec![t(0), t(1)]),
            ],
            2,
            1,
            po,
        ),
        (
            vec![
                CertNode::ConstBool(false),
                CertNode::ConstBool(true),
                CertNode::AcMulti(CertAcOp::Or, vec![t(0), t(1)]),
            ],
            2,
            1,
            ss,
        ),
        (
            vec![
                CertNode::Var(0),
                CertNode::ConstBool(true),
                CertNode::AcMulti(CertAcOp::Or, vec![t(0), t(1)]),
            ],
            2,
            1,
            po,
        ),
    ];
    for (terms, lhs, rhs, safety) in fold_cases {
        for forward in [true, false] {
            let (sl, sr) = if forward { (lhs, rhs) } else { (rhs, lhs) };
            let cert = EGraphCert::new(
                terms.clone(),
                t(sl),
                t(sr),
                vec![CertStep {
                    lhs: t(sl),
                    rhs: t(sr),
                    justification: CertJustification::ConstantFold { forward, safety },
                }],
            );
            assert_eq!(verify_egraph_cert(&cert, &policy)?.grade, Grade::Proved);
        }
    }

    // ConstantFold error paths: wrong sum, non-foldable node, float-tainted, wipe-tainted, EliminatesWipe.
    let bad_fold = EGraphCert::new(
        vec![
            CertNode::ConstInt(Int::from(2)),
            CertNode::ConstInt(Int::from(3)),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
            CertNode::ConstInt(Int::from(6)),
        ],
        t(2),
        t(3),
        vec![CertStep {
            lhs: t(2),
            rhs: t(3),
            justification: CertJustification::ConstantFold {
                forward: true,
                safety: ss,
            },
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&bad_fold, &policy),
        Err(EGraphVerifyError::InvalidConstantFold { .. })
    ));

    let unfoldable = EGraphCert::new(
        vec![CertNode::Var(0), CertNode::ConstInt(Int::zero())],
        t(0),
        t(1),
        vec![CertStep {
            lhs: t(0),
            rhs: t(1),
            justification: CertJustification::ConstantFold {
                forward: true,
                safety: ss,
            },
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&unfoldable, &policy),
        Err(EGraphVerifyError::InvalidConstantFold { .. })
    ));

    let flt_fold = EGraphCert::new(
        vec![
            CertNode::ConstF64(CanonF64::new(1.0)),
            CertNode::Unary(CertUnaryOp::Neg, t(0)),
        ],
        t(1),
        t(0),
        vec![CertStep {
            lhs: t(1),
            rhs: t(0),
            justification: CertJustification::ConstantFold {
                forward: true,
                safety: ss,
            },
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&flt_fold, &policy),
        Err(EGraphVerifyError::FloatTaintViolation { .. })
    ));

    let wipe_fold = EGraphCert::new(
        vec![
            CertNode::ConstInt(Int::zero()),
            CertNode::Unary(CertUnaryOp::Wipe, t(0)),
        ],
        t(1),
        t(1),
        vec![CertStep {
            lhs: t(1),
            rhs: t(1),
            justification: CertJustification::ConstantFold {
                forward: true,
                safety: ss,
            },
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&wipe_fold, &policy),
        Err(EGraphVerifyError::WipeElisionViolation { .. })
    ));

    // AC identity stripping across Add/Mul/And/Or and idempotence across BitAnd/Min/SetUnion + errors.
    let id_cases = vec![
        (CertAcOp::Add, CertNode::ConstInt(Int::zero())),
        (CertAcOp::Mul, CertNode::ConstInt(Int::one())),
        (CertAcOp::And, CertNode::ConstBool(true)),
        (CertAcOp::Or, CertNode::ConstBool(false)),
    ];
    for (op, id_node) in id_cases {
        let cert = EGraphCert::new(
            vec![
                CertNode::Var(0),
                id_node,
                CertNode::AcMulti(op, vec![t(0), t(1), t(1)]),
            ],
            t(2),
            t(0),
            vec![CertStep {
                lhs: t(2),
                rhs: t(0),
                justification: CertJustification::AcCanonicalize { forward: true },
            }],
        );
        assert_eq!(verify_egraph_cert(&cert, &policy)?.grade, Grade::Proved);
    }

    for op in [
        CertAcOp::And,
        CertAcOp::Or,
        CertAcOp::BitAnd,
        CertAcOp::BitOr,
        CertAcOp::Min,
        CertAcOp::Max,
        CertAcOp::SetUnion,
        CertAcOp::SetInter,
    ] {
        let cert = EGraphCert::new(
            vec![
                CertNode::Var(0),
                CertNode::Var(1),
                CertNode::AcMulti(op, vec![t(0), t(0), t(1)]),
                CertNode::AcMulti(op, vec![t(1), t(0)]),
            ],
            t(2),
            t(3),
            vec![CertStep {
                lhs: t(2),
                rhs: t(3),
                justification: CertJustification::AcCanonicalize { forward: true },
            }],
        );
        assert_eq!(verify_egraph_cert(&cert, &policy)?.grade, Grade::Proved);
    }

    // Invalid AC canonicalize: BitXor is NOT idempotent, non-AcMulti src rejected, float reassoc rejected without APPROX.
    let bad_xor = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::AcMulti(CertAcOp::BitXor, vec![t(0), t(0)]),
        ],
        t(1),
        t(0),
        vec![CertStep {
            lhs: t(1),
            rhs: t(0),
            justification: CertJustification::AcCanonicalize { forward: true },
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&bad_xor, &policy),
        Err(EGraphVerifyError::InvalidAcCanonicalize { .. })
    ));

    let flt_swap = EGraphCert::new(
        vec![
            CertNode::ConstF64(CanonF64::new(1.5)),
            CertNode::Var(0),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
            CertNode::AcMulti(CertAcOp::Add, vec![t(1), t(0)]),
        ],
        t(2),
        t(3),
        vec![CertStep {
            lhs: t(2),
            rhs: t(3),
            justification: CertJustification::AcCanonicalize { forward: true },
        }],
    );
    assert!(verify_egraph_cert(&flt_swap, &policy)?.root_is_float);

    let flt_reassoc = EGraphCert::new(
        vec![
            CertNode::ConstF64(CanonF64::new(1.0)),
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
            CertNode::AcMulti(CertAcOp::Add, vec![t(3), t(2)]),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1), t(2)]),
        ],
        t(4),
        t(5),
        vec![CertStep {
            lhs: t(4),
            rhs: t(5),
            justification: CertJustification::AcCanonicalize { forward: true },
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&flt_reassoc, &policy),
        Err(EGraphVerifyError::FloatTaintViolation { .. })
    ));
    let flt_optin = flt_reassoc.with_active_flags(
        CertLawFlags::EXACT_DEFAULT.with_bits(CertLawFlags::APPROX_OR_REALS_BIT),
    );
    assert_eq!(
        verify_egraph_cert(&flt_optin, &policy.allow_float_approx())?.grade,
        Grade::Proved
    );
    Ok(())
}
