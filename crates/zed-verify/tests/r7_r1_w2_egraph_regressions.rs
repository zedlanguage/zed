//! Dedicated `#1077` regressions for `U-07`:
//! - Cross-sort rejection (`ConstInt(0) == ConstF64(0.0)`, mixed `Add`, `Var` sort mismatch)
//! - `NaN - NaN == 0.0` and `Inf - Inf == 0.0` float cancellation rejection (Rule 19)
//! - Non-total `(1 / 0) * 0 == 0` and `(x mod (-2)) * 0 == 0` erasure rejection (Rule 3 & ConstantFold)
//! - Transcendental `Exp`/`Log`/`Sin`/`Cos` float-taint propagation (`Sub(Log(x), Log(x)) -> 0` and AC reassoc)
//! - Backward Rule-16 `DISTRIBUTIVE_BIT` enforcement
//! - Monotone e-class secret taint propagation across `Chain`/earlier steps
//! - Structural `(before_module, after_module)` <-> `(cert.initial_root, cert.final_root)` binding
//!   inside `verify_egraph_cert_with_trace_order`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_verify::TraceOrderCert;
use zed_verify::egraph_verify::{
    CertAcOp, CertBinOp, CertJustification, CertLawFlags, CertNode, CertRewriteSafety, CertSort,
    CertStep, CertTermId, CertUnaryOp, EGraphCert, EGraphVerifyError,
    TraceOrderPreservationWitness, VerifyPolicy, VersionPreservationEntry, decode_egraph_cert,
    encode_egraph_cert, verify_egraph_cert, verify_egraph_cert_with_trace_order,
};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ValueDdgRank, VersionRank,
    ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn t(id: u32) -> CertTermId {
    CertTermId(id)
}

#[test]
fn u07_rejects_cross_sort_and_var_sort_smuggling() -> TestRes {
    let policy_all = VerifyPolicy::strict_default().allow_float_approx();

    // 1. Direct cross-sort ConstInt(0) == ConstF64(0.0) bridged through Sub(Var(0), Var(0)).
    let cross = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Binary(CertBinOp::Sub, t(0), t(0)),
            CertNode::ConstInt(Int::zero()),
            CertNode::ConstF64(CanonF64::new(0.0)),
        ],
        t(2),
        t(3),
        vec![
            CertStep {
                lhs: t(1),
                rhs: t(2),
                justification: CertJustification::Rule {
                    rule_id: 4,
                    forward: true,
                    safety: CertRewriteSafety::SecretSafe,
                },
            },
            CertStep {
                lhs: t(1),
                rhs: t(3),
                justification: CertJustification::Rule {
                    rule_id: 19,
                    forward: true,
                    safety: CertRewriteSafety::SecretSafe,
                },
            },
            CertStep {
                lhs: t(2),
                rhs: t(3),
                justification: CertJustification::Chain {
                    step_ids: vec![0, 1],
                },
            },
        ],
    )
    .with_active_flags(CertLawFlags::EXACT_DEFAULT.with_bits(CertLawFlags::APPROX_OR_REALS_BIT));
    assert!(matches!(
        verify_egraph_cert(&cross, &policy_all),
        Err(EGraphVerifyError::SortMismatch { .. })
    ));

    // 2. Mixed Add(ConstInt(0), ConstF64(0.0)) rejected immediately.
    let mixed_add = EGraphCert::new(
        vec![
            CertNode::ConstInt(Int::zero()),
            CertNode::ConstF64(CanonF64::new(0.0)),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
        ],
        t(2),
        t(0),
        vec![CertStep {
            lhs: t(2),
            rhs: t(0),
            justification: CertJustification::Rule {
                rule_id: 17,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    )
    .with_active_flags(CertLawFlags::EXACT_DEFAULT.with_bits(CertLawFlags::APPROX_OR_REALS_BIT));
    assert!(matches!(
        verify_egraph_cert(&mixed_add, &policy_all),
        Err(EGraphVerifyError::SortMismatch { .. })
    ));

    // 3. Policy-pinned F64 Var(0) cannot be smuggled through integer Rule 1 (x + 0 = x).
    let smuggled = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
        ],
        t(2),
        t(0),
        vec![CertStep {
            lhs: t(2),
            rhs: t(0),
            justification: CertJustification::Rule {
                rule_id: 1,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    );
    let pinned_f64 = VerifyPolicy::strict_default().with_var_sorts(vec![(0, CertSort::F64)]);
    assert!(matches!(
        verify_egraph_cert(&smuggled, &pinned_f64),
        Err(EGraphVerifyError::SortMismatch { .. })
    ));

    // 4. var_sorts codec roundtrip & non-canonical table rejection.
    let valid_vs = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
        ],
        t(2),
        t(0),
        vec![CertStep {
            lhs: t(2),
            rhs: t(0),
            justification: CertJustification::Rule {
                rule_id: 1,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    )
    .with_var_sorts(vec![(0, CertSort::Int)]);
    let enc = encode_egraph_cert(&valid_vs);
    let dec = decode_egraph_cert(&enc)?;
    assert_eq!(dec, valid_vs);
    assert!(verify_egraph_cert(&dec, &VerifyPolicy::strict_default()).is_ok());

    let unsorted_vs = valid_vs.with_var_sorts(vec![(1, CertSort::Int), (0, CertSort::Int)]);
    assert!(matches!(
        verify_egraph_cert(&unsorted_vs, &VerifyPolicy::strict_default()),
        Err(EGraphVerifyError::NonCanonicalVarSortTable)
    ));
    Ok(())
}

#[test]
fn u07_rejects_nan_sub_and_non_total_erasure_and_transcendentals() -> TestRes {
    let policy_strict = VerifyPolicy::strict_default();
    let policy_approx = VerifyPolicy::strict_default().allow_float_approx();
    let approx_flags = CertLawFlags::EXACT_DEFAULT.with_bits(CertLawFlags::APPROX_OR_REALS_BIT);

    // 1. NaN - NaN == 0.0 and Inf - Inf == 0.0 rejected under APPROX_OR_REALS_BIT.
    for nonfin in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        let cert = EGraphCert::new(
            vec![
                CertNode::ConstF64(CanonF64::new(nonfin)),
                CertNode::ConstF64(CanonF64::new(0.0)),
                CertNode::Binary(CertBinOp::Sub, t(0), t(0)),
            ],
            t(2),
            t(1),
            vec![CertStep {
                lhs: t(2),
                rhs: t(1),
                justification: CertJustification::Rule {
                    rule_id: 19,
                    forward: true,
                    safety: CertRewriteSafety::SecretSafe,
                },
            }],
        )
        .with_active_flags(approx_flags);
        assert!(matches!(
            verify_egraph_cert(&cert, &policy_approx),
            Err(EGraphVerifyError::NonFiniteFloatViolation { .. })
        ));
    }

    // 2. (1 / 0) * 0 == 0 rejected under BOTH Rule 3 AND ConstantFold.
    for just in [
        CertJustification::Rule {
            rule_id: 3,
            forward: true,
            safety: CertRewriteSafety::PublicOnly,
        },
        CertJustification::ConstantFold {
            forward: true,
            safety: CertRewriteSafety::PublicOnly,
        },
    ] {
        let div0_mul0 = EGraphCert::new(
            vec![
                CertNode::ConstInt(Int::one()),
                CertNode::ConstInt(Int::zero()),
                CertNode::Binary(CertBinOp::Div, t(0), t(1)),
                CertNode::AcMulti(CertAcOp::Mul, vec![t(2), t(1)]),
            ],
            t(3),
            t(1),
            vec![CertStep {
                lhs: t(3),
                rhs: t(1),
                justification: just,
            }],
        );
        assert!(matches!(
            verify_egraph_cert(&div0_mul0, &policy_strict),
            Err(EGraphVerifyError::TotalityViolation { .. })
        ));
    }

    // 3. (x mod (-2)) * 0 == 0 rejected (negative modulus traps #divByZero).
    let neg_mod_mul0 = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::from(-2)),
            CertNode::ConstInt(Int::zero()),
            CertNode::Binary(CertBinOp::Mod, t(0), t(1)),
            CertNode::AcMulti(CertAcOp::Mul, vec![t(3), t(2)]),
        ],
        t(4),
        t(2),
        vec![CertStep {
            lhs: t(4),
            rhs: t(2),
            justification: CertJustification::Rule {
                rule_id: 3,
                forward: true,
                safety: CertRewriteSafety::PublicOnly,
            },
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&neg_mod_mul0, &policy_strict),
        Err(EGraphVerifyError::TotalityViolation { .. })
    ));

    // 4. Transcendental Exp/Log/Sin/Cos float-taint: Sub(Log(x), Log(x)) -> 0 & AC reassoc rejected.
    let sub_log = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Unary(CertUnaryOp::Log, t(0)),
            CertNode::Binary(CertBinOp::Sub, t(1), t(1)),
            CertNode::ConstInt(Int::zero()),
        ],
        t(2),
        t(3),
        vec![CertStep {
            lhs: t(2),
            rhs: t(3),
            justification: CertJustification::Rule {
                rule_id: 4,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    );
    assert!(verify_egraph_cert(&sub_log, &policy_strict).is_err());

    let trig_reassoc = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Unary(CertUnaryOp::Sin, t(0)),
            CertNode::Unary(CertUnaryOp::Cos, t(0)),
            CertNode::Unary(CertUnaryOp::Exp, t(0)),
            CertNode::AcMulti(CertAcOp::Add, vec![t(1), t(2)]),
            CertNode::AcMulti(CertAcOp::Add, vec![t(4), t(3)]),
            CertNode::AcMulti(CertAcOp::Add, vec![t(2), t(3)]),
            CertNode::AcMulti(CertAcOp::Add, vec![t(1), t(6)]),
        ],
        t(5),
        t(7),
        vec![CertStep {
            lhs: t(5),
            rhs: t(7),
            justification: CertJustification::AcCanonicalize { forward: true },
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&trig_reassoc, &policy_strict),
        Err(EGraphVerifyError::FloatTaintViolation { .. })
    ));
    Ok(())
}

#[test]
fn u07_rejects_backward_rule16_without_distributive_and_eclass_secret_bypass() -> TestRes {
    let policy = VerifyPolicy::strict_default();

    // 1. Backward Rule 16 (expanding a*(b+c) -> a*b + a*c) requires DISTRIBUTIVE_BIT.
    let back16 = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Var(2),
            CertNode::AcMulti(CertAcOp::Mul, vec![t(0), t(1)]),
            CertNode::AcMulti(CertAcOp::Mul, vec![t(0), t(2)]),
            CertNode::AcMulti(CertAcOp::Add, vec![t(3), t(4)]),
            CertNode::AcMulti(CertAcOp::Add, vec![t(1), t(2)]),
            CertNode::AcMulti(CertAcOp::Mul, vec![t(0), t(6)]),
        ],
        t(7),
        t(5),
        vec![CertStep {
            lhs: t(7),
            rhs: t(5),
            justification: CertJustification::Rule {
                rule_id: 16,
                forward: false,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&back16, &policy),
        Err(EGraphVerifyError::UnauthorizedLawFlags { .. })
    ));

    // 2. Monotone e-class secret propagation: secret Var(0) unioned with Var(1) via CtSelect(s, y, y) == y
    //    taints y's e-class so subsequent PublicOnly Rule 3 (y * 0 == 0) MUST fail with SecretViolation!
    let eclass_sec = EGraphCert::new(
        vec![
            CertNode::Var(0), // secret bool cond
            CertNode::Var(1), // syntactically public int y
            CertNode::ConstInt(Int::zero()),
            CertNode::CtSelect {
                cond: t(0),
                then_val: t(1),
                else_val: t(1),
            },
            CertNode::AcMulti(CertAcOp::Mul, vec![t(1), t(2)]),
        ],
        t(4),
        t(2),
        vec![
            CertStep {
                lhs: t(3),
                rhs: t(1),
                justification: CertJustification::Rule {
                    rule_id: 13,
                    forward: true,
                    safety: CertRewriteSafety::SecretSafe,
                },
            },
            CertStep {
                lhs: t(4),
                rhs: t(2),
                justification: CertJustification::Rule {
                    rule_id: 3,
                    forward: true,
                    safety: CertRewriteSafety::PublicOnly,
                },
            },
        ],
    )
    .with_secrets(vec![0], vec![]);
    assert!(matches!(
        verify_egraph_cert(&eclass_sec, &policy),
        Err(EGraphVerifyError::SecretViolation { step: 1, .. })
    ));
    Ok(())
}

fn build_unary_int_mod(
    interner: &mut Interner,
    op: PrimOp,
    k: i64,
) -> Result<(ZirModule, TraceOrderCert, zed_zir::ValueId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, body, params) = b.begin_function(
        interner.intern("f"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, vk) = b.emit_const(body, ConstVal::Int(Int::from(k)), int_f.clone(), sp)?;
    let (_, res) = b.emit_prim(body, op, &[params[0], vk], int_f, sp)?;
    b.set_region_results(body, &[res])?;
    let mut m = b.finish();
    m.ddg_ranks = vec![ValueDdgRank::new(
        params[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    )];
    let tr = TraceOrderCert::new(alpha_hash_module(&m, interner)?, vec![], vec![], vec![]);
    Ok((m, tr, params[0]))
}

#[test]
fn u07_rejects_unbound_before_after_modules_in_trace_order_verify() -> TestRes {
    let mut interner = Interner::new();
    let (before_mod, before_trace, bp0) = build_unary_int_mod(&mut interner, PrimOp::Add, 1)?;
    let (after_mod, after_trace, ap0) = build_unary_int_mod(&mut interner, PrimOp::Mul, 99_999)?;

    let witness = TraceOrderPreservationWitness {
        before_module_alpha_hash: before_trace.module_alpha_hash,
        before_trace_cert_digest: before_trace.cert_digest,
        after_module_alpha_hash: after_trace.module_alpha_hash,
        after_trace_cert_digest: after_trace.cert_digest,
        preserved_versions: vec![VersionPreservationEntry {
            after_value: ap0,
            before_value: bp0,
            expected_rank: VersionRank::new(0, 0),
        }],
    };
    let bogus_cert = EGraphCert::new(vec![CertNode::ConstInt(Int::zero())], t(0), t(0), vec![])
        .with_trace_preservation(Some(witness));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &bogus_cert,
            &VerifyPolicy::strict_default(),
            &before_mod,
            &before_trace,
            &after_mod,
            &after_trace,
            &interner,
        ),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. })
    ));
    Ok(())
}

#[test]
fn u07_sort_analysis_totality_and_trace_bind_coverage() -> TestRes {
    // 1. CertSort tag roundtrip covering all 6 variants + invalid tags.
    for tag in 1..=6u8 {
        let s = CertSort::from_tag(tag).ok_or("valid CertSort tag")?;
        assert_eq!(s as u8, tag);
    }
    assert!(CertSort::from_tag(0).is_none());
    assert!(CertSort::from_tag(99).is_none());

    let strict = VerifyPolicy::strict_default();
    let approx = VerifyPolicy::strict_default().allow_float_approx();

    // 2. Policy required_var_sorts conflict & constrain_var_sort conflict.
    let c_vs = EGraphCert::new(vec![CertNode::Var(0)], t(0), t(0), vec![])
        .with_var_sorts(vec![(0, CertSort::Int)]);
    let pol_bool = VerifyPolicy::strict_default().with_var_sorts(vec![(0, CertSort::Bool)]);
    assert!(matches!(
        verify_egraph_cert(&c_vs, &pol_bool),
        Err(EGraphVerifyError::SortMismatch { .. })
    ));
    let c_var_conflict = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Unary(CertUnaryOp::BitNot, t(0)),
            CertNode::Unary(CertUnaryOp::Not, t(0)),
        ],
        t(0),
        t(0),
        vec![],
    );
    assert!(matches!(
        verify_egraph_cert(&c_var_conflict, &strict),
        Err(EGraphVerifyError::SortMismatch { .. })
    ));

    // 3. CtSelect, IEEE Op, Unary, Binary, and AcMulti sort mismatch & F32 branches.
    let bad_certs = [
        EGraphCert::new(
            vec![
                CertNode::ConstInt(Int::one()),
                CertNode::CtSelect {
                    cond: t(0),
                    then_val: t(0),
                    else_val: t(0),
                },
            ],
            t(1),
            t(1),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstBool(true),
                CertNode::ConstInt(Int::one()),
                CertNode::CtSelect {
                    cond: t(0),
                    then_val: t(1),
                    else_val: t(0),
                },
            ],
            t(2),
            t(2),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstInt(Int::one()),
                CertNode::Op {
                    tag: 0x1001,
                    args: vec![t(0), t(0)],
                },
            ],
            t(1),
            t(1),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstBool(true),
                CertNode::Unary(CertUnaryOp::Neg, t(0)),
            ],
            t(1),
            t(1),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstInt(Int::one()),
                CertNode::Unary(CertUnaryOp::Sin, t(0)),
            ],
            t(1),
            t(1),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstBool(true),
                CertNode::Binary(CertBinOp::Sub, t(0), t(0)),
            ],
            t(1),
            t(1),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstBool(true),
                CertNode::Binary(CertBinOp::Lt, t(0), t(0)),
            ],
            t(1),
            t(1),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstBool(true),
                CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(0)]),
            ],
            t(1),
            t(1),
            vec![],
        ),
    ];
    for c in &bad_certs {
        assert!(matches!(
            verify_egraph_cert(c, &strict),
            Err(EGraphVerifyError::SortMismatch { .. })
        ));
    }

    // 4. Valid F32 Op & Unary(Sin) + non-finite ConstF32 + Total Div(Int/Rat) + MayFault Shl/Pow.
    let f32_cert = EGraphCert::new(
        vec![
            CertNode::ConstF32(CanonF32::new(1.5)),
            CertNode::Op {
                tag: 0x1001,
                args: vec![t(0), t(0)],
            },
            CertNode::Unary(CertUnaryOp::Sin, t(1)),
            CertNode::ConstF32(CanonF32::new(f32::NAN)),
        ],
        t(2),
        t(2),
        vec![],
    );
    assert!(verify_egraph_cert(&f32_cert, &approx)?.root_is_float);

    let total_div_int = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::from(2)),
            CertNode::Binary(CertBinOp::Div, t(0), t(1)),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Mul, vec![t(2), t(3)]),
        ],
        t(4),
        t(3),
        vec![CertStep {
            lhs: t(4),
            rhs: t(3),
            justification: CertJustification::Rule {
                rule_id: 3,
                forward: true,
                safety: CertRewriteSafety::PublicOnly,
            },
        }],
    );
    verify_egraph_cert(&total_div_int, &strict)?;

    let total_div_rat = EGraphCert::new(
        vec![
            CertNode::ConstRat(Rat::new(Int::from(3), Int::from(2))?),
            CertNode::ConstRat(Rat::new(Int::from(1), Int::from(2))?),
            CertNode::Binary(CertBinOp::Div, t(0), t(1)),
        ],
        t(2),
        t(2),
        vec![],
    );
    verify_egraph_cert(&total_div_rat, &strict)?;

    for op in [CertBinOp::Shl, CertBinOp::Pow] {
        let mf = EGraphCert::new(
            vec![
                CertNode::Var(0),
                CertNode::ConstInt(Int::from(-1)),
                CertNode::Binary(op, t(0), t(1)),
                CertNode::ConstInt(Int::zero()),
                CertNode::AcMulti(CertAcOp::Mul, vec![t(2), t(3)]),
            ],
            t(4),
            t(3),
            vec![CertStep {
                lhs: t(4),
                rhs: t(3),
                justification: CertJustification::Rule {
                    rule_id: 3,
                    forward: true,
                    safety: CertRewriteSafety::PublicOnly,
                },
            }],
        );
        assert!(matches!(
            verify_egraph_cert(&mf, &strict),
            Err(EGraphVerifyError::TotalityViolation { .. })
        ));
    }

    // 5. trace_bind.rs full lowering matrix (Rat/F64/F32/Bool/Str, float/bool/int prims, flattened AC, Apply).
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut build_rich_mod =
        |simplified: bool,
         with_str: bool|
         -> Result<(ZirModule, TraceOrderCert, zed_zir::ValueId), Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            // Helper 0: float prims (F64 & F32) + Rat const
            let (_, r_f64, pf) = b.begin_function(
                interner.intern("h_f64"),
                &[ParamSpec::typed(None, ZirType::F64)],
                false,
                sp,
            )?;
            let (_, cf64) = b.emit_const(
                r_f64,
                ConstVal::F64(CanonF64::new(1.0)),
                EdgeFact::typed(ZirType::F64),
                sp,
            )?;
            let mut fv = pf[0];
            for op in [PrimOp::Add, PrimOp::Sub, PrimOp::Mul, PrimOp::Div] {
                fv = b
                    .emit_prim(r_f64, op, &[fv, cf64], EdgeFact::typed(ZirType::F64), sp)?
                    .1;
            }
            fv = b
                .emit_prim(r_f64, PrimOp::Neg, &[fv], EdgeFact::typed(ZirType::F64), sp)?
                .1;
            fv = b
                .emit_prim(r_f64, PrimOp::Abs, &[fv], EdgeFact::typed(ZirType::F64), sp)?
                .1;
            b.set_region_results(r_f64, &[fv])?;

            let (_, r_f32, pf32) = b.begin_function(
                interner.intern("h_f32"),
                &[ParamSpec::typed(None, ZirType::F32)],
                false,
                sp,
            )?;
            let (_, cf32) = b.emit_const(
                r_f32,
                ConstVal::F32(CanonF32::new(2.0)),
                EdgeFact::typed(ZirType::F32),
                sp,
            )?;
            let (_, f32_out) = b.emit_prim(
                r_f32,
                PrimOp::Add,
                &[pf32[0], cf32],
                EdgeFact::typed(ZirType::F32),
                sp,
            )?;
            b.set_region_results(r_f32, &[f32_out])?;

            let (_, r_rat, _) = b.begin_function(
                interner.intern("h_rat"),
                &[ParamSpec::typed(None, ZirType::Rat)],
                false,
                sp,
            )?;
            let (_, crat) = b.emit_const(
                r_rat,
                ConstVal::Rat(Rat::new(Int::from(1), Int::from(3))?),
                EdgeFact::typed(ZirType::Rat),
                sp,
            )?;
            b.set_region_results(r_rat, &[crat])?;

            // Helper: Bool prims
            let (_, r_bool, pb) = b.begin_function(
                interner.intern("h_bool"),
                &[ParamSpec::typed(None, ZirType::Bool)],
                false,
                sp,
            )?;
            let (_, cb) = b.emit_const(
                r_bool,
                ConstVal::Bool(true),
                EdgeFact::typed(ZirType::Bool),
                sp,
            )?;
            let (_, bn) = b.emit_prim(
                r_bool,
                PrimOp::Not,
                &[pb[0]],
                EdgeFact::typed(ZirType::Bool),
                sp,
            )?;
            let (_, ba) = b.emit_prim(
                r_bool,
                PrimOp::And,
                &[bn, cb],
                EdgeFact::typed(ZirType::Bool),
                sp,
            )?;
            let (_, bo) = b.emit_prim(
                r_bool,
                PrimOp::Or,
                &[ba, cb],
                EdgeFact::typed(ZirType::Bool),
                sp,
            )?;
            let (_, be) = b.emit_prim(
                r_bool,
                PrimOp::Eq,
                &[bo, cb],
                EdgeFact::typed(ZirType::Bool),
                sp,
            )?;
            let (_, bne) = b.emit_prim(
                r_bool,
                PrimOp::Ne,
                &[be, cb],
                EdgeFact::typed(ZirType::Bool),
                sp,
            )?;
            b.set_region_results(r_bool, &[bne])?;

            // Helper: All Int prims + nested Add flattening
            let (_, r_int, pi) = b.begin_function(
                interner.intern("h_int"),
                &[ParamSpec::typed(None, ZirType::Int)],
                false,
                sp,
            )?;
            let (_, c2) = b.emit_const(
                r_int,
                ConstVal::Int(Int::from(2)),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            let mut iv = pi[0];
            for op in [PrimOp::Neg, PrimOp::Abs, PrimOp::BitNot] {
                iv = b
                    .emit_prim(r_int, op, &[iv], EdgeFact::typed(ZirType::Int), sp)?
                    .1;
            }
            for op in [
                PrimOp::Add,
                PrimOp::Add,
                PrimOp::Mul,
                PrimOp::BitAnd,
                PrimOp::BitOr,
                PrimOp::BitXor,
                PrimOp::Sub,
                PrimOp::Div,
                PrimOp::Mod,
                PrimOp::Shr,
                PrimOp::Shl,
                PrimOp::Pow,
            ] {
                iv = b
                    .emit_prim(r_int, op, &[iv, c2], EdgeFact::typed(ZirType::Int), sp)?
                    .1;
            }
            let mut cmp = b
                .emit_prim(
                    r_int,
                    PrimOp::Eq,
                    &[iv, c2],
                    EdgeFact::typed(ZirType::Bool),
                    sp,
                )?
                .1;
            for op in [PrimOp::Ne, PrimOp::Lt, PrimOp::Le, PrimOp::Gt, PrimOp::Ge] {
                let next = b
                    .emit_prim(r_int, op, &[iv, c2], EdgeFact::typed(ZirType::Bool), sp)?
                    .1;
                cmp = b
                    .emit_prim(
                        r_int,
                        PrimOp::And,
                        &[cmp, next],
                        EdgeFact::typed(ZirType::Bool),
                        sp,
                    )?
                    .1;
            }
            b.set_region_results(r_int, &[cmp])?;

            if with_str {
                let (_, r_str, ps) = b.begin_function(
                    interner.intern("h_str"),
                    &[ParamSpec::typed(None, ZirType::Str)],
                    false,
                    sp,
                )?;
                b.set_region_results(r_str, &[ps[0]])?;
            }

            // Entry function matching `x + 0 -> x`
            let (fid, body, p) = b.begin_function(
                interner.intern("target_fn"),
                &[ParamSpec::typed(None, ZirType::Int)],
                true,
                sp,
            )?;
            b.set_entry(fid);
            let out = if simplified {
                p[0]
            } else {
                let (_, z) = b.emit_const(
                    body,
                    ConstVal::Int(Int::zero()),
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?;
                b.emit_prim(
                    body,
                    PrimOp::Add,
                    &[p[0], z],
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?
                .1
            };
            b.set_region_results(body, &[out])?;
            let mut m = b.finish();
            m.ddg_ranks = vec![ValueDdgRank::new(
                p[0],
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, 0),
            )];
            let tr = TraceOrderCert::new(alpha_hash_module(&m, &interner)?, vec![], vec![], vec![]);
            Ok((m, tr, p[0]))
        };
    let (bm, bt, bp0) = build_rich_mod(false, false)?;
    let (am, at, ap0) = build_rich_mod(true, false)?;
    let (bm_s, bt_s, bp_s) = build_rich_mod(false, true)?;
    let (am_s, at_s, ap_s) = build_rich_mod(true, true)?;
    let wit = TraceOrderPreservationWitness {
        before_module_alpha_hash: bt.module_alpha_hash,
        before_trace_cert_digest: bt.cert_digest,
        after_module_alpha_hash: at.module_alpha_hash,
        after_trace_cert_digest: at.cert_digest,
        preserved_versions: vec![VersionPreservationEntry {
            after_value: ap0,
            before_value: bp0,
            expected_rank: VersionRank::new(0, 0),
        }],
    };
    let ok_cert = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
        ],
        t(2),
        t(0),
        vec![CertStep {
            lhs: t(2),
            rhs: t(0),
            justification: CertJustification::Rule {
                rule_id: 1,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    )
    .with_trace_preservation(Some(wit));
    verify_egraph_cert_with_trace_order(&ok_cert, &strict, &bm, &bt, &am, &at, &interner)?;

    let wit_s = TraceOrderPreservationWitness {
        before_module_alpha_hash: bt_s.module_alpha_hash,
        before_trace_cert_digest: bt_s.cert_digest,
        after_module_alpha_hash: at_s.module_alpha_hash,
        after_trace_cert_digest: at_s.cert_digest,
        preserved_versions: vec![VersionPreservationEntry {
            after_value: ap_s,
            before_value: bp_s,
            expected_rank: VersionRank::new(0, 0),
        }],
    };
    let s_cert = ok_cert.with_trace_preservation(Some(wit_s));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &s_cert, &strict, &bm_s, &bt_s, &am_s, &at_s, &interner
        ),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. })
    ));
    Ok(())
}
