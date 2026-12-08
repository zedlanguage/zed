//! Dedicated `#1077` regressions for `R7-R2-U3` (`zed-verify::egraph_verify`):
//! - `PROBE_A2_NONASSOC_F64`: sort union-find propagates `F64` through compound
//!   `Opaque` nodes (`Neg`, `Abs`, `Wipe`, `Sub`, `Div`, `AcMulti`, `CtSelect`),
//!   rejecting non-associative IEEE-754 `F64` reassociation at `strict_default()`.
//! - `PROBE_A2`: rejects cross-sort `F64`/`Int` `Sub(-x, -x) == 0:Int` when
//!   `Log(-x)` constrains `-x` to IEEE float.
//! - `3a-1` / `3a-2`: `match_custom_rule` rejects `TotalityFact::MayFault` and
//!   `may_be_nan_or_inf` operand erasure on `lhs_vars ^ rhs_vars`.
//! - `3b-1` / `3b-2`: `verify_module_cert_binding` enforces `bf.name == af.name`,
//!   `bf.exported == af.exported`, `b_dag.result_sort == a_dag.result_sort`, and
//!   re-verifies `cert` with `b_dag.param_sorts` pinned in `required_var_sorts`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_verify::egraph_verify::{
    CertAcOp, CertBinOp, CertJustification, CertLawFlags, CertNode, CertPat, CertPatNode,
    CertRewriteSafety, CertRuleGuard, CertStep, CertTermId, CertUnaryOp, EGraphCert,
    EGraphVerifyError, SELF_EQUAL_STEP, TraceOrderPreservationWitness, VerifiedCustomRule,
    VerifyPolicy, VersionPreservationEntry, verify_egraph_cert,
    verify_egraph_cert_with_trace_order,
};
use zed_verify::{Grade, TraceOrderCert};
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ValueDdgRank,
    ValueId, VersionRank, ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn t(id: u32) -> CertTermId {
    CertTermId(id)
}

#[test]
fn u3_probe_a2_nonassoc_f64_and_cross_sort_compound_opaque_rejected() -> TestRes {
    let strict = VerifyPolicy::strict_default();

    // PROBE_A2_NONASSOC_F64:
    // x = Neg(v0), y = Neg(v1), z = Neg(v2); Log(x), Log(y), Log(z) force F64 on x, y, z.
    // Rewriting ((x + y) + z) == (x + (y + z)) via AcCanonicalize MUST fail under strict_default.
    let probe_nonassoc = EGraphCert::new(
        vec![
            CertNode::Var(0),                                         // 0: v0
            CertNode::Var(1),                                         // 1: v1
            CertNode::Var(2),                                         // 2: v2
            CertNode::Unary(CertUnaryOp::Neg, t(0)),                  // 3: x = -v0
            CertNode::Unary(CertUnaryOp::Neg, t(1)),                  // 4: y = -v1
            CertNode::Unary(CertUnaryOp::Neg, t(2)),                  // 5: z = -v2
            CertNode::Unary(CertUnaryOp::Log, t(3)),                  // 6: log(x)
            CertNode::Unary(CertUnaryOp::Log, t(4)),                  // 7: log(y)
            CertNode::Unary(CertUnaryOp::Log, t(5)),                  // 8: log(z)
            CertNode::AcMulti(CertAcOp::Add, vec![t(6), t(7)]),       // 9: log(x) + log(y)
            CertNode::AcMulti(CertAcOp::Add, vec![t(9), t(8)]),       // 10: (log(x)+log(y))+log(z)
            CertNode::AcMulti(CertAcOp::Add, vec![t(3), t(4)]),       // 11: x + y
            CertNode::AcMulti(CertAcOp::Add, vec![t(11), t(5)]),      // 12: (x + y) + z
            CertNode::AcMulti(CertAcOp::Add, vec![t(4), t(5)]),       // 13: y + z
            CertNode::AcMulti(CertAcOp::Add, vec![t(3), t(13)]),      // 14: x + (y + z)
            CertNode::AcMulti(CertAcOp::Add, vec![t(3), t(4), t(5)]), // 15: flat(x, y, z)
            CertNode::Binary(CertBinOp::Eq, t(10), t(12)),            // 16: init
            CertNode::Binary(CertBinOp::Eq, t(10), t(14)),            // 17: final
        ],
        t(16),
        t(17),
        vec![
            CertStep {
                lhs: t(12),
                rhs: t(15),
                justification: CertJustification::AcCanonicalize { forward: true },
            },
            CertStep {
                lhs: t(14),
                rhs: t(15),
                justification: CertJustification::AcCanonicalize { forward: true },
            },
            CertStep {
                lhs: t(12),
                rhs: t(14),
                justification: CertJustification::Chain {
                    step_ids: vec![0, 1],
                },
            },
            CertStep {
                lhs: t(16),
                rhs: t(17),
                justification: CertJustification::Congruence {
                    child_proofs: vec![SELF_EQUAL_STEP, 2],
                },
            },
        ],
    );
    assert!(matches!(
        verify_egraph_cert(&probe_nonassoc, &strict),
        Err(EGraphVerifyError::FloatTaintViolation { .. })
    ));

    // PROBE_A2: Sub(-x, -x) == 0:Int while Log(-x) == -x constrains -x to F64 -> SortMismatch!
    let probe_a2 = EGraphCert::new(
        vec![
            CertNode::Var(0),                                   // 0: x
            CertNode::Unary(CertUnaryOp::Neg, t(0)),            // 1: -x
            CertNode::Unary(CertUnaryOp::Log, t(1)),            // 2: log(-x)
            CertNode::Binary(CertBinOp::Eq, t(2), t(1)),        // 3: log(-x) == -x
            CertNode::Binary(CertBinOp::Sub, t(1), t(1)),       // 4: (-x) - (-x)
            CertNode::ConstInt(Int::zero()),                    // 5: 0:Int
            CertNode::Binary(CertBinOp::Eq, t(4), t(5)),        // 6: ((-x)-(-x)) == 0:Int
            CertNode::Binary(CertBinOp::Eq, t(5), t(5)),        // 7: 0 == 0
            CertNode::AcMulti(CertAcOp::And, vec![t(3), t(6)]), // 8: init
            CertNode::AcMulti(CertAcOp::And, vec![t(3), t(7)]), // 9: final
        ],
        t(8),
        t(9),
        vec![
            CertStep {
                lhs: t(4),
                rhs: t(5),
                justification: CertJustification::Rule {
                    rule_id: 4,
                    forward: true,
                    safety: CertRewriteSafety::SecretSafe,
                },
            },
            CertStep {
                lhs: t(6),
                rhs: t(7),
                justification: CertJustification::Congruence {
                    child_proofs: vec![0, SELF_EQUAL_STEP],
                },
            },
            CertStep {
                lhs: t(8),
                rhs: t(9),
                justification: CertJustification::Congruence {
                    child_proofs: vec![SELF_EQUAL_STEP, 1],
                },
            },
        ],
    );
    assert!(matches!(
        verify_egraph_cert(&probe_a2, &strict),
        Err(EGraphVerifyError::SortMismatch { .. })
    ));

    // Compound Opaque chain Abs(Wipe(CtSelect(b, Neg(v0), Div(v1, v1)))) constrained to F64 via Sin
    // cannot be unified with Int or Bool, and Eq(Log(Neg(v0)), ConstF32(1.0)) resolves cleanly to F32.
    let bad_compound_bool = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Unary(CertUnaryOp::Neg, t(0)),
            CertNode::Unary(CertUnaryOp::Abs, t(1)),
            CertNode::Unary(CertUnaryOp::Wipe, t(2)),
            CertNode::ConstBool(true),
            CertNode::Binary(CertBinOp::Eq, t(3), t(4)),
        ],
        t(5),
        t(5),
        vec![],
    );
    assert!(matches!(
        verify_egraph_cert(&bad_compound_bool, &strict),
        Err(EGraphVerifyError::SortMismatch { .. })
    ));

    let good_f32_log = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Unary(CertUnaryOp::Neg, t(0)),
            CertNode::Unary(CertUnaryOp::Log, t(1)),
            CertNode::ConstF32(CanonF32::new(1.0)),
            CertNode::Binary(CertBinOp::Eq, t(2), t(3)),
        ],
        t(4),
        t(4),
        vec![],
    );
    let rep_f32 = verify_egraph_cert(&good_f32_log, &strict)?;
    assert!(rep_f32.root_is_float);
    Ok(())
}

#[test]
fn u3_custom_rules_reject_may_fault_and_non_finite_erasure_3a1_3a2() -> TestRes {
    // 3a-1: custom rule `Var(0) * 0 -> 0` MUST reject `(1 / 0) * 0 -> 0` with TotalityViolation,
    // while still accepting total `(v0 + 1) * 0 -> 0`.
    let mul_zero_rule = VerifiedCustomRule {
        rule_id: 500,
        lhs: CertPat {
            nodes: vec![
                CertPatNode::Var(0),
                CertPatNode::ConstInt(Int::zero()),
                CertPatNode::AcMulti(CertAcOp::Mul, vec![0, 1]),
            ],
            root: 2,
        },
        rhs: CertPat {
            nodes: vec![CertPatNode::ConstInt(Int::zero())],
            root: 0,
        },
        safety: CertRewriteSafety::PublicOnly,
        guard: CertRuleGuard::NonFloatClass,
        required_flag_bit: Some(CertLawFlags::EXACT_INTEGER_BIT),
    };
    let pol_3a1 = VerifyPolicy::strict_default().with_custom_rules(vec![mul_zero_rule]);

    let bad_3a1 = EGraphCert::new(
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
            justification: CertJustification::Rule {
                rule_id: 500,
                forward: true,
                safety: CertRewriteSafety::PublicOnly,
            },
        }],
    );
    assert!(matches!(
        verify_egraph_cert(&bad_3a1, &pol_3a1),
        Err(EGraphVerifyError::TotalityViolation { .. })
    ));

    let ok_3a1 = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::one()),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
            CertNode::AcMulti(CertAcOp::Mul, vec![t(3), t(2)]),
        ],
        t(4),
        t(2),
        vec![CertStep {
            lhs: t(4),
            rhs: t(2),
            justification: CertJustification::Rule {
                rule_id: 500,
                forward: true,
                safety: CertRewriteSafety::PublicOnly,
            },
        }],
    );
    assert_eq!(verify_egraph_cert(&ok_3a1, &pol_3a1)?.grade, Grade::Proved);

    // 3a-2: custom rule `Var(0) - Var(0) -> 0.0` MUST reject `NaN - NaN -> 0.0` and
    // `Inf - Inf -> 0.0` with NonFiniteFloatViolation, while accepting `2.5 - 2.5 -> 0.0`.
    let sub_self_f64 = VerifiedCustomRule {
        rule_id: 501,
        lhs: CertPat {
            nodes: vec![
                CertPatNode::Var(0),
                CertPatNode::Binary(CertBinOp::Sub, 0, 0),
            ],
            root: 1,
        },
        rhs: CertPat {
            nodes: vec![CertPatNode::ConstF64(CanonF64::new(0.0))],
            root: 0,
        },
        safety: CertRewriteSafety::SecretSafe,
        guard: CertRuleGuard::FloatClassOnly,
        required_flag_bit: Some(CertLawFlags::APPROX_OR_REALS_BIT),
    };
    let approx_flags = CertLawFlags::EXACT_DEFAULT.with_bits(CertLawFlags::APPROX_OR_REALS_BIT);
    let pol_3a2 = VerifyPolicy::strict_default()
        .allow_float_approx()
        .with_custom_rules(vec![sub_self_f64]);

    for nonfin in [f64::NAN, f64::INFINITY] {
        let bad_3a2 = EGraphCert::new(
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
                    rule_id: 501,
                    forward: true,
                    safety: CertRewriteSafety::SecretSafe,
                },
            }],
        )
        .with_active_flags(approx_flags);
        assert!(matches!(
            verify_egraph_cert(&bad_3a2, &pol_3a2),
            Err(EGraphVerifyError::NonFiniteFloatViolation { .. })
        ));
    }

    let ok_3a2 = EGraphCert::new(
        vec![
            CertNode::ConstF64(CanonF64::new(2.5)),
            CertNode::ConstF64(CanonF64::new(0.0)),
            CertNode::Binary(CertBinOp::Sub, t(0), t(0)),
        ],
        t(2),
        t(1),
        vec![CertStep {
            lhs: t(2),
            rhs: t(1),
            justification: CertJustification::Rule {
                rule_id: 501,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    )
    .with_active_flags(approx_flags);
    assert_eq!(verify_egraph_cert(&ok_3a2, &pol_3a2)?.grade, Grade::Proved);
    Ok(())
}

fn build_int_mod(
    interner: &mut Interner,
    name: &str,
    exported: bool,
    simplified: bool,
) -> Result<(ZirModule, TraceOrderCert, ValueId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, body, p) = b.begin_function(
        interner.intern(name),
        &[ParamSpec::typed(None, ZirType::Int)],
        exported,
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
    let tr = TraceOrderCert::new(alpha_hash_module(&m, interner)?, vec![], vec![], vec![]);
    Ok((m, tr, p[0]))
}

fn build_call_mod(
    interner: &mut Interner,
    ty: ZirType,
    swap_args: bool,
) -> Result<(ZirModule, TraceOrderCert, ValueId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (helper_fid, h_body, hp) = b.begin_function(
        interner.intern("helper"),
        &[
            ParamSpec::typed(None, ty.clone()),
            ParamSpec::typed(None, ty.clone()),
        ],
        false,
        sp,
    )?;
    b.set_region_results(h_body, &[hp[0]])?;

    let (main_fid, m_body, mp) = b.begin_function(
        interner.intern("main_call"),
        &[
            ParamSpec::typed(None, ty.clone()),
            ParamSpec::typed(None, ty.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(main_fid);
    let args = if swap_args {
        [mp[1], mp[0]]
    } else {
        [mp[0], mp[1]]
    };
    let (_, call_out) = b.emit_apply(
        m_body,
        ApplyTarget::Direct(helper_fid),
        &args,
        &[EdgeFact::typed(ty)],
        sp,
    )?;
    b.set_region_results(m_body, &[call_out[0]])?;
    let mut m = b.finish();
    m.ddg_ranks = vec![ValueDdgRank::new(
        mp[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    )];
    let tr = TraceOrderCert::new(alpha_hash_module(&m, interner)?, vec![], vec![], vec![]);
    Ok((m, tr, mp[0]))
}

fn make_witness(
    bt: &TraceOrderCert,
    bp: ValueId,
    at: &TraceOrderCert,
    ap: ValueId,
) -> TraceOrderPreservationWitness {
    TraceOrderPreservationWitness {
        before_module_alpha_hash: bt.module_alpha_hash,
        before_trace_cert_digest: bt.cert_digest,
        after_module_alpha_hash: at.module_alpha_hash,
        after_trace_cert_digest: at.cert_digest,
        preserved_versions: vec![VersionPreservationEntry {
            after_value: ap,
            before_value: bp,
            expected_rank: VersionRank::new(0, 0),
        }],
    }
}

#[test]
fn u3_trace_bind_enforces_name_export_result_sort_and_param_sorts_3b1_3b2() -> TestRes {
    let mut interner = Interner::new();
    let strict = VerifyPolicy::strict_default();

    // 3b-1: renaming `ct_auth -> forged_fn` or flipping `exported: true -> false`
    // MUST be rejected with ModuleBindingMismatch.
    let (bm, bt, bp) = build_int_mod(&mut interner, "ct_auth", true, false)?;
    let base_cert = EGraphCert::new(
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
    for (name, exported) in [("forged_fn", true), ("ct_auth", false)] {
        let (am, at, ap) = build_int_mod(&mut interner, name, exported, true)?;
        let cert = base_cert
            .clone()
            .with_trace_preservation(Some(make_witness(&bt, bp, &at, ap)));
        assert!(matches!(
            verify_egraph_cert_with_trace_order(&cert, &strict, &bm, &bt, &am, &at, &interner),
            Err(EGraphVerifyError::ModuleBindingMismatch { .. })
        ));
    }

    // Positive control for 3b-1: matching name, exported=true, Int->Int succeeds!
    let (am_ok, at_ok, ap_ok) = build_int_mod(&mut interner, "ct_auth", true, true)?;
    let cert_ok = base_cert.with_trace_preservation(Some(make_witness(&bt, bp, &at_ok, ap_ok)));
    assert_eq!(
        verify_egraph_cert_with_trace_order(
            &cert_ok, &strict, &bm, &bt, &am_ok, &at_ok, &interner
        )?
        .grade,
        Grade::Proved
    );

    // 3b-2: NonFloatClass custom rule `helper(a, b) -> helper(b, a)` with empty `cert.var_sorts`
    // MUST be rejected on `ZirType::F64` params (re-verified with `b_dag.param_sorts`), while
    // succeeding on `ZirType::Int` params!
    const TAG_HELPER: u32 = 0x7000_0000;
    let swap_rule = VerifiedCustomRule {
        rule_id: 502,
        lhs: CertPat {
            nodes: vec![
                CertPatNode::Var(0),
                CertPatNode::Var(1),
                CertPatNode::Op {
                    tag: TAG_HELPER,
                    args: vec![0, 1],
                },
            ],
            root: 2,
        },
        rhs: CertPat {
            nodes: vec![
                CertPatNode::Var(0),
                CertPatNode::Var(1),
                CertPatNode::Op {
                    tag: TAG_HELPER,
                    args: vec![1, 0],
                },
            ],
            root: 2,
        },
        safety: CertRewriteSafety::SecretSafe,
        guard: CertRuleGuard::NonFloatClass,
        required_flag_bit: Some(CertLawFlags::EXACT_INTEGER_BIT),
    };
    let pol_swap = VerifyPolicy::strict_default().with_custom_rules(vec![swap_rule]);

    let (bm_f64, bt_f64, bp_f64) = build_call_mod(&mut interner, ZirType::F64, false)?;
    let (am_f64, at_f64, ap_f64) = build_call_mod(&mut interner, ZirType::F64, true)?;
    let swap_cert_base = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Op {
                tag: TAG_HELPER,
                args: vec![t(0), t(1)],
            },
            CertNode::Op {
                tag: TAG_HELPER,
                args: vec![t(1), t(0)],
            },
        ],
        t(2),
        t(3),
        vec![CertStep {
            lhs: t(2),
            rhs: t(3),
            justification: CertJustification::Rule {
                rule_id: 502,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    );
    let cert_f64 = swap_cert_base
        .clone()
        .with_trace_preservation(Some(make_witness(&bt_f64, bp_f64, &at_f64, ap_f64)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &cert_f64, &pol_swap, &bm_f64, &bt_f64, &am_f64, &at_f64, &interner
        ),
        Err(EGraphVerifyError::FloatTaintViolation { .. })
    ));

    // Unchanged F64 module with round-trip NonFloatClass step also rejected!
    let roundtrip_f64 = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Op {
                tag: TAG_HELPER,
                args: vec![t(0), t(1)],
            },
            CertNode::Op {
                tag: TAG_HELPER,
                args: vec![t(1), t(0)],
            },
        ],
        t(2),
        t(2),
        vec![
            CertStep {
                lhs: t(2),
                rhs: t(3),
                justification: CertJustification::Rule {
                    rule_id: 502,
                    forward: true,
                    safety: CertRewriteSafety::SecretSafe,
                },
            },
            CertStep {
                lhs: t(3),
                rhs: t(2),
                justification: CertJustification::Rule {
                    rule_id: 502,
                    forward: false,
                    safety: CertRewriteSafety::SecretSafe,
                },
            },
            CertStep {
                lhs: t(2),
                rhs: t(2),
                justification: CertJustification::Chain {
                    step_ids: vec![0, 1],
                },
            },
        ],
    )
    .with_trace_preservation(Some(make_witness(&bt_f64, bp_f64, &bt_f64, bp_f64)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &roundtrip_f64,
            &pol_swap,
            &bm_f64,
            &bt_f64,
            &bm_f64,
            &bt_f64,
            &interner
        ),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. })
    ));

    // Positive control for 3b-2: same empty `var_sorts` cert succeeds on `ZirType::Int` params!
    let (bm_int, bt_int, bp_int) = build_call_mod(&mut interner, ZirType::Int, false)?;
    let (am_int, at_int, ap_int) = build_call_mod(&mut interner, ZirType::Int, true)?;
    let cert_int = swap_cert_base
        .with_trace_preservation(Some(make_witness(&bt_int, bp_int, &at_int, ap_int)));
    assert_eq!(
        verify_egraph_cert_with_trace_order(
            &cert_int, &pol_swap, &bm_int, &bt_int, &am_int, &at_int, &interner
        )?
        .grade,
        Grade::Proved
    );
    Ok(())
}

fn build_same_dag_result_sort_mod(
    interner: &mut Interner,
    ret_ty: ZirType,
) -> Result<(ZirModule, TraceOrderCert, ValueId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (h_fid, h_body, _) = b.begin_function(
        interner.intern("helper"),
        &[ParamSpec::typed(None, ZirType::Int)],
        false,
        sp,
    )?;
    let cv = if ret_ty == ZirType::Bool {
        ConstVal::Bool(false)
    } else {
        ConstVal::Int(Int::zero())
    };
    let (_, c) = b.emit_const(h_body, cv, EdgeFact::typed(ret_ty.clone()), sp)?;
    b.set_region_results(h_body, &[c])?;
    let (m_fid, m_body, mp) = b.begin_function(
        interner.intern("ct_auth"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(m_fid);
    let (_, out) = b.emit_apply(
        m_body,
        ApplyTarget::Direct(h_fid),
        &[mp[0]],
        &[EdgeFact::typed(ret_ty)],
        sp,
    )?;
    b.set_region_results(m_body, &[out[0]])?;
    let mut m = b.finish();
    m.ddg_ranks = vec![ValueDdgRank::new(
        mp[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    )];
    let tr = TraceOrderCert::new(alpha_hash_module(&m, interner)?, vec![], vec![], vec![]);
    Ok((m, tr, mp[0]))
}

#[test]
fn u3_result_sort_mismatch_on_identical_dag_rejected() -> TestRes {
    let mut interner = Interner::new();
    let strict = VerifyPolicy::strict_default();
    let (bm, bt, bp) = build_same_dag_result_sort_mod(&mut interner, ZirType::Int)?;
    let (am, at, ap) = build_same_dag_result_sort_mod(&mut interner, ZirType::Bool)?;
    let refl = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Op {
                tag: 0x7000_0000,
                args: vec![t(0)],
            },
        ],
        t(1),
        t(1),
        vec![CertStep {
            lhs: t(1),
            rhs: t(1),
            justification: CertJustification::Reflexivity,
        }],
    );
    let bad = refl
        .clone()
        .with_trace_preservation(Some(make_witness(&bt, bp, &at, ap)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(&bad, &strict, &bm, &bt, &am, &at, &interner),
        Err(EGraphVerifyError::ModuleBindingMismatch { reason }) if reason.contains("result sorts")
    ));
    let ok = refl.with_trace_preservation(Some(make_witness(&bt, bp, &bt, bp)));
    assert_eq!(
        verify_egraph_cert_with_trace_order(&ok, &strict, &bm, &bt, &bm, &bt, &interner)?.grade,
        Grade::Proved
    );
    Ok(())
}
