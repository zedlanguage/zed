//! Regressions for `R7-R3-U1` (`zed-verify::egraph_verify`):
//! - Resolved sort `sort[idx].is_float()` (not float-taint) governs `Div` totality.
//! - RHS-only pattern variables introducing faulting terms fail `TotalityViolation`.
//! - `verify_module_cert_binding` binds direct-call `(arg_sorts, ret_sort)` and root
//!   `result_sort` into `SortUnionFind` and returns the bound `EGraphVerifyReport`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_verify::egraph_verify::{
    CertAcOp, CertBinOp, CertJustification, CertLawFlags, CertNode, CertPat, CertPatNode,
    CertRewriteSafety, CertRuleGuard, CertSort, CertStep, CertTermId, EGraphCert,
    EGraphVerifyError, SELF_EQUAL_STEP, TraceOrderPreservationWitness, VerifiedCustomRule,
    VerifyPolicy, VersionPreservationEntry, verify_egraph_cert,
    verify_egraph_cert_with_trace_order,
};
use zed_verify::{Grade, TraceOrderCert};
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, CpuTierSpec, DdgEdgeRank, DomainSummary, EdgeFact, FuncId,
    IntInterval, IntrinsicId, IntrinsicTag, ModuleBuilder, ParamSpec, PrimOp, TargetArch,
    TierVariantEntry, ValueDdgRank, ValueId, VersionRank, ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;
const TAG_H0: u32 = 0x7000_0000;
const TAG_H1: u32 = 0x7000_0001;
const TAG_H2: u32 = 0x7000_0002;

fn t(id: u32) -> CertTermId {
    CertTermId(id)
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

fn swap_rule_policy() -> VerifyPolicy {
    let swap_rule = VerifiedCustomRule {
        rule_id: 502,
        lhs: CertPat {
            nodes: vec![
                CertPatNode::Var(0),
                CertPatNode::Var(1),
                CertPatNode::Op {
                    tag: TAG_H0,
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
                    tag: TAG_H0,
                    args: vec![1, 0],
                },
            ],
            root: 2,
        },
        safety: CertRewriteSafety::SecretSafe,
        guard: CertRuleGuard::NonFloatClass,
        required_flag_bit: Some(CertLawFlags::EXACT_INTEGER_BIT),
    };
    VerifyPolicy::strict_default().with_custom_rules(vec![swap_rule])
}

#[test]
fn float_tainted_int_div_remains_may_fault_under_rules_14_and_15() -> TestRes {
    let strict = VerifyPolicy::strict_default();
    let (f1, f2) = (CanonF64::new(1.0), CanonF64::new(2.0));
    for (rule_id, cond_val, swap_branches) in [(14u32, true, false), (15u32, false, true)] {
        let (tv, ev) = if swap_branches {
            (t(6), t(8))
        } else {
            (t(8), t(6))
        };
        let cert = EGraphCert::new(
            vec![
                CertNode::ConstF64(f1),
                CertNode::ConstF64(f2),
                CertNode::Binary(CertBinOp::Lt, t(0), t(1)),
                CertNode::Var(0),
                CertNode::Var(1),
                CertNode::CtSelect {
                    cond: t(2),
                    then_val: t(3),
                    else_val: t(3),
                },
                CertNode::Binary(CertBinOp::Div, t(5), t(4)),
                CertNode::ConstBool(cond_val),
                CertNode::Var(2),
                CertNode::CtSelect {
                    cond: t(7),
                    then_val: tv,
                    else_val: ev,
                },
            ],
            t(9),
            t(8),
            vec![CertStep {
                lhs: t(9),
                rhs: t(8),
                justification: CertJustification::Rule {
                    rule_id,
                    forward: true,
                    safety: CertRewriteSafety::PublicOnly,
                },
            }],
        )
        .with_var_sorts(vec![
            (0, CertSort::Int),
            (1, CertSort::Int),
            (2, CertSort::Int),
        ]);
        assert!(matches!(
            verify_egraph_cert(&cert, &strict),
            Err(EGraphVerifyError::TotalityViolation { step: 0, .. })
        ));
    }
    Ok(())
}

#[test]
fn true_f64_div_remains_total_positive_control() -> TestRes {
    let strict = VerifyPolicy::strict_default();
    let ok_fdiv = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Binary(CertBinOp::Div, t(0), t(1)),
            CertNode::ConstBool(true),
            CertNode::Var(2),
            CertNode::CtSelect {
                cond: t(3),
                then_val: t(4),
                else_val: t(2),
            },
        ],
        t(5),
        t(4),
        vec![CertStep {
            lhs: t(5),
            rhs: t(4),
            justification: CertJustification::Rule {
                rule_id: 14,
                forward: true,
                safety: CertRewriteSafety::PublicOnly,
            },
        }],
    )
    .with_var_sorts(vec![
        (0, CertSort::F64),
        (1, CertSort::F64),
        (2, CertSort::F64),
    ]);
    assert_eq!(verify_egraph_cert(&ok_fdiv, &strict)?.grade, Grade::Proved);
    Ok(())
}

#[test]
fn custom_rule_rhs_only_faulting_var_is_rejected() -> TestRes {
    let intro_zero = VerifiedCustomRule {
        rule_id: 502,
        lhs: CertPat {
            nodes: vec![CertPatNode::ConstInt(Int::zero())],
            root: 0,
        },
        rhs: CertPat {
            nodes: vec![
                CertPatNode::Var(0),
                CertPatNode::ConstInt(Int::zero()),
                CertPatNode::AcMulti(CertAcOp::Mul, vec![0, 1]),
            ],
            root: 2,
        },
        safety: CertRewriteSafety::SecretSafe,
        guard: CertRuleGuard::NonFloatClass,
        required_flag_bit: Some(CertLawFlags::EXACT_INTEGER_BIT),
    };
    let pol = VerifyPolicy::strict_default().with_custom_rules(vec![intro_zero]);
    let step = |lhs, rhs| CertStep {
        lhs,
        rhs,
        justification: CertJustification::Rule {
            rule_id: 502,
            forward: true,
            safety: CertRewriteSafety::SecretSafe,
        },
    };
    let bad = EGraphCert::new(
        vec![
            CertNode::ConstInt(Int::from(1i64)),
            CertNode::ConstInt(Int::zero()),
            CertNode::Binary(CertBinOp::Div, t(0), t(1)),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Mul, vec![t(2), t(3)]),
        ],
        t(3),
        t(4),
        vec![step(t(3), t(4))],
    );
    assert!(matches!(
        verify_egraph_cert(&bad, &pol),
        Err(EGraphVerifyError::TotalityViolation { step: 0, .. })
    ));
    let ok = EGraphCert::new(
        vec![
            CertNode::ConstInt(Int::from(7i64)),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Mul, vec![t(0), t(1)]),
        ],
        t(1),
        t(2),
        vec![step(t(1), t(2))],
    );
    assert_eq!(verify_egraph_cert(&ok, &pol)?.grade, Grade::Proved);
    Ok(())
}

fn finish_with_rank(
    b: ModuleBuilder,
    interner: &Interner,
    p0: ValueId,
) -> Result<(ZirModule, TraceOrderCert, ValueId), Box<dyn Error>> {
    let mut m = b.finish();
    m.ddg_ranks = vec![ValueDdgRank::new(
        p0,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    )];
    let tr = TraceOrderCert::new(alpha_hash_module(&m, interner)?, vec![], vec![], vec![]);
    Ok((m, tr, p0))
}

fn build_int_to_f64_mod(
    interner: &mut Interner,
    swap_args: bool,
) -> Result<(ZirModule, TraceOrderCert, ValueId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let int_pair = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (h_fid, h_body, _) = b.begin_function(interner.intern("to_f64"), &int_pair, false, sp)?;
    let (_, c) = b.emit_const(
        h_body,
        ConstVal::F64(CanonF64::new(1.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    b.set_region_results(h_body, &[c])?;
    let (m_fid, m_body, mp) =
        b.begin_function(interner.intern("main_f64_ret"), &int_pair, true, sp)?;
    b.set_entry(m_fid);
    let args = if swap_args {
        [mp[1], mp[0]]
    } else {
        [mp[0], mp[1]]
    };
    let (_, out) = b.emit_apply(
        m_body,
        ApplyTarget::Direct(h_fid),
        &args,
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    b.set_region_results(m_body, &[out[0]])?;
    finish_with_rank(b, interner, mp[0])
}

#[test]
fn trace_bind_enforces_f64_result_sort_on_swap() -> TestRes {
    let mut interner = Interner::new();
    let pol_swap = swap_rule_policy();
    let (bm, bt, bp) = build_int_to_f64_mod(&mut interner, false)?;
    let (am, at, ap) = build_int_to_f64_mod(&mut interner, true)?;

    let swap_cert = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Op {
                tag: TAG_H0,
                args: vec![t(0), t(1)],
            },
            CertNode::Op {
                tag: TAG_H0,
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
    )
    .with_trace_preservation(Some(make_witness(&bt, bp, &at, ap)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(&swap_cert, &pol_swap, &bm, &bt, &am, &at, &interner),
        Err(EGraphVerifyError::FloatTaintViolation { .. })
    ));
    Ok(())
}

#[test]
fn trace_bind_reports_root_is_float_and_rejects_arity_mismatch() -> TestRes {
    let mut interner = Interner::new();
    let strict = VerifyPolicy::strict_default();
    let (bm, bt, bp) = build_int_to_f64_mod(&mut interner, false)?;

    let refl = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Op {
                tag: TAG_H0,
                args: vec![t(0), t(1)],
            },
        ],
        t(2),
        t(2),
        vec![CertStep {
            lhs: t(2),
            rhs: t(2),
            justification: CertJustification::Reflexivity,
        }],
    )
    .with_trace_preservation(Some(make_witness(&bt, bp, &bt, bp)));
    let rep = verify_egraph_cert_with_trace_order(&refl, &strict, &bm, &bt, &bm, &bt, &interner)?;
    assert!(rep.egraph.root_is_float);

    let bad_arity = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Op {
                tag: TAG_H0,
                args: vec![t(0), t(1)],
            },
            CertNode::Op {
                tag: TAG_H0,
                args: vec![t(0)],
            },
        ],
        t(2),
        t(2),
        vec![CertStep {
            lhs: t(2),
            rhs: t(2),
            justification: CertJustification::Reflexivity,
        }],
    )
    .with_trace_preservation(Some(make_witness(&bt, bp, &bt, bp)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(&bad_arity, &strict, &bm, &bt, &bm, &bt, &interner),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. }
            | EGraphVerifyError::MalformedTermArena { .. })
    ));
    Ok(())
}

fn build_nan_two_call_mod(
    interner: &mut Interner,
    swap_args: bool,
) -> Result<(ZirModule, TraceOrderCert, ValueId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (h_fid, h_body, hp) = b.begin_function(
        interner.intern("helper"),
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        false,
        sp,
    )?;
    b.set_region_results(h_body, &[hp[0]])?;
    let int_one = [ParamSpec::typed(None, ZirType::Int)];
    let (nan_fid, nb, _) = b.begin_function(interner.intern("f_nan"), &int_one, false, sp)?;
    let (_, nc) = b.emit_const(
        nb,
        ConstVal::F64(CanonF64::new(f64::NAN)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    b.set_region_results(nb, &[nc])?;
    let (two_fid, tb, _) = b.begin_function(interner.intern("f_two"), &int_one, false, sp)?;
    let (_, tc) = b.emit_const(
        tb,
        ConstVal::F64(CanonF64::new(2.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    b.set_region_results(tb, &[tc])?;
    let (m_fid, mb, mp) =
        b.begin_function(interner.intern("main_f64_calls"), &int_one, true, sp)?;
    b.set_entry(m_fid);
    let f64_fact = [EdgeFact::typed(ZirType::F64)];
    let (_, v_nan) = b.emit_apply(mb, ApplyTarget::Direct(nan_fid), &[mp[0]], &f64_fact, sp)?;
    let (_, v_two) = b.emit_apply(mb, ApplyTarget::Direct(two_fid), &[mp[0]], &f64_fact, sp)?;
    let args = if swap_args {
        [v_two[0], v_nan[0]]
    } else {
        [v_nan[0], v_two[0]]
    };
    let (_, out) = b.emit_apply(mb, ApplyTarget::Direct(h_fid), &args, &f64_fact, sp)?;
    b.set_region_results(mb, &[out[0]])?;
    finish_with_rank(b, interner, mp[0])
}

#[test]
fn trace_bind_rejects_f64_nan_two_call_swap() -> TestRes {
    let mut interner = Interner::new();
    let pol_swap = swap_rule_policy();
    let (bm_n, bt_n, bp_n) = build_nan_two_call_mod(&mut interner, false)?;
    let (am_n, at_n, ap_n) = build_nan_two_call_mod(&mut interner, true)?;
    let nan_cert = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Op {
                tag: TAG_H1,
                args: vec![t(0)],
            },
            CertNode::Op {
                tag: TAG_H2,
                args: vec![t(0)],
            },
            CertNode::Op {
                tag: TAG_H0,
                args: vec![t(1), t(2)],
            },
            CertNode::Op {
                tag: TAG_H0,
                args: vec![t(2), t(1)],
            },
        ],
        t(3),
        t(4),
        vec![CertStep {
            lhs: t(3),
            rhs: t(4),
            justification: CertJustification::Rule {
                rule_id: 502,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    )
    .with_trace_preservation(Some(make_witness(&bt_n, bp_n, &at_n, ap_n)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &nan_cert, &pol_swap, &bm_n, &bt_n, &am_n, &at_n, &interner
        ),
        Err(EGraphVerifyError::FloatTaintViolation { .. })
    ));
    Ok(())
}

#[test]
fn trace_bind_rejects_f64_call_punned_through_int_bitand() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let int_one = [ParamSpec::typed(None, ZirType::Int)];
    let (f_fid, f_body, _) = b.begin_function(interner.intern("f_f64"), &int_one, false, sp)?;
    let (_, fc) = b.emit_const(
        f_body,
        ConstVal::F64(CanonF64::new(1.5)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    b.set_region_results(f_body, &[fc])?;
    let (m_fid, m_body, mp) =
        b.begin_function(interner.intern("main_f64_bitand"), &int_one, true, sp)?;
    b.set_entry(m_fid);
    let (_, out) = b.emit_apply(
        m_body,
        ApplyTarget::Direct(f_fid),
        &[mp[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    b.set_region_results(m_body, &[out[0]])?;
    let (m2, tr2, p0) = finish_with_rank(b, &interner, mp[0])?;
    let bitand_cert = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Op {
                tag: TAG_H0,
                args: vec![t(0)],
            },
            CertNode::AcMulti(CertAcOp::BitAnd, vec![t(1), t(1)]),
        ],
        t(1),
        t(1),
        vec![
            CertStep {
                lhs: t(1),
                rhs: t(2),
                justification: CertJustification::Rule {
                    rule_id: 8,
                    forward: false,
                    safety: CertRewriteSafety::SecretSafe,
                },
            },
            CertStep {
                lhs: t(2),
                rhs: t(1),
                justification: CertJustification::Rule {
                    rule_id: 8,
                    forward: true,
                    safety: CertRewriteSafety::SecretSafe,
                },
            },
            CertStep {
                lhs: t(1),
                rhs: t(1),
                justification: CertJustification::Chain {
                    step_ids: vec![0, 1],
                },
            },
        ],
    )
    .with_trace_preservation(Some(make_witness(&tr2, p0, &tr2, p0)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &bitand_cert,
            &VerifyPolicy::strict_default(),
            &m2,
            &tr2,
            &m2,
            &tr2,
            &interner
        ),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. }
            | EGraphVerifyError::SortMismatch { .. })
    ));
    Ok(())
}

#[test]
fn u1_m3_non_root_bound_op_result_sort_kills_revert() -> TestRes {
    let mut interner = Interner::new();
    let pol_swap = swap_rule_policy();
    let (bm, bt, bp) = build_int_to_f64_mod(&mut interner, false)?;
    let (am, at, ap) = build_int_to_f64_mod(&mut interner, true)?;
    let cert = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Op {
                tag: TAG_H0,
                args: vec![t(0), t(1)],
            },
            CertNode::Op {
                tag: TAG_H0,
                args: vec![t(1), t(0)],
            },
            CertNode::Op {
                tag: TAG_H0,
                args: vec![t(0), t(1)],
            },
            CertNode::Op {
                tag: TAG_H0,
                args: vec![t(1), t(0)],
            },
        ],
        t(2),
        t(3),
        vec![
            CertStep {
                lhs: t(4),
                rhs: t(5),
                justification: CertJustification::Rule {
                    rule_id: 502,
                    forward: true,
                    safety: CertRewriteSafety::SecretSafe,
                },
            },
            CertStep {
                lhs: t(2),
                rhs: t(4),
                justification: CertJustification::Congruence {
                    child_proofs: vec![SELF_EQUAL_STEP, SELF_EQUAL_STEP],
                },
            },
            CertStep {
                lhs: t(5),
                rhs: t(3),
                justification: CertJustification::Congruence {
                    child_proofs: vec![SELF_EQUAL_STEP, SELF_EQUAL_STEP],
                },
            },
            CertStep {
                lhs: t(2),
                rhs: t(3),
                justification: CertJustification::Chain {
                    step_ids: vec![1, 0, 2],
                },
            },
        ],
    )
    .with_trace_preservation(Some(make_witness(&bt, bp, &at, ap)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(&cert, &pol_swap, &bm, &bt, &am, &at, &interner),
        Err(EGraphVerifyError::FloatTaintViolation {
            step: 0,
            lhs,
            rhs,
            ..
        }) if lhs == t(4) && rhs == t(5)
    ));
    Ok(())
}

fn build_arg_mismatch_mod(
    interner: &mut Interner,
    swap_args: bool,
) -> Result<(ZirModule, TraceOrderCert, ValueId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (h_fid, h_body, _) = b.begin_function(
        interner.intern("f64_to_int"),
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        false,
        sp,
    )?;
    let (_, c0) = b.emit_const(
        h_body,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(h_body, &[c0])?;
    let (m_fid, m_body, mp) = b.begin_function(
        interner.intern("main_arg_mismatch"),
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    b.set_entry(m_fid);
    let args = if swap_args {
        [mp[1], mp[0]]
    } else {
        [mp[0], mp[1]]
    };
    let (_, out) = b.emit_apply(
        m_body,
        ApplyTarget::Direct(h_fid),
        &args,
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    b.set_region_results(m_body, &[out[0]])?;
    finish_with_rank(b, interner, mp[0])
}

#[test]
fn u1_m4_bound_op_arg_sorts_mismatch_kills_revert() -> TestRes {
    let mut interner = Interner::new();
    let pol_swap = swap_rule_policy();
    let (bm, bt, bp) = build_arg_mismatch_mod(&mut interner, false)?;
    let (am, at, ap) = build_arg_mismatch_mod(&mut interner, true)?;
    let cert = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Op {
                tag: TAG_H0,
                args: vec![t(0), t(1)],
            },
            CertNode::Op {
                tag: TAG_H0,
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
    )
    .with_trace_preservation(Some(make_witness(&bt, bp, &at, ap)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(&cert, &pol_swap, &bm, &bt, &am, &at, &interner),
        Err(EGraphVerifyError::SortMismatch { .. })
    ));
    Ok(())
}

#[test]
fn u1_m5_bound_root_sort_mismatch_kills_revert() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let int_two = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (h_fid, h_body, hp) = b.begin_function(interner.intern("int_id"), &int_two, false, sp)?;
    b.set_region_results(h_body, &[hp[0]])?;
    let (m_fid, m_body, mp) =
        b.begin_function(interner.intern("main_f64_decl"), &int_two, true, sp)?;
    b.set_entry(m_fid);
    let (_, out) = b.emit_apply(
        m_body,
        ApplyTarget::Direct(h_fid),
        &[mp[0], mp[1]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    b.set_region_results(m_body, &[out[0]])?;
    let (bm, bt, bp) = finish_with_rank(b, &interner, mp[0])?;
    let refl = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Op {
                tag: TAG_H0,
                args: vec![t(0), t(1)],
            },
        ],
        t(2),
        t(2),
        vec![CertStep {
            lhs: t(2),
            rhs: t(2),
            justification: CertJustification::Reflexivity,
        }],
    )
    .with_trace_preservation(Some(make_witness(&bt, bp, &bt, bp)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &refl,
            &VerifyPolicy::strict_default(),
            &bm,
            &bt,
            &bm,
            &bt,
            &interner
        ),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. })
    ));
    Ok(())
}

#[test]
fn trace_bind_rejects_module_metadata_mutation() -> TestRes {
    let mut interner = Interner::new();
    let strict = VerifyPolicy::strict_default();
    let (bm, bt, bp) = build_int_to_f64_mod(&mut interner, false)?;
    let base_cert = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Op {
                tag: TAG_H0,
                args: vec![t(0), t(1)],
            },
        ],
        t(2),
        t(2),
        vec![CertStep {
            lhs: t(2),
            rhs: t(2),
            justification: CertJustification::Reflexivity,
        }],
    );
    let mut am_cs = bm.clone();
    am_cs.cryptosafe_funcs.push(FuncId(1));
    let mut am_intr = bm.clone();
    am_intr.intrinsics.push(IntrinsicTag {
        func: FuncId(1),
        id: IntrinsicId::BitPopcount,
    });
    let mut am_tier = bm.clone();
    am_tier
        .cpu_tiers
        .push(CpuTierSpec::baseline(TargetArch::X86_64));
    for am in [am_cs, am_intr, am_tier.clone()] {
        let at = TraceOrderCert::new(alpha_hash_module(&am, &interner)?, vec![], vec![], vec![]);
        let cert = base_cert
            .clone()
            .with_trace_preservation(Some(make_witness(&bt, bp, &at, bp)));
        assert!(matches!(
            verify_egraph_cert_with_trace_order(&cert, &strict, &bm, &bt, &am, &at, &interner),
            Err(EGraphVerifyError::ModuleBindingMismatch { .. })
        ));
    }
    let bt_tier = TraceOrderCert::new(
        alpha_hash_module(&am_tier, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    let mut am_var = am_tier.clone();
    am_var.tier_variants.push(TierVariantEntry {
        base_func: FuncId(1),
        tier_idx: 0,
        variant_func: FuncId(0),
    });
    let at_var = TraceOrderCert::new(
        alpha_hash_module(&am_var, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    let cert_var = base_cert.with_trace_preservation(Some(make_witness(&bt_tier, bp, &at_var, bp)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &cert_var, &strict, &am_tier, &bt_tier, &am_var, &at_var, &interner
        ),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. })
    ));
    Ok(())
}

fn build_apply_pair_mod(
    corrupt_v1: bool,
    interner: &mut Interner,
) -> Result<(ZirModule, TraceOrderCert, ValueId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b.begin_function(
        interner.intern("f0"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    b.set_region_results(r0, &[p0[0]])?;
    let (f1, r1, p1) = b.begin_function(
        interner.intern("f1"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, sum) = b.emit_prim(r1, PrimOp::Add, &[p1[0], p1[1]], int_f.clone(), sp)?;
    b.set_region_results(r1, &[sum])?;
    let (m, rm, pm) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(m);
    let v1_f = if corrupt_v1 {
        EdgeFact::typed(ZirType::F64)
    } else {
        int_f.clone()
    };
    let (_, v1) = b.emit_apply(rm, ApplyTarget::Direct(f0), &[pm[0]], &[v1_f], sp)?;
    let arg2 = if corrupt_v1 {
        pm[0]
    } else {
        let (_, z) = b.emit_const(rm, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        b.emit_prim(rm, PrimOp::Add, &[pm[0], z], int_f.clone(), sp)?
            .1
    };
    let (_, out) = b.emit_apply(rm, ApplyTarget::Direct(f1), &[v1[0], arg2], &[int_f], sp)?;
    b.set_region_results(rm, &[out[0]])?;
    finish_with_rank(b, interner, pm[0])
}

fn add_zero_cert(bt: &TraceOrderCert, bp: ValueId, at: &TraceOrderCert, ap: ValueId) -> EGraphCert {
    EGraphCert::new(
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
    .with_trace_preservation(Some(make_witness(bt, bp, at, ap)))
}

#[test]
fn u4_r5_direct_apply_sort_corruption_and_forged_edge_facts_rejected() -> TestRes {
    let mut interner = Interner::new();
    let strict = VerifyPolicy::strict_default();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (bm, bt, bp) = build_apply_pair_mod(false, &mut interner)?;
    let (am_bad, at_bad, ap_bad) = build_apply_pair_mod(true, &mut interner)?;
    let c_b6 = add_zero_cert(&bt, bp, &at_bad, ap_bad);
    assert!(matches!(
        verify_egraph_cert_with_trace_order(&c_b6, &strict, &bm, &bt, &am_bad, &at_bad, &interner),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. })
    ));
    let mut am_ok = am_bad;
    let (v1_idx, res_idx) = ((ap_bad.0 + 1) as usize, am_ok.edge_facts.len() - 1);
    am_ok.edge_facts[v1_idx] = int_f.clone();
    let at_ok = TraceOrderCert::new(
        alpha_hash_module(&am_ok, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    let c_ok = add_zero_cert(&bt, bp, &at_ok, ap_bad);
    assert_eq!(
        verify_egraph_cert_with_trace_order(&c_ok, &strict, &bm, &bt, &am_ok, &at_ok, &interner)?
            .grade,
        Grade::Proved
    );
    let dom0 = DomainSummary::from_interval(IntInterval::closed(Int::zero(), Int::zero()));
    let mut muts = vec![am_ok.clone(); 5];
    muts[0].edge_facts[ap_bad.0 as usize].domain = Some(dom0.clone());
    muts[1].edge_facts[ap_bad.0 as usize].domain = Some(DomainSummary::bottom());
    muts[2].edge_facts[ap_bad.0 as usize].alias = AliasClass::Unique;
    muts[3].edge_facts[res_idx].domain = Some(dom0.clone());
    muts[4].edge_facts[v1_idx].domain = Some(dom0.clone());
    for bad in muts {
        let at = TraceOrderCert::new(alpha_hash_module(&bad, &interner)?, vec![], vec![], vec![]);
        let c = add_zero_cert(&bt, bp, &at, ap_bad);
        assert!(matches!(
            verify_egraph_cert_with_trace_order(&c, &strict, &bm, &bt, &bad, &at, &interner),
            Err(EGraphVerifyError::ModuleBindingMismatch { .. })
        ));
    }
    let (mut bm_ref, mut am_ref) = (bm, am_ok);
    let ref_f = int_f
        .with_domain(dom0.clone())
        .with_alias(AliasClass::Unique);
    bm_ref.edge_facts[bp.0 as usize] = ref_f.clone();
    am_ref.edge_facts[ap_bad.0 as usize] = ref_f;
    bm_ref.edge_facts[(bp.0 + 1) as usize].domain = Some(dom0.clone());
    am_ref.edge_facts[v1_idx].domain = Some(dom0);
    let bt_r = TraceOrderCert::new(
        alpha_hash_module(&bm_ref, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    let at_r = TraceOrderCert::new(
        alpha_hash_module(&am_ref, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    let c_r = add_zero_cert(&bt_r, bp, &at_r, ap_bad);
    assert_eq!(
        verify_egraph_cert_with_trace_order(
            &c_r, &strict, &bm_ref, &bt_r, &am_ref, &at_r, &interner
        )?
        .grade,
        Grade::Proved
    );
    let mut c_vs = EGraphCert::new(vec![CertNode::Var(0)], t(0), t(0), vec![])
        .with_trace_preservation(Some(make_witness(&at_r, ap_bad, &at_r, ap_bad)));
    c_vs.var_sorts = vec![(0, zed_verify::egraph_verify::CertSort::F64)];
    c_vs.cert_digest = zed_verify::egraph_verify::compute_egraph_cert_digest(&c_vs);
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &c_vs, &strict, &am_ref, &at_r, &am_ref, &at_r, &interner
        ),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. })
    ));
    Ok(())
}
