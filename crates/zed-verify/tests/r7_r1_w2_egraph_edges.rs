//! Dedicated branch-coverage edge tests for `egraph_verify/{replay,analysis,trace_bind}.rs` (`U-07`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_verify::TraceOrderCert;
use zed_verify::egraph_verify::{
    CertAcOp, CertBinOp, CertJustification, CertNode, CertRewriteSafety, CertSort, CertStep,
    CertTermId, CertUnaryOp, EGraphCert, EGraphVerifyError, TraceOrderPreservationWitness,
    VerifyPolicy, VersionPreservationEntry, verify_egraph_cert,
    verify_egraph_cert_with_trace_order,
};
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp,
    Purity, RegionId, RegionKind, ValueDdgRank, ValueId, VersionRank, ZirModule, ZirType,
    alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn t(id: u32) -> CertTermId {
    CertTermId(id)
}

fn mk_wit(
    b_tr: &TraceOrderCert,
    a_tr: &TraceOrderCert,
    bv: ValueId,
    av: ValueId,
) -> TraceOrderPreservationWitness {
    TraceOrderPreservationWitness {
        before_module_alpha_hash: b_tr.module_alpha_hash,
        before_trace_cert_digest: b_tr.cert_digest,
        after_module_alpha_hash: a_tr.module_alpha_hash,
        after_trace_cert_digest: a_tr.cert_digest,
        preserved_versions: vec![VersionPreservationEntry {
            after_value: av,
            before_value: bv,
            expected_rank: VersionRank::new(0, 0),
        }],
    }
}

fn make_single_fn(
    interner: &mut Interner,
    name: &str,
    param_ty: ZirType,
    extra_fn: bool,
    simplified: bool,
) -> Result<(ZirModule, TraceOrderCert, ValueId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    if extra_fn {
        let (_, r0, p0) = b.begin_function(
            interner.intern("helper_id"),
            &[ParamSpec::typed(None, ZirType::Int)],
            false,
            sp,
        )?;
        b.set_region_results(r0, &[p0[0]])?;
    }
    let (fid, body, p) = b.begin_function(
        interner.intern(name),
        &[ParamSpec::typed(None, param_ty.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let out = if simplified || param_ty != ZirType::Int {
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

#[test]
fn u07_replay_analysis_and_trace_bind_edge_branches() -> TestRes {
    let strict = VerifyPolicy::strict_default();
    let approx = VerifyPolicy::strict_default().allow_float_approx();

    // 1. Wipe == Wipe covers both halves of `root_has_wipe` in replay.rs.
    let wipe_self = EGraphCert::new(
        vec![CertNode::Var(0), CertNode::Unary(CertUnaryOp::Wipe, t(0))],
        t(1),
        t(1),
        vec![],
    );
    assert!(verify_egraph_cert(&wipe_self, &strict)?.root_has_wipe);

    // 2. analysis.rs totality & non-finite branches: Mod(+5), Shr(-1), Add(Inf, x).
    let mod_pos_total = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::from(5)),
            CertNode::Binary(CertBinOp::Mod, t(0), t(1)),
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
    verify_egraph_cert(&mod_pos_total, &strict)?;

    let shr_neg = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::from(-1)),
            CertNode::Binary(CertBinOp::Shr, t(0), t(1)),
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
        verify_egraph_cert(&shr_neg, &strict),
        Err(EGraphVerifyError::TotalityViolation { .. })
    ));

    let inf_compound = EGraphCert::new(
        vec![
            CertNode::ConstF64(CanonF64::new(f64::INFINITY)),
            CertNode::Var(0),
            CertNode::Op {
                tag: 0x1001,
                args: vec![t(0), t(1)],
            },
        ],
        t(2),
        t(2),
        vec![],
    );
    assert!(verify_egraph_cert(&inf_compound, &approx)?.root_is_float);

    // 3. trace_bind.rs: var_sorts Opaque/mismatch, func-count mismatch, param-sort mismatch,
    //    identical-module unmatched cert, and Apply(Direct) frame match.
    let mut interner = Interner::new();
    let (bm, bt, bp) = make_single_fn(&mut interner, "f", ZirType::Int, false, false)?;
    let (am, at, ap) = make_single_fn(&mut interner, "f", ZirType::Int, false, true)?;
    let (am2, at2, ap2) = make_single_fn(&mut interner, "f", ZirType::Int, true, true)?;
    let (am_b, at_b, ap_b) = make_single_fn(&mut interner, "f", ZirType::Bool, false, true)?;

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

    // 3a. Opaque var_sort matches Int param cleanly.
    let opq = base_cert
        .clone()
        .with_var_sorts(vec![(0, CertSort::Opaque)])
        .with_trace_preservation(Some(mk_wit(&bt, &at, bp, ap)));
    verify_egraph_cert_with_trace_order(&opq, &strict, &bm, &bt, &am, &at, &interner)?;

    // 3b. Conflicting var_sort rejected fail-closed.
    let c_vs_bad = EGraphCert::new(vec![CertNode::Var(0)], t(0), t(0), vec![])
        .with_var_sorts(vec![(0, CertSort::Bool)])
        .with_trace_preservation(Some(mk_wit(&at, &at, ap, ap)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(&c_vs_bad, &strict, &am, &at, &am, &at, &interner),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. })
    ));

    // 3c. Function count mismatch & param sort mismatch & identical modules unrelated cert.
    let c_diff_fn = base_cert
        .clone()
        .with_trace_preservation(Some(mk_wit(&bt, &at2, bp, ap2)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(&c_diff_fn, &strict, &bm, &bt, &am2, &at2, &interner),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. })
    ));
    let c_diff_param = base_cert
        .clone()
        .with_trace_preservation(Some(mk_wit(&bt, &at_b, bp, ap_b)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &c_diff_param,
            &strict,
            &bm,
            &bt,
            &am_b,
            &at_b,
            &interner
        ),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. })
    ));
    let c_unmatch = EGraphCert::new(vec![CertNode::ConstInt(Int::from(777))], t(0), t(0), vec![])
        .with_trace_preservation(Some(mk_wit(&bt, &bt, bp, bp)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(&c_unmatch, &strict, &bm, &bt, &bm, &bt, &interner),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. })
    ));

    // 3d. Apply(Direct) frame match: `main() = f(x + 0)` -> `main() = f(x)`!
    let sp = Span::synthetic();
    let mut build_apply_mod =
        |simplified: bool| -> Result<(ZirModule, TraceOrderCert, ValueId), Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            let (f_id, rf, pf) = b.begin_function(
                interner.intern("callee"),
                &[ParamSpec::typed(None, ZirType::Int)],
                false,
                sp,
            )?;
            b.set_region_results(rf, &[pf[0]])?;
            let (mid, rm, pm) = b.begin_function(
                interner.intern("caller"),
                &[ParamSpec::typed(None, ZirType::Int)],
                true,
                sp,
            )?;
            b.set_entry(mid);
            let arg = if simplified {
                pm[0]
            } else {
                let (_, z) = b.emit_const(
                    rm,
                    ConstVal::Int(Int::zero()),
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?;
                b.emit_prim(
                    rm,
                    PrimOp::Add,
                    &[pm[0], z],
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?
                .1
            };
            let (_, call_outs) = b.emit_node(
                rm,
                NodeKind::Apply {
                    target: ApplyTarget::Direct(f_id),
                },
                &[arg],
                &[EdgeFact::typed(ZirType::Int)],
                sp,
            )?;
            b.set_region_results(rm, &call_outs)?;
            let mut m = b.finish();
            m.ddg_ranks = vec![ValueDdgRank::new(
                pm[0],
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, 0),
            )];
            let tr = TraceOrderCert::new(alpha_hash_module(&m, &interner)?, vec![], vec![], vec![]);
            Ok((m, tr, pm[0]))
        };
    let (abm, abt, abp) = build_apply_mod(false)?;
    let (aam, aat, aap) = build_apply_mod(true)?;
    let c_apply = base_cert
        .clone()
        .with_trace_preservation(Some(mk_wit(&abt, &aat, abp, aap)));
    verify_egraph_cert_with_trace_order(&c_apply, &strict, &abm, &abt, &aam, &aat, &interner)?;

    // 4. Remaining analysis.rs sort-mismatch & float-div branches + replay.rs reversed endpoints/congruence.
    let extra_bad_sorts = [
        EGraphCert::new(
            vec![
                CertNode::ConstF64(CanonF64::new(1.0)),
                CertNode::ConstF32(CanonF32::new(1.0)),
                CertNode::Op {
                    tag: 0x1001,
                    args: vec![t(0), t(1)],
                },
            ],
            t(2),
            t(2),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstInt(Int::one()),
                CertNode::Unary(CertUnaryOp::Not, t(0)),
            ],
            t(1),
            t(1),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstBool(true),
                CertNode::Unary(CertUnaryOp::BitNot, t(0)),
            ],
            t(1),
            t(1),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstBool(true),
                CertNode::ConstInt(Int::from(2)),
                CertNode::Binary(CertBinOp::Mod, t(0), t(1)),
            ],
            t(2),
            t(2),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstInt(Int::from(2)),
                CertNode::ConstBool(true),
                CertNode::Binary(CertBinOp::Mod, t(0), t(1)),
            ],
            t(2),
            t(2),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstInt(Int::from(2)),
                CertNode::ConstF64(CanonF64::new(2.0)),
                CertNode::Binary(CertBinOp::Sub, t(0), t(1)),
            ],
            t(2),
            t(2),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstInt(Int::from(2)),
                CertNode::ConstBool(true),
                CertNode::Binary(CertBinOp::Eq, t(0), t(1)),
            ],
            t(2),
            t(2),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstInt(Int::from(2)),
                CertNode::ConstF64(CanonF64::new(2.0)),
                CertNode::Binary(CertBinOp::Lt, t(0), t(1)),
            ],
            t(2),
            t(2),
            vec![],
        ),
    ];
    for c in &extra_bad_sorts {
        assert!(matches!(
            verify_egraph_cert(c, &strict),
            Err(EGraphVerifyError::SortMismatch { .. })
        ));
    }

    // Float Binary::Div exercises analysis.rs is_float totality + c_nonfin=true.
    let fdiv_cert = EGraphCert::new(
        vec![
            CertNode::ConstF64(CanonF64::new(4.0)),
            CertNode::ConstF64(CanonF64::new(2.0)),
            CertNode::Binary(CertBinOp::Div, t(0), t(1)),
        ],
        t(2),
        t(2),
        vec![],
    );
    assert!(verify_egraph_cert(&fdiv_cert, &approx)?.root_is_float);

    // Reversed congruence child proof & reversed endpoint step for replay.rs region coverage.
    let rev_cong = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
            CertNode::Unary(CertUnaryOp::Neg, t(0)),
            CertNode::Unary(CertUnaryOp::Neg, t(2)),
        ],
        t(4),
        t(3),
        vec![
            CertStep {
                lhs: t(2),
                rhs: t(0),
                justification: CertJustification::Rule {
                    rule_id: 1,
                    forward: true,
                    safety: CertRewriteSafety::SecretSafe,
                },
            },
            CertStep {
                lhs: t(3),
                rhs: t(4),
                justification: CertJustification::Congruence {
                    child_proofs: vec![0],
                },
            },
        ],
    );
    verify_egraph_cert(&rev_cong, &strict)?;

    // Changed function with mismatched cert var_sorts hits trace_bind.rs line 434.
    let c_chg_vs = base_cert
        .with_var_sorts(vec![(0, CertSort::Bool)])
        .with_trace_preservation(Some(mk_wit(&bt, &at, bp, ap)));
    assert!(
        verify_egraph_cert_with_trace_order(&c_chg_vs, &strict, &bm, &bt, &am, &at, &interner)
            .is_err()
    );

    // Unlowerable ZIR shapes (F64 Mod, Bool Add, Int TupleMake, 2-result region, Gamma node) hit trace_bind None arms.
    for kind in ["f64_mod", "bool_add", "int_tup", "two_res", "gamma"] {
        let mut b = ModuleBuilder::new();
        let (fid, reg, p) = b.begin_function(
            interner.intern(kind),
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::F64),
                ParamSpec::typed(None, ZirType::Bool),
            ],
            true,
            sp,
        )?;
        b.set_entry(fid);
        match kind {
            "f64_mod" => {
                let (_, o) = b.emit_prim(
                    reg,
                    PrimOp::Mod,
                    &[p[1], p[1]],
                    EdgeFact::typed(ZirType::F64),
                    sp,
                )?;
                b.set_region_results(reg, &[o])?;
            }
            "bool_add" => {
                let (_, o) = b.emit_prim(
                    reg,
                    PrimOp::Add,
                    &[p[2], p[2]],
                    EdgeFact::typed(ZirType::Bool),
                    sp,
                )?;
                b.set_region_results(reg, &[o])?;
            }
            "int_tup" => {
                let (_, o) = b.emit_prim(
                    reg,
                    PrimOp::TupleMake,
                    &[p[0], p[0]],
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?;
                b.set_region_results(reg, &[o])?;
            }
            "two_res" => {
                b.set_region_results(reg, &[p[0], p[0]])?;
            }
            _ => {
                let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(g0, &[p[0]])?;
                let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(g1, &[p[0]])?;
                let (_, go) = b.emit_gamma(
                    reg,
                    p[2],
                    &[],
                    &[g0, g1],
                    &[EdgeFact::typed(ZirType::Int)],
                    sp,
                )?;
                b.set_region_results(reg, &go)?;
            }
        }
        let mut mu = b.finish();
        mu.ddg_ranks = vec![ValueDdgRank::new(
            p[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        )];
        let tu = TraceOrderCert::new(alpha_hash_module(&mu, &interner)?, vec![], vec![], vec![]);
        let cu = EGraphCert::new(vec![CertNode::Var(0)], t(0), t(0), vec![])
            .with_trace_preservation(Some(mk_wit(&tu, &tu, p[0], p[0])));
        assert!(matches!(
            verify_egraph_cert_with_trace_order(&cu, &strict, &mu, &tu, &mu, &tu, &interner),
            Err(EGraphVerifyError::ModuleBindingMismatch { .. })
        ));
    }
    Ok(())
}

#[test]
fn u07_analysis_sort_and_policy_edges() -> TestRes {
    let strict = VerifyPolicy::strict_default();
    // 1. Policy with Opaque required_var_sorts hits analysis.rs:84-86 false branch.
    let mut pol_op = VerifyPolicy::strict_default();
    pol_op.required_var_sorts.push((0, CertSort::Opaque));
    let c_id = EGraphCert::new(vec![CertNode::Var(0)], t(0), t(0), vec![]);
    verify_egraph_cert(&c_id, &pol_op)?;

    // 2. Pass-1 late var conflict: t0 = Var(0), t1 = BitNot(t0) -> Int, t2 = Not(t0) -> Bool.
    let c_late = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Unary(CertUnaryOp::BitNot, t(0)),
            CertNode::Unary(CertUnaryOp::Not, t(0)),
        ],
        t(1),
        t(1),
        vec![],
    );
    assert!(matches!(
        verify_egraph_cert(&c_late, &strict),
        Err(EGraphVerifyError::SortMismatch { .. })
    ));

    // 3. Direct sort mismatches across require_sort, unify_pair, IEEE Op, Exp, and AcMulti.
    let bad_certs = [
        EGraphCert::new(
            vec![
                CertNode::ConstInt(Int::from(1)),
                CertNode::ConstBool(true),
                CertNode::CtSelect {
                    cond: t(0),
                    then_val: t(1),
                    else_val: t(1),
                },
            ],
            t(2),
            t(2),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstBool(true),
                CertNode::ConstInt(Int::from(1)),
                CertNode::CtSelect {
                    cond: t(0),
                    then_val: t(0),
                    else_val: t(1),
                },
            ],
            t(2),
            t(2),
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
                CertNode::ConstInt(Int::from(1)),
                CertNode::Unary(CertUnaryOp::Exp, t(0)),
            ],
            t(1),
            t(1),
            vec![],
        ),
        EGraphCert::new(
            vec![
                CertNode::ConstF64(CanonF64::new(1.0)),
                CertNode::ConstF32(CanonF32::new(1.0)),
                CertNode::Op {
                    tag: 0x1001,
                    args: vec![t(0), t(1)],
                },
            ],
            t(2),
            t(2),
            vec![],
        ),
    ];
    for bc in &bad_certs {
        assert!(matches!(
            verify_egraph_cert(bc, &strict),
            Err(EGraphVerifyError::SortMismatch { .. })
        ));
    }
    Ok(())
}

#[test]
fn u07_trace_bind_extra_edge_branches() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let strict = VerifyPolicy::strict_default();

    // 1. Unchanged identity rewrite x -> x on identical modules hits trace_bind.rs:424!
    let (id_m, id_t, id_p) = make_single_fn(&mut interner, "id_fn", ZirType::Int, false, true)?;
    let c_id = EGraphCert::new(vec![CertNode::Var(0)], t(0), t(0), vec![])
        .with_trace_preservation(Some(mk_wit(&id_t, &id_t, id_p, id_p)));
    verify_egraph_cert_with_trace_order(&c_id, &strict, &id_m, &id_t, &id_m, &id_t, &interner)?;

    // 2. Changed f(x: int, y: int) -> int = (x + 0) -> x with cert var_sorts=[(0, Int), (1, Bool)] hits 365 & 434!
    let mut b_eq = ModuleBuilder::new();
    let (fid_e, reg_e, pe) = b_eq.begin_function(
        interner.intern("add_vs"),
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    b_eq.set_entry(fid_e);
    let (_, z_e) = b_eq.emit_const(
        reg_e,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, add_o) = b_eq.emit_prim(
        reg_e,
        PrimOp::Add,
        &[pe[0], z_e],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b_eq.set_region_results(reg_e, &[add_o])?;
    let mut bm_eq = b_eq.finish();
    bm_eq.ddg_ranks = vec![ValueDdgRank::new(
        pe[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    )];
    let mut a_eq = ModuleBuilder::new();
    let (afid_e, areg_e, ape) = a_eq.begin_function(
        interner.intern("add_vs"),
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    a_eq.set_entry(afid_e);
    a_eq.set_region_results(areg_e, &[ape[0]])?;
    let mut am_eq = a_eq.finish();
    am_eq.ddg_ranks = vec![ValueDdgRank::new(
        ape[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    )];
    let bt_eq = TraceOrderCert::new(
        alpha_hash_module(&bm_eq, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    let at_eq = TraceOrderCert::new(
        alpha_hash_module(&am_eq, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    let c_eq_bad = EGraphCert::new(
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
    .with_var_sorts(vec![(0, CertSort::Int), (1, CertSort::Bool)])
    .with_trace_preservation(Some(mk_wit(&bt_eq, &at_eq, pe[0], ape[0])));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &c_eq_bad, &strict, &bm_eq, &bt_eq, &am_eq, &at_eq, &interner
        ),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. })
    ));

    // 3. Apply frame with changed arg NOT matching cert hits trace_bind.rs:350!
    let mut b_ap = ModuleBuilder::new();
    let (h1, rh1, ph1) = b_ap.begin_function(
        interner.intern("callee_ap"),
        &[ParamSpec::typed(None, ZirType::Int)],
        false,
        sp,
    )?;
    b_ap.set_region_results(rh1, &[ph1[0]])?;
    let (f1, rf1, pf1) = b_ap.begin_function(
        interner.intern("caller_ap"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b_ap.set_entry(f1);
    let (_, c1) = b_ap.emit_const(
        rf1,
        ConstVal::Int(Int::from(7)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, ap1) = b_ap.emit_apply(
        rf1,
        ApplyTarget::Direct(h1),
        &[c1],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    b_ap.set_region_results(rf1, &ap1)?;
    let mut bm_ap = b_ap.finish();
    bm_ap.ddg_ranks = vec![ValueDdgRank::new(
        pf1[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    )];
    let mut am_ap = bm_ap.clone();
    if let Some(cv) = am_ap.consts.get_mut(zed_zir::ConstId(0)) {
        *cv = ConstVal::Int(Int::from(9));
    }
    let bt_ap = TraceOrderCert::new(
        alpha_hash_module(&bm_ap, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    let at_ap = TraceOrderCert::new(
        alpha_hash_module(&am_ap, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    let c_ap = EGraphCert::new(vec![CertNode::Var(0)], t(0), t(0), vec![])
        .with_trace_preservation(Some(mk_wit(&bt_ap, &at_ap, pf1[0], pf1[0])));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &c_ap, &strict, &bm_ap, &bt_ap, &am_ap, &at_ap, &interner
        ),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. })
    ));

    // 4. Impure value, Unit const, mixed-sort prim, float->bool prim, bool->int prim, Rat prim, 0-out node, missing body!
    for kind in [
        "impure",
        "unit_const",
        "mixed_sort",
        "f64_to_bool",
        "bool_to_int",
        "rat_prim",
        "zero_out",
        "missing_body",
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, reg, p) = b.begin_function(
            interner.intern(kind),
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::F64),
                ParamSpec::typed(None, ZirType::Bool),
                ParamSpec::typed(None, ZirType::Rat),
            ],
            true,
            sp,
        )?;
        b.set_entry(fid);
        match kind {
            "impure" => {
                let mut ef = EdgeFact::typed(ZirType::Int);
                ef.purity = Purity::Impure;
                let (_, o) = b.emit_prim(reg, PrimOp::Neg, &[p[0]], ef, sp)?;
                b.set_region_results(reg, &[o])?;
            }
            "unit_const" => {
                let (_, o) =
                    b.emit_const(reg, ConstVal::Unit, EdgeFact::typed(ZirType::Int), sp)?;
                b.set_region_results(reg, &[o])?;
            }
            "mixed_sort" => {
                let (_, o) = b.emit_prim(
                    reg,
                    PrimOp::Add,
                    &[p[0], p[2]],
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?;
                b.set_region_results(reg, &[o])?;
            }
            "f64_to_bool" => {
                let (_, o) = b.emit_prim(
                    reg,
                    PrimOp::Lt,
                    &[p[1], p[1]],
                    EdgeFact::typed(ZirType::Bool),
                    sp,
                )?;
                b.set_region_results(reg, &[o])?;
            }
            "bool_to_int" => {
                let (_, o) = b.emit_prim(
                    reg,
                    PrimOp::Eq,
                    &[p[2], p[2]],
                    EdgeFact::typed(ZirType::Int),
                    sp,
                )?;
                b.set_region_results(reg, &[o])?;
            }
            "rat_prim" => {
                let (_, o) = b.emit_prim(
                    reg,
                    PrimOp::Add,
                    &[p[3], p[3]],
                    EdgeFact::typed(ZirType::Rat),
                    sp,
                )?;
                b.set_region_results(reg, &[o])?;
            }
            "zero_out" => {
                let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(g0, &[])?;
                let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(g1, &[])?;
                let _ = b.emit_gamma(reg, p[2], &[], &[g0, g1], &[], sp)?;
                b.set_region_results(reg, &[p[0]])?;
            }
            _ => {
                b.set_region_results(reg, &[p[0]])?;
            }
        }
        let mut mu = b.finish();
        if kind == "missing_body"
            && let Some(fdef) = mu.funcs.get_mut(fid)
        {
            fdef.body = RegionId(999);
        }
        mu.ddg_ranks = vec![ValueDdgRank::new(
            p[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        )];
        let tu = if kind == "missing_body" {
            TraceOrderCert::new(zed_hash::Digest::ZERO, vec![], vec![], vec![])
        } else {
            TraceOrderCert::new(alpha_hash_module(&mu, &interner)?, vec![], vec![], vec![])
        };
        let cu = EGraphCert::new(vec![CertNode::Var(0)], t(0), t(0), vec![])
            .with_trace_preservation(Some(mk_wit(&tu, &tu, p[0], p[0])));
        assert!(
            verify_egraph_cert_with_trace_order(&cu, &strict, &mu, &tu, &mu, &tu, &interner)
                .is_err()
        );
    }
    Ok(())
}
