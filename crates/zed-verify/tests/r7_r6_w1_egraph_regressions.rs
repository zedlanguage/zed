//! Regressions for `R7-R6-U1` (`zed-verify::egraph_verify`):
//! - Strictly `O(N)` AC flattened digests for linear `Add` chains and shared SSA DAGs.
//! - `@cryptosafe` function parameter secret-taint enforcement even when `cert.secret_vars` is empty.
//! - Fail-closed rejection of dead unreferenced `region.nodes` (`Apply`, `Div`).
//! - Non-vacuous isolated `M05` (Apply result-sort) and `M06` (Apply arg-sort) regressions.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_verify::egraph_verify::{
    CertAcOp, CertJustification, CertNode, CertRewriteSafety, CertSort, CertStep, CertTermId,
    EGraphCert, EGraphVerifyError, TraceOrderPreservationWitness, VerifyPolicy,
    VersionPreservationEntry, verify_egraph_cert_with_trace_order,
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

fn finish_ranked(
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

fn build_shared_dag_mod(
    interner: &mut Interner,
    depth: usize,
    add_zero: bool,
) -> Result<(ZirModule, TraceOrderCert, ValueId), Box<dyn Error>> {
    let (mut b, sp, int_f) = (
        ModuleBuilder::new(),
        Span::synthetic(),
        EdgeFact::typed(ZirType::Int),
    );
    let ps = [ParamSpec::new(int_f.clone())];
    let (_, rb, pb) = b.begin_function(interner.intern("shared_dag"), &ps, false, sp)?;
    let mut cur = pb[0];
    for _ in 0..depth {
        cur = b
            .emit_prim(rb, PrimOp::Add, &[cur, cur], int_f.clone(), sp)?
            .1;
    }
    b.set_region_results(rb, &[cur])?;
    let (m, rm, pm) = b.begin_function(interner.intern("main"), &ps, true, sp)?;
    b.set_entry(m);
    let out = if add_zero {
        let z = b
            .emit_const(rm, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
            .1;
        b.emit_prim(rm, PrimOp::Add, &[pm[0], z], int_f, sp)?.1
    } else {
        pm[0]
    };
    b.set_region_results(rm, &[out])?;
    finish_ranked(b, interner, pm[0])
}

#[test]
fn u1_r6_flat_ac_digest_handles_shared_ssa_dag_and_linear_chain_without_blowup() -> TestRes {
    let (mut interner, sp, int_f) = (
        Interner::new(),
        Span::synthetic(),
        EdgeFact::typed(ZirType::Int),
    );
    // Depth 24 shared SSA DAG (`2^24 = 16M` leaves if naively materialized) lowers in O(24)!
    let (bm, bt, bp) = build_shared_dag_mod(&mut interner, 24, true)?;
    let (am, at, ap) = build_shared_dag_mod(&mut interner, 24, false)?;
    let cert = add_zero_cert(&bt, bp, &at, ap);
    let rep = verify_egraph_cert_with_trace_order(
        &cert,
        &VerifyPolicy::strict_default(),
        &bm,
        &bt,
        &am,
        &at,
        &interner,
    )?;
    assert_eq!(rep.grade, Grade::Proved);

    // Positive control: ZIR `(x + y) + z` binds to flattened 3-ary `AcMulti(Add, [x, y, z])`.
    let mut b3 = ModuleBuilder::new();
    let ps = [
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(int_f.clone()),
    ];
    let (f3, r3, p3) = b3.begin_function(interner.intern("sum3"), &ps, true, sp)?;
    b3.set_entry(f3);
    let xy = b3
        .emit_prim(r3, PrimOp::Add, &[p3[0], p3[1]], int_f.clone(), sp)?
        .1;
    let xyz = b3.emit_prim(r3, PrimOp::Add, &[xy, p3[2]], int_f, sp)?.1;
    b3.set_region_results(r3, &[xyz])?;
    let (m3, t3, v3) = finish_ranked(b3, &interner, p3[0])?;
    let c3 = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Var(1),
            CertNode::Var(2),
            CertNode::AcMulti(CertAcOp::Add, vec![t(2), t(0), t(1)]),
        ],
        t(3),
        t(3),
        vec![],
    )
    .with_trace_preservation(Some(make_witness(&t3, v3, &t3, v3)));
    assert_eq!(
        verify_egraph_cert_with_trace_order(
            &c3,
            &VerifyPolicy::strict_default(),
            &m3,
            &t3,
            &m3,
            &t3,
            &interner
        )?
        .grade,
        Grade::Proved
    );
    Ok(())
}

fn build_cryptosafe_mod(
    interner: &mut Interner,
    op: Option<PrimOp>,
    return_param: bool,
) -> Result<(ZirModule, TraceOrderCert, ValueId), Box<dyn Error>> {
    let (mut b, sp, int_f) = (
        ModuleBuilder::new(),
        Span::synthetic(),
        EdgeFact::typed(ZirType::Int),
    );
    let (fid, body, ps) = b.begin_function(
        interner.intern("cs_fn"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    b.record_cryptosafe(fid);
    let out = if return_param {
        ps[0]
    } else {
        let z = b
            .emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
            .1;
        match op {
            Some(p) => b.emit_prim(body, p, &[ps[0], z], int_f, sp)?.1,
            None => z,
        }
    };
    b.set_region_results(body, &[out])?;
    finish_ranked(b, interner, ps[0])
}

#[test]
fn u1_r6_cryptosafe_func_enforces_secret_taint_without_cert_secret_vars() -> TestRes {
    let mut interner = Interner::new();
    let (bm_mul, bt_mul, bp_mul) = build_cryptosafe_mod(&mut interner, Some(PrimOp::Mul), false)?;
    let (am_zero, at_zero, ap_zero) = build_cryptosafe_mod(&mut interner, None, false)?;
    // Untrusted cert omits `secret_vars` and applies `PublicOnly` rule 3 (`k * 0 -> 0`).
    let mul_zero_cert = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Mul, vec![t(0), t(1)]),
        ],
        t(2),
        t(1),
        vec![CertStep {
            lhs: t(2),
            rhs: t(1),
            justification: CertJustification::Rule {
                rule_id: 3,
                forward: true,
                safety: CertRewriteSafety::PublicOnly,
            },
        }],
    )
    .with_trace_preservation(Some(make_witness(&bt_mul, bp_mul, &at_zero, ap_zero)));
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &mul_zero_cert,
            &VerifyPolicy::strict_default(),
            &bm_mul,
            &bt_mul,
            &am_zero,
            &at_zero,
            &interner
        ),
        Err(EGraphVerifyError::SecretViolation { .. })
    ));

    // Positive control: `SecretSafe` rule 1 (`k + 0 -> k`) on `@cryptosafe` passes.
    let (bm_add, bt_add, bp_add) = build_cryptosafe_mod(&mut interner, Some(PrimOp::Add), false)?;
    let (am_id, at_id, ap_id) = build_cryptosafe_mod(&mut interner, None, true)?;
    let ok_cert = add_zero_cert(&bt_add, bp_add, &at_id, ap_id);
    assert_eq!(
        verify_egraph_cert_with_trace_order(
            &ok_cert,
            &VerifyPolicy::strict_default(),
            &bm_add,
            &bt_add,
            &am_id,
            &at_id,
            &interner
        )?
        .grade,
        Grade::Proved
    );
    Ok(())
}

#[test]
fn u1_r6_dead_unreferenced_region_nodes_fail_closed() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let build_mod = |interner: &mut Interner, with_add_zero: bool, dead_kind: u8| {
        let mut b = ModuleBuilder::new();
        let (h, rh, ph) = b.begin_function(
            interner.intern("helper"),
            &[ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;
        b.set_region_results(rh, &[ph[0]])?;
        let (m, rm, pm) = b.begin_function(
            interner.intern("main"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp,
        )?;
        b.set_entry(m);
        if dead_kind == 1 {
            let _ = b.emit_apply(
                rm,
                ApplyTarget::Direct(h),
                &[pm[0]],
                std::slice::from_ref(&int_f),
                sp,
            )?;
        } else if dead_kind == 2 {
            let three = b
                .emit_const(rm, ConstVal::Int(Int::from(3)), int_f.clone(), sp)?
                .1;
            let _ = b.emit_prim(rm, PrimOp::Div, &[pm[0], three], int_f.clone(), sp)?;
        }
        let out = if with_add_zero {
            let z = b
                .emit_const(rm, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
                .1;
            b.emit_prim(rm, PrimOp::Add, &[pm[0], z], int_f.clone(), sp)?
                .1
        } else {
            pm[0]
        };
        b.set_region_results(rm, &[out])?;
        finish_ranked(b, interner, pm[0])
    };
    let (bm, bt, bp) = build_mod(&mut interner, true, 0)?;
    for dead_kind in [1u8, 2u8] {
        let (am, at, ap) = build_mod(&mut interner, false, dead_kind)?;
        let cert = add_zero_cert(&bt, bp, &at, ap);
        assert!(matches!(
            verify_egraph_cert_with_trace_order(
                &cert,
                &VerifyPolicy::strict_default(),
                &bm,
                &bt,
                &am,
                &at,
                &interner
            ),
            Err(EGraphVerifyError::ModuleBindingMismatch { .. })
        ));
    }
    Ok(())
}

fn build_isolated_apply_sort_mod(
    interner: &mut Interner,
    with_add_zero: bool,
    corrupt_result: bool,
    corrupt_arg: bool,
) -> Result<(ZirModule, TraceOrderCert, ValueId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b.begin_function(
        interner.intern("f0"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    b.set_region_results(r0, &[p0[0]])?;
    let g_param = if corrupt_arg { &f64_f } else { &int_f };
    let g_ret = if corrupt_result { &f64_f } else { &int_f };
    let (_, rg, pg) = b.begin_function(
        interner.intern("unchanged_g"),
        &[ParamSpec::new(g_param.clone())],
        false,
        sp,
    )?;
    let (_, gv) = b.emit_apply(
        rg,
        ApplyTarget::Direct(f0),
        &[pg[0]],
        std::slice::from_ref(g_ret),
        sp,
    )?;
    b.set_region_results(rg, &[gv[0]])?;
    let (m, rm, pm) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(m);
    let out = if with_add_zero {
        let z = b
            .emit_const(rm, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
            .1;
        b.emit_prim(rm, PrimOp::Add, &[pm[0], z], int_f, sp)?.1
    } else {
        pm[0]
    };
    b.set_region_results(rm, &[out])?;
    finish_ranked(b, interner, pm[0])
}

#[test]
fn u1_r6_non_vacuous_isolated_m05_and_m06_direct_apply_sort_killers() -> TestRes {
    let mut interner = Interner::new();
    let strict = VerifyPolicy::strict_default();
    // Positive control: valid unchanged helper `unchanged_g` passes.
    let (bm_ok, bt_ok, bp_ok) = build_isolated_apply_sort_mod(&mut interner, true, false, false)?;
    let (am_ok, at_ok, ap_ok) = build_isolated_apply_sort_mod(&mut interner, false, false, false)?;
    let c_ok = add_zero_cert(&bt_ok, bp_ok, &at_ok, ap_ok);
    assert_eq!(
        verify_egraph_cert_with_trace_order(
            &c_ok, &strict, &bm_ok, &bt_ok, &am_ok, &at_ok, &interner
        )?
        .grade,
        Grade::Proved
    );

    // Isolated M05 killer: BOTH bm & am share identical corrupted result sort (`F64 != Int`)
    // on `unchanged_g` while arg sorts match (`Int == Int`).
    let (bm5, bt5, bp5) = build_isolated_apply_sort_mod(&mut interner, true, true, false)?;
    let (am5, at5, ap5) = build_isolated_apply_sort_mod(&mut interner, false, true, false)?;
    let c5 = add_zero_cert(&bt5, bp5, &at5, ap5);
    assert!(matches!(
        verify_egraph_cert_with_trace_order(&c5, &strict, &bm5, &bt5, &am5, &at5, &interner),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. })
    ));

    // Isolated M06 killer: BOTH bm & am share identical corrupted arg sort (`F64 != Int`)
    // on `unchanged_g` while result sort matches (`Int == Int`).
    let (bm6, bt6, bp6) = build_isolated_apply_sort_mod(&mut interner, true, false, true)?;
    let (am6, at6, ap6) = build_isolated_apply_sort_mod(&mut interner, false, false, true)?;
    let c6 = add_zero_cert(&bt6, bp6, &at6, ap6);
    assert!(matches!(
        verify_egraph_cert_with_trace_order(&c6, &strict, &bm6, &bt6, &am6, &at6, &interner),
        Err(EGraphVerifyError::ModuleBindingMismatch { .. })
    ));
    Ok(())
}

#[test]
fn u1_r6_bound_cache_hits_and_dead_const_vs_prim_coverage() -> TestRes {
    let (mut interner, sp) = (Interner::new(), Span::synthetic());
    let (int_f, bool_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let mut mk = |add_zero: bool| -> Result<(ZirModule, TraceOrderCert, ValueId), Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (mut first_p, ip, bp) = (
            ValueId(0),
            [ParamSpec::new(int_f.clone())],
            [ParamSpec::new(bool_f.clone())],
        );
        for name in ["h_bool_0", "h_bool_1"] {
            let (_, rb, pb) = b.begin_function(interner.intern(name), &bp, false, sp)?;
            b.set_region_results(rb, &[pb[0]])?;
        }
        for (i, name) in ["f_int_0", "f_int_1"].iter().enumerate() {
            let (fid, r, p) = b.begin_function(interner.intern(name), &ip, i == 0, sp)?;
            if i == 0 {
                b.set_entry(fid);
                first_p = p[0];
            }
            let z = b
                .emit_const(r, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
                .1;
            let _ = b.emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)?;
            let _ = b.emit_const(
                r,
                ConstVal::F64(CanonF64::new(1.0)),
                EdgeFact::typed(ZirType::F64),
                sp,
            )?;
            let _ = b.emit_const(
                r,
                ConstVal::F32(CanonF32::new(1.0)),
                EdgeFact::typed(ZirType::F32),
                sp,
            )?;
            let _ = b.emit_const(
                r,
                ConstVal::Rat(Rat::new(Int::one(), Int::from(2))?),
                EdgeFact::typed(ZirType::Rat),
                sp,
            )?;
            let out = if add_zero {
                b.emit_prim(r, PrimOp::Add, &[p[0], z], int_f.clone(), sp)?
                    .1
            } else {
                p[0]
            };
            b.set_region_results(r, &[out])?;
        }
        finish_ranked(b, &interner, first_p)
    };
    let (bm, bt, bp) = mk(true)?;
    let (am, at, ap) = mk(false)?;
    let strict = VerifyPolicy::strict_default();
    let cert_add = add_zero_cert(&bt, bp, &at, ap);
    assert_eq!(
        verify_egraph_cert_with_trace_order(&cert_add, &strict, &bm, &bt, &am, &at, &interner)?
            .grade,
        Grade::Proved
    );
    let cert_id = EGraphCert::new(vec![CertNode::Var(0)], t(0), t(0), vec![])
        .with_var_sorts(vec![(0, CertSort::Int)])
        .with_trace_preservation(Some(make_witness(&at, ap, &at, ap)));
    assert_eq!(
        verify_egraph_cert_with_trace_order(&cert_id, &strict, &am, &at, &am, &at, &interner)?
            .grade,
        Grade::Proved
    );
    Ok(())
}
