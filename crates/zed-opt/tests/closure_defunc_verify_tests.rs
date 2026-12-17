//! Verification, tamper-rejection, and nested control-flow tests for `closure_defunc`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::closure_defunc::{
    ClosureDefuncCert, ClosureDefuncCertEntry, ClosureDefuncCertError, ClosureDefuncConfig,
    DevirtMode, build_closure_defunc_cert, defunctionalize_known_closures,
    verify_closure_defunc_cert,
};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ForkMode, FuncId, JoinMode, ModuleBuilder, NodeId,
    NodeKind, ParBoolOp, ParForkEmitSpec, ParamSpec, PrimOp, RegionId, RegionKind, WorkQuantum,
    ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn fn1_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn build_affine_factory(
    b: &mut ModuleBuilder,
    name: SymId,
    span: Span,
) -> Result<FuncId, Box<dyn Error>> {
    let (fid, rid, p) = b.begin_function(
        name,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        false,
        span,
    )?;
    let (lb, lp) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(int_f()),
            ParamSpec::new(int_f()),
        ],
    )?;
    let (_, m) = b.emit_prim(lb, PrimOp::Mul, &[lp[1], lp[0]], int_f(), span)?;
    let (_, a) = b.emit_prim(lb, PrimOp::Add, &[m, lp[2]], int_f(), span)?;
    b.set_region_results(lb, &[a])?;
    let (_, lv) = b.emit_lambda(rid, lb, 1, 1, &[p[0], p[1]], fn1_f(), span)?;
    b.set_region_results(rid, &[lv])?;
    Ok(fid)
}

#[test]
fn clone_nested_par_bool_par_fork_else_and_cryptosafe_skip() -> TestRes {
    let mut interner = Interner::new();
    let main_sym = interner.intern("main");
    let crypto_sym = interner.intern("secret_fn");
    let err_sym = interner.intern("fail");
    let span = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let mut b = ModuleBuilder::new();
    let (cfid, crid, cp) = b.begin_function(crypto_sym, &[ParamSpec::new(int_f())], false, span)?;
    let (clb, clp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f())])?;
    b.set_region_results(clb, &[clp[0]])?;
    let (_, clv) = b.emit_lambda(crid, clb, 1, 1, &[], fn1_f(), span)?;
    let (_, ccall) = b.emit_apply(crid, ApplyTarget::Indirect, &[clv, cp[0]], &[int_f()], span)?;
    b.set_region_results(crid, &[ccall[0]])?;

    let (mfid, mrid, mp) = b.begin_function(main_sym, &[ParamSpec::new(int_f())], true, span)?;
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f())])?;
    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, bt) = b.emit_const(pb0, ConstVal::Bool(true), bool_f.clone(), span)?;
    b.set_region_results(pb0, &[bt])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, bf) = b.emit_const(pb1, ConstVal::Bool(false), bool_f.clone(), span)?;
    b.set_region_results(pb1, &[bf])?;
    let (_, pb_out) = b.emit_par_bool(
        lb,
        ParBoolOp::And,
        false,
        &[],
        &[pb0, pb1],
        bool_f.clone(),
        span,
    )?;

    let (pf0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    b.set_region_results(pf0, &[lp[0]])?;
    let (pf1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    b.set_region_results(pf1, &[lp[0]])?;
    let _ = b.emit_par_fork(
        lb,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[pf0, pf1],
            branch_quanta: vec![WorkQuantum::default(), WorkQuantum::default()],
            out_facts: &[int_f(), int_f()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        span,
    )?;

    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb, &[lp[0]])?;
    let atom_any = EdgeFact::typed(ZirType::Atom(None));
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_any.clone())])?;
    b.set_region_results(eh, &[lp[0]])?;
    let (ed, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_any)])?;
    b.set_region_results(ed, &[lp[0]])?;
    let (_, eout) = b.emit_else_handle(
        lb,
        eb,
        &[ElseArm {
            atom: err_sym,
            handler: eh,
        }],
        Some(ed),
        &[],
        &[int_f()],
        span,
    )?;

    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb0, &[eout[0]])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb1, &[lp[0]])?;
    let (_, gout) = b.emit_gamma(lb, pb_out, &[], &[gb0, gb1], &[int_f()], span)?;

    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])?;
    let (_, tf) = b.emit_const(tb, ConstVal::Bool(false), bool_f, span)?;
    b.set_region_results(tb, &[tf, tp[0]])?;
    let (_, tout) = b.emit_theta(lb, tb, &[gout[0]], &[int_f()], span)?;

    b.set_region_results(lb, &[tout[0]])?;
    let (_, lam_v) = b.emit_lambda(mrid, lb, 1, 1, &[], fn1_f(), span)?;
    let (_, mcall) = b.emit_apply(
        mrid,
        ApplyTarget::Indirect,
        &[lam_v, mp[0]],
        &[int_f()],
        span,
    )?;
    b.set_region_results(mrid, &[mcall[0]])?;
    b.set_entry(mfid);
    let mut m = b.finish();
    m.cryptosafe_funcs.push(cfid);

    let res = defunctionalize_known_closures(&mut m, &interner, &ClosureDefuncConfig::release())?;
    assert_eq!(res.stats.direct_calls_devirtualized, 1);
    let audit = res.audit.ok_or("missing audit")?;
    assert_eq!(audit.cryptosafe_checked, 1);
    assert_eq!(audit.indirect_before, 2);
    assert_eq!(audit.indirect_after, 1);
    Ok(())
}

#[test]
fn certificate_tamper_negative_controls_fail_closed() -> TestRes {
    let mut interner = Interner::new();
    let fac_sym = interner.intern("fac");
    let main_sym = interner.intern("main");
    let crypto_sym = interner.intern("sec");
    let span = Span::synthetic();

    let mut b = ModuleBuilder::new();
    let fac_fid = build_affine_factory(&mut b, fac_sym, span)?;
    let (cfid, crid, cp) = b.begin_function(crypto_sym, &[ParamSpec::new(int_f())], false, span)?;
    b.set_region_results(crid, &[cp[0]])?;

    let (mfid, mrid, mp) = b.begin_function(main_sym, &[ParamSpec::new(int_f())], true, span)?;
    let (_, c2) = b.emit_const(mrid, ConstVal::Int(Int::from(2)), int_f(), span)?;
    let (_, c3) = b.emit_const(mrid, ConstVal::Int(Int::from(3)), int_f(), span)?;
    let (_, f) = b.emit_apply(
        mrid,
        ApplyTarget::Direct(fac_fid),
        &[c2, c3],
        &[fn1_f()],
        span,
    )?;
    let (_, out) = b.emit_apply(
        mrid,
        ApplyTarget::Indirect,
        &[f[0], mp[0]],
        &[int_f()],
        span,
    )?;
    b.set_region_results(mrid, &[out[0]])?;
    b.set_entry(mfid);
    let mut before = b.finish();
    before.cryptosafe_funcs.push(cfid);

    let mut after = before.clone();
    let res =
        defunctionalize_known_closures(&mut after, &interner, &ClosureDefuncConfig::release())?;
    let cert = res.cert.ok_or("missing cert")?;

    let mut bad = cert.clone();
    bad.before_hash = Digest([0xAA; 32]);
    assert!(matches!(
        verify_closure_defunc_cert(&before, &after, &interner, &bad),
        Err(ClosureDefuncCertError::BeforeHashMismatch)
    ));

    let mut bad = cert.clone();
    bad.after_hash = Digest([0xBB; 32]);
    assert!(matches!(
        verify_closure_defunc_cert(&before, &after, &interner, &bad),
        Err(ClosureDefuncCertError::AfterHashMismatch)
    ));

    let mut bad = cert.clone();
    bad.cert_digest = Digest([0xCC; 32]);
    assert!(matches!(
        verify_closure_defunc_cert(&before, &after, &interner, &bad),
        Err(ClosureDefuncCertError::DigestMismatch)
    ));

    let mut bad_after = after.clone();
    bad_after.cryptosafe_funcs.clear();
    let c_cs = build_closure_defunc_cert(&before, &bad_after, &interner, cert.entries.clone())?;
    assert!(matches!(
        verify_closure_defunc_cert(&before, &bad_after, &interner, &c_cs),
        Err(ClosureDefuncCertError::CryptosafeViolation { .. })
    ));

    let bad_entries: Vec<ClosureDefuncCertEntry> = vec![
        {
            let mut e = cert.entries[0].clone();
            e.apply_nid = NodeId(9999);
            e
        },
        {
            let mut e = cert.entries[0].clone();
            e.apply_nid = NodeId(0);
            e
        },
        {
            let mut e = cert.entries[0].clone();
            e.mode = DevirtMode::Switch(1);
            e
        },
        {
            let mut e = cert.entries[0].clone();
            e.capture_counts.push(0);
            e
        },
        {
            let mut e = cert.entries[0].clone();
            e.source_lambdas[0] = NodeId(9999);
            e
        },
        {
            let mut e = cert.entries[0].clone();
            e.capture_counts[0] = 99;
            e
        },
        {
            let mut e = cert.entries[0].clone();
            e.specialized_funcs[0] = FuncId(9999);
            e
        },
        {
            let mut e = cert.entries[0].clone();
            e.specialized_funcs[0] = mfid;
            e
        },
    ];
    for entry in bad_entries {
        let c = build_closure_defunc_cert(&before, &after, &interner, vec![entry])?;
        assert!(matches!(
            verify_closure_defunc_cert(&before, &after, &interner, &c),
            Err(ClosureDefuncCertError::InvalidEntry { .. })
        ));
    }

    let _ = ClosureDefuncCert {
        before_hash: cert.before_hash,
        after_hash: cert.after_hash,
        entries: Vec::new(),
        cert_digest: Hasher::new(Domain::Zir).finish(),
    };
    Ok(())
}

#[test]
fn verifier_error_branches_and_structural_cryptosafe_mismatch() -> TestRes {
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let s_sec = interner.intern("sec");
    let s_help = interner.intern("helper");
    let s_main = interner.intern("main");

    let mut b = ModuleBuilder::new();
    let (cfid, crid, cp) = b.begin_function(s_sec, &[ParamSpec::new(int_f())], false, span)?;
    let (clb, clp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f())])?;
    b.set_region_results(clb, &[clp[0]])?;
    let (c_lam_nid, clv) = b.emit_lambda(crid, clb, 1, 1, &[], fn1_f(), span)?;
    let (c_app_nid, c_out) =
        b.emit_apply(crid, ApplyTarget::Indirect, &[clv, cp[0]], &[int_f()], span)?;
    b.set_region_results(crid, &[c_out[0]])?;

    // Non-exported helper with 2 params (arity mismatch vs 1-param lambda).
    let (hfid, hrid, hp) = b.begin_function(
        s_help,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        false,
        span,
    )?;
    b.set_region_results(hrid, &[hp[0]])?;

    let (mfid, mrid, mp) = b.begin_function(s_main, &[ParamSpec::new(int_f())], true, span)?;
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f())])?;
    b.set_region_results(lb, &[lp[0]])?;
    let (_, lv) = b.emit_lambda(mrid, lb, 1, 1, &[], fn1_f(), span)?;
    let (_, mout) = b.emit_apply(mrid, ApplyTarget::Indirect, &[lv, mp[0]], &[int_f()], span)?;
    b.set_region_results(mrid, &[mout[0]])?;
    b.set_entry(mfid);
    let mut before = b.finish();
    before.cryptosafe_funcs.push(cfid);

    let mut after = before.clone();
    let res =
        defunctionalize_known_closures(&mut after, &interner, &ClosureDefuncConfig::release())?;
    let cert = res.cert.ok_or("missing cert")?;
    let base_entry = cert.entries[0].clone();

    // 1. apply_nid in @cryptosafe region
    let mut e1 = base_entry.clone();
    e1.apply_nid = c_app_nid;
    let c1 = build_closure_defunc_cert(&before, &after, &interner, vec![e1])?;
    assert!(matches!(
        verify_closure_defunc_cert(&before, &after, &interner, &c1),
        Err(ClosureDefuncCertError::InvalidEntry { .. })
    ));

    // 2. source_lambda in @cryptosafe region
    let mut e2 = base_entry.clone();
    e2.source_lambdas[0] = c_lam_nid;
    let c2 = build_closure_defunc_cert(&before, &after, &interner, vec![e2])?;
    assert!(matches!(
        verify_closure_defunc_cert(&before, &after, &interner, &c2),
        Err(ClosureDefuncCertError::InvalidEntry { .. })
    ));

    // 3. source_lambda is not NodeKind::Lambda (c_app_nid is Apply, not Lambda, or main's Apply)
    let mut e3 = base_entry.clone();
    e3.source_lambdas[0] = base_entry.apply_nid;
    let c3 = build_closure_defunc_cert(&before, &after, &interner, vec![e3])?;
    assert!(matches!(
        verify_closure_defunc_cert(&before, &after, &interner, &c3),
        Err(ClosureDefuncCertError::InvalidEntry { .. })
    ));

    // 4. specialized_func arity mismatch (hfid has 2 params, lambda has 1 param + 0 caps)
    let mut e4 = base_entry.clone();
    e4.specialized_funcs[0] = hfid;
    let c4 = build_closure_defunc_cert(&before, &after, &interner, vec![e4])?;
    assert!(matches!(
        verify_closure_defunc_cert(&before, &after, &interner, &c4),
        Err(ClosureDefuncCertError::InvalidEntry { .. })
    ));

    // 5. IndirectCountNotReduced: keep a second indirect call in `after` so indirect_after >= indirect_before
    let mut b_un = ModuleBuilder::new();
    let (u_cfid, u_crid, u_cp) =
        b_un.begin_function(s_sec, &[ParamSpec::new(int_f())], false, span)?;
    let (u_clb, u_clp) = b_un.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f())])?;
    b_un.set_region_results(u_clb, &[u_clp[0]])?;
    let (_, u_clv) = b_un.emit_lambda(u_crid, u_clb, 1, 1, &[], fn1_f(), span)?;
    let (_, u_cout) = b_un.emit_apply(
        u_crid,
        ApplyTarget::Indirect,
        &[u_clv, u_cp[0]],
        &[int_f()],
        span,
    )?;
    b_un.set_region_results(u_crid, &[u_cout[0]])?;
    let (_, u_hrid, u_hp) = b_un.begin_function(
        s_help,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        false,
        span,
    )?;
    b_un.set_region_results(u_hrid, &[u_hp[0]])?;
    let (u_mfid, u_mrid, u_mp) =
        b_un.begin_function(s_main, &[ParamSpec::new(int_f())], true, span)?;
    let (u_lb, u_lp) = b_un.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f())])?;
    b_un.set_region_results(u_lb, &[u_lp[0]])?;
    let (_, u_lv) = b_un.emit_lambda(u_mrid, u_lb, 1, 1, &[], fn1_f(), span)?;
    let (_, u_mout) = b_un.emit_apply(
        u_mrid,
        ApplyTarget::Indirect,
        &[u_lv, u_mp[0]],
        &[int_f()],
        span,
    )?;
    b_un.set_region_results(u_mrid, &[u_mout[0]])?;
    let s_spec = interner.intern("spec_dup");
    let (u_sfid, u_srid, u_sp) =
        b_un.begin_function(s_spec, &[ParamSpec::new(int_f())], false, span)?;
    b_un.set_region_results(u_srid, &[u_sp[0]])?;
    b_un.set_entry(u_mfid);
    let mut after_unreduced = b_un.finish();
    after_unreduced.cryptosafe_funcs.push(u_cfid);
    let mut e5 = base_entry.clone();
    e5.specialized_funcs[0] = u_sfid;
    let c5 = build_closure_defunc_cert(&before, &after_unreduced, &interner, vec![e5])?;
    assert!(matches!(
        verify_closure_defunc_cert(&before, &after_unreduced, &interner, &c5),
        Err(ClosureDefuncCertError::IndirectCountNotReduced { .. })
    ));

    // 6. Structural @cryptosafe mutation: change @cryptosafe ApplyTarget::Indirect -> Direct
    let mut bad_crypto = after.clone();
    let cbody = bad_crypto.funcs.get(cfid).ok_or("cf")?.body;
    let cnodes = bad_crypto.regions.get(cbody).ok_or("cr")?.nodes.clone();
    for nid in cnodes {
        if let Some(n) = bad_crypto.nodes.get_mut(nid)
            && matches!(
                n.kind,
                NodeKind::Apply {
                    target: ApplyTarget::Indirect
                }
            )
        {
            n.kind = NodeKind::Apply {
                target: ApplyTarget::Direct(hfid),
            };
        }
    }
    let c6 = build_closure_defunc_cert(&before, &bad_crypto, &interner, cert.entries.clone())?;
    assert!(matches!(
        verify_closure_defunc_cert(&before, &bad_crypto, &interner, &c6),
        Err(ClosureDefuncCertError::CryptosafeViolation { .. })
    ));

    let mut bad_mod = ZirModule::new();
    bad_mod.entry = Some(FuncId(99));
    assert!(matches!(
        verify_closure_defunc_cert(&bad_mod, &after, &interner, &cert),
        Err(ClosureDefuncCertError::InvalidZir(_))
    ));
    assert!(matches!(
        verify_closure_defunc_cert(&before, &bad_mod, &interner, &cert),
        Err(ClosureDefuncCertError::InvalidZir(_))
    ));
    let _ = (NodeId(0), RegionId(0));
    Ok(())
}
