//! End-to-end certifying pass tests for `inline_small_helpers_certified` and
//! `sroa_loop_records_certified`, verifying emitted certificates with the
//! independent `zed-verify` checkers.

use zed_intern::Interner;
use zed_opt::{InlineSmallConfig, inline_small_helpers_certified, sroa_loop_records_certified};
use zed_span::Span;
use zed_verify::{
    decode_inline_cert, decode_sroa_cert, encode_inline_cert, encode_sroa_cert, verify_inline_cert,
    verify_sroa_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn build_inline_fixture(
    interner: &mut Interner,
    with_union_atom: bool,
    cryptosafe_mismatch: bool,
) -> Result<ZirModule, Box<dyn std::error::Error>> {
    let mut b = ModuleBuilder::new();
    let f_add = interner.intern("add_one");
    let f_main = interner.intern("main");
    let px = interner.intern("x");
    let p0 = interner.intern("a");
    let err_atom = interner.intern("div_zero");
    let ret_ty = if with_union_atom {
        ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(err_atom))])
    } else {
        ZirType::Int
    };

    let (callee_fid, callee_reg, c_params) = b.begin_function(
        f_add,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        false,
        sp(),
    )?;
    let (_, one) = b.emit_const(
        callee_reg,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, sum) = b.emit_prim(
        callee_reg,
        PrimOp::Add,
        &[c_params[0], one],
        EdgeFact::typed(ret_ty.clone()),
        sp(),
    )?;
    b.set_region_results(callee_reg, &[sum])?;

    let (caller_fid, caller_reg, m_params) = b.begin_function(
        f_main,
        &[ParamSpec {
            name: Some(p0),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        true,
        sp(),
    )?;
    // Add a few padding ops in caller so 1.35x growth bound is satisfied.
    let (_, c2) = b.emit_const(
        caller_reg,
        ConstVal::Int(2i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, s1) = b.emit_prim(
        caller_reg,
        PrimOp::Add,
        &[m_params[0], c2],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, s2) = b.emit_prim(
        caller_reg,
        PrimOp::Add,
        &[s1, c2],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, s3) = b.emit_prim(
        caller_reg,
        PrimOp::Add,
        &[s2, c2],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, call_outs) = b.emit_apply(
        caller_reg,
        ApplyTarget::Direct(callee_fid),
        &[s3],
        &[EdgeFact::typed(ret_ty)],
        sp(),
    )?;
    let (_, res) = b.emit_prim(
        caller_reg,
        PrimOp::Add,
        &[call_outs[0], c2],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(caller_reg, &[res])?;
    if cryptosafe_mismatch {
        b.record_cryptosafe(caller_fid);
    }
    let mut m = b.finish();
    m.entry = Some(caller_fid);
    let _ = callee_fid;
    Ok(m)
}

#[test]
fn inline_small_helpers_certified_emits_verified_cert_and_roundtrips() -> TestRes {
    let mut interner = Interner::new();
    let before = build_inline_fixture(&mut interner, true, false)?;
    let mut after = before.clone();
    let cfg = InlineSmallConfig::default();

    zed_zir::validate_module(&before)?;
    let (stats, cert) = inline_small_helpers_certified(&mut after, &cfg, &interner);
    assert_eq!(stats.inlined_calls, 1);
    let cert = cert.ok_or("expected InlineCert")?;
    assert_eq!(cert.sites.len(), 1);
    assert_eq!(cert.sites[0].preserved_failure_atoms.len(), 1);

    let report = verify_inline_cert(&before, &after, &cert, &interner)?;
    assert_eq!(report.sites_verified, 1);

    let bytes = encode_inline_cert(&cert);
    let decoded = decode_inline_cert(&bytes)?;
    assert_eq!(decoded, cert);
    verify_inline_cert(&before, &after, &decoded, &interner)?;
    Ok(())
}

#[test]
fn inline_small_helpers_certified_skips_ineligible_and_invalid_modules() -> TestRes {
    let mut interner = Interner::new();
    let cfg = InlineSmallConfig::default();

    // Empty module.
    let mut empty = ZirModule::new();
    let (st, cert) = inline_small_helpers_certified(&mut empty, &cfg, &interner);
    assert_eq!(st.inlined_calls, 0);
    assert!(cert.is_none());

    // Invalid module.
    let mut bad = build_inline_fixture(&mut interner, false, false)?;
    bad.entry = Some(FuncId(999));
    let (st, cert) = inline_small_helpers_certified(&mut bad, &cfg, &interner);
    assert_eq!(st.inlined_calls, 0);
    assert!(cert.is_none());

    // Cryptosafe mismatch -> skipped cleanly.
    let mut cs_mod = build_inline_fixture(&mut interner, false, true)?;
    let (st, cert) = inline_small_helpers_certified(&mut cs_mod, &cfg, &interner);
    assert_eq!(st.inlined_calls, 0);
    assert!(cert.is_none());

    // max_callee_nodes = 1 -> callee has 2 nodes, skipped.
    let small_cfg = InlineSmallConfig {
        max_callee_nodes: 1,
        ..InlineSmallConfig::default()
    };
    let mut m_cap = build_inline_fixture(&mut interner, false, false)?;
    let (st, cert) = inline_small_helpers_certified(&mut m_cap, &small_cfg, &interner);
    assert_eq!(st.inlined_calls, 0);
    assert!(cert.is_none());

    // Tiny caller where inlining exceeds 1.35x growth cap -> skipped.
    let mut b = ModuleBuilder::new();
    let f1 = interner.intern("cal");
    let f2 = interner.intern("top");
    let p = interner.intern("x");
    let (cf, cr, cp) = b.begin_function(
        f1,
        &[ParamSpec {
            name: Some(p),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        false,
        sp(),
    )?;
    let (_, c1) = b.emit_const(
        cr,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, c2) = b.emit_prim(
        cr,
        PrimOp::Add,
        &[cp[0], c1],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, c3) = b.emit_prim(
        cr,
        PrimOp::Add,
        &[c2, c1],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(cr, &[c3])?;
    let (mf, mr, mp) = b.begin_function(
        f2,
        &[ParamSpec {
            name: Some(p),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        true,
        sp(),
    )?;
    let (_, outs) = b.emit_apply(
        mr,
        ApplyTarget::Direct(cf),
        &[mp[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    b.set_region_results(mr, &[outs[0]])?;
    let mut tiny = b.finish();
    tiny.entry = Some(mf);
    let (st, cert) = inline_small_helpers_certified(&mut tiny, &cfg, &interner);
    assert_eq!(st.inlined_calls, 0);
    assert!(cert.is_none());
    Ok(())
}

#[test]
fn sroa_loop_records_certified_direct_and_gamma_verified() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let p_a = interner.intern("a");
    let p_b = interner.intern("b");
    let p_cond = interner.intern("cond");
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let rec_ty = ZirType::Record(vec![(fx, ZirType::Int), (fy, ZirType::Int)]);

    // 1. DirectRecordMake fixture.
    let mut b = ModuleBuilder::new();
    let (fid, reg, params) = b.begin_function(
        f_main,
        &[
            ParamSpec {
                name: Some(p_a),
                fact: EdgeFact::typed(ZirType::Int),
            },
            ParamSpec {
                name: Some(p_b),
                fact: EdgeFact::typed(ZirType::Int),
            },
        ],
        true,
        sp(),
    )?;
    let (_, kx) = b.emit_const(
        reg,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp(),
    )?;
    let (_, ky) = b.emit_const(
        reg,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp(),
    )?;
    let (_, rec) = b.emit_prim(
        reg,
        PrimOp::RecordMake,
        &[kx, params[0], ky, params[1]],
        EdgeFact::typed(rec_ty.clone()),
        sp(),
    )?;
    let (_, gx) = b.emit_prim(
        reg,
        PrimOp::RecordGet(fx),
        &[rec],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, gy) = b.emit_prim(
        reg,
        PrimOp::RecordGet(fy),
        &[rec],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, sum) = b.emit_prim(
        reg,
        PrimOp::Add,
        &[gx, gy],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(reg, &[sum])?;
    let mut before_direct = b.finish();
    before_direct.entry = Some(fid);

    let mut after_direct = before_direct.clone();
    let (rep, cert) = sroa_loop_records_certified(&mut after_direct, &interner);
    assert!(rep.record_gets_folded >= 2);
    let cert = cert.ok_or("expected DirectRecordMake SroaCert")?;
    verify_sroa_cert(&before_direct, &after_direct, &cert, &interner)?;
    let decoded = decode_sroa_cert(&encode_sroa_cert(&cert))?;
    assert_eq!(decoded, cert);

    // 2. GammaRecordSplit fixture.
    let mut bg = ModuleBuilder::new();
    let (gfid, greg, gparams) = bg.begin_function(
        f_main,
        &[
            ParamSpec {
                name: Some(p_cond),
                fact: EdgeFact::typed(ZirType::Bool),
            },
            ParamSpec {
                name: Some(p_a),
                fact: EdgeFact::typed(ZirType::Int),
            },
            ParamSpec {
                name: Some(p_b),
                fact: EdgeFact::typed(ZirType::Int),
            },
        ],
        true,
        sp(),
    )?;
    let (br0, bp0) = bg.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec {
                name: Some(p_a),
                fact: EdgeFact::typed(ZirType::Int),
            },
            ParamSpec {
                name: Some(p_b),
                fact: EdgeFact::typed(ZirType::Int),
            },
        ],
    )?;
    let (_, k0x) = bg.emit_const(
        br0,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp(),
    )?;
    let (_, k0y) = bg.emit_const(
        br0,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp(),
    )?;
    let (_, r0) = bg.emit_prim(
        br0,
        PrimOp::RecordMake,
        &[k0x, bp0[0], k0y, bp0[1]],
        EdgeFact::typed(rec_ty.clone()),
        sp(),
    )?;
    bg.set_region_results(br0, &[r0])?;

    let (br1, bp1) = bg.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec {
                name: Some(p_a),
                fact: EdgeFact::typed(ZirType::Int),
            },
            ParamSpec {
                name: Some(p_b),
                fact: EdgeFact::typed(ZirType::Int),
            },
        ],
    )?;
    let (_, k1x) = bg.emit_const(
        br1,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp(),
    )?;
    let (_, k1y) = bg.emit_const(
        br1,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp(),
    )?;
    let (_, r1) = bg.emit_prim(
        br1,
        PrimOp::RecordMake,
        &[k1x, bp1[1], k1y, bp1[0]],
        EdgeFact::typed(rec_ty.clone()),
        sp(),
    )?;
    bg.set_region_results(br1, &[r1])?;

    let (_, g_outs) = bg.emit_gamma(
        greg,
        gparams[0],
        &[gparams[1], gparams[2]],
        &[br0, br1],
        &[EdgeFact::typed(rec_ty)],
        sp(),
    )?;
    let (_, ggx) = bg.emit_prim(
        greg,
        PrimOp::RecordGet(fx),
        &[g_outs[0]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, ggy) = bg.emit_prim(
        greg,
        PrimOp::RecordGet(fy),
        &[g_outs[0]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, gsum) = bg.emit_prim(
        greg,
        PrimOp::Add,
        &[ggx, ggy],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    bg.set_region_results(greg, &[gsum])?;
    let mut before_gamma = bg.finish();
    before_gamma.entry = Some(gfid);

    let mut after_gamma = before_gamma.clone();
    let (grep, gcert) = sroa_loop_records_certified(&mut after_gamma, &interner);
    assert!(grep.gammas_split >= 1);
    let gcert = gcert.ok_or("expected GammaRecordSplit SroaCert")?;
    verify_sroa_cert(&before_gamma, &after_gamma, &gcert, &interner)?;

    // 3. No-op module -> None cert.
    let mut noop = ZirModule::new();
    let (nrep, ncert) = sroa_loop_records_certified(&mut noop, &interner);
    assert_eq!(nrep.record_gets_folded, 0);
    assert!(ncert.is_none());
    Ok(())
}
