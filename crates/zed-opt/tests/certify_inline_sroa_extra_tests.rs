//! End-to-end certifying pass tests for `inline_small_helpers_certified` and
//! `sroa_loop_records_certified`, verifying emitted certificates with the
//! independent `zed-verify` checkers.

use zed_intern::Interner;
use zed_opt::{InlineSmallConfig, inline_small_helpers_certified, sroa_loop_records_certified};
use zed_span::Span;
use zed_verify::{verify_inline_cert, verify_sroa_cert};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn certify_inline_sroa_extra_branches() -> TestRes {
    let mut interner = Interner::new();
    let cfg = InlineSmallConfig::default();

    // 1. Existing Unit const + direct call output as region result + non-pure callee skipped.
    let mut b = ModuleBuilder::new();
    let f_leaf = interner.intern("leaf");
    let f_impure = interner.intern("impure");
    let f_top = interner.intern("top");
    let px = interner.intern("x");
    let (lf, lr, lp) = b.begin_function(
        f_leaf,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        false,
        sp(),
    )?;
    let (_, k1) = b.emit_const(
        lr,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, s1) = b.emit_prim(
        lr,
        PrimOp::Add,
        &[lp[0], k1],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(lr, &[s1])?;

    let (imf, imr, imp) = b.begin_function(
        f_impure,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        false,
        sp(),
    )?;
    let (_, im_c) = b.emit_apply(
        imr,
        ApplyTarget::Direct(lf),
        &[imp[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    b.set_region_results(imr, &[im_c[0]])?;

    let (tf, tr, tp) = b.begin_function(
        f_top,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        true,
        sp(),
    )?;
    let _ = b.emit_const(tr, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?;
    let (_, p1) = b.emit_const(
        tr,
        ConstVal::Int(2i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, p2) = b.emit_prim(
        tr,
        PrimOp::Add,
        &[tp[0], p1],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, p3) = b.emit_prim(
        tr,
        PrimOp::Add,
        &[p2, p1],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, p4) = b.emit_prim(
        tr,
        PrimOp::Add,
        &[p3, p1],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, p5) = b.emit_prim(
        tr,
        PrimOp::Add,
        &[p4, p1],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, p6) = b.emit_prim(
        tr,
        PrimOp::Add,
        &[p5, p1],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, im_out) = b.emit_apply(
        tr,
        ApplyTarget::Direct(imf),
        &[p6],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    let (_, direct_res) = b.emit_apply(
        tr,
        ApplyTarget::Direct(lf),
        &[im_out[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    b.set_region_results(tr, &[direct_res[0]])?;
    let mut before = b.finish();
    before.entry = Some(tf);
    let mut after = before.clone();
    let (st, cert) = inline_small_helpers_certified(&mut after, &cfg, &interner);
    assert!(st.inlined_calls >= 1);
    let cert = cert.ok_or("expected cert")?;
    verify_inline_cert(&before, &after, &cert, &interner)?;

    // 2. Mixed module with an escaping RecordMake + non-record Gamma alongside a foldable RecordMake.
    let mut bm = ModuleBuilder::new();
    let fx = interner.intern("x");
    let rec_ty = ZirType::Record(vec![(fx, ZirType::Int)]);
    let (mf, mr, mp) = bm.begin_function(
        f_top,
        &[
            ParamSpec {
                name: Some(px),
                fact: EdgeFact::typed(ZirType::Bool),
            },
            ParamSpec {
                name: Some(fx),
                fact: EdgeFact::typed(ZirType::Int),
            },
        ],
        true,
        sp(),
    )?;
    let (_, kx) = bm.emit_const(
        mr,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp(),
    )?;
    let (_, r_fold) = bm.emit_prim(
        mr,
        PrimOp::RecordMake,
        &[kx, mp[1]],
        EdgeFact::typed(rec_ty.clone()),
        sp(),
    )?;
    let (_, g_fold) = bm.emit_prim(
        mr,
        PrimOp::RecordGet(fx),
        &[r_fold],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (br0, bp0) = bm.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: Some(fx),
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    bm.set_region_results(br0, &[bp0[0]])?;
    let (br1, bp1) = bm.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: Some(fx),
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    bm.set_region_results(br1, &[bp1[0]])?;
    let (_, g_int) = bm.emit_gamma(
        mr,
        mp[0],
        &[g_fold],
        &[br0, br1],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    let (_, r_esc) = bm.emit_prim(
        mr,
        PrimOp::RecordMake,
        &[kx, g_int[0]],
        EdgeFact::typed(rec_ty),
        sp(),
    )?;
    bm.set_region_results(mr, &[r_esc])?;
    let mut mixed = bm.finish();
    mixed.entry = Some(mf);
    let mixed_before = mixed.clone();
    let (mrep, mcert) = sroa_loop_records_certified(&mut mixed, &interner);
    assert!(mrep.record_gets_folded >= 1);
    let mcert = mcert.ok_or("expected mixed SroaCert")?;
    verify_sroa_cert(&mixed_before, &mixed, &mcert, &interner)?;

    // 3. Invalid module passed to sroa_loop_records_certified restores before.
    let mut bad = before.clone();
    bad.entry = Some(FuncId(999));
    let (rep, cert) = sroa_loop_records_certified(&mut bad, &interner);
    assert_eq!(rep.record_gets_folded, 0);
    assert!(cert.is_none());
    Ok(())
}
