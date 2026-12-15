use super::*;
use crate::proof_opts::analyze_module_opts;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ModuleRcPlan, ParamSpec, RegionKind, ZirType};

#[test]
fn scan_outer_and_inner_reads_bailouts_and_aliases() {
    let (mut it, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let (fi, fb, ff, fa) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::F64),
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
    );
    let p = [
        ParamSpec::new(fa.clone()),
        ParamSpec::new(fa.clone()),
        ParamSpec::new(fi.clone()),
        ParamSpec::new(fb),
    ];
    let (fid, r, ps) = b.begin_function(it.intern("f"), &p, false, sp).expect("fn");
    let g_row = b
        .emit_prim(r, PrimOp::ArrayGet, &[ps[1], ps[2]], fi.clone(), sp)
        .expect("gr")
        .0;
    let g_ext1 = b
        .emit_prim(r, PrimOp::ArrayGet, &[ps[0], ps[2]], fi.clone(), sp)
        .expect("ge1")
        .0;
    let c1 = b
        .emit_const(r, ConstVal::Int(Int::from(1)), fi.clone(), sp)
        .expect("c1")
        .1;
    let i1 = b
        .emit_prim(r, PrimOp::Add, &[ps[2], c1], fi.clone(), sp)
        .expect("i1")
        .1;
    let g_ext2 = b
        .emit_prim(r, PrimOp::ArrayGet, &[ps[0], i1], fi.clone(), sp)
        .expect("ge2")
        .0;
    let app = b
        .emit_apply(
            r,
            zed_zir::ApplyTarget::Direct(fid),
            &ps,
            std::slice::from_ref(&fi),
            sp,
        )
        .expect("app")
        .0;
    let (gb, gp) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(fa.clone()), ParamSpec::new(fi.clone())],
        )
        .expect("gb");
    let _ = b
        .emit_prim(gb, PrimOp::ArrayGet, &[gp[0], gp[1]], fi.clone(), sp)
        .expect("gg");
    b.set_region_results(gb, &[gp[1]]).expect("grs");
    let (gf, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gf");
    b.set_region_results(gf, &[ps[2]]).expect("gfr");
    let gn = b
        .emit_gamma(
            r,
            ps[3],
            &[ps[0], ps[2]],
            &[gf, gb],
            std::slice::from_ref(&fi),
            sp,
        )
        .expect("gm")
        .0;
    let (eb, ep) = b
        .create_region(
            RegionKind::ElseBody,
            &[ParamSpec::new(fa.clone()), ParamSpec::new(fi.clone())],
        )
        .expect("eb");
    let _ = b
        .emit_prim(eb, PrimOp::ArrayGet, &[ep[0], ep[1]], fi.clone(), sp)
        .expect("eg");
    b.set_region_results(eb, &[ep[1]]).expect("ers");
    let (ed, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("ed");
    b.set_region_results(ed, &[ps[2]]).expect("edr");
    let en = b
        .emit_else_handle(
            r,
            eb,
            &[],
            Some(ed),
            &[ps[0], ps[2]],
            std::slice::from_ref(&fi),
            sp,
        )
        .expect("el")
        .0;
    let (bad_r, bad_p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fa), ParamSpec::new(fi.clone())],
        )
        .expect("br");
    let _ = b
        .emit_prim(bad_r, PrimOp::ArrayGet, &[bad_p[0], bad_p[1]], ff, sp)
        .expect("bf");
    b.set_region_results(bad_r, &[bad_p[1]]).expect("brs");
    let (big_r, big_p) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi.clone())])
        .expect("bigr");
    for _ in 0..=MAX_2D_INNER_NODES {
        let _ = b
            .emit_const(big_r, ConstVal::Int(Int::from(0)), fi.clone(), sp)
            .expect("bc");
    }
    b.set_region_results(big_r, &[big_p[0]]).expect("bigrs");
    b.set_region_results(r, &[ps[2]]).expect("rr");
    let m = b.finish();
    let opt = analyze_module_opts(&m, &ModuleRcPlan::default(), true);
    let mut licm = FlatLicmCache::default();
    licm.insert_entry(
        ps[0],
        HoistedFlatArray {
            ptr: Value::from_u32(10),
            eff_len: Value::from_u32(11),
            want_tag: ObjTag::FlatI64,
        },
    );
    let sc = ScanCtx {
        zir: &m,
        opt: &opt,
        licm: &licm,
    };
    assert!(
        scan_outer_reads(sc, &[app], ps[2], ps[1]).is_none()
            && scan_outer_reads(sc, &[g_row], ps[2], ps[1]).is_none()
    );
    let ok = scan_outer_reads(sc, &[g_ext1, g_ext2, gn, en], ps[2], ps[1]).expect("outer ok");
    assert_eq!((ok.len(), ok[0].max_off), (1, 1));
    assert!(scan_inner_reads(sc, bad_r, bad_p[1], bad_p[0], ObjTag::FlatI64).is_none());
    assert!(scan_inner_reads(sc, big_r, big_p[0], ps[1], ObjTag::FlatI64).is_none());
    assert!(scan_inner_reads(sc, r, ps[2], ps[1], ObjTag::FlatI64).is_none());
    assert!(collect_row_aliases(&m, r, ps[0]).len() >= 2);
}
