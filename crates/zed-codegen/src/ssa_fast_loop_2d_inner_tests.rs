#![forbid(unsafe_code)]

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

#[test]
fn skew_step_used_only_by_index_or_cond_nested_gamma_and_iv_guards() {
    use super::super::ssa_fast_loop_2d_skew::step::{
        inner_iv_only_used_for_indexing_and_step, used_only_by_index_or_cond,
    };
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = || EdgeFact::typed(ZirType::Int);
    let bool_f = || EdgeFact::typed(ZirType::Bool);
    let arr_f = || EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (fid, rid, ps) = b
        .begin_function(
            zed_intern::SymId(1),
            &[
                ParamSpec::new(bool_f()),
                ParamSpec::new(int_f()),
                ParamSpec::new(arr_f()),
            ],
            true,
            sp,
        )
        .expect("begin fn");
    let (f_br, f_ps) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])
        .expect("f_br");
    b.set_region_results(f_br, &[f_ps[0]]).expect("f_br res");
    let (t_br, t_ps) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])
        .expect("t_br");
    let (_, bad_use) = b
        .emit_prim(t_br, PrimOp::Mul, &[t_ps[0], ps[1]], int_f(), sp)
        .expect("mul");
    b.set_region_results(t_br, &[bad_use]).expect("t_br res");
    let (_, g_outs) = b
        .emit_gamma(rid, ps[0], &[ps[1]], &[f_br, t_br], &[int_f()], sp)
        .expect("gamma");
    let (_, lt_v) = b
        .emit_prim(rid, PrimOp::Lt, &[ps[1], ps[1]], bool_f(), sp)
        .expect("lt");
    let (_, get_v) = b
        .emit_prim(rid, PrimOp::ArrayGet, &[ps[2], ps[1]], int_f(), sp)
        .expect("get");
    let (_, push_v) = b
        .emit_prim(rid, PrimOp::ArrayPush, &[ps[2], ps[1]], arr_f(), sp)
        .expect("push");
    b.set_region_results(rid, &[g_outs[0]]).expect("rid res");
    b.set_entry(fid);
    let m = b.finish();
    assert!(!used_only_by_index_or_cond(
        &m,
        zed_zir::RegionId(999),
        ps[1]
    ));
    assert!(!used_only_by_index_or_cond(&m, rid, ps[1]));
    assert!(used_only_by_index_or_cond(&m, rid, lt_v));
    assert!(used_only_by_index_or_cond(&m, rid, get_v));
    assert!(used_only_by_index_or_cond(&m, rid, push_v));
    assert!(!inner_iv_only_used_for_indexing_and_step(
        &m, rid, ps[1], ps[2]
    ));
    assert!(!inner_iv_only_used_for_indexing_and_step(
        &m, rid, ps[0], ps[2]
    ));
}

#[test]
fn skew_step_iv_guard_rejections() {
    use super::super::ssa_fast_loop_2d_skew::step::inner_iv_only_used_for_indexing_and_step;
    let sp = Span::synthetic();
    let int_f = || EdgeFact::typed(ZirType::Int);
    let arr_f = || EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut b2 = ModuleBuilder::new();
    let (f2, r_get, p2) = b2
        .begin_function(
            zed_intern::SymId(2),
            &[ParamSpec::new(int_f()), ParamSpec::new(arr_f())],
            true,
            sp,
        )
        .expect("f2");
    let (_, g2) = b2
        .emit_prim(r_get, PrimOp::ArrayGet, &[p2[1], p2[0]], int_f(), sp)
        .expect("g2");
    b2.set_region_results(r_get, &[g2]).expect("r_get res");
    let (r_push, pp) = b2
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(arr_f())],
        )
        .expect("r_push");
    let (_, pu2) = b2
        .emit_prim(r_push, PrimOp::ArrayPush, &[pp[1], pp[0]], arr_f(), sp)
        .expect("pu2");
    b2.set_region_results(r_push, &[pu2]).expect("r_push res");
    let (r_add, pa) = b2
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f()), ParamSpec::new(arr_f())],
        )
        .expect("r_add");
    let (_, av) = b2
        .emit_prim(r_add, PrimOp::Add, &[pa[0], pa[0]], int_f(), sp)
        .expect("av");
    let (_, mv) = b2
        .emit_prim(r_add, PrimOp::Mul, &[av, av], int_f(), sp)
        .expect("mv");
    b2.set_region_results(r_add, &[mv]).expect("r_add res");
    b2.set_entry(f2);
    let m2 = b2.finish();
    assert!(!inner_iv_only_used_for_indexing_and_step(
        &m2, r_get, p2[0], p2[1]
    ));
    assert!(!inner_iv_only_used_for_indexing_and_step(
        &m2, r_push, pp[0], pp[1]
    ));
    assert!(!inner_iv_only_used_for_indexing_and_step(
        &m2, r_add, pa[0], pa[1]
    ));
}

#[test]
fn skew_step_unpack_slice_covers_all_reprs() {
    use super::super::ssa_fast_loop_2d_skew::step::unpack_slice;
    use crate::abi_map::ValRepr;
    use cranelift_codegen::ir::Value;
    let ps = [
        Value::from_u32(0),
        Value::from_u32(1),
        Value::from_u32(2),
        Value::from_u32(3),
        Value::from_u32(4),
        Value::from_u32(5),
    ];
    let reprs = [
        ValRepr::UnboxedI64,
        ValRepr::UnboxedF64,
        ValRepr::UnboxedBool,
        ValRepr::BoxedWord,
        ValRepr::NichedPtr(1),
        ValRepr::UnboxedUnit,
    ];
    let (out, cur) = unpack_slice(&ps, 0, &reprs);
    assert_eq!((out.len(), cur), (6, 6));
}
