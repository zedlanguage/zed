//! Unit tests sealing `>= 95.00%` unrounded R/F/L coverage across
//! `proof_opts_bce.rs` and `proof_opts_bce_loop.rs`.

use std::error::Error;

use zed_ds::DenseMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirType, plan_module_rc,
};

use super::super::{BceContext, BceView, RegionBceFacts, build_param_aliases};
use super::{find_map_margin, induct_map, region_const_bool};
use crate::proof_opts::analyze_module_opts;

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn symbolic_bce_covers_loop_2d_base_plus_i_slot_bytes_neg_guards_and_cryptosafe() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let bytes_f = EdgeFact::typed(ZirType::Bytes);
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. Short-circuit Gamma &&/||, Not, Or, Eq, BytesLen, base+i, 2D row*stride+col.
    let (_, r1, p) = b.begin_function(
        it.intern("bce_guards_2d"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(bytes_f),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp(),
    )?;
    let [arr, bs, rows, cols, rv, cv] = [p[0], p[1], p[2], p[3], p[4], p[5]];
    let (_, c0) = b.emit_const(r1, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;
    let (_, blen) = b.emit_prim(r1, PrimOp::BytesLen, &[bs], int_f.clone(), sp())?;
    let (_, alen) = b.emit_prim(r1, PrimOp::ArrayLen, &[arr], int_f.clone(), sp())?;
    let (_, eq_n) = b.emit_prim(r1, PrimOp::Eq, &[rows, blen], bool_f.clone(), sp())?;
    let (_, r_ge0) = b.emit_prim(r1, PrimOp::Ge, &[rows, c0], bool_f.clone(), sp())?;
    let (_, c_ge0) = b.emit_prim(r1, PrimOp::Ge, &[cols, c0], bool_f.clone(), sp())?;
    let (_, prod) = b.emit_prim(r1, PrimOp::Mul, &[rows, cols], int_f.clone(), sp())?;
    let (_, p_le) = b.emit_prim(r1, PrimOp::Le, &[prod, alen], bool_f.clone(), sp())?;
    let (_, sum_bk) = b.emit_prim(r1, PrimOp::Add, &[rows, cols], int_f.clone(), sp())?;
    let (_, s_le) = b.emit_prim(r1, PrimOp::Le, &[sum_bk, alen], bool_f.clone(), sp())?;
    let (_, rv_ge0) = b.emit_prim(r1, PrimOp::Ge, &[rv, c0], bool_f.clone(), sp())?;
    let (_, rv_lt) = b.emit_prim(r1, PrimOp::Lt, &[rv, rows], bool_f.clone(), sp())?;
    let (_, cv_ge0) = b.emit_prim(r1, PrimOp::Ge, &[cv, c0], bool_f.clone(), sp())?;
    let (_, cv_lt) = b.emit_prim(r1, PrimOp::Lt, &[cv, cols], bool_f.clone(), sp())?;

    // Short-circuit Gamma && (`r_ge0 && c_ge0`)
    let (sc0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, bf) = b.emit_const(sc0, ConstVal::Bool(false), bool_f.clone(), sp())?;
    b.set_region_results(sc0, &[bf])?;
    let (sc1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(sc1, &[c_ge0])?;
    let (_, sc_and) = b.emit_gamma(
        r1,
        r_ge0,
        &[],
        &[sc0, sc1],
        std::slice::from_ref(&bool_f),
        sp(),
    )?;

    let (_, ga) = b.emit_prim(r1, PrimOp::And, &[sc_and[0], eq_n], bool_f.clone(), sp())?;
    let (_, gb) = b.emit_prim(r1, PrimOp::And, &[p_le, s_le], bool_f.clone(), sp())?;
    let (_, gc) = b.emit_prim(r1, PrimOp::And, &[rv_ge0, rv_lt], bool_f.clone(), sp())?;
    let (_, gd) = b.emit_prim(r1, PrimOp::And, &[cv_ge0, cv_lt], bool_f.clone(), sp())?;
    let (_, gab) = b.emit_prim(r1, PrimOp::And, &[ga, gb], bool_f.clone(), sp())?;
    let (_, gcd) = b.emit_prim(r1, PrimOp::And, &[gc, gd], bool_f.clone(), sp())?;
    let (_, g7) = b.emit_prim(r1, PrimOp::And, &[gab, gcd], bool_f.clone(), sp())?;
    let (_, not_g7) = b.emit_prim(r1, PrimOp::Not, &[g7], bool_f.clone(), sp())?;
    // Short-circuit Gamma || (`not_g7 || not_g7`) negated via false branch
    let (so0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, or_p) = b.emit_prim(so0, PrimOp::Or, &[not_g7, not_g7], bool_f.clone(), sp())?;
    b.set_region_results(so0, &[or_p])?;
    let (so1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, bt0) = b.emit_const(so1, ConstVal::Bool(true), bool_f.clone(), sp())?;
    b.set_region_results(so1, &[bt0])?;
    let (_, sc_or) = b.emit_gamma(
        r1,
        not_g7,
        &[],
        &[so0, so1],
        std::slice::from_ref(&bool_f),
        sp(),
    )?;

    let (br_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, r_mul_c) = b.emit_prim(br_ok, PrimOp::Mul, &[rv, cols], int_f.clone(), sp())?;
    let (_, idx_2d) = b.emit_prim(br_ok, PrimOp::Add, &[r_mul_c, cv], int_f.clone(), sp())?;
    let (n_2d, v_2d) = b.emit_prim(br_ok, PrimOp::ArrayGet, &[arr, idx_2d], int_f.clone(), sp())?;
    let (_, idx_sum) = b.emit_prim(br_ok, PrimOp::Add, &[rows, cv], int_f.clone(), sp())?;
    let (n_sum, _) = b.emit_prim(
        br_ok,
        PrimOp::ArrayGet,
        &[arr, idx_sum],
        int_f.clone(),
        sp(),
    )?;
    let (n_bget, _) = b.emit_prim(br_ok, PrimOp::BytesGet, &[bs, rv], int_f.clone(), sp())?;
    // Unprovable sum & non-2D add to exercise false paths in proves_sum_in_bounds / proves_2d
    let (_, bad_idx) = b.emit_prim(br_ok, PrimOp::Add, &[rv, cv], int_f.clone(), sp())?;
    let (n_bad, _) = b.emit_prim(
        br_ok,
        PrimOp::ArrayGet,
        &[arr, bad_idx],
        int_f.clone(),
        sp(),
    )?;
    b.set_region_results(br_ok, &[v_2d])?;
    let (br_no, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_no, &[c0])?;
    let (_, g_res) = b.emit_gamma(
        r1,
        sc_or[0],
        &[],
        &[br_ok, br_no],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(r1, &[g_res[0]])?;

    // 2. Theta with 2-slot frame ArrayMake([0, 0]), ArraySet len-preservation + slot_nonneg + Gamma break.
    let (_, r2, p2) = b.begin_function(
        it.intern("bce_frame_theta"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp(),
    )?;
    let (_, z0) = b.emit_const(r2, ConstVal::Int(Int::from(0)), bounded(0, 0), sp())?;
    let (_, z1) = b.emit_const(r2, ConstVal::Int(Int::from(1)), bounded(1, 1), sp())?;
    let (_, frm0) = b.emit_prim(r2, PrimOp::ArrayMake, &[z0, z0], arr_f.clone(), sp())?;
    let (_, len2) = b.emit_prim(r2, PrimOp::ArrayLen, &[p2[0]], int_f.clone(), sp())?;
    let (_, n_le) = b.emit_prim(r2, PrimOp::Le, &[p2[1], len2], bool_f.clone(), sp())?;
    let (t_in, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    let (_, i_rd) = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[0], z1], int_f.clone(), sp())?;
    let (_, ge_n) = b.emit_prim(tb, PrimOp::Ge, &[i_rd, p2[1]], bool_f.clone(), sp())?;
    let (gb_cont, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, i_rd2) = b.emit_prim(gb_cont, PrimOp::ArrayGet, &[tp[0], z1], int_f.clone(), sp())?;
    let (n_fget, _) = b.emit_prim(
        gb_cont,
        PrimOp::ArrayGet,
        &[tp[1], i_rd2],
        int_f.clone(),
        sp(),
    )?;
    let (eh_b, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (n_fset, a_set) = b.emit_prim(
        eh_b,
        PrimOp::ArraySet,
        &[tp[1], i_rd2, z0],
        arr_f.clone(),
        sp(),
    )?;
    b.set_region_results(eh_b, &[a_set])?;
    let (eh_d, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Unknown))],
    )?;
    b.set_region_results(eh_d, &[tp[1]])?;
    let (_, a_eh) = b.emit_else_handle(
        gb_cont,
        eh_b,
        &[],
        Some(eh_d),
        &[],
        std::slice::from_ref(&arr_f),
        sp(),
    )?;
    let (_, i_inc) = b.emit_prim(gb_cont, PrimOp::Add, &[i_rd2, z1], int_f.clone(), sp())?;
    let (_, f_s0) = b.emit_prim(
        gb_cont,
        PrimOp::ArraySet,
        &[tp[0], z0, z0],
        arr_f.clone(),
        sp(),
    )?;
    let (_, f_s1) = b.emit_prim(
        gb_cont,
        PrimOp::ArraySet,
        &[f_s0, z1, i_inc],
        arr_f.clone(),
        sp(),
    )?;
    let (_, k_inc) = b.emit_prim(gb_cont, PrimOp::Add, &[tp[2], z1], int_f.clone(), sp())?;
    let (_, bt) = b.emit_const(gb_cont, ConstVal::Bool(true), bool_f.clone(), sp())?;
    b.set_region_results(gb_cont, &[bt, f_s1, a_eh[0], k_inc])?;
    let (gb_brk, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, bf2) = b.emit_const(gb_brk, ConstVal::Bool(false), bool_f.clone(), sp())?;
    b.set_region_results(gb_brk, &[bf2, tp[0], tp[1], tp[2]])?;
    let (_, tg) = b.emit_gamma(
        tb,
        ge_n,
        &[],
        &[gb_cont, gb_brk],
        &[bool_f.clone(), arr_f.clone(), arr_f.clone(), int_f.clone()],
        sp(),
    )?;
    b.set_region_results(tb, &[tg[0], tg[1], tg[2], tg[3]])?;
    let (_, th_out) = b.emit_theta(
        t_in,
        tb,
        &[frm0, p2[0], z0],
        &[arr_f.clone(), arr_f.clone(), int_f.clone()],
        sp(),
    )?;
    b.set_region_results(t_in, &[th_out[1]])?;
    let (t_out, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(t_out, &[p2[0]])?;
    let (_, g2_out) = b.emit_gamma(
        r2,
        n_le,
        &[],
        &[t_out, t_in],
        std::slice::from_ref(&arr_f),
        sp(),
    )?;
    b.set_region_results(r2, &[g2_out[0]])?;

    // 3. @cryptosafe function MUST NOT apply symbolic BCE.
    let (f_cs, r_cs, pcs) = b.begin_function(
        it.intern("bce_cs"),
        &[ParamSpec::new(arr_f), ParamSpec::new(int_f.clone())],
        true,
        sp(),
    )?;
    let (_, cs_c0) = b.emit_const(r_cs, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;
    let (_, cs_c1) = b.emit_const(r_cs, ConstVal::Int(Int::from(1)), int_f.clone(), sp())?;
    let (_, cs_len) = b.emit_prim(r_cs, PrimOp::ArrayLen, &[pcs[0]], int_f.clone(), sp())?;
    let (_, cs_lt) = b.emit_prim(r_cs, PrimOp::Lt, &[pcs[1], cs_len], bool_f.clone(), sp())?;
    let (_, cs_ge) = b.emit_prim(r_cs, PrimOp::Ge, &[pcs[1], cs_c0], bool_f.clone(), sp())?;
    let (_, cs_ok) = b.emit_prim(r_cs, PrimOp::And, &[cs_ge, cs_lt], bool_f, sp())?;
    let (cb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(cb0, &[cs_c1])?;
    let (cb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (n_cs, cs_v) = b.emit_prim(
        cb1,
        PrimOp::ArrayGet,
        &[pcs[0], pcs[1]],
        int_f.clone(),
        sp(),
    )?;
    b.set_region_results(cb1, &[cs_v])?;
    let (_, cs_out) = b.emit_gamma(r_cs, cs_ok, &[], &[cb0, cb1], &[int_f], sp())?;
    b.set_region_results(r_cs, &[cs_out[0]])?;
    b.record_cryptosafe(f_cs);

    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    let plan = analyze_module_opts(&module, &rc, true);
    assert!(plan.node(n_2d).elide_bounds, "2D row*cols+c BCE");
    assert!(plan.node(n_sum).elide_bounds, "base+i BCE");
    assert!(plan.node(n_bget).elide_bounds, "BytesGet BCE");
    assert!(
        !plan.node(n_bad).elide_bounds,
        "unprovable rv+cv must not elide"
    );
    assert!(plan.node(n_fget).elide_bounds, "frame-slot ArrayGet BCE");
    assert!(plan.node(n_fset).elide_bounds, "frame-slot ArraySet BCE");
    assert!(
        !plan.node(n_cs).elide_bounds,
        "@cryptosafe must fail closed"
    );

    // 4. Direct edge-case coverage for depth guards, region_const_bool, and induct_map.
    let pa = build_param_aliases(&module);
    let ctx = BceContext::new(Default::default(), &pa);
    let nvals = module.values.len();
    let view = BceView {
        module: &module,
        known_consts: &DenseMap::with_capacity(nvals),
        known_bounds: &DenseMap::with_capacity(nvals),
        val_reprs: &DenseMap::with_capacity(nvals),
        forced_boxed: &vec![false; nvals],
    };
    assert!(!ctx.preserves_len(&module, p2[0], p2[0], 16));
    assert!(!ctx.is_mono_ge(view, p2[1], p2[1], 6));
    assert!(!ctx.is_mono_ge(view, p2[1], c0, 0));
    assert!(!ctx.slot_mono_ge(view, p2[0], p2[0], 0, 6));
    assert!(!ctx.slot_mono_ge(view, p2[0], c0, 0, 0));
    assert_eq!(region_const_bool(&module, RegionId(999)), None);
    assert_eq!(region_const_bool(&module, r1), None);
    assert_eq!(region_const_bool(&module, br_no), None);
    let mut cf = zed_hash::FastHashMap::default();
    let mut pf = zed_hash::FastHashMap::default();
    let mut out = zed_hash::FastHashMap::default();
    cf.insert((ValueId(1), ValueId(2)), 1);
    pf.insert((ValueId(0), ValueId(2)), 2);
    induct_map(
        view,
        &cf,
        &pf,
        (ValueId(3), ValueId(0), Some(0), ValueId(1), 1),
        &mut out,
    );
    assert_eq!(out.get(&(ValueId(3), ValueId(2))), Some(&0));
    assert_eq!(
        find_map_margin(view, &pf, ValueId(0), Some(0), ValueId(2)),
        Some(2)
    );
    let _ = RegionBceFacts::default();
    Ok(())
}
