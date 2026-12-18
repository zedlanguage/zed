//! Targeted unit tests for Wave O10 `ssa_bytes_fast` and `ssa_loop_prealloc`
//! covering every lowering path, fallback, and defensive IR bailout branch.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType, plan_module_rc,
};

use crate::{
    AtomTable, EmitKind, InspectConfig, OptLevel, analyze_module_opts, inspect_module_codegen,
};

type TestRes = Result<(), Box<dyn Error>>;

fn i64_f() -> EdgeFact {
    let iv = IntInterval::closed(Int::from(0), Int::from(1000));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}

fn neg_f() -> EdgeFact {
    let iv = IntInterval::closed(Int::from(-10), Int::from(100));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}

fn box_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn bytes_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bytes)
}

fn arr_f(elem: ZirType) -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(elem)))
}

fn run_inspect(b: ModuleBuilder, enable_proof_opts: bool) -> Result<Vec<String>, Box<dyn Error>> {
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let _plan = analyze_module_opts(&zir, &rc, enable_proof_opts);
    let clifs = inspect_module_codegen(
        &zir,
        &rc,
        AtomTable::default(),
        None,
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts,
        },
    )?;
    Ok(clifs.into_iter().map(|f| f.clif).collect())
}

#[test]
fn bytes_fast_covers_all_reprs_and_fallbacks() -> TestRes {
    let mut intern = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    let (_, r1, p1) = b.begin_function(
        intern.intern("bg_i64"),
        &[ParamSpec::new(i64_f())],
        true,
        sp,
    )?;
    let (_, c1) = b.emit_const(r1, ConstVal::Int(Int::from(7)), i64_f(), sp)?;
    let (_, mk) = b.emit_prim(r1, PrimOp::BytesMake, &[c1, c1], bytes_f(), sp)?;
    let (_, idx0) = b.emit_const(r1, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (_, g1) = b.emit_prim(r1, PrimOp::BytesGet, &[mk, idx0], i64_f(), sp)?;
    let (_, g2) = b.emit_prim(r1, PrimOp::BytesGet, &[mk, p1[0]], i64_f(), sp)?;
    let (_, sum) = b.emit_prim(r1, PrimOp::Add, &[g1, g2], i64_f(), sp)?;
    b.set_region_results(r1, &[sum])?;

    let (_, r2, p2) = b.begin_function(
        intern.intern("bg_fb"),
        &[
            ParamSpec::new(bytes_f()),
            ParamSpec::new(box_f()),
            ParamSpec::new(EdgeFact::typed(ZirType::Unit)),
        ],
        true,
        sp,
    )?;
    let (_, bw) = b.emit_prim(r2, PrimOp::BytesGet, &[p2[0], p2[1]], box_f(), sp)?;
    let (_, fb_r) = b.emit_prim(r2, PrimOp::BytesGet, &[p2[0], p2[1]], f64_f(), sp)?;
    let (_, fb_i) = b.emit_prim(r2, PrimOp::BytesGet, &[p2[0], p2[2]], i64_f(), sp)?;
    let (_, l_i64) = b.emit_prim(r2, PrimOp::BytesLen, &[p2[0]], i64_f(), sp)?;
    let (_, l_bw) = b.emit_prim(r2, PrimOp::BytesLen, &[p2[0]], box_f(), sp)?;
    let (_, l_fb) = b.emit_prim(r2, PrimOp::BytesLen, &[p2[0]], f64_f(), sp)?;
    let (_, t2) = b.emit_prim(
        r2,
        PrimOp::TupleMake,
        &[bw, fb_r, fb_i, l_i64, l_bw, l_fb],
        EdgeFact::typed(ZirType::Unit),
        sp,
    )?;
    b.set_region_results(r2, &[t2])?;

    let clifs = run_inspect(b, true)?;
    assert!(clifs[0].contains("uload8"));
    assert!(clifs[1].contains("ushr"));
    Ok(())
}

#[test]
fn loop_prealloc_covers_induction_bound_and_kind_variants() -> TestRes {
    let mut intern = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    // Commutative `1 + i`, invariant Theta-param bound, boxed elems pushing into [f64]/[int]/[unit].
    let (_, r1, p1) = b.begin_function(
        intern.intern("comm_and_boxed"),
        &[ParamSpec::new(i64_f()), ParamSpec::new(box_f())],
        true,
        sp,
    )?;
    let (_, z0) = b.emit_const(r1, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (_, e_f) = b.emit_prim(r1, PrimOp::ArrayMake, &[], arr_f(ZirType::F64), sp)?;
    let (_, e_i) = b.emit_prim(r1, PrimOp::ArrayMake, &[], arr_f(ZirType::Int), sp)?;
    let (_, e_u) = b.emit_prim(r1, PrimOp::ArrayMake, &[], arr_f(ZirType::Unit), sp)?;
    let (_, e_nop) = b.emit_prim(r1, PrimOp::ArrayMake, &[], arr_f(ZirType::Int), sp)?;
    let (_, e_np) = b.emit_prim(r1, PrimOp::ArrayMake, &[], arr_f(ZirType::Int), sp)?;
    let (_, e_wb) = b.emit_prim(r1, PrimOp::ArrayMake, &[], arr_f(ZirType::Int), sp)?;
    let af_i = arr_f(ZirType::Int);
    let specs = [
        ParamSpec::new(i64_f()),
        ParamSpec::new(i64_f()),
        ParamSpec::new(arr_f(ZirType::F64)),
        ParamSpec::new(af_i.clone()),
        ParamSpec::new(arr_f(ZirType::Unit)),
        ParamSpec::new(af_i.clone()),
        ParamSpec::new(af_i.clone()),
        ParamSpec::new(af_i.clone()),
    ];
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[c1, tp[0]], i64_f(), sp)?;
    let (_, cond) = b.emit_prim(tb, PrimOp::Lt, &[next_i, tp[1]], bool_f(), sp)?;
    let (_, f_bw) = b.emit_prim(
        tb,
        PrimOp::ArrayPush,
        &[tp[2], p1[1]],
        arr_f(ZirType::F64),
        sp,
    )?;
    let (_, i_bw) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[3], p1[1]], af_i.clone(), sp)?;
    let (_, u_bw) = b.emit_prim(
        tb,
        PrimOp::ArrayPush,
        &[tp[4], p1[1]],
        arr_f(ZirType::Unit),
        sp,
    )?;
    let (_, non_p) = b.emit_prim(tb, PrimOp::ArrayMake, &[c1], af_i.clone(), sp)?;
    let (_, w_base) = b.emit_prim(tb, PrimOp::ArrayPush, &[non_p, c1], af_i.clone(), sp)?;
    b.set_region_results(
        tb,
        &[cond, next_i, tp[1], f_bw, i_bw, u_bw, tp[5], non_p, w_base],
    )?;
    let outs_f = [
        i64_f(),
        i64_f(),
        arr_f(ZirType::F64),
        af_i.clone(),
        arr_f(ZirType::Unit),
        af_i.clone(),
        af_i.clone(),
        af_i.clone(),
    ];
    let (_, outs) = b.emit_theta(
        r1,
        tb,
        &[z0, p1[0], e_f, e_i, e_u, e_nop, e_np, e_wb],
        &outs_f,
        sp,
    )?;
    let (_, tup) = b.emit_prim(
        r1,
        PrimOp::TupleMake,
        &[outs[2], outs[3], outs[4]],
        EdgeFact::typed(ZirType::Unit),
        sp,
    )?;
    b.set_region_results(r1, &[tup])?;

    // Constant-bound Theta (also tested with proof_opts disabled below).
    let make_const_mod = |intern: &mut Interner| -> Result<ModuleBuilder, Box<dyn Error>> {
        let mut mb = ModuleBuilder::new();
        let (_, r2, _) = mb.begin_function(intern.intern("const_bound"), &[], true, sp)?;
        let (_, z2) = mb.emit_const(r2, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
        let (_, e2) = mb.emit_prim(r2, PrimOp::ArrayMake, &[], af_i.clone(), sp)?;
        let (tb2, tp2) = mb.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(i64_f()), ParamSpec::new(af_i.clone())],
        )?;
        let (_, one2) = mb.emit_const(tb2, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
        let (_, ten2) = mb.emit_const(tb2, ConstVal::Int(Int::from(10)), i64_f(), sp)?;
        let (_, ni2) = mb.emit_prim(tb2, PrimOp::Add, &[tp2[0], one2], i64_f(), sp)?;
        let (_, cd2) = mb.emit_prim(tb2, PrimOp::Lt, &[ni2, ten2], bool_f(), sp)?;
        let (_, np2) = mb.emit_prim(tb2, PrimOp::ArrayPush, &[tp2[1], tp2[0]], af_i.clone(), sp)?;
        mb.set_region_results(tb2, &[cd2, ni2, np2])?;
        let (_, o2) = mb.emit_theta(r2, tb2, &[z2, e2], &[i64_f(), af_i.clone()], sp)?;
        mb.set_region_results(r2, &[o2[1]])?;
        Ok(mb)
    };

    let clifs = run_inspect(b, true)?;
    assert!(clifs[0].contains("isub"));
    let clifs_on = run_inspect(make_const_mod(&mut intern)?, true)?;
    assert!(
        clifs_on[0].contains("isub") || clifs_on[0].contains("iconst.i64 10"),
        "expected loop prealloc trip-count in CLIF:\n{}",
        clifs_on[0]
    );
    // Exercises `!fl.mctx.opt.enabled` early return in `prealloc_theta_builders`.
    let _ = run_inspect(make_const_mod(&mut intern)?, false)?;
    Ok(())
}

#[test]
fn loop_prealloc_covers_bailout_and_bounds_elision_edge_cases() -> TestRes {
    let mut intern = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let af_i = arr_f(ZirType::Int);

    let (_, r1, p1) = b.begin_function(
        intern.intern("bailout_thetas"),
        &[
            ParamSpec::new(i64_f()),
            ParamSpec::new(box_f()),
            ParamSpec::new(bool_f()),
            ParamSpec::new(af_i.clone()),
        ],
        true,
        sp,
    )?;
    let (_, z0) = b.emit_const(r1, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (_, z0_box) = b.emit_const(r1, ConstVal::Int(Int::from(0)), box_f(), sp)?;
    let (_, z0_alt) = b.emit_const(r1, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (_, neg1) = b.emit_const(r1, ConstVal::Int(Int::from(-1)), neg_f(), sp)?;
    let (_, btrue) = b.emit_const(r1, ConstVal::Bool(true), bool_f(), sp)?;
    let (_, len_arr) = b.emit_prim(r1, PrimOp::ArrayLen, &[p1[3]], i64_f(), sp)?;
    let (_, entry_lt) = b.emit_prim(r1, PrimOp::Lt, &[z0, len_arr], bool_f(), sp)?;
    let (_, entry_lt_alt) = b.emit_prim(r1, PrimOp::Lt, &[z0_alt, len_arr], bool_f(), sp)?;

    // (a) Gt cond + Sub step
    let (t_gt, p_gt) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(i64_f())])?;
    let (_, sub_v) = b.emit_prim(t_gt, PrimOp::Sub, &[p_gt[0], z0], i64_f(), sp)?;
    let (_, gt_c) = b.emit_prim(t_gt, PrimOp::Gt, &[sub_v, z0], bool_f(), sp)?;
    b.set_region_results(t_gt, &[gt_c, sub_v])?;
    let (_, _) = b.emit_theta(r1, t_gt, &[p1[0]], &[i64_f()], sp)?;

    // (b) Lt with non-Add step (Sub)
    let (t_ni, p_ni) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(i64_f()), ParamSpec::new(i64_f())],
    )?;
    let (_, sub2) = b.emit_prim(t_ni, PrimOp::Sub, &[p_ni[0], z0], i64_f(), sp)?;
    let (_, c_ni) = b.emit_prim(t_ni, PrimOp::Lt, &[p_ni[0], p_ni[1]], bool_f(), sp)?;
    b.set_region_results(t_ni, &[c_ni, sub2, p_ni[1]])?;
    let (_, _) = b.emit_theta(r1, t_ni, &[z0, p1[0]], &[i64_f(), i64_f()], sp)?;

    // (c) Mutated Theta bound param
    let (t_mut, p_mut) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(i64_f()), ParamSpec::new(i64_f())],
    )?;
    let (_, one_m) = b.emit_const(t_mut, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, ni_m) = b.emit_prim(t_mut, PrimOp::Add, &[p_mut[0], one_m], i64_f(), sp)?;
    let (_, nb_m) = b.emit_prim(t_mut, PrimOp::Add, &[p_mut[1], one_m], i64_f(), sp)?;
    let (_, cd_m) = b.emit_prim(t_mut, PrimOp::Lt, &[ni_m, p_mut[1]], bool_f(), sp)?;
    b.set_region_results(t_mut, &[cd_m, ni_m, nb_m])?;
    let (_, _) = b.emit_theta(r1, t_mut, &[z0, p1[0]], &[i64_f(), i64_f()], sp)?;

    // (d) Boxed Theta bound param + negative init
    let (t_bw, p_bw) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(i64_f()), ParamSpec::new(box_f())],
    )?;
    let (_, one_b) = b.emit_const(t_bw, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, ni_b) = b.emit_prim(t_bw, PrimOp::Add, &[p_bw[0], one_b], i64_f(), sp)?;
    let (_, cd_b) = b.emit_prim(t_bw, PrimOp::Lt, &[ni_b, p_bw[1]], bool_f(), sp)?;
    b.set_region_results(t_bw, &[cd_b, ni_b, p_bw[1]])?;
    let (_, _) = b.emit_theta(r1, t_bw, &[neg1, p1[1]], &[i64_f(), box_f()], sp)?;

    // (e) Inner-body computed bound (`n.region == body`)
    let (t_in, p_in) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(i64_f())])?;
    let (_, one_i) = b.emit_const(t_in, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, ni_i) = b.emit_prim(t_in, PrimOp::Add, &[p_in[0], one_i], i64_f(), sp)?;
    let (_, dyn_b) = b.emit_prim(t_in, PrimOp::Add, &[p_in[0], p1[0]], i64_f(), sp)?;
    let (_, cd_i) = b.emit_prim(t_in, PrimOp::Lt, &[ni_i, dyn_b], bool_f(), sp)?;
    b.set_region_results(t_in, &[cd_i, ni_i])?;
    let (_, _) = b.emit_theta(r1, t_in, &[z0], &[i64_f()], sp)?;

    // (f) Outer boxed bound + separate Theta with boxed iv_idx (`init_vals[iv_idx]` not I64)
    let (t_ob, p_ob) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(i64_f())])?;
    let (_, one_o) = b.emit_const(t_ob, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, ni_o) = b.emit_prim(t_ob, PrimOp::Add, &[p_ob[0], one_o], i64_f(), sp)?;
    let (_, cd_o) = b.emit_prim(t_ob, PrimOp::Lt, &[ni_o, p1[1]], bool_f(), sp)?;
    b.set_region_results(t_ob, &[cd_o, ni_o])?;
    let (_, _) = b.emit_theta(r1, t_ob, &[z0], &[i64_f()], sp)?;

    let (t_biv, p_biv) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(box_f())])?;
    let (_, one_bv) = b.emit_const(t_biv, ConstVal::Int(Int::from(1)), box_f(), sp)?;
    let (_, ni_bv) = b.emit_prim(t_biv, PrimOp::Add, &[p_biv[0], one_bv], box_f(), sp)?;
    let (_, cd_bv) = b.emit_prim(t_biv, PrimOp::Lt, &[ni_bv, p1[0]], bool_f(), sp)?;
    b.set_region_results(t_biv, &[cd_bv, ni_bv])?;
    let (_, _) = b.emit_theta(r1, t_biv, &[z0_box], &[box_f()], sp)?;

    // (g) Guarded Theta with invariant seq param, ArrayGet + ArraySet, and Bool-const Gamma
    let (g_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g_f, &[z0])?;
    let (g_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (t_ok, p_ok) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(i64_f()), ParamSpec::new(af_i.clone())],
    )?;
    let (_, one_k) = b.emit_const(t_ok, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, ni_k) = b.emit_prim(t_ok, PrimOp::Add, &[p_ok[0], one_k], i64_f(), sp)?;
    let (_, lk) = b.emit_prim(t_ok, PrimOp::ArrayLen, &[p_ok[1]], i64_f(), sp)?;
    let (_, cd_k) = b.emit_prim(t_ok, PrimOp::Lt, &[ni_k, lk], bool_f(), sp)?;
    let (_, _) = b.emit_prim(t_ok, PrimOp::ArrayGet, &[p_ok[1], p_ok[0]], i64_f(), sp)?;
    let (_, _) = b.emit_prim(
        t_ok,
        PrimOp::ArraySet,
        &[p_ok[1], p_ok[0], one_k],
        af_i.clone(),
        sp,
    )?;
    b.set_region_results(t_ok, &[cd_k, ni_k, p_ok[1]])?;
    let (_, tk_o) = b.emit_theta(g_t, t_ok, &[z0, p1[3]], &[i64_f(), af_i.clone()], sp)?;
    b.set_region_results(g_t, &[tk_o[0]])?;
    let (_, g_res) = b.emit_gamma(r1, entry_lt, &[], &[g_f, g_t], &[i64_f()], sp)?;

    let (g2_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g2_f, &[z0])?;
    let (g2_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g2_t, &[g_res[0]])?;
    let (_, g2_res) = b.emit_gamma(r1, btrue, &[], &[g2_f, g2_t], &[i64_f()], sp)?;

    // (h) Inclusive Le, RegionParam next_vid, non-Int const in Add, and mutated seq param
    let (t_le, p_le) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(i64_f())])?;
    let (_, one_l) = b.emit_const(t_le, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, ni_l) = b.emit_prim(t_le, PrimOp::Add, &[p_le[0], one_l], i64_f(), sp)?;
    let (_, cd_l) = b.emit_prim(t_le, PrimOp::Le, &[ni_l, p1[0]], bool_f(), sp)?;
    b.set_region_results(t_le, &[cd_l, ni_l])?;
    let (_, _) = b.emit_theta(r1, t_le, &[z0], &[i64_f()], sp)?;

    let (t_rp, p_rp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(i64_f())])?;
    let (_, cd_rp) = b.emit_prim(t_rp, PrimOp::Lt, &[p_rp[0], p1[0]], bool_f(), sp)?;
    b.set_region_results(t_rp, &[cd_rp, p_rp[0]])?;
    let (_, _) = b.emit_theta(r1, t_rp, &[z0], &[i64_f()], sp)?;

    let (t_bc, p_bc) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(i64_f())])?;
    let (_, add_bc) = b.emit_prim(t_bc, PrimOp::Add, &[p_bc[0], btrue], i64_f(), sp)?;
    let (_, cd_bc) = b.emit_prim(t_bc, PrimOp::Lt, &[p_bc[0], p1[0]], bool_f(), sp)?;
    b.set_region_results(t_bc, &[cd_bc, add_bc])?;
    let (_, _) = b.emit_theta(r1, t_bc, &[z0], &[i64_f()], sp)?;

    let (t_ms, p_ms) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(i64_f()), ParamSpec::new(af_i.clone())],
    )?;
    let (_, one_ms) = b.emit_const(t_ms, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, ni_ms) = b.emit_prim(t_ms, PrimOp::Add, &[p_ms[0], one_ms], i64_f(), sp)?;
    let (_, l_ms) = b.emit_prim(t_ms, PrimOp::ArrayLen, &[p_ms[1]], i64_f(), sp)?;
    let (_, cd_ms) = b.emit_prim(t_ms, PrimOp::Lt, &[ni_ms, l_ms], bool_f(), sp)?;
    let (_, pushed) = b.emit_prim(
        t_ms,
        PrimOp::ArrayPush,
        &[p_ms[1], one_ms],
        af_i.clone(),
        sp,
    )?;
    b.set_region_results(t_ms, &[cd_ms, ni_ms, pushed])?;
    let (_, _) = b.emit_theta(r1, t_ms, &[z0, p1[3]], &[i64_f(), af_i.clone()], sp)?;

    // (i) Guarded Theta with distinct zero const (`z0_box`, no known_bounds -> hits const_i64_of
    //     fallback in both find_guarded_theta_seq and theta_guarded_by_entry_lt), invariant bound
    //     Theta param (`p_eh[2]`), and ElseHandle (both explicit & captured iv_param).
    let (g3_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g3_f, &[z0])?;
    let (g3_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (t_eh, p_eh) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(box_f()),
            ParamSpec::new(af_i.clone()),
            ParamSpec::new(i64_f()),
        ],
    )?;
    let (_, one_e) = b.emit_const(t_eh, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, ni_e) = b.emit_prim(t_eh, PrimOp::Add, &[p_eh[0], one_e], box_f(), sp)?;
    let (_, cd_e) = b.emit_prim(t_eh, PrimOp::Lt, &[ni_e, p_eh[2]], bool_f(), sp)?;
    let (eh_b, eh_p) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::new(af_i.clone()), ParamSpec::new(box_f())],
    )?;
    let (_, eh_g) = b.emit_prim(eh_b, PrimOp::ArrayGet, &[eh_p[0], eh_p[1]], i64_f(), sp)?;
    b.set_region_results(eh_b, &[eh_g])?;
    let (eh_d, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::unknown()),
            ParamSpec::new(af_i.clone()),
            ParamSpec::new(box_f()),
        ],
    )?;
    b.set_region_results(eh_d, &[z0])?;
    let (_, _) = b.emit_else_handle(
        t_eh,
        eh_b,
        &[],
        Some(eh_d),
        &[p_eh[1], p_eh[0]],
        &[i64_f()],
        sp,
    )?;
    // Second ElseHandle with empty `eh_ins` hits `.unwrap_or(iv_param)`.
    let (eh2_b, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, eh2_g) = b.emit_prim(eh2_b, PrimOp::ArrayGet, &[p_eh[1], p_eh[0]], i64_f(), sp)?;
    b.set_region_results(eh2_b, &[eh2_g])?;
    let (eh2_d, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    b.set_region_results(eh2_d, &[z0])?;
    let (_, _) = b.emit_else_handle(t_eh, eh2_b, &[], Some(eh2_d), &[], &[i64_f()], sp)?;
    b.set_region_results(t_eh, &[cd_e, ni_e, p_eh[1], p_eh[2]])?;
    let (_, teh_o) = b.emit_theta(
        g3_t,
        t_eh,
        &[z0_box, p1[3], len_arr],
        &[box_f(), af_i.clone(), i64_f()],
        sp,
    )?;
    b.set_region_results(g3_t, &[teh_o[2]])?;
    let (_, _) = b.emit_gamma(r1, entry_lt_alt, &[], &[g3_f, g3_t], &[i64_f()], sp)?;

    // (j) Gammas holding Thetas with non-Lt selector (Gt) and RegionParam selector (`p1[2]`)
    for sel in [
        b.emit_prim(r1, PrimOp::Gt, &[p1[0], z0], bool_f(), sp)?.1,
        p1[2],
    ] {
        let (gf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(gf, &[z0])?;
        let (gt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tl, pl) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(i64_f())])?;
        let (_, ol) = b.emit_const(tl, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
        let (_, nl) = b.emit_prim(tl, PrimOp::Add, &[pl[0], ol], i64_f(), sp)?;
        let (_, cl) = b.emit_prim(tl, PrimOp::Lt, &[nl, len_arr], bool_f(), sp)?;
        b.set_region_results(tl, &[cl, nl])?;
        let (_, to) = b.emit_theta(gt, tl, &[z0], &[i64_f()], sp)?;
        b.set_region_results(gt, &[to[0]])?;
        let (_, _) = b.emit_gamma(r1, sel, &[], &[gf, gt], &[i64_f()], sp)?;
    }

    // (k) Theta whose condition result is a RegionParam (`origin_node(cond_vid)` -> None)
    let (t_pc, p_pc) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(i64_f())])?;
    b.set_region_results(t_pc, &[p1[2], p_pc[0]])?;
    let (_, _) = b.emit_theta(r1, t_pc, &[z0], &[i64_f()], sp)?;

    b.set_region_results(r1, &[g2_res[0]])?;
    let _ = run_inspect(b, true)?;
    Ok(())
}
