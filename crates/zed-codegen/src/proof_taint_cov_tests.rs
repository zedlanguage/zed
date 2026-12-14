//! Additional unit tests covering `RecordMake`, `AtomWrap`, guarded/unguarded
//! native scalar `@intrinsic` propagation, phantom `State` multi-output nodes,
//! and malformed/short-output ZIR guards in `proof_taint.rs`.

#![forbid(unsafe_code)]

use super::super::*;
use super::{TestRes, i64_f, sp};
use crate::proof_fold::region_preorder;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_zir::{
    ConstId, CpuTierSpec, EdgeFact, IntrinsicId, IntrinsicTag, ModuleBuilder, ParamSpec,
    RegionKind, TargetArch,
};

#[test]
fn record_make_atom_wrap_guarded_intrinsic_and_phantom_state() -> TestRes {
    let mut intr = Interner::new();
    let err_sym = intr.intern("fail_tag");
    let field_sym = intr.intern("fld");
    let mut b = ModuleBuilder::new();
    let int_f = i64_f(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let st_f = EdgeFact::typed(ZirType::State(SymId(1)));
    let rec_f = EdgeFact::typed(ZirType::Record(vec![(field_sym, ZirType::Unknown)]));
    let out_i = std::slice::from_ref(&int_f);

    let (f_rec, r_rec, rp) = b.begin_function(
        intr.intern("rec_g"),
        std::slice::from_ref(&ParamSpec::new(int_f.clone())),
        false,
        sp(),
    )?;
    let (_, rc_o) = b.emit_apply(r_rec, ApplyTarget::Direct(f_rec), &[rp[0]], out_i, sp())?;
    let (_, rc_s) = b.emit_prim(r_rec, PrimOp::Add, &[rc_o[0], rp[0]], int_f.clone(), sp())?;
    b.set_region_results(r_rec, &[rc_s])?;

    let (f_gbs, r_gbs, gbp) = b.begin_function(
        intr.intern("bswap_guarded"),
        std::slice::from_ref(&ParamSpec::new(int_f.clone())),
        false,
        sp(),
    )?;
    let (_, gbc) = b.emit_apply(r_gbs, ApplyTarget::Direct(f_rec), &[gbp[0]], out_i, sp())?;
    let (_, gbs) = b.emit_prim(r_gbs, PrimOp::Add, &[gbc[0], gbp[0]], int_f.clone(), sp())?;
    b.set_region_results(r_gbs, &[gbs])?;

    let (f_ubs, r_ubs, ubp) = b.begin_function(
        intr.intern("bswap_leaf"),
        std::slice::from_ref(&ParamSpec::new(int_f.clone())),
        false,
        sp(),
    )?;
    b.set_region_results(r_ubs, &[ubp[0]])?;

    let (_, r_main, mp) = b.begin_function(
        intr.intern("main_cov"),
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(st_f.clone()),
        ],
        true,
        sp(),
    )?;
    let (_, key_c) = b.emit_const(r_main, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;
    let (_, atom_c) = b.emit_const(r_main, ConstVal::Atom(err_sym), unk_f.clone(), sp())?;
    let (_, wrap_v) = b.emit_prim(r_main, PrimOp::AtomWrap(err_sym), &[mp[0]], unk_f, sp())?;
    let (_, rec_odd) = b.emit_prim(
        r_main,
        PrimOp::RecordMake,
        &[key_c, wrap_v],
        rec_f.clone(),
        sp(),
    )?;
    let (_, rec_even) = b.emit_prim(r_main, PrimOp::RecordMake, &[atom_c, key_c], rec_f, sp())?;
    let (_, t_int) = b.emit_prim(r_main, PrimOp::Add, &[mp[0], mp[1]], int_f.clone(), sp())?;

    let (_, ub_taint) = b.emit_apply(r_main, ApplyTarget::Direct(f_ubs), &[t_int], out_i, sp())?;
    let (_, gb_clean) = b.emit_apply(r_main, ApplyTarget::Direct(f_gbs), &[mp[1]], out_i, sp())?;
    let (_, gb_taint) = b.emit_apply(r_main, ApplyTarget::Direct(f_gbs), &[t_int], out_i, sp())?;
    let (_, rec_clean) = b.emit_apply(r_main, ApplyTarget::Direct(f_rec), &[mp[1]], out_i, sp())?;

    let (gsb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gsb, &[mp[1]])?;
    let (_, g_stat) = b.emit_gamma(r_main, mp[2], &[], &[gsb, gsb], out_i, sp())?;

    let (gmb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gmb, &[mp[1], mp[3]])?;
    let (_, g_ph) = b.emit_gamma(
        r_main,
        mp[0],
        &[],
        &[gmb, gmb],
        &[int_f.clone(), st_f],
        sp(),
    )?;

    let (tb_ok, tbp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(tb_ok, &[mp[2], tbp[0]])?;
    let (_, th_ok) = b.emit_theta(r_main, tb_ok, &[mp[1]], out_i, sp())?;
    b.set_region_results(r_main, &[ub_taint[0], gb_taint[0], rec_clean[0], th_ok[0]])?;

    let mut m = b.finish();
    m.cpu_tiers.push(CpuTierSpec::baseline(TargetArch::host()));
    for func in [f_gbs, f_ubs] {
        m.intrinsics.push(IntrinsicTag {
            func,
            id: IntrinsicId::BitBswap,
        });
    }
    let ta = analyze_taint_and_calls(&m, &ModuleRcPlan::default(), &region_preorder(&m));
    assert!(ta.forced_boxed[wrap_v.index()] && ta.forced_boxed[rec_odd.index()]);
    assert!(!ta.forced_boxed[rec_even.index()] && !ta.forced_boxed[key_c.index()]);
    assert!(ta.forced_boxed[ub_taint[0].index()] && !ta.forced_boxed[gb_clean[0].index()]);
    assert!(ta.forced_boxed[gb_taint[0].index()] && ta.forced_boxed[rec_clean[0].index()]);
    assert!(!ta.forced_boxed[g_stat[0].index()] && !ta.forced_boxed[th_ok[0].index()]);
    assert!(ta.forced_boxed[g_ph[0].index()] && !ta.forced_boxed[g_ph[1].index()]);
    Ok(())
}

#[test]
fn malformed_ir_and_short_output_bounds_guards() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = i64_f(0, 10);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let out_i = std::slice::from_ref(&int_f);

    let (f_two, r_two, tp) = b.begin_function(
        intr.intern("two_res"),
        std::slice::from_ref(&ParamSpec::new(unk_f.clone())),
        false,
        sp(),
    )?;
    b.set_region_results(r_two, &[tp[0], tp[0]])?;

    let (_, root, ps) = b.begin_function(
        intr.intern("bounds_fn"),
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(bool_f)],
        true,
        sp(),
    )?;
    let (lp_bad_out, _) = b.emit_load_param(root, 0, unk_f.clone(), sp())?;
    let (lp_bad_reg, _) = b.emit_load_param(root, 0, unk_f.clone(), sp())?;
    let (bad_const, _) = b.emit_const(root, ConstVal::Int(Int::from(1)), int_f.clone(), sp())?;

    let (eb0, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb0, &[ps[0]])?;
    let _ = b.emit_else_handle(root, eb0, &[], None, &[], &[], sp())?;

    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb2, &[ps[0], ps[0]])?;
    let _ = b.emit_else_handle(root, eb2, &[], None, &[], out_i, sp())?;

    let (gb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb2, &[ps[0], ps[0]])?;
    let _ = b.emit_gamma(root, ps[1], &[], &[gb2, gb2], out_i, sp())?;
    let (g_empty_in, _) = b.emit_gamma(root, ps[1], &[], &[gb2, gb2], out_i, sp())?;

    let (tb2, _) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(unk_f.clone())])?;
    b.set_region_results(tb2, &[ps[1], ps[0], ps[0]])?;
    let _ = b.emit_theta(root, tb2, &[ps[0]], out_i, sp())?;
    let _ = b.emit_theta(root, RegionId(999), &[], out_i, sp())?;

    let (_, short_ap) = b.emit_apply(root, ApplyTarget::Direct(f_two), &[ps[0]], out_i, sp())?;
    let _ = b.emit_apply(root, ApplyTarget::Direct(FuncId(999)), &[ps[0]], &[], sp())?;
    b.set_region_results(root, &short_ap)?;

    let mut m = b.finish();
    if let Some(n) = m.nodes.get_mut(lp_bad_out) {
        n.outputs = IdSpan::new(9999, 1);
    }
    if let Some(n) = m.nodes.get_mut(lp_bad_reg) {
        n.region = RegionId(999);
    }
    if let Some(n) = m.nodes.get_mut(bad_const) {
        n.kind = NodeKind::Const(ConstId(999));
    }
    if let Some(n) = m.nodes.get_mut(g_empty_in) {
        n.inputs = IdSpan::EMPTY;
    }

    let ta = analyze_taint_and_calls(&m, &ModuleRcPlan::default(), &region_preorder(&m));
    assert!(ta.forced_boxed[short_ap[0].index()]);

    let g = build_consumer_graph(&m);
    let ctx = SeedCtx {
        region_calls: &[],
        func_guarded: &[],
        par_bool_inline: &[],
        native_intrinsic_calls: &[],
    };
    let (ab, mut masks, mut work) = (AtomBits::default(), Vec::new(), Vec::new());
    propagate_region_result(
        &m,
        &g,
        &ctx,
        &ab,
        (RegionId(999), 0, 1),
        &mut masks,
        &mut work,
    );
    Ok(())
}
