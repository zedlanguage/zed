//! Targeted Wave O21 coverage tests (Part F): SM heap-array & SLP BitXor,
//! mut-LICM ElseHandle & alias paths, and final four-file direct guards.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::InstBuilder;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IdSpan, IntInterval, ModuleBuilder, NodeId,
    ParamSpec, PrimOp, RegionId, RegionKind, ZirModule, ZirType,
};

use super::{build_fixture, lower_aot_and_jit_ok, run_four_file_guards, with_both_mods};
use crate::ssa_theta_dispatch::{is_exit_only_slot, try_emit_state_machine_theta as try_sm};

fn sp() -> Span {
    Span::synthetic()
}

fn build_sm_heap_array_and_slp_xor_mod() -> (ZirModule, Interner) {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(10)),
    ));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));

    let (_, rid, ps) = b
        .begin_function(
            it.intern("sm_arr"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp,
        )
        .expect("sm_arr");
    let (_, z) = b
        .emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .expect("z");
    let (_, one) = b
        .emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
        .expect("1");
    let (_, two) = b
        .emit_const(rid, ConstVal::Int(Int::from(2)), int_f.clone(), sp)
        .expect("2");
    let (_, arr0) = b
        .emit_prim(rid, PrimOp::ArrayMake, &[z, one], arr_f.clone(), sp)
        .expect("a0");
    let (body, bps) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
        )
        .expect("tb");
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("b0");
    let (_, t0) = b
        .emit_const(b0, ConstVal::Bool(true), bool_f.clone(), sp)
        .expect("t0");
    b.set_region_results(b0, &[t0, bps[2], bps[1], bps[2]])
        .expect("r0");

    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("b1");
    let (_, t1) = b
        .emit_const(b1, ConstVal::Bool(true), bool_f.clone(), sp)
        .expect("t1");
    let (_, a1) = b
        .emit_prim(
            b1,
            PrimOp::ArraySet,
            &[bps[1], z, bps[2]],
            arr_f.clone(),
            sp,
        )
        .expect("as");
    b.set_region_results(b1, &[t1, bps[2], a1, bps[2]])
        .expect("r1");

    let (_, f_out) = b
        .emit_const(rid, ConstVal::Bool(false), bool_f.clone(), sp)
        .expect("f2");
    let (b2, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("b2");
    b.set_region_results(b2, &[f_out, two, bps[1], bps[2]])
        .expect("r2");

    let (_, gouts) = b
        .emit_gamma(
            body,
            bps[0],
            &[],
            &[b0, b1, b2],
            &[bool_f, int_f.clone(), arr_f.clone(), int_f.clone()],
            sp,
        )
        .expect("g");
    b.set_region_results(body, &gouts).expect("tbr");
    let (_, touts) = b
        .emit_theta(
            rid,
            body,
            &[z, arr0, ps[0]],
            &[int_f.clone(), arr_f, int_f.clone()],
            sp,
        )
        .expect("th");
    let (_, alen) = b
        .emit_prim(rid, PrimOp::ArrayLen, &[touts[1]], int_f.clone(), sp)
        .expect("al");
    b.set_region_results(rid, &[alen]).expect("fr");

    let (_, xrid, xps) = b
        .begin_function(
            it.intern("slp_xor"),
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
            true,
            sp,
        )
        .expect("sx");
    let (_, x0) = b
        .emit_prim(xrid, PrimOp::BitXor, &[xps[0], xps[1]], int_f.clone(), sp)
        .expect("x0");
    let (_, x1) = b
        .emit_prim(xrid, PrimOp::BitXor, &[xps[2], xps[3]], int_f.clone(), sp)
        .expect("x1");
    let (_, y0) = b
        .emit_prim(xrid, PrimOp::BitXor, &[x0, xps[0]], int_f.clone(), sp)
        .expect("y0");
    let (_, y1) = b
        .emit_prim(xrid, PrimOp::BitXor, &[x1, xps[2]], int_f.clone(), sp)
        .expect("y1");
    let (_, xs) = b
        .emit_prim(xrid, PrimOp::Add, &[y0, y1], int_f, sp)
        .expect("xs");
    b.set_region_results(xrid, &[xs]).expect("xr");
    (b.finish(), it)
}

fn build_mut_licm_else_and_alias_mod() -> (ZirModule, Interner) {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(10)),
    ));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let err_f = EdgeFact::unknown();

    let (_, rid, ps) = b
        .begin_function(
            it.intern("mut_else_alias"),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(EdgeFact::typed(ZirType::Union(vec![
                    ZirType::Array(Box::new(ZirType::Int)),
                    ZirType::Int,
                ]))),
            ],
            true,
            sp,
        )
        .expect("me");
    let (_, z) = b
        .emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .expect("z");
    let (_, one) = b
        .emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
        .expect("1");
    let (body, bps) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        )
        .expect("tb");
    let (_, cond) = b
        .emit_prim(body, PrimOp::Lt, &[bps[1], ps[1]], bool_f.clone(), sp)
        .expect("lt");
    let (_, _lp) = b.emit_load_param(body, 0, arr_f.clone(), sp).expect("lp");
    let (_, _as_ext) = b
        .emit_prim(body, PrimOp::ArraySet, &[ps[0], z, z], arr_f.clone(), sp)
        .expect("as_ext");
    let (ga, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ga");
    b.set_region_results(ga, &[bps[0]]).expect("rga");
    let (gb, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gb");
    b.set_region_results(gb, &[bps[0]]).expect("rgb");
    let (_, g_same) = b
        .emit_gamma(body, cond, &[], &[ga, gb], std::slice::from_ref(&arr_f), sp)
        .expect("gs");

    let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, got) = b
        .emit_prim(
            eb,
            PrimOp::ArrayGet,
            &[g_same[0], bps[1]],
            int_f.clone(),
            sp,
        )
        .expect("ag");
    b.set_region_results(eb, &[got]).expect("reb");
    let (eh, _) = b
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_f)])
        .expect("eh");
    b.set_region_results(eh, &[z]).expect("reh");
    let (_, val) = b
        .emit_else_handle(
            body,
            eb,
            &[ElseArm {
                atom: it.intern("oob"),
                handler: eh,
            }],
            None,
            &[],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("eh_node");

    let (gd1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gd1");
    b.set_region_results(gd1, &[bps[0]]).expect("rgd1");
    let (gd2, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gd2");
    b.set_region_results(gd2, &[ps[0]]).expect("rgd2");
    let (_, _g_diff) = b
        .emit_gamma(
            body,
            cond,
            &[],
            &[gd1, gd2],
            std::slice::from_ref(&arr_f),
            sp,
        )
        .expect("gd");
    let (gs1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gs1");
    let (_, s_in) = b
        .emit_prim(
            gs1,
            PrimOp::ArraySet,
            &[g_same[0], bps[1], val[0]],
            arr_f.clone(),
            sp,
        )
        .expect("asin");
    b.set_region_results(gs1, &[s_in]).expect("rgs1");
    let (gs2, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gs2");
    b.set_region_results(gs2, &[g_same[0]]).expect("rgs2");
    let (_, a_next_v) = b
        .emit_gamma(
            body,
            cond,
            &[],
            &[gs1, gs2],
            std::slice::from_ref(&arr_f),
            sp,
        )
        .expect("gset");
    let a_next = a_next_v[0];
    let (_, i_next) = b
        .emit_prim(body, PrimOp::Add, &[bps[1], one], int_f.clone(), sp)
        .expect("inc");
    b.set_region_results(body, &[cond, a_next, i_next])
        .expect("tbr");
    let (_, touts) = b
        .emit_theta(rid, body, &[ps[0], z], &[arr_f, int_f], sp)
        .expect("th");
    b.set_region_results(rid, &[touts[1]]).expect("fr");
    (b.finish(), it)
}

#[test]
fn covers_sm_heap_array_slp_xor_and_mut_licm_else_paths() {
    let (m1, it1) = build_sm_heap_array_and_slp_xor_mod();
    lower_aot_and_jit_ok(&m1, &it1);

    let (m2, it2) = build_mut_licm_else_and_alias_mod();
    lower_aot_and_jit_ok(&m2, &it2);

    let fx = build_fixture();
    assert!(is_exit_only_slot(&fx.zir, fx.p_int, fx.p_int, fx.p_bool));
    assert!(!is_exit_only_slot(&fx.zir, fx.p_bool, fx.p_int, fx.p_int));
}

#[test]
fn covers_final_four_files_direct_guards() {
    let mut it = Interner::new();
    let d_sym = it.intern("d");
    let mut b = ModuleBuilder::new();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let i_small = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(10)),
    ));
    let (_, rid, ps) = b
        .begin_function(
            it.intern("f4"),
            &[
                ParamSpec::new(bool_f),
                ParamSpec::new(arr_f),
                ParamSpec::new(i_small.clone()),
            ],
            true,
            sp(),
        )
        .expect("f4");
    let (g1a, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1a");
    b.set_region_results(g1a, &[ps[0], ps[0], ps[1], ps[2]])
        .expect("rg1a");
    let (g1b, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1b");
    b.set_region_results(g1b, &[ps[0], ps[0], ps[1], ps[2]])
        .expect("rg1b");
    let outs4 = [
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
        i_small,
    ];
    let (gn, g_outs) = b
        .emit_gamma(rid, ps[0], &[], &[g1a, g1b], &outs4, sp())
        .expect("gn");
    b.set_region_results(rid, &g_outs).expect("rf");
    let zir = b.finish();
    let mut rc = zed_zir::plan_module_rc(&zir).expect("rc");

    let mut z2 = zir.clone();
    z2.regions.get_mut(g1a).expect("g1a").results.clear();
    z2.regions
        .get_mut(rid)
        .expect("rid")
        .nodes
        .push(NodeId(99_999));
    let mut rc2 = rc.clone();
    rc2.regions.clear();
    with_both_mods(
        &zir,
        &rc,
        |fl| run_four_file_guards(fl, ps[0], ps[1], ps[2], g1a, g1b, rid),
        |fl| run_four_file_guards(fl, ps[0], ps[1], ps[2], g1a, g1b, rid),
    );
    with_both_mods(
        &z2,
        &rc2,
        |fl| run_four_file_guards(fl, ps[0], ps[1], ps[2], g1a, g1b, rid),
        |fl| run_four_file_guards(fl, ps[0], ps[1], ps[2], g1a, g1b, rid),
    );
    rc.node_ops.insert(
        gn,
        zed_zir::NodeRcOps {
            pre: vec![zed_zir::RcOp::Drop(ps[2])],
            post: Vec::new(),
            input_modes: Vec::new(),
        },
    );
    let z_sm = zir.clone();
    let mut rc_pre = rc.clone();
    rc_pre.regions.clear();
    rc_pre.node_ops.insert(
        gn,
        zed_zir::NodeRcOps {
            pre: vec![zed_zir::RcOp::Drop(ps[2])],
            post: Vec::new(),
            input_modes: Vec::new(),
        },
    );
    let rc_empty = zed_zir::ModuleRcPlan::default();
    let mut z_bad_n = z_sm.clone();
    z_bad_n.regions.get_mut(rid).expect("rid").nodes = vec![NodeId(99_999)];
    let mut z_no_vp = z_sm.clone();
    z_no_vp.value_pool.clear();
    let mut z_no_rp = z_sm.clone();

    z_no_rp.region_pool.clear();
    let mut z_bad_br = zir.clone();
    z_bad_br.region_pool[1] = RegionId(99_999);
    let rmut = z_bad_br.regions.get_mut(rid).expect("rid");
    rmut.nodes.push(NodeId(99_999));
    rmut.results = vec![ps[2]];
    for (zm, rm, ins) in [
        (&z_sm, &rc_pre, &[ps[0], ps[1], ps[2]][..]),
        (&z_bad_n, &rc_empty, &[ps[0], ps[1], ps[2]][..]),
        (&z_no_vp, &rc_empty, &[ps[0], ps[1], ps[2]][..]),
        (&z_no_rp, &rc_empty, &[ps[0], ps[1], ps[2]][..]),
        (&zir, &rc_empty, &[][..]),
    ] {
        with_both_mods(
            zm,
            rm,
            |fl| {
                let _ = try_sm(fl, rid, ins, &[]);
            },
            |fl| {
                let _ = try_sm(fl, rid, ins, &[]);
            },
        );
    }
    let mut rc_bad = rc.clone();
    rc_bad
        .regions
        .get_mut(rid)
        .expect("rr")
        .node_order
        .push(NodeId(99_999));
    let mut z_bad_out = z_sm.clone();
    z_bad_out.nodes.get_mut(gn).expect("gn").outputs = IdSpan::new(999, 4);
    with_both_mods(
        &z_bad_out,
        &rc_empty,
        |fl| {
            let _ = try_sm(fl, rid, &[ps[0], ps[1], ps[2]], &[]);
        },
        |fl| {
            let _ = try_sm(fl, rid, &[ps[0], ps[1], ps[2]], &[]);
        },
    );
    let mut z_oob_v = zir.clone();
    z_oob_v.values.get_mut(g_outs[0]).expect("v").origin = zed_zir::ValueOrigin::NodeOutput {
        node: NodeId(99_999),
        index: 0,
    };
    assert_eq!(
        crate::ssa_theta_dispatch::const_int(&z_oob_v, g_outs[0]),
        None
    );
    assert!(!is_exit_only_slot(&z_oob_v, ps[2], g_outs[3], g_outs[0]));
    fn emit_bad_br<M: cranelift_module::Module>(
        fl: &mut crate::ssa_lower::FuncLowerCtx<'_, '_, M>,
        ps: &[zed_zir::ValueId],
        rid: RegionId,
        g1a: RegionId,
        d_sym: zed_intern::SymId,
    ) {
        let vb = fl.builder.ins().iconst(cranelift_codegen::ir::types::I8, 1);
        fl.set_val(ps[0], crate::abi_map::SsaVal::Bool(vb));
        let _ = crate::ssa_ctrl::emit_gamma(
            fl,
            IdSpan::new(0, 2),
            &[ps[0]],
            &[ps[2]],
            Default::default(),
        );
        let _ = crate::ssa_ctrl::emit_else_handle(
            fl,
            rid,
            g1a,
            IdSpan::EMPTY,
            Some(RegionId(99_999)),
            &[],
            &[ps[2]],
        );
        let _ = crate::ssa_flat_else::try_emit_fused_else_flat_op(
            fl,
            rid,
            &[],
            &[ps[2]],
            &[crate::abi_map::ValRepr::UnboxedI64],
        );
        let fid0 = zed_zir::FuncId(0);
        fl.mctx.funcs.insert(
            fid0,
            crate::ssa_lower::FuncMeta {
                clif_id: fl.mctx.rt.inc_rc,
                zir_id: fid0,
                name: d_sym,
                body: RegionId(99_999),
                span: sp(),
                wrapper_id: fl.mctx.rt.inc_rc,
            },
        );
        let _ = crate::ssa_ctrl::emit_direct_apply(fl, NodeId(0), fid0, &[], &[]);
    }
    with_both_mods(
        &z_bad_br,
        &rc_bad,
        |fl| emit_bad_br(fl, &ps, rid, g1a, d_sym),
        |fl| emit_bad_br(fl, &ps, rid, g1a, d_sym),
    );
}
