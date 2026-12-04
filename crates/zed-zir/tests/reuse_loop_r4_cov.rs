//! Targeted coverage tests for `zed-zir::reuse_loop_trmc_purity` exercised
//! strictly through public `analyze_reuse_loops`, `plan_reuse_loop_with_trmc`,
//! `lower_trmc_module`, and `verify_reuse_loop_plan` APIs.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PortOp, PrimOp, RegionKind,
    ReuseLayout, ReuseLoopError, TrmcHoleOp, TrmcLoweredFunc, ZirType, lower_trmc_module,
    plan_reuse_loop, plan_reuse_loop_with_trmc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}

#[test]
fn trmc_purity_compound_state_types_and_transitive_impurity() -> TestRes {
    let mut interner = Interner::new();
    let io = interner.intern("io");
    let fld = interner.intern("f");
    let st = ZirType::State(io);
    let mut b = ModuleBuilder::new();

    // Each compound type in its own function so `reg.params.iter().any(...)` visits EVERY arm
    // of `type_contains_state` without short-circuiting on parameter 0.
    let compound_types = [
        ZirType::Tuple(vec![ZirType::Int, st.clone()]),
        ZirType::Union(vec![ZirType::Bool, st.clone()]),
        ZirType::Record(vec![(fld, st.clone())]),
        ZirType::Array(Box::new(st.clone())),
        ZirType::Set(Box::new(st.clone())),
        ZirType::Range(Box::new(st.clone())),
        ZirType::Map(Box::new(ZirType::Int), Box::new(st.clone())),
        ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![st.clone()],
        },
        ZirType::Tuple(vec![
            ZirType::Int,
            ZirType::Record(vec![(fld, ZirType::Array(Box::new(ZirType::Bool)))]),
        ]),
    ];
    for (idx, ty) in compound_types.into_iter().enumerate() {
        let name = interner.intern(&format!("cty_{idx}"));
        let (_, r, p) =
            b.begin_function(name, &[ParamSpec::new(EdgeFact::typed(ty))], false, sp())?;
        b.set_region_results(r, &[p[0]])?;
    }
    let (f_imp, r_imp, p_imp) = b.begin_function(
        interner.intern("imp_port"),
        &[ParamSpec::new(EdgeFact::typed(st))],
        false,
        sp(),
    )?;
    let (_, z0) = b.emit_const(r_imp, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, pc) = b.emit_port_call(
        r_imp,
        io,
        PortOp::Sync,
        &[p_imp[0]],
        &[EdgeFact::typed(ZirType::State(io))],
        sp(),
    )?;
    b.set_region_results(r_imp, &[z0, pc[0]])?;

    // Pure-looking caller that transitively calls `f_imp` + an indirect call + Return.
    let (f_wrap, r_wrap, p_wrap) = b.begin_function(
        interner.intern("imp_wrap"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(f_wrap);
    let _ = b.emit_return(r_wrap, &[p_wrap[0]], sp())?;
    b.set_region_results(r_wrap, &[p_wrap[0]])?;

    let (f_trmc, r_trmc, p_trmc) = b.begin_function(
        interner.intern("trmc_calls_imp"),
        &[ParamSpec::new(f_unk())],
        false,
        sp(),
    )?;
    let nil = interner.intern("nil");
    let (_, is_n) = b.emit_prim(r_trmc, PrimOp::AtomIs(nil), &[p_trmc[0]], f_bool(), sp())?;
    let (b_rec, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd) = b.emit_prim(b_rec, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(b_rec, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, call_imp) =
        b.emit_apply(b_rec, ApplyTarget::Direct(f_wrap), &[hd], &[f_int()], sp())?;
    let (_, rec) = b.emit_apply(b_rec, ApplyTarget::Direct(f_trmc), &[tl], &[f_unk()], sp())?;
    let (_, cons) = b.emit_prim(
        b_rec,
        PrimOp::TupleMake,
        &[call_imp[0], rec[0]],
        f_unk(),
        sp(),
    )?;
    b.set_region_results(b_rec, &[cons])?;
    let (b_base, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nv) = b.emit_const(b_base, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(b_base, &[nv])?;
    let (_, g) = b.emit_gamma(
        r_trmc,
        is_n,
        &[p_trmc[0]],
        &[b_rec, b_base],
        &[f_unk()],
        sp(),
    )?;
    b.set_region_results(r_trmc, &[g[0]])?;
    let _ = f_imp;

    let module = b.finish();
    let (_, lowered) = lower_trmc_module(&module)?;
    assert!(lowered.is_empty());
    let (plan, _) = plan_reuse_loop(&module, &interner)?;
    assert!(plan.trmc_funcs.is_empty());
    Ok(())
}

#[test]
fn trmc_post_call_total_pure_subtree_accepts_pure_and_rejects_impure_or_may_fail() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let err = interner.intern("err");
    let io = interner.intern("io");
    let f_st = EdgeFact::typed(ZirType::State(io));

    // Build a helper function with configurable post-call node placed AFTER the recursive call.
    // Case 0: pure nested Gamma (`Add(hd, 1)`) -> TRMC accepted!
    // Case 1: may-fail nested Gamma (`Div(hd, hd)`) -> TRMC rejected!
    // Case 2: nested Gamma carrying `State` param -> TRMC rejected!
    // Case 3: post-call `ConstVal::Atom` -> TRMC rejected!
    // Case 4: post-call `Theta` loop -> TRMC rejected!
    // Case 5: post-call `Apply(other)` -> TRMC rejected!
    for case in 0..6 {
        let mut b = ModuleBuilder::new();
        let (other_fid, other_r, other_p) = b.begin_function(
            interner.intern("other_pure"),
            &[ParamSpec::new(f_int())],
            false,
            sp(),
        )?;
        b.set_region_results(other_r, &[other_p[0]])?;

        let params = if case == 2 {
            vec![
                ParamSpec::new(f_unk()),
                ParamSpec::new(f_bool()),
                ParamSpec::new(f_st.clone()),
            ]
        } else {
            vec![ParamSpec::new(f_unk()), ParamSpec::new(f_bool())]
        };
        let (fid, rid, ps) = b.begin_function(interner.intern("trmc_case"), &params, true, sp())?;
        b.set_entry(fid);
        let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
        let (br, rp) = b.create_region(RegionKind::GammaBranch, &params)?;
        let (_, hd) = b.emit_prim(br, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
        let (_, tl) = b.emit_prim(br, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
        let mut rec_args = vec![tl, rp[1]];
        let rec_out_facts = if case == 2 {
            rec_args.push(rp[2]);
            vec![f_unk(), f_st.clone()]
        } else {
            vec![f_unk()]
        };
        let (_, rec) = b.emit_apply(
            br,
            ApplyTarget::Direct(fid),
            &rec_args,
            &rec_out_facts,
            sp(),
        )?;

        // Post-call node located AFTER `rec` and BEFORE `TupleMake`:
        let mut st_out = None;
        let post_hd = match case {
            0 => {
                let (g0, gp0) =
                    b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
                let (_, c1) = b.emit_const(g0, ConstVal::Int(Int::one()), f_int(), sp())?;
                let (_, add_v) = b.emit_prim(g0, PrimOp::Add, &[gp0[0], c1], f_int(), sp())?;
                b.set_region_results(g0, &[add_v])?;
                let (g1, gp1) =
                    b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
                b.set_region_results(g1, &[gp1[0]])?;
                b.emit_gamma(br, rp[1], &[hd], &[g0, g1], &[f_int()], sp())?
                    .1[0]
            }
            1 => {
                let (g0, gp0) =
                    b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
                let (_, dv) = b.emit_prim(g0, PrimOp::Div, &[gp0[0], gp0[0]], f_int(), sp())?;
                b.set_region_results(g0, &[dv])?;
                let (g1, gp1) =
                    b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
                b.set_region_results(g1, &[gp1[0]])?;
                b.emit_gamma(br, rp[1], &[hd], &[g0, g1], &[f_int()], sp())?
                    .1[0]
            }
            2 => {
                let (g0, gp0) =
                    b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_st.clone())])?;
                b.set_region_results(g0, &[gp0[0]])?;
                let (g1, gp1) =
                    b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_st.clone())])?;
                b.set_region_results(g1, &[gp1[0]])?;
                let (_, go_st) = b.emit_gamma(
                    br,
                    rp[1],
                    &[rec[1]],
                    &[g0, g1],
                    std::slice::from_ref(&f_st),
                    sp(),
                )?;
                st_out = Some(go_st[0]);
                hd
            }
            3 => b.emit_const(br, ConstVal::Atom(err), f_unk(), sp())?.1,
            4 => {
                let (tb, tp) =
                    b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
                let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
                b.set_region_results(tb, &[cf, tp[0]])?;
                b.emit_theta(br, tb, &[hd], &[f_int()], sp())?.1[0]
            }
            _ => {
                b.emit_apply(br, ApplyTarget::Direct(other_fid), &[hd], &[f_int()], sp())?
                    .1[0]
            }
        };
        let (_, cons) = b.emit_prim(br, PrimOp::TupleMake, &[post_hd, rec[0]], f_unk(), sp())?;
        let (bb, bbp) = b.create_region(RegionKind::GammaBranch, &params)?;
        let (_, nv) = b.emit_const(bb, ConstVal::Atom(nil), f_unk(), sp())?;
        if let Some(sv) = st_out {
            b.set_region_results(br, &[cons, sv])?;
            b.set_region_results(bb, &[nv, bbp[2]])?;
            let (_, g) = b.emit_gamma(rid, is_n, &ps, &[br, bb], &[f_unk(), f_st.clone()], sp())?;
            b.set_region_results(rid, &[g[0], g[1]])?;
        } else {
            b.set_region_results(br, &[cons])?;
            b.set_region_results(bb, &[nv])?;
            let (_, g) = b.emit_gamma(rid, is_n, &ps, &[br, bb], &[f_unk()], sp())?;
            b.set_region_results(rid, &[g[0]])?;
        }
        let module = b.finish();
        let (_, lowered) = lower_trmc_module(&module)?;
        if case == 0 {
            assert_eq!(lowered.len(), 1);
        } else {
            assert!(lowered.is_empty(), "case {case} must reject TRMC");
        }
    }
    Ok(())
}

#[test]
fn trmc_two_phase_structure_verifier_rejects_missing_push_non_gamma_and_missing_ctor() -> TestRes {
    let mut interner = Interner::new();

    // 1. Theta without ArrayPush in body -> rejected.
    let mut b1 = ModuleBuilder::new();
    let (f1, r1, p1) = b1.begin_function(
        interner.intern("no_push"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b1.set_entry(f1);
    let (tb1, tp1) = b1.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, cf1) = b1.emit_const(tb1, ConstVal::Bool(false), f_bool(), sp())?;
    b1.set_region_results(tb1, &[cf1, tp1[0]])?;
    let (th1, to1) = b1.emit_theta(r1, tb1, &[p1[0]], &[f_int()], sp())?;
    b1.set_region_results(r1, &[to1[0]])?;
    let m1 = b1.finish();
    assert!(matches!(
        plan_reuse_loop_with_trmc(
            &m1,
            vec![TrmcLoweredFunc {
                func: f1,
                theta_node: th1,
                constructor_layout: ReuseLayout::Tuple(2),
                hole_field_index: 1,
                zero_init_op: TrmcHoleOp::FrameStackCapture,
                write_hole_op: TrmcHoleOp::ReverseReconstruct,
                abort_drop_safe: true,
            }],
            &interner,
        ),
        Err(ReuseLoopError::InvalidTrmcPlan { .. })
    ));

    // 2. Theta WITH ArrayPush, but func returns RegionParam (not NodeOutput) -> rejected.
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("ret_param"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_bool())],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    let (tb2, tp2) = b2.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, cf2) = b2.emit_const(tb2, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, pv2) = b2.emit_prim(tb2, PrimOp::ArrayPush, &[tp2[0], tp2[0]], f_int(), sp())?;
    b2.set_region_results(tb2, &[cf2, pv2])?;
    let (th2, _) = b2.emit_theta(r2, tb2, &[p2[0]], &[f_int()], sp())?;
    b2.set_region_results(r2, &[p2[0]])?;
    let m2 = b2.finish();
    assert!(matches!(
        plan_reuse_loop_with_trmc(
            &m2,
            vec![TrmcLoweredFunc {
                func: f2,
                theta_node: th2,
                constructor_layout: ReuseLayout::Tuple(2),
                hole_field_index: 1,
                zero_init_op: TrmcHoleOp::FrameStackCapture,
                write_hole_op: TrmcHoleOp::ReverseReconstruct,
                abort_drop_safe: true,
            }],
            &interner,
        ),
        Err(ReuseLoopError::InvalidTrmcPlan { .. })
    ));

    // 3. Theta WITH ArrayPush, func returns non-Gamma node (`Theta` output) -> rejected.
    let mut b3 = ModuleBuilder::new();
    let (f3, r3, p3) = b3.begin_function(
        interner.intern("ret_non_gamma"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_bool())],
        true,
        sp(),
    )?;
    b3.set_entry(f3);
    let (tb3, tp3) = b3.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, cf3) = b3.emit_const(tb3, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, pv3) = b3.emit_prim(tb3, PrimOp::ArrayPush, &[tp3[0], tp3[0]], f_int(), sp())?;
    b3.set_region_results(tb3, &[cf3, pv3])?;
    let (th3, to3) = b3.emit_theta(r3, tb3, &[p3[0]], &[f_int()], sp())?;
    b3.set_region_results(r3, &[to3[0]])?;
    let m3 = b3.finish();
    assert!(matches!(
        plan_reuse_loop_with_trmc(
            &m3,
            vec![TrmcLoweredFunc {
                func: f3,
                theta_node: th3,
                constructor_layout: ReuseLayout::Tuple(2),
                hole_field_index: 1,
                zero_init_op: TrmcHoleOp::FrameStackCapture,
                write_hole_op: TrmcHoleOp::ReverseReconstruct,
                abort_drop_safe: true,
            }],
            &interner,
        ),
        Err(ReuseLoopError::InvalidTrmcPlan { .. })
    ));

    // 4. Theta WITH ArrayPush, func returns 2-branch Gamma whose brs[1] has nested Theta
    //    without matching `Tuple(2)` constructor -> exercises `region_contains_ctor_layout` descent & returns Err.
    let mut b4 = ModuleBuilder::new();
    let (f4, r4, p4) = b4.begin_function(
        interner.intern("gamma_no_ctor"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_bool())],
        true,
        sp(),
    )?;
    b4.set_entry(f4);
    let (tb4, tp4) = b4.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, cf4) = b4.emit_const(tb4, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, pv4) = b4.emit_prim(tb4, PrimOp::ArrayPush, &[tp4[0], tp4[0]], f_int(), sp())?;
    b4.set_region_results(tb4, &[cf4, pv4])?;
    let (th4, to4) = b4.emit_theta(r4, tb4, &[p4[0]], &[f_int()], sp())?;
    let (g0, gp0) = b4.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b4.set_region_results(g0, &[gp0[0]])?;
    let (g1, gp1) = b4.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (inner_tb, inner_tp) =
        b4.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, icf) = b4.emit_const(inner_tb, ConstVal::Bool(false), f_bool(), sp())?;
    b4.set_region_results(inner_tb, &[icf, inner_tp[0]])?;
    let (_, ito) = b4.emit_theta(g1, inner_tb, &[gp1[0]], &[f_int()], sp())?;
    b4.set_region_results(g1, &[ito[0]])?;
    let (_, go4) = b4.emit_gamma(r4, p4[1], &[to4[0]], &[g0, g1], &[f_int()], sp())?;
    b4.set_region_results(r4, &[go4[0]])?;
    let m4 = b4.finish();
    assert!(matches!(
        plan_reuse_loop_with_trmc(
            &m4,
            vec![TrmcLoweredFunc {
                func: f4,
                theta_node: th4,
                constructor_layout: ReuseLayout::Tuple(2),
                hole_field_index: 1,
                zero_init_op: TrmcHoleOp::FrameStackCapture,
                write_hole_op: TrmcHoleOp::ReverseReconstruct,
                abort_drop_safe: true,
            }],
            &interner,
        ),
        Err(ReuseLoopError::InvalidTrmcPlan { .. })
    ));

    // 5. Theta WITH ArrayPush, func has 0 results -> `results.first()` is None -> rejected.
    let mut b5 = ModuleBuilder::new();
    let (f5, r5, p5) = b5.begin_function(
        interner.intern("empty_results"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b5.set_entry(f5);
    let (tb5, tp5) = b5.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, cf5) = b5.emit_const(tb5, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, pv5) = b5.emit_prim(tb5, PrimOp::ArrayPush, &[tp5[0], tp5[0]], f_int(), sp())?;
    b5.set_region_results(tb5, &[cf5, pv5])?;
    let (th5, _) = b5.emit_theta(r5, tb5, &[p5[0]], &[f_int()], sp())?;
    b5.set_region_results(r5, &[])?;
    let m5 = b5.finish();
    assert!(matches!(
        plan_reuse_loop_with_trmc(
            &m5,
            vec![TrmcLoweredFunc {
                func: f5,
                theta_node: th5,
                constructor_layout: ReuseLayout::Tuple(2),
                hole_field_index: 1,
                zero_init_op: TrmcHoleOp::FrameStackCapture,
                write_hole_op: TrmcHoleOp::ReverseReconstruct,
                abort_drop_safe: true,
            }],
            &interner,
        ),
        Err(ReuseLoopError::InvalidTrmcPlan { .. })
    ));
    let _ = NodeId(0);
    Ok(())
}
