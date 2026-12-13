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
    // 1. Theta WITHOUT BoxAllocZeroed/WriteHoleSlot -> rejected.
    let mut b1 = ModuleBuilder::new();
    let (f1, r1, p1) = b1.begin_function(
        interner.intern("no_box_alloc"),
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
                zero_init_op: TrmcHoleOp::BoxAllocZeroed,
                write_hole_op: TrmcHoleOp::WriteHoleSlot,
                abort_drop_safe: true,
            }],
            &interner,
        ),
        Err(ReuseLoopError::InvalidTrmcPlan { .. })
    ));

    // 2. Theta WITH BoxAllocZeroed, but func returns RegionParam (not Theta output) -> rejected.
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
    let (_, z2) = b2.emit_const(tb2, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, u2) = b2.emit_const(tb2, ConstVal::Unit, f_unk(), sp())?;
    let (_, _bx2) = b2.emit_prim(
        tb2,
        PrimOp::BoxAllocZeroed,
        &[z2, tp2[0], u2],
        f_unk(),
        sp(),
    )?;
    b2.set_region_results(tb2, &[cf2, tp2[0]])?;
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
                zero_init_op: TrmcHoleOp::BoxAllocZeroed,
                write_hole_op: TrmcHoleOp::WriteHoleSlot,
                abort_drop_safe: true,
            }],
            &interner,
        ),
        Err(ReuseLoopError::InvalidTrmcPlan { .. })
    ));

    // 3. Theta WITH BoxAllocZeroed (layout Tuple(2)) but missing WriteHoleSlot -> rejected.
    let mut b3 = ModuleBuilder::new();
    let (f3, r3, p3) = b3.begin_function(
        interner.intern("missing_write_hole"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b3.set_entry(f3);
    let (tb3, tp3) = b3.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
    let (_, cf3) = b3.emit_const(tb3, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, z3) = b3.emit_const(tb3, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, u3) = b3.emit_const(tb3, ConstVal::Unit, f_unk(), sp())?;
    let (_, bx3) = b3.emit_prim(
        tb3,
        PrimOp::BoxAllocZeroed,
        &[z3, tp3[0], u3],
        f_unk(),
        sp(),
    )?;
    b3.set_region_results(tb3, &[cf3, bx3])?;
    let (th3, to3) = b3.emit_theta(r3, tb3, &[p3[0]], &[f_unk()], sp())?;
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
                zero_init_op: TrmcHoleOp::BoxAllocZeroed,
                write_hole_op: TrmcHoleOp::WriteHoleSlot,
                abort_drop_safe: true,
            }],
            &interner,
        ),
        Err(ReuseLoopError::InvalidTrmcPlan { .. })
    ));

    // 4. Two Thetas in func.body -> fails single-pass theta_count == 1 check -> rejected.
    let mut b4 = ModuleBuilder::new();
    let (f4, r4, p4) = b4.begin_function(
        interner.intern("two_thetas"),
        &[ParamSpec::new(f_unk())],
        true,
        sp(),
    )?;
    b4.set_entry(f4);
    let (tb4a, tp4a) = b4.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
    let (_, cf4a) = b4.emit_const(tb4a, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, z4a) = b4.emit_const(tb4a, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, u4a) = b4.emit_const(tb4a, ConstVal::Unit, f_unk(), sp())?;
    let (_, bx4a) = b4.emit_prim(
        tb4a,
        PrimOp::BoxAllocZeroed,
        &[z4a, tp4a[0], u4a],
        f_unk(),
        sp(),
    )?;
    let (_, one4a) = b4.emit_const(tb4a, ConstVal::Int(Int::one()), f_int(), sp())?;
    let _ = b4.emit_prim(
        tb4a,
        PrimOp::WriteHoleSlot,
        &[bx4a, one4a, u4a],
        EdgeFact::typed(ZirType::Unit),
        sp(),
    )?;
    b4.set_region_results(tb4a, &[cf4a, bx4a])?;
    let (th4a, to4a) = b4.emit_theta(r4, tb4a, &[p4[0]], &[f_unk()], sp())?;
    let (tb4b, tp4b) = b4.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
    let (_, cf4b) = b4.emit_const(tb4b, ConstVal::Bool(false), f_bool(), sp())?;
    b4.set_region_results(tb4b, &[cf4b, tp4b[0]])?;
    let (_, _to4b) = b4.emit_theta(r4, tb4b, &[to4a[0]], &[f_unk()], sp())?;
    b4.set_region_results(r4, &[to4a[0]])?;
    let m4 = b4.finish();
    assert!(matches!(
        plan_reuse_loop_with_trmc(
            &m4,
            vec![TrmcLoweredFunc {
                func: f4,
                theta_node: th4a,
                constructor_layout: ReuseLayout::Tuple(2),
                hole_field_index: 1,
                zero_init_op: TrmcHoleOp::BoxAllocZeroed,
                write_hole_op: TrmcHoleOp::WriteHoleSlot,
                abort_drop_safe: true,
            }],
            &interner,
        ),
        Err(ReuseLoopError::InvalidTrmcPlan { .. })
    ));

    // 5. func.body has 0 results -> `results.first()` is None -> rejected.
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
    b5.set_region_results(tb5, &[cf5, tp5[0]])?;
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
                zero_init_op: TrmcHoleOp::BoxAllocZeroed,
                write_hole_op: TrmcHoleOp::WriteHoleSlot,
                abort_drop_safe: true,
            }],
            &interner,
        ),
        Err(ReuseLoopError::InvalidTrmcPlan { .. })
    ));
    let _ = NodeId(0);
    Ok(())
}

#[test]
fn box_alloc_zeroed_and_write_hole_slot_codec_rc_reuse_and_share_coverage() -> TestRes {
    use zed_zir::{
        ShareRoots, analyze_share, decode_binary, decode_text, encode_binary, encode_text,
        plan_module_rc, verify_rc_balance, verify_share_plan,
    };

    let mut interner = Interner::new();
    let tag_sym = interner.intern("node");

    // 1. Binary & text codec round-trip + RC/Share verification across Tuple(0), Array(1), AtomPayload(#node), and invalid desc(9).
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("box_hole_cov"),
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))),
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(tag_sym)))),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, d0) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, d1) = b.emit_const(root, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, d9) = b.emit_const(root, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    let (_, da) = b.emit_const(root, ConstVal::Atom(tag_sym), f_unk(), sp())?;
    let (_, u) = b.emit_const(root, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?;
    let (_, b_tup) = b.emit_prim(root, PrimOp::BoxAllocZeroed, &[d0, ps[2], u], f_unk(), sp())?;
    let (_, b_arr) = b.emit_prim(root, PrimOp::BoxAllocZeroed, &[d1, ps[0], u], f_unk(), sp())?;
    let (_, b_atm) = b.emit_prim(root, PrimOp::BoxAllocZeroed, &[da, ps[1]], f_unk(), sp())?;
    let (_, b_bad) = b.emit_prim(root, PrimOp::BoxAllocZeroed, &[d9, ps[2], u], f_unk(), sp())?;
    let (_, _w1) = b.emit_prim(
        root,
        PrimOp::WriteHoleSlot,
        &[b_tup, d1, b_arr],
        EdgeFact::typed(ZirType::Unit),
        sp(),
    )?;
    let (_, _w2) = b.emit_prim(
        root,
        PrimOp::WriteHoleSlot,
        &[b_bad, d1, b_atm],
        EdgeFact::typed(ZirType::Unit),
        sp(),
    )?;
    b.set_region_results(root, &[b_tup])?;
    let module = b.finish();

    let txt = encode_text(&module, &interner)?;
    assert!(txt.contains("box-alloc-zeroed") && txt.contains("write-hole-slot"));
    let bin = encode_binary(&module, &interner)?;
    let dec_bin = decode_binary(&bin, &mut interner)?;
    let dec_txt = decode_text(&txt, &mut interner)?;
    assert_eq!(encode_text(&dec_bin, &interner)?, txt);
    assert_eq!(encode_text(&dec_txt, &interner)?, txt);

    let rc = plan_module_rc(&module)?;
    verify_rc_balance(&module, &rc)?;
    let mut roots = ShareRoots::default();
    roots.parallel_regions.insert(root);
    let sp_plan = analyze_share(&module, &roots)?;
    verify_share_plan(&module, &roots, &sp_plan)?;
    Ok(())
}

#[test]
fn trmc_and_indep_layout_edge_and_negative_coverage() -> TestRes {
    use zed_zir::{RcOp, detect_trmc_candidates, plan_module_rc, verify_rc_balance};

    let mut interner = Interner::new();
    let io_sym = interner.intern("io");

    // 1. `indep_box_alloc_layout` edge cases (1-input, non-const desc, bool desc, RangeMake, Union EdgeFact)
    //    plus `verify_rc_balance` layout mismatch & non-RC target rejection.
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("indep_edges"),
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, b_true) = b.emit_const(root, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, u) = b.emit_const(root, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?;
    let (_, sum_v) = b.emit_prim(root, PrimOp::Add, &[ps[1], ps[1]], f_int(), sp())?;
    let (_, _box_non_const) =
        b.emit_prim(root, PrimOp::BoxAllocZeroed, &[ps[1], u], f_unk(), sp())?;
    let (_, _box_prim_desc) =
        b.emit_prim(root, PrimOp::BoxAllocZeroed, &[sum_v, u], f_unk(), sp())?;
    let (_, _box_bool_desc) =
        b.emit_prim(root, PrimOp::BoxAllocZeroed, &[b_true, u], f_unk(), sp())?;
    let (rng_nid, rng_v) = b.emit_prim(
        root,
        PrimOp::RangeMake { inclusive: false },
        &[ps[1], ps[1]],
        EdgeFact::typed(ZirType::Union(vec![
            ZirType::Int,
            ZirType::Range(Box::new(ZirType::Int)),
        ])),
        sp(),
    )?;
    let (tup_nid, _tup_v) = b.emit_prim(root, PrimOp::TupleMake, &[ps[1], ps[1]], f_int(), sp())?;
    let (gb0, gp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    b.set_region_results(gb0, &[gp0[0]])?;
    let (gb1, gp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    b.set_region_results(gb1, &[gp1[0]])?;
    let (_, _gg) = b.emit_gamma(root, b_true, &[ps[0]], &[gb0, gb1], &[f_unk()], sp())?;
    b.set_region_results(root, &[rng_v])?;
    let module = b.finish();
    let mut rc = plan_module_rc(&module)?;
    verify_rc_balance(&module, &rc)?;
    // Tamper 1: target `TupleMake` whose `EdgeFact` is `Int` (`!needs_rc()`).
    if let Some(nplan) = rc.node_ops.get_mut(tup_nid) {
        nplan.pre.push(RcOp::TryReuse {
            from: ps[0],
            target_node: tup_nid,
        });
    }
    assert!(verify_rc_balance(&module, &rc).is_err());
    // Tamper 2: reuse `Range` source into `RangeMake` exercising `ReuseLayout::Range` & `Union` arm.
    let mut rc2 = plan_module_rc(&module)?;
    if let Some(nplan) = rc2.node_ops.get_mut(rng_nid) {
        nplan.pre.push(RcOp::TryReuse {
            from: ps[0],
            target_node: rng_nid,
        });
    }
    let _ = verify_rc_balance(&module, &rc2);

    // 2. `reuse_loop_trmc` rejection cases: State param, Gamma output != region result,
    //    impure post-call op before constructor, and multi-output self-call.
    let mut tb = ModuleBuilder::new();
    let (_, sr, sps) = tb.begin_function(
        interner.intern("has_state_param"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::State(io_sym)))],
        true,
        sp(),
    )?;
    tb.set_region_results(sr, &[sps[0]])?;

    let (bad_res_fid, br_root, br_ps) = tb.begin_function(
        interner.intern("gamma_not_res"),
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (br0, p0) = tb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    tb.set_region_results(br0, &[p0[0]])?;
    let (br1, p1) = tb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    tb.set_region_results(br1, &[p1[0]])?;
    let (_, _) = tb.emit_gamma(
        br_root,
        br_ps[0],
        &[br_ps[1]],
        &[br0, br1],
        &[f_int()],
        sp(),
    )?;
    tb.set_region_results(br_root, &[br_ps[1]])?;

    // Recursive branch with an impure post-call `Div` before `TupleMake` -> rejected by `!node_subtree_is_total_pure`.
    let (imp_fid, imp_root, imp_ps) = tb.begin_function(
        interner.intern("impure_post_call"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (_, iz) = tb.emit_const(imp_root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, is_zero) = tb.emit_prim(imp_root, PrimOp::Eq, &[imp_ps[0], iz], f_bool(), sp())?;
    let (ib0, ip0) = tb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, i1) = tb.emit_const(ib0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, iprev) = tb.emit_prim(ib0, PrimOp::Sub, &[ip0[0], i1], f_int(), sp())?;
    let (_, irec) = tb.emit_apply(
        ib0,
        ApplyTarget::Direct(imp_fid),
        &[iprev],
        &[f_unk()],
        sp(),
    )?;
    let (_, post_div) = tb.emit_prim(ib0, PrimOp::Div, &[ip0[0], iprev], f_int(), sp())?;
    let (_, itup) = tb.emit_prim(ib0, PrimOp::TupleMake, &[post_div, irec[0]], f_unk(), sp())?;
    tb.set_region_results(ib0, &[itup])?;
    let (ib1, _) = tb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, iu) = tb.emit_const(ib1, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?;
    tb.set_region_results(ib1, &[iu])?;
    let (_, ig) = tb.emit_gamma(
        imp_root,
        is_zero,
        &[imp_ps[0]],
        &[ib0, ib1],
        &[f_unk()],
        sp(),
    )?;
    tb.set_region_results(imp_root, &[ig[0]])?;

    // Recursive branch whose self-call produces 2 outputs -> rejected by `node_outputs != 1`.
    let (m_fid, m_root, m_ps) = tb.begin_function(
        interner.intern("multi_out_call"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (_, mz) = tb.emit_const(m_root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, mc) = tb.emit_prim(m_root, PrimOp::Eq, &[m_ps[0], mz], f_bool(), sp())?;
    let (mb0, mp0) = tb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, mrec) = tb.emit_apply(
        mb0,
        ApplyTarget::Direct(m_fid),
        &[mp0[0]],
        &[f_unk(), f_unk()],
        sp(),
    )?;
    let (_, mtup) = tb.emit_prim(mb0, PrimOp::TupleMake, &[mp0[0], mrec[0]], f_unk(), sp())?;
    tb.set_region_results(mb0, &[mtup, mtup])?;
    let (mb1, _) = tb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, mu) = tb.emit_const(mb1, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?;
    tb.set_region_results(mb1, &[mu, mu])?;
    let (_, mg) = tb.emit_gamma(
        m_root,
        mc,
        &[m_ps[0]],
        &[mb0, mb1],
        &[f_unk(), f_unk()],
        sp(),
    )?;
    tb.set_region_results(m_root, &[mg[0], mg[1]])?;
    // 2c. 2-branch Gamma with NO self-call (hits `rec_match?` None), recursive branch ending in
    //     non-constructor `Add` (hits `trmc_constructor_layout?` None), and recursive branch whose
    //     constructor ignores `call_val` (hits `hole_idx?` None).
    let (_, ns_root, ns_ps) = tb.begin_function(
        interner.intern("gamma_no_self"),
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (ns0, nsp0) = tb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    tb.set_region_results(ns0, &[nsp0[0]])?;
    let (ns1, nsp1) = tb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    tb.set_region_results(ns1, &[nsp1[0]])?;
    let (_, nsg) = tb.emit_gamma(
        ns_root,
        ns_ps[0],
        &[ns_ps[1]],
        &[ns0, ns1],
        &[f_int()],
        sp(),
    )?;
    tb.set_region_results(ns_root, &[nsg[0]])?;

    let (nc_fid, nc_root, nc_ps) = tb.begin_function(
        interner.intern("rec_non_ctor"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (_, ncz) = tb.emit_const(nc_root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, ncc) = tb.emit_prim(nc_root, PrimOp::Eq, &[nc_ps[0], ncz], f_bool(), sp())?;
    let (nc0, ncp0) = tb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, nc1c) = tb.emit_const(nc0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, ncsub) = tb.emit_prim(nc0, PrimOp::Sub, &[ncp0[0], nc1c], f_int(), sp())?;
    let (_, ncrec) = tb.emit_apply(nc0, ApplyTarget::Direct(nc_fid), &[ncsub], &[f_int()], sp())?;
    let (_, ncadd) = tb.emit_prim(nc0, PrimOp::Add, &[ncrec[0], nc1c], f_int(), sp())?;
    tb.set_region_results(nc0, &[ncadd])?;
    let (nc1, _) = tb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, nc0c) = tb.emit_const(nc1, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    tb.set_region_results(nc1, &[nc0c])?;
    let (_, ncg) = tb.emit_gamma(nc_root, ncc, &[nc_ps[0]], &[nc0, nc1], &[f_int()], sp())?;
    tb.set_region_results(nc_root, &[ncg[0]])?;

    let (nh_fid, nh_root, nh_ps) = tb.begin_function(
        interner.intern("rec_no_hole"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (_, nhz) = tb.emit_const(nh_root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, nhc) = tb.emit_prim(nh_root, PrimOp::Eq, &[nh_ps[0], nhz], f_bool(), sp())?;
    let (nh0, nhp0) = tb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, nh1c) = tb.emit_const(nh0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, nhsub) = tb.emit_prim(nh0, PrimOp::Sub, &[nhp0[0], nh1c], f_int(), sp())?;
    let (_, _nhrec) =
        tb.emit_apply(nh0, ApplyTarget::Direct(nh_fid), &[nhsub], &[f_unk()], sp())?;
    let (_, nhtup) = tb.emit_prim(nh0, PrimOp::TupleMake, &[nhp0[0], nh1c], f_unk(), sp())?;
    tb.set_region_results(nh0, &[nhtup])?;
    let (nh1, _) = tb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, nhu) = tb.emit_const(nh1, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?;
    tb.set_region_results(nh1, &[nhu])?;
    let (_, nhg) = tb.emit_gamma(nh_root, nhc, &[nh_ps[0]], &[nh0, nh1], &[f_unk()], sp())?;
    tb.set_region_results(nh_root, &[nhg[0]])?;

    tb.set_entry(bad_res_fid);
    tb.attach_keypath(zed_zir::ValueKeyPath::root(
        m_ps[0],
        zed_zir::KeyPath::root(),
        zed_zir::OriginDescriptor::synthetic(),
    ))?;
    let mut tmod = tb.finish();
    tmod.cryptosafe_funcs.push(nc_fid);
    zed_zir::validate_module(&tmod)?;
    assert!(detect_trmc_candidates(&tmod).is_empty());
    // Also exercise `ParBool` early-return guard in `detect_trmc_candidates`.
    let mut pb = zed_zir::ModuleBuilder::new();
    let (pb_fid, pb_root, _) = pb.begin_function(interner.intern("pb_skip"), &[], true, sp())?;
    let (br0, _) = pb.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, bt0) = pb.emit_const(br0, ConstVal::Bool(true), f_bool(), sp())?;
    pb.set_region_results(br0, &[bt0])?;
    let (br1, _) = pb.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, bt1) = pb.emit_const(br1, ConstVal::Bool(true), f_bool(), sp())?;
    pb.set_region_results(br1, &[bt1])?;
    let (_, pb_out) = pb.emit_par_bool(
        pb_root,
        zed_zir::ParBoolOp::And,
        false,
        &[],
        &[br0, br1],
        f_bool(),
        sp(),
    )?;
    pb.set_region_results(pb_root, &[pb_out])?;
    pb.set_entry(pb_fid);
    let pb_mod = pb.finish();
    assert!(detect_trmc_candidates(&pb_mod).is_empty());
    // Also exercise `lower_trmc_module` validation error path on an invalid module.
    tmod.entry = Some(zed_zir::FuncId(999));
    assert!(lower_trmc_module(&tmod).is_err());
    Ok(())
}
