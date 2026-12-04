//! Core functional, composition, TRMC, `REFCOUNT_FRAME`, α-invariance, and
//! lossless binary codec tests for `zed_zir::reuse_loop` (`R4-02b/reuse-opt`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ClosureAllocMode, ConstVal, EdgeFact, ElseArm, ModuleBuilder, NodeKind, ParamSpec,
    PortOp, PrimOp, REFCOUNT_FRAME, ReuseDispatchKind, ReuseLayout, ReuseScope, ReuseSizeClass,
    TrmcHoleOp, ValueHoleNode, ValueHoleOp, ValueHoleProgram, ZirModule, ZirType,
    analyze_frame_callables, compute_reuse_loop_digest, decode_reuse_loop_plan,
    detect_trmc_candidates, encode_reuse_loop_plan, eval_trmc_reference, eval_trmc_value_hole,
    eval_trmc_value_hole_in_place, lower_trmc_module, plan_reuse_loop, plan_reuse_loop_with_trmc,
    verify_rc_balance, verify_reuse_loop_plan,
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
fn f_tup2() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_fn_int_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn build_theta_reuse_module(
    interner: &mut Interner,
    exported_param: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let f = interner.intern("theta_loop");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = if exported_param {
        b.begin_function(
            f,
            &[ParamSpec::new(f_tup2()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?
    } else {
        b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?
    };
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (init_tup, n_val) = if exported_param {
        (ps[0], ps[1])
    } else {
        let (_, t) = b.emit_prim(rid, PrimOp::TupleMake, &[c0, c1], f_tup2(), sp())?;
        (t, ps[0])
    };
    let (tb, tp) = b.create_region(
        zed_zir::RegionKind::ThetaBody,
        &[ParamSpec::new(f_tup2()), ParamSpec::new(f_int())],
    )?;
    let (_, a) = b.emit_prim(tb, PrimOp::TupleGet(0), &[tp[0]], f_int(), sp())?;
    let (_, d) = b.emit_prim(tb, PrimOp::TupleGet(1), &[tp[0]], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, a2) = b.emit_prim(tb, PrimOp::Add, &[a, one], f_int(), sp())?;
    let (_, next_t) = b.emit_prim(tb, PrimOp::TupleMake, &[a2, d], f_tup2(), sp())?;
    let (_, rem) = b.emit_prim(tb, PrimOp::Sub, &[tp[1], one], f_int(), sp())?;
    let (_, z) = b.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Gt, &[rem, z], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, next_t, rem])?;
    let (_, outs) = b.emit_theta(rid, tb, &[init_tup, n_val], &[f_tup2(), f_int()], sp())?;
    b.set_region_results(rid, &[outs[0]])?;
    Ok(b.finish())
}

#[test]
fn theta_and_recursive_reuse_static_unique_vs_dynamic_and_dismantle_restitution() -> TestRes {
    let mut interner = Interner::new();

    // 1. Fresh unique init -> ThetaLoop StaticUnconditionalInPlace (elides rc == 1 check!).
    let m_uniq = build_theta_reuse_module(&mut interner, false)?;
    let (plan_u, rc_u) = plan_reuse_loop(&m_uniq, &interner)?;
    verify_reuse_loop_plan(&m_uniq, &rc_u, &plan_u, &interner)?;
    assert_eq!(plan_u.stats.theta_loop_reuses, 1);
    assert_eq!(plan_u.stats.static_unique_reuses, 1);
    assert_eq!(plan_u.stats.dynamic_rc_reuses, 0);
    assert_eq!(plan_u.reuse_sites[0].scope, ReuseScope::ThetaLoop);
    assert_eq!(
        plan_u.reuse_sites[0].dispatch,
        ReuseDispatchKind::StaticUnconditionalInPlace
    );
    assert_eq!(plan_u.reuse_sites[0].size_class, ReuseSizeClass::WordSeq(2));
    assert!(plan_u.stats.to_string().contains("static_unique=1"));

    // 2. Exported param init -> ThetaLoop DynamicCheckRcOne (NEVER forged StaticUnique!).
    let m_dyn = build_theta_reuse_module(&mut interner, true)?;
    let (plan_d, rc_d) = plan_reuse_loop(&m_dyn, &interner)?;
    verify_reuse_loop_plan(&m_dyn, &rc_d, &plan_d, &interner)?;
    assert_eq!(plan_d.stats.theta_loop_reuses, 1);
    assert_eq!(plan_d.stats.static_unique_reuses, 0);
    assert_eq!(plan_d.stats.dynamic_rc_reuses, 1);
    assert_eq!(
        plan_d.reuse_sites[0].dispatch,
        ReuseDispatchKind::DynamicCheckRcOne
    );

    // 3. Non-exported self-recursive helper called with fresh unique Tuple -> RecursiveFunc StaticUnique!
    {
        let f_rec = interner.intern("rec_step");
        let f_main = interner.intern("main_entry");
        let mut b = ModuleBuilder::new();
        let (rec_id, rec_r, rec_p) = b.begin_function(
            f_rec,
            &[ParamSpec::new(f_tup2()), ParamSpec::new(f_int())],
            false,
            sp(),
        )?;
        let (_, z) = b.emit_const(rec_r, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, done) = b.emit_prim(rec_r, PrimOp::Le, &[rec_p[1], z], f_bool(), sp())?;
        let (br_step, sp_p) = b.create_region(
            zed_zir::RegionKind::GammaBranch,
            &[ParamSpec::new(f_tup2()), ParamSpec::new(f_int())],
        )?;
        let (_, x) = b.emit_prim(br_step, PrimOp::TupleGet(0), &[sp_p[0]], f_int(), sp())?;
        let (_, y) = b.emit_prim(br_step, PrimOp::TupleGet(1), &[sp_p[0]], f_int(), sp())?;
        let (_, one) = b.emit_const(br_step, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, x2) = b.emit_prim(br_step, PrimOp::Add, &[x, one], f_int(), sp())?;
        let (_, t2) = b.emit_prim(br_step, PrimOp::TupleMake, &[x2, y], f_tup2(), sp())?;
        let (_, n2) = b.emit_prim(br_step, PrimOp::Sub, &[sp_p[1], one], f_int(), sp())?;
        let (_, rec_out) = b.emit_apply(
            br_step,
            ApplyTarget::Direct(rec_id),
            &[t2, n2],
            &[f_tup2()],
            sp(),
        )?;
        b.set_region_results(br_step, &[rec_out[0]])?;
        let (br_done, dp) = b.create_region(
            zed_zir::RegionKind::GammaBranch,
            &[ParamSpec::new(f_tup2()), ParamSpec::new(f_int())],
        )?;
        b.set_region_results(br_done, &[dp[0]])?;
        let (_, g_out) = b.emit_gamma(
            rec_r,
            done,
            &[rec_p[0], rec_p[1]],
            &[br_step, br_done],
            &[f_tup2()],
            sp(),
        )?;
        b.set_region_results(rec_r, &[g_out[0]])?;

        let (entry_id, er, ep) =
            b.begin_function(f_main, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(entry_id);
        let (_, a0) = b.emit_const(er, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, b0) = b.emit_const(er, ConstVal::Int(Int::from(7)), f_int(), sp())?;
        let (_, fresh) = b.emit_prim(er, PrimOp::TupleMake, &[a0, b0], f_tup2(), sp())?;
        let (_, call_o) = b.emit_apply(
            er,
            ApplyTarget::Direct(rec_id),
            &[fresh, ep[0]],
            &[f_tup2()],
            sp(),
        )?;
        b.set_region_results(er, &[call_o[0]])?;

        let m_rec = b.finish();
        let (plan_r, rc_r) = plan_reuse_loop(&m_rec, &interner)?;
        verify_reuse_loop_plan(&m_rec, &rc_r, &plan_r, &interner)?;
        assert_eq!(plan_r.stats.recursive_func_reuses, 1);
        assert_eq!(plan_r.stats.static_unique_reuses, 1);
        assert_eq!(plan_r.reuse_sites[0].scope, ReuseScope::RecursiveFunc);
        assert_eq!(
            plan_r.reuse_sites[0].dispatch,
            ReuseDispatchKind::StaticUnconditionalInPlace
        );
    }

    // 4. Composition with §2.4.2 DismantleTake/DropResidual + §2.4.1 ElseHandle restitution!
    {
        let f_dis = interner.intern("dismantle_and_restitute");
        let oob = interner.intern("outOfBounds");
        let arr_t = ZirType::Array(Box::new(ZirType::Int));
        let f_agg = EdgeFact::typed(ZirType::Tuple(vec![arr_t.clone(), ZirType::Int]));
        let f_set = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));
        let f_oob = EdgeFact::typed(ZirType::Atom(Some(oob)));
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f_dis,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);

        // Inside ElseBody:
        // - `ps[0]` is used by fallible `ArraySet` AND recovered by handler `eh` (§2.4.1 restitution!),
        // - `agg` is a fresh unique tuple dismantled via `TupleGet(0)` + rebuilt via `TupleMake` (§2.4.2 dismantle!).
        let (eb, _) = b.create_region(zed_zir::RegionKind::ElseBody, &[])?;
        let (_, a0) = b.emit_prim(eb, PrimOp::ArrayMake, &[ps[1]], f_arr_int(), sp())?;
        let (_, agg) = b.emit_prim(eb, PrimOp::TupleMake, &[a0, ps[1]], f_agg.clone(), sp())?;
        let (_, inner) = b.emit_prim(eb, PrimOp::TupleGet(0), &[agg], f_arr_int(), sp())?;
        let (_, tag_i) = b.emit_prim(eb, PrimOp::TupleGet(1), &[agg], f_int(), sp())?;
        let (_, pushed) = b.emit_prim(eb, PrimOp::ArrayPush, &[inner, tag_i], f_arr_int(), sp())?;
        let (_, rebuilt) = b.emit_prim(eb, PrimOp::TupleMake, &[pushed, tag_i], f_agg, sp())?;
        let (_, idx) = b.emit_prim(eb, PrimOp::TupleGet(1), &[rebuilt], f_int(), sp())?;
        let (_, set_v) = b.emit_prim(eb, PrimOp::ArraySet, &[ps[0], idx, ps[1]], f_set, sp())?;
        b.set_region_results(eb, &[set_v])?;

        let (eh, _) =
            b.create_region(zed_zir::RegionKind::ElseHandler, &[ParamSpec::new(f_oob)])?;
        b.set_region_results(eh, &[ps[0]])?;

        let (_, eh_o) = b.emit_else_handle(
            rid,
            eb,
            &[ElseArm {
                atom: oob,
                handler: eh,
            }],
            None,
            &[],
            &[f_arr_int()],
            sp(),
        )?;
        b.set_region_results(rid, &[eh_o[0]])?;
        let m = b.finish();
        let (plan, rc) = plan_reuse_loop(&m, &interner)?;
        verify_reuse_loop_plan(&m, &rc, &plan, &interner)?;
        assert!(plan.stats.dismantle_composed_reuses >= 1);
        assert!(
            plan.reuse_sites
                .iter()
                .any(|s| s.composes_with_dismantle && s.respects_restitution)
        );
        // Restitutable `ps[0]` MUST NOT be paired as a reuse source in `eb`.
        assert!(!plan.reuse_sites.iter().any(|s| s.from == ps[0]));
    }
    Ok(())
}

#[test]
fn value_hole_trmc_detect_lower_sim_and_negative_controls() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let wrap = interner.intern("wrap");
    let f_map = interner.intern("map_list");
    let f_wrap = interner.intern("wrap_rec");
    let f_helper = interner.intern("helper");
    let io = interner.intern("io");

    // 1. Multi-function module: 2-arg cons map (hole=1) + 1-arg AtomWrap (hole=0) + untouched helper!
    let mut b = ModuleBuilder::new();
    let (map_id, mr, mp) = b.begin_function(f_map, &[ParamSpec::new(f_unk())], true, sp())?;
    b.set_entry(map_id);
    let (_, is_nil) = b.emit_prim(mr, PrimOp::AtomIs(nil), &[mp[0]], f_bool(), sp())?;
    let (b_cons, cp) =
        b.create_region(zed_zir::RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, h) = b.emit_prim(b_cons, PrimOp::TupleGet(0), &[cp[0]], f_int(), sp())?;
    let (_, t) = b.emit_prim(b_cons, PrimOp::TupleGet(1), &[cp[0]], f_unk(), sp())?;
    let (_, one) = b.emit_const(b_cons, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, h2) = b.emit_prim(b_cons, PrimOp::Add, &[h, one], f_int(), sp())?;
    let (_, rest) = b.emit_apply(b_cons, ApplyTarget::Direct(map_id), &[t], &[f_unk()], sp())?;
    let (_, cell) = b.emit_prim(b_cons, PrimOp::TupleMake, &[h2, rest[0]], f_unk(), sp())?;
    b.set_region_results(b_cons, &[cell])?;
    let (b_nil, _) =
        b.create_region(zed_zir::RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nil_v) = b.emit_const(b_nil, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(b_nil, &[nil_v])?;
    let (_, gm) = b.emit_gamma(mr, is_nil, &[mp[0]], &[b_cons, b_nil], &[f_unk()], sp())?;
    b.set_region_results(mr, &[gm[0]])?;

    // Unary AtomWrap TRMC (sib_count == 0)
    let (wrap_id, wr, wp) = b.begin_function(f_wrap, &[ParamSpec::new(f_int())], true, sp())?;
    let (_, z0) = b.emit_const(wr, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, is_z) = b.emit_prim(wr, PrimOp::Le, &[wp[0], z0], f_bool(), sp())?;
    let (w_rec, wrp) =
        b.create_region(zed_zir::RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, w1) = b.emit_const(w_rec, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, n1) = b.emit_prim(w_rec, PrimOp::Sub, &[wrp[0], w1], f_int(), sp())?;
    let (_, r1) = b.emit_apply(w_rec, ApplyTarget::Direct(wrap_id), &[n1], &[f_unk()], sp())?;
    let (_, wrapped) = b.emit_prim(w_rec, PrimOp::AtomWrap(wrap), &[r1[0]], f_unk(), sp())?;
    b.set_region_results(w_rec, &[wrapped])?;
    let (w_base, _) =
        b.create_region(zed_zir::RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, base_v) = b.emit_const(w_base, ConstVal::Int(Int::zero()), f_unk(), sp())?;
    b.set_region_results(w_base, &[base_v])?;
    let (_, gw) = b.emit_gamma(wr, is_z, &[wp[0]], &[w_rec, w_base], &[f_unk()], sp())?;
    b.set_region_results(wr, &[gw[0]])?;

    // Untouched helper exercising iterative region cloner across Lambda/Theta/ElseHandle/PortCall/LoadParam.
    let f_st = EdgeFact::typed(ZirType::State(io));
    let (_, hr, hp) = b.begin_function(
        f_helper,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_st.clone())],
        false,
        sp(),
    )?;
    let (_, lp0) = b.emit_load_param(hr, 0, f_int(), sp())?;
    let (lr, lps) = b.create_region(zed_zir::RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr, &[lps[0]])?;
    let (_, lam) = b.emit_lambda(hr, lr, 1, 1, &[], f_fn_int_int(), sp())?;
    let (_, _app) = b.emit_apply(hr, ApplyTarget::Indirect, &[lam, lp0], &[f_int()], sp())?;
    let (_, po) = b.emit_port_call(hr, io, PortOp::Sync, &[hp[1]], &[f_st], sp())?;
    b.set_region_results(hr, &[po[0]])?;

    let m = b.finish();
    let cands = detect_trmc_candidates(&m);
    assert_eq!(cands.len(), 2);
    assert_eq!(cands[0].hole_field_index, 1);
    assert_eq!(cands[0].constructor_layout, ReuseLayout::Tuple(2));
    assert_eq!(cands[1].hole_field_index, 0);
    assert_eq!(cands[1].constructor_layout, ReuseLayout::AtomPayload);

    assert_eq!(REFCOUNT_FRAME, -1);
    assert_eq!(REFCOUNT_FRAME as u64, u64::MAX);
    let (lowered_m, trmc_funcs) = lower_trmc_module(&m)?;
    assert_eq!(trmc_funcs.len(), 2);
    assert!(trmc_funcs.iter().all(|t| {
        t.zero_init_op == TrmcHoleOp::FrameStackCapture
            && t.write_hole_op == TrmcHoleOp::ReverseReconstruct
            && t.abort_drop_safe
    }));
    // Lowered module has ZERO remaining TRMC self-recursive candidates!
    assert!(detect_trmc_candidates(&lowered_m).is_empty());
    let (plan, rc) = plan_reuse_loop_with_trmc(&lowered_m, trmc_funcs, &interner)?;
    verify_rc_balance(&lowered_m, &rc)?;
    verify_reuse_loop_plan(&lowered_m, &rc, &plan, &interner)?;
    assert_eq!(plan.stats.trmc_lowered_funcs, 2);

    // 2. Non-TRMC negative controls (binary tree 2 self-calls, non-constructor Add(rec, 1), dup hole).
    {
        let f_bad = interner.intern("non_trmc");
        for mode in 0..3u8 {
            let mut bm = ModuleBuilder::new();
            let (fid, rid, ps) =
                bm.begin_function(f_bad, &[ParamSpec::new(f_int())], true, sp())?;
            let (_, z) = bm.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, cond) = bm.emit_prim(rid, PrimOp::Le, &[ps[0], z], f_bool(), sp())?;
            let (br0, bp0) =
                bm.create_region(zed_zir::RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
            let (_, one) = bm.emit_const(br0, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, n1) = bm.emit_prim(br0, PrimOp::Sub, &[bp0[0], one], f_int(), sp())?;
            let (_, r1) = bm.emit_apply(br0, ApplyTarget::Direct(fid), &[n1], &[f_unk()], sp())?;
            let out = match mode {
                0 => {
                    let (_, r2) =
                        bm.emit_apply(br0, ApplyTarget::Direct(fid), &[n1], &[f_unk()], sp())?;
                    bm.emit_prim(br0, PrimOp::TupleMake, &[r1[0], r2[0]], f_unk(), sp())?
                        .1
                }
                1 => {
                    bm.emit_prim(br0, PrimOp::Add, &[r1[0], one], f_unk(), sp())?
                        .1
                }
                _ => {
                    bm.emit_prim(br0, PrimOp::TupleMake, &[r1[0], r1[0]], f_unk(), sp())?
                        .1
                }
            };
            bm.set_region_results(br0, &[out])?;
            let (br1, _) =
                bm.create_region(zed_zir::RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
            let (_, zv) = bm.emit_const(br1, ConstVal::Int(Int::zero()), f_unk(), sp())?;
            bm.set_region_results(br1, &[zv])?;
            let (_, g) = bm.emit_gamma(rid, cond, &[ps[0]], &[br0, br1], &[f_unk()], sp())?;
            bm.set_region_results(rid, &[g[0]])?;
            let mb = bm.finish();
            assert!(
                detect_trmc_candidates(&mb).is_empty(),
                "mode {mode} must not match TRMC"
            );
        }
    }

    // 3. Value-Hole 10,000-deep O(1)-stack parity + unique 0-alloc + null-hole early abort drop-safety!
    let deep: Vec<i64> = (0..10_000).collect();
    for (op, unique, frame_cb) in [
        (ValueHoleOp::MapAffine { scale: 3, bias: 1 }, true, true),
        (ValueHoleOp::FilterAtLeast { threshold: 5_000 }, true, true),
        (
            ValueHoleOp::MapFallible {
                bias: 10,
                abort_on: 7_777,
                fail_atom_id: 99,
            },
            false,
            true,
        ),
        (
            ValueHoleOp::MapFallible {
                bias: 10,
                abort_on: 7_777,
                fail_atom_id: 99,
            },
            true,
            false,
        ),
    ] {
        let prog = ValueHoleProgram {
            op,
            input_unique: unique,
            frame_callable_step: frame_cb,
        };
        let r_ref = eval_trmc_reference(&deep, prog);
        let mut cells: Vec<ValueHoleNode> = deep
            .iter()
            .enumerate()
            .map(|(i, &h)| ValueHoleNode {
                head: h,
                tail: (i + 1 < deep.len()).then_some(i + 1),
                rc: if unique { 1 } else { 2 },
            })
            .collect();
        let r_opt = eval_trmc_value_hole(&mut cells, Some(0), prog);
        assert_eq!(r_ref.outcome, r_opt.outcome);
        assert_eq!(r_opt.stats.max_stack_depth, 1);
        assert_eq!(r_opt.stats.live_objects, 0);
        assert!(r_opt.stats.frame_sentinel_verified);
        if unique {
            assert_eq!(r_opt.stats.heap_cell_allocs, 0);
        }
        if frame_cb {
            assert_eq!(r_opt.stats.closure_heap_allocs, 0);
        }
    }
    // Also exercise in-place zero-alloc entrypoint directly.
    let mut small = vec![
        ValueHoleNode {
            head: 1,
            tail: Some(1),
            rc: 1,
        },
        ValueHoleNode {
            head: 2,
            tail: None,
            rc: 1,
        },
    ];
    let (head_opt, st_ip) = eval_trmc_value_hole_in_place(
        &mut small,
        Some(0),
        ValueHoleProgram {
            op: ValueHoleOp::MapAffine { scale: 2, bias: 5 },
            input_unique: true,
            frame_callable_step: true,
        },
    )
    .map_err(|(a, _)| format!("unexpected abort {a}"))?;
    assert_eq!(head_opt, Some(0));
    assert_eq!(st_ip.heap_cell_allocs, 0);
    assert_eq!(st_ip.in_place_reuses, 2);
    assert_eq!(small[0].head, 7);
    assert_eq!(small[1].head, 9);
    Ok(())
}

#[test]
fn frame_callables_64_param_boundary_scrub_and_alpha_invariant_codec() -> TestRes {
    let mut interner = Interner::new();
    let f_ho = interner.intern("apply_66");
    let f_call = interner.intern("caller");

    // Function with 66 parameters:
    // - param 0..64: even params invoked via Apply(Indirect) (non-escaping!), odd params stored in Tuple (escaping!).
    // - param 64 & 65 (>= 64): invoked via Apply(Indirect), MUST still be conservatively treated as escaping!
    let mut b = ModuleBuilder::new();
    let params_66: Vec<ParamSpec> = (0..66).map(|_| ParamSpec::new(f_fn_int_int())).collect();
    let (ho_id, hr, hp) = b.begin_function(f_ho, &params_66, true, sp())?;
    let (_, c1) = b.emit_const(hr, ConstVal::Int(Int::one()), f_int(), sp())?;
    let mut acc = c1;
    for i in (0..66).step_by(2) {
        let (_, r) = b.emit_apply(hr, ApplyTarget::Indirect, &[hp[i], acc], &[f_int()], sp())?;
        acc = r[0];
    }
    let mut esc_args = Vec::new();
    for i in (1..64).step_by(2) {
        esc_args.push(hp[i]);
    }
    let (_, esc_tup) = b.emit_prim(hr, PrimOp::TupleMake, &esc_args, f_unk(), sp())?;
    let (_, res) = b.emit_prim(hr, PrimOp::TupleMake, &[acc, esc_tup], f_unk(), sp())?;
    b.set_region_results(hr, &[res])?;

    // Caller passes a fresh Lambda to each slot 0..66; also creates two back-to-back
    // non-escaping 1-capture closures to trigger FrameCallable TryReuse scrubbing!
    let (cid, cr, cp) = b.begin_function(f_call, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(cid);
    let mut lam_nodes = Vec::with_capacity(66);
    let mut lam_vals = Vec::with_capacity(66);
    for _ in 0..66 {
        let (lr, lp) = b.create_region(
            zed_zir::RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, s) = b.emit_prim(lr, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?;
        b.set_region_results(lr, &[s])?;
        let (ln, lv) = b.emit_lambda(cr, lr, 1, 1, &[cp[0]], f_fn_int_int(), sp())?;
        lam_nodes.push(ln);
        lam_vals.push(lv);
    }
    let (_, call_o) = b.emit_apply(cr, ApplyTarget::Direct(ho_id), &lam_vals, &[f_unk()], sp())?;
    b.set_region_results(cr, &[call_o[0]])?;

    let m = b.finish();
    let (escapes, closures) = analyze_frame_callables(&m)?;
    assert_eq!(escapes[ho_id.0 as usize].param_count, 66);
    let expected_mask: u64 = 0x5555_5555_5555_5555; // even bits 0,2,..,62 = 1; odd = 0
    assert_eq!(
        escapes[ho_id.0 as usize].nonescaping_fn_params,
        expected_mask
    );
    assert!(escapes[ho_id.0 as usize].param_is_nonescaping(0));
    assert!(!escapes[ho_id.0 as usize].param_is_nonescaping(1));
    assert!(escapes[ho_id.0 as usize].param_is_nonescaping(62));
    assert!(!escapes[ho_id.0 as usize].param_is_nonescaping(63));
    assert!(!escapes[ho_id.0 as usize].param_is_nonescaping(64));
    assert!(!escapes[ho_id.0 as usize].param_is_nonescaping(65));
    assert_eq!(closures.len(), 66);

    let (plan, rc) = plan_reuse_loop(&m, &interner)?;
    verify_reuse_loop_plan(&m, &rc, &plan, &interner)?;
    assert_eq!(plan.nonescaping_mask(ho_id), expected_mask);
    // Slots 0,2,..,62 (32 lambdas) are FrameCallable; odd 1..63 (32) + slots 64,65 (2) = 34 HeapRc!
    assert_eq!(plan.stats.frame_callable_closures, 32);
    assert_eq!(plan.stats.heap_rc_closures, 34);
    assert_eq!(
        plan.closure_mode(lam_nodes[0]),
        Some(ClosureAllocMode::FrameCallable)
    );
    assert_eq!(
        plan.closure_mode(lam_nodes[1]),
        Some(ClosureAllocMode::HeapRc)
    );
    assert_eq!(
        plan.closure_mode(lam_nodes[62]),
        Some(ClosureAllocMode::FrameCallable)
    );
    assert_eq!(
        plan.closure_mode(lam_nodes[64]),
        Some(ClosureAllocMode::HeapRc)
    );
    assert_eq!(
        plan.closure_sites
            .iter()
            .find(|c| c.lambda_node == lam_nodes[0])
            .and_then(|c| c.refcount_sentinel),
        Some(REFCOUNT_FRAME)
    );

    // Binary codec lossless roundtrip + α-invariance across renamed symbols!
    let encoded = encode_reuse_loop_plan(&plan);
    let decoded = decode_reuse_loop_plan(&encoded)?;
    assert_eq!(decoded, plan);
    verify_reuse_loop_plan(&m, &rc, &decoded, &interner)?;

    let mut interner2 = Interner::new();
    let _noise = interner2.intern("unrelated_first_symbol");
    let m_a = build_theta_reuse_module(&mut interner, false)?;
    let m_b = build_theta_reuse_module(&mut interner2, false)?;
    let (pa, _) = plan_reuse_loop(&m_a, &interner)?;
    let (pb, _) = plan_reuse_loop(&m_b, &interner2)?;
    assert_eq!(
        compute_reuse_loop_digest(&pa, &m_a, &interner)?,
        compute_reuse_loop_digest(&pb, &m_b, &interner2)?
    );
    assert!(
        m_a.nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Theta { .. }))
    );
    Ok(())
}

#[test]
fn covers_cloner_escape_wire_and_trmc_edge_cases() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let oob = interner.intern("oob");
    let f_trmc = interner.intern("trmc_nested_base");
    let f_help = interner.intern("helper_all_kinds");
    let f_callee = interner.intern("shared_callee");
    let f_ret = interner.intern("early_ret");

    // 1. Invalid ZirModule error paths (out-of-bounds entry FuncId).
    let invalid = ZirModule {
        entry: Some(zed_zir::FuncId(99)),
        ..ZirModule::default()
    };
    assert!(plan_reuse_loop(&invalid, &interner).is_err());
    assert!(lower_trmc_module(&invalid).is_err());

    // 2. Module combining TRMC (with nested Gamma inside base branch!) + untouched helper
    //    exercising Theta, Gamma, ElseHandle (arm + default_arm + forwarded inputs),
    //    LoadParam, Return, non-escaping Lambda in Theta/Gamma/ElseHandle, and shared Direct call.
    let mut b = ModuleBuilder::new();
    let (cid, cr, cp) = b.begin_function(f_callee, &[ParamSpec::new(f_tup2())], false, sp())?;
    let (_, c0) = b.emit_prim(cr, PrimOp::TupleGet(0), &[cp[0]], f_int(), sp())?;
    b.set_region_results(cr, &[c0])?;

    let (tfid, tr, tp) = b.begin_function(
        f_trmc,
        &[ParamSpec::new(f_unk()), ParamSpec::new(f_bool())],
        true,
        sp(),
    )?;
    b.set_entry(tfid);
    let (_, is_n) = b.emit_prim(tr, PrimOp::AtomIs(nil), &[tp[0]], f_bool(), sp())?;
    let (br_r, rp) = b.create_region(
        zed_zir::RegionKind::GammaBranch,
        &[ParamSpec::new(f_unk()), ParamSpec::new(f_bool())],
    )?;
    let (_, h) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, rec) = b.emit_apply(
        br_r,
        ApplyTarget::Direct(tfid),
        &[tl, rp[1]],
        &[f_unk()],
        sp(),
    )?;
    let (_, cons) = b.emit_prim(br_r, PrimOp::TupleMake, &[h, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_r, &[cons])?;

    // Base branch contains an inner Gamma (exercises clone_node_iterative child-region loop!).
    let (br_b, bp) = b.create_region(
        zed_zir::RegionKind::GammaBranch,
        &[ParamSpec::new(f_unk()), ParamSpec::new(f_bool())],
    )?;
    let (ib0, _) = b.create_region(zed_zir::RegionKind::GammaBranch, &[])?;
    let (_, n0) = b.emit_const(ib0, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(ib0, &[n0])?;
    let (ib1, _) = b.create_region(zed_zir::RegionKind::GammaBranch, &[])?;
    let (_, n1) = b.emit_const(ib1, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(ib1, &[n1])?;
    let (_, ig) = b.emit_gamma(br_b, bp[1], &[], &[ib0, ib1], &[f_unk()], sp())?;
    b.set_region_results(br_b, &[ig[0]])?;

    let (_, tg) = b.emit_gamma(tr, is_n, &[tp[0], tp[1]], &[br_r, br_b], &[f_unk()], sp())?;
    b.set_region_results(tr, &[tg[0]])?;

    // Untouched helper with Theta + Gamma + ElseHandle (arm + default + fwd) + shared Direct call.
    let (_, hr, hp) = b.begin_function(
        f_help,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_bool())],
        false,
        sp(),
    )?;
    let (_, lp_i) = b.emit_load_param(hr, 0, f_int(), sp())?;
    let (_, tup_shared) = b.emit_prim(hr, PrimOp::TupleMake, &[lp_i, hp[0]], f_tup2(), sp())?;
    // Two uses of tup_shared force RcOp::Dup and non-Owned call arg wiring!
    let (_, call1) = b.emit_apply(
        hr,
        ApplyTarget::Direct(cid),
        &[tup_shared],
        &[f_int()],
        sp(),
    )?;
    let (_, call2) = b.emit_apply(
        hr,
        ApplyTarget::Direct(cid),
        &[tup_shared],
        &[f_int()],
        sp(),
    )?;
    let (_, sum_c) = b.emit_prim(hr, PrimOp::Add, &[call1[0], call2[0]], f_int(), sp())?;

    // Theta carrying a non-escaping Lambda + borrowed/owned int.
    let (lr, lp) = b.create_region(zed_zir::RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr, &[lp[0]])?;
    let (_, lam_v) = b.emit_lambda(hr, lr, 1, 1, &[], f_fn_int_int(), sp())?;
    let (tb, tps) = b.create_region(
        zed_zir::RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_fn_int_int())],
    )?;
    let (_, app_t) = b.emit_apply(
        tb,
        ApplyTarget::Indirect,
        &[tps[1], tps[0]],
        &[f_int()],
        sp(),
    )?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb, &[cf, app_t[0], tps[1]])?;
    let (_, th_o) = b.emit_theta(hr, tb, &[sum_c, lam_v], &[f_int(), f_fn_int_int()], sp())?;

    // ElseHandle with OWNED forwarded tuple input, explicit ElseArm, and default_arm!
    let (_, fwd_tup) = b.emit_prim(hr, PrimOp::TupleMake, &[th_o[0], hp[0]], f_tup2(), sp())?;
    let (eb, ep) = b.create_region(zed_zir::RegionKind::ElseBody, &[ParamSpec::new(f_tup2())])?;
    b.set_region_results(eb, &[ep[0]])?;
    let (ea, eap) = b.create_region(
        zed_zir::RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob)))),
            ParamSpec::new(f_tup2()),
        ],
    )?;
    b.set_region_results(ea, &[eap[1]])?;
    let (ed, edp) = b.create_region(
        zed_zir::RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
            ParamSpec::new(f_tup2()),
        ],
    )?;
    b.set_region_results(ed, &[edp[1]])?;
    let (_, eh_o) = b.emit_else_handle(
        hr,
        eb,
        &[ElseArm {
            atom: oob,
            handler: ea,
        }],
        Some(ed),
        &[fwd_tup],
        &[f_tup2()],
        sp(),
    )?;
    let (_, eh_int) = b.emit_prim(hr, PrimOp::TupleGet(0), &[eh_o[0]], f_int(), sp())?;
    let (_, fin_app) = b.emit_apply(
        hr,
        ApplyTarget::Indirect,
        &[th_o[1], eh_int],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(hr, &[fin_app[0]])?;

    // Function with explicit Return node so clone_region_iterative hits NodeKind::Return.
    let (_, rr, rps) = b.begin_function(f_ret, &[ParamSpec::new(f_int())], false, sp())?;
    b.emit_return(rr, &[rps[0]], sp())?;
    b.set_region_results(rr, &[rps[0]])?;

    let m = b.finish();
    let (lowered, tfs) = lower_trmc_module(&m)?;
    assert_eq!(tfs.len(), 1);
    let (plan, rc) = plan_reuse_loop_with_trmc(&lowered, tfs, &interner)?;
    verify_reuse_loop_plan(&lowered, &rc, &plan, &interner)?;

    // Fast-path lower_trmc_module when no TRMC candidates exist.
    let (same, empty_tfs) = lower_trmc_module(&lowered)?;
    assert!(empty_tfs.is_empty());
    assert_eq!(same.funcs.len(), lowered.funcs.len());

    // 3. Exhaustive non-TRMC shapes exercising analyze_trmc_func & match_trmc_recursive_branch:
    //    (a) 0-param func, (b) 3-branch Gamma, (c) self-call before Gamma,
    //    (d) self-call in BOTH branches, (e) self-call nested inside inner Gamma,
    //    (f) ctor not last node in rec branch, (g) call result also used by extra node.
    for shape in 0..7u8 {
        let mut bn = ModuleBuilder::new();
        let fname = interner.intern(&format!("non_trmc_shape_{shape}"));
        if shape == 0 {
            let (fid, rid, _) = bn.begin_function(fname, &[], true, sp())?;
            bn.set_entry(fid);
            let (_, z) = bn.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            bn.set_region_results(rid, &[z])?;
        } else {
            let (fid, rid, ps) =
                bn.begin_function(fname, &[ParamSpec::new(f_int())], true, sp())?;
            bn.set_entry(fid);
            let (_, z) = bn.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, cond) = bn.emit_prim(rid, PrimOp::Le, &[ps[0], z], f_bool(), sp())?;
            if shape == 2 {
                // Self-call BEFORE Gamma.
                let _ = bn.emit_apply(rid, ApplyTarget::Direct(fid), &[ps[0]], &[f_unk()], sp())?;
            }
            let (b0, bp0) =
                bn.create_region(zed_zir::RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
            let (_, one) = bn.emit_const(b0, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, n1) = bn.emit_prim(b0, PrimOp::Sub, &[bp0[0], one], f_int(), sp())?;
            let out0 = match shape {
                4 => {
                    // Self-call nested inside an inner Gamma in rec branch!
                    let (_, c2) = bn.emit_prim(b0, PrimOp::Le, &[n1, one], f_bool(), sp())?;
                    let (ib0, _) = bn.create_region(zed_zir::RegionKind::GammaBranch, &[])?;
                    let (_, r) =
                        bn.emit_apply(ib0, ApplyTarget::Direct(fid), &[n1], &[f_unk()], sp())?;
                    bn.set_region_results(ib0, &[r[0]])?;
                    let (ib1, _) = bn.create_region(zed_zir::RegionKind::GammaBranch, &[])?;
                    bn.set_region_results(ib1, &[n1])?;
                    let (_, ig) = bn.emit_gamma(b0, c2, &[], &[ib0, ib1], &[f_unk()], sp())?;
                    bn.emit_prim(b0, PrimOp::TupleMake, &[one, ig[0]], f_unk(), sp())?
                        .1
                }
                5 => {
                    // Extra node AFTER constructor (ctor is not last node!).
                    let (_, r) =
                        bn.emit_apply(b0, ApplyTarget::Direct(fid), &[n1], &[f_unk()], sp())?;
                    let (_, c) =
                        bn.emit_prim(b0, PrimOp::TupleMake, &[one, r[0]], f_unk(), sp())?;
                    let _ = bn.emit_const(b0, ConstVal::Int(Int::zero()), f_int(), sp())?;
                    c
                }
                6 => {
                    // Call result used by an extra node BEFORE constructor!
                    let (_, r) =
                        bn.emit_apply(b0, ApplyTarget::Direct(fid), &[n1], &[f_unk()], sp())?;
                    let (_, tag) = bn.emit_prim(b0, PrimOp::TupleGet(0), &[r[0]], f_int(), sp())?;
                    bn.emit_prim(b0, PrimOp::TupleMake, &[tag, r[0]], f_unk(), sp())?
                        .1
                }
                _ => {
                    let (_, r) =
                        bn.emit_apply(b0, ApplyTarget::Direct(fid), &[n1], &[f_unk()], sp())?;
                    bn.emit_prim(b0, PrimOp::TupleMake, &[one, r[0]], f_unk(), sp())?
                        .1
                }
            };
            bn.set_region_results(b0, &[out0])?;
            let (b1, bp1) =
                bn.create_region(zed_zir::RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
            let out1 = if shape == 3 {
                // Self-call in BOTH branches!
                let (_, r) =
                    bn.emit_apply(b1, ApplyTarget::Direct(fid), &[bp1[0]], &[f_unk()], sp())?;
                bn.emit_prim(b1, PrimOp::TupleMake, &[bp1[0], r[0]], f_unk(), sp())?
                    .1
            } else {
                bn.emit_const(b1, ConstVal::Atom(nil), f_unk(), sp())?.1
            };
            bn.set_region_results(b1, &[out1])?;
            let mut brs = vec![b0, b1];
            if shape == 1 {
                let (b2, _) =
                    bn.create_region(zed_zir::RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
                let (_, v2) = bn.emit_const(b2, ConstVal::Atom(nil), f_unk(), sp())?;
                bn.set_region_results(b2, &[v2])?;
                brs.push(b2);
            }
            let (_, g) = bn.emit_gamma(rid, cond, &[ps[0]], &brs, &[f_unk()], sp())?;
            bn.set_region_results(rid, &[g[0]])?;
        }
        let mn = bn.finish();
        assert!(
            detect_trmc_candidates(&mn).is_empty(),
            "shape {shape} must not be detected as TRMC"
        );
    }

    // Extra TRMC rejection shapes: (a) 2-result self-call inside Gamma branch,
    // (b) Gamma branch with 2 results (non-scalar branch).
    {
        let f_2out = interner.intern("trmc_two_out");
        let mut b2 = ModuleBuilder::new();
        let (fid, rid, ps) = b2.begin_function(f_2out, &[ParamSpec::new(f_int())], true, sp())?;
        b2.set_entry(fid);
        let (_, z) = b2.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, cond) = b2.emit_prim(rid, PrimOp::Le, &[ps[0], z], f_bool(), sp())?;
        let (br0, bp0) =
            b2.create_region(zed_zir::RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        let (_, one) = b2.emit_const(br0, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, n1) = b2.emit_prim(br0, PrimOp::Sub, &[bp0[0], one], f_int(), sp())?;
        let (_, ro) = b2.emit_apply(
            br0,
            ApplyTarget::Direct(fid),
            &[n1],
            &[f_unk(), f_int()],
            sp(),
        )?;
        let (_, c) = b2.emit_prim(br0, PrimOp::TupleMake, &[ro[0], ro[1]], f_unk(), sp())?;
        b2.set_region_results(br0, &[c])?;
        let (br1, _) =
            b2.create_region(zed_zir::RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        let (_, nv) = b2.emit_const(br1, ConstVal::Atom(nil), f_unk(), sp())?;
        b2.set_region_results(br1, &[nv])?;
        let (_, g) = b2.emit_gamma(rid, cond, &[ps[0]], &[br0, br1], &[f_unk()], sp())?;
        b2.set_region_results(rid, &[g[0]])?;
        let m2 = b2.finish();
        assert!(detect_trmc_candidates(&m2).is_empty());

        // Plain tail-call function (no constructor wrapping the recursive call -> ctor_nid == call_nid).
        let f_tail = interner.intern("plain_tail_rec");
        let mut b3 = ModuleBuilder::new();
        let (fid3, rid3, ps3) =
            b3.begin_function(f_tail, &[ParamSpec::new(f_int())], true, sp())?;
        b3.set_entry(fid3);
        let (_, z3) = b3.emit_const(rid3, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, cond3) = b3.emit_prim(rid3, PrimOp::Le, &[ps3[0], z3], f_bool(), sp())?;
        let (ba0, bap0) =
            b3.create_region(zed_zir::RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        let (_, one3) = b3.emit_const(ba0, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, n3) = b3.emit_prim(ba0, PrimOp::Sub, &[bap0[0], one3], f_int(), sp())?;
        let (_, r3) = b3.emit_apply(ba0, ApplyTarget::Direct(fid3), &[n3], &[f_int()], sp())?;
        b3.set_region_results(ba0, &[r3[0]])?;
        let (ba1, _) =
            b3.create_region(zed_zir::RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        let (_, z_b) = b3.emit_const(ba1, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b3.set_region_results(ba1, &[z_b])?;
        let (_, g3) = b3.emit_gamma(rid3, cond3, &[ps3[0]], &[ba0, ba1], &[f_int()], sp())?;
        b3.set_region_results(rid3, &[g3[0]])?;
        let m3 = b3.finish();
        assert!(detect_trmc_candidates(&m3).is_empty());
    }
    Ok(())
}
