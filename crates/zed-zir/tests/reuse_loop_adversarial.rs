//! Fail-closed adversarial negative controls for `verify_reuse_loop_plan` and
//! `decode_reuse_loop_plan`: escaping `FrameCallable`s, forged 64-bit masks,
//! forged `AliasClass::Unique` reuse, invalid TRMC plans, RC leaks, and
//! anti-OOM / malformed binary codec mutations.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ClosureAllocMode, ConstVal, EdgeFact, FrameCallableSite, FuncId, ModuleBuilder,
    NodeId, ParamSpec, PortOp, PrimOp, REFCOUNT_FRAME, REUSE_LOOP_CODEC_MAGIC, RcOp, RegionId,
    RegionKind, ReuseDispatchKind, ReuseLayout, ReuseLoopError, ReuseScope, ReuseSitePlan,
    ReuseSizeClass, TrmcHoleOp, TrmcLoweredFunc, ValueId, ZirModule, ZirType,
    decode_reuse_loop_plan, encode_reuse_loop_plan, lower_trmc_module, plan_reuse_loop,
    plan_reuse_loop_with_trmc, verify_reuse_loop_plan,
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
fn f_fn_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn build_escaping_lambda_module(
    interner: &mut Interner,
    sink: u8,
) -> Result<(ZirModule, NodeId), Box<dyn Error>> {
    let f = interner.intern("esc_test");
    let io = interner.intern("io");
    let tag = interner.intern("wrap");
    let mut b = ModuleBuilder::new();
    let st_f = EdgeFact::typed(ZirType::State(io));
    let params = match sink {
        4 => vec![ParamSpec::new(f_int()), ParamSpec::new(st_f.clone())],
        5 => vec![ParamSpec::new(f_fn_int()), ParamSpec::new(f_int())],
        _ => vec![ParamSpec::new(f_int())],
    };
    let (fid, rid, ps) = b.begin_function(f, &params, true, sp())?;
    b.set_entry(fid);
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr, &[lp[0]])?;
    let (lam_n, lam_v) = b.emit_lambda(rid, lr, 1, 1, &[], f_fn_int(), sp())?;
    let out = match sink {
        0 => lam_v, // returned directly
        1 => {
            b.emit_prim(rid, PrimOp::TupleMake, &[lam_v, ps[0]], f_unk(), sp())?
                .1
        }
        2 => {
            b.emit_prim(rid, PrimOp::ArrayMake, &[lam_v], f_unk(), sp())?
                .1
        }
        3 => {
            b.emit_prim(rid, PrimOp::AtomWrap(tag), &[lam_v], f_unk(), sp())?
                .1
        }
        4 => {
            b.emit_port_call(rid, io, PortOp::Push, &[ps[1], lam_v], &[st_f], sp())?
                .1[0]
        }
        5 => {
            // Passed as argument slot 1 to an indirect unknown callee!
            b.emit_apply(
                rid,
                ApplyTarget::Indirect,
                &[ps[0], lam_v],
                &[f_unk()],
                sp(),
            )?
            .1[0]
        }
        _ => {
            // Captured inside another Lambda!
            let (outer_r, outer_p) = b.create_region(
                RegionKind::Lambda,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_fn_int())],
            )?;
            let (_, r) = b.emit_apply(
                outer_r,
                ApplyTarget::Indirect,
                &[outer_p[1], outer_p[0]],
                &[f_int()],
                sp(),
            )?;
            b.set_region_results(outer_r, &[r[0]])?;
            let (_, outer_lam) = b.emit_lambda(rid, outer_r, 1, 1, &[lam_v], f_fn_int(), sp())?;
            b.emit_apply(
                rid,
                ApplyTarget::Indirect,
                &[outer_lam, ps[0]],
                &[f_int()],
                sp(),
            )?
            .1[0]
        }
    };
    b.set_region_results(rid, &[out])?;
    Ok((b.finish(), lam_n))
}

#[test]
fn rejects_all_escaping_frame_callable_sinks_and_forged_masks() -> TestRes {
    let mut interner = Interner::new();
    for sink in 0..7u8 {
        let (m, lam_n) = build_escaping_lambda_module(&mut interner, sink)?;
        let (mut plan, rc) = plan_reuse_loop(&m, &interner)?;
        verify_reuse_loop_plan(&m, &rc, &plan, &interner)?;
        assert_eq!(plan.closure_mode(lam_n), Some(ClosureAllocMode::HeapRc));

        // Forge FrameCallable on the escaping Lambda -> MUST fail closed with EscapingFrameCallable!
        if let Some(cs) = plan
            .closure_sites
            .iter_mut()
            .find(|c| c.lambda_node == lam_n)
        {
            cs.alloc_mode = ClosureAllocMode::FrameCallable;
            cs.refcount_sentinel = Some(REFCOUNT_FRAME);
        }
        assert!(
            matches!(
                verify_reuse_loop_plan(&m, &rc, &plan, &interner),
                Err(ReuseLoopError::EscapingFrameCallable { .. })
            ),
            "sink {sink} must reject forged FrameCallable"
        );
    }

    // Forged nonescaping_fn_params bitmask (escaping param bit set, or out-of-range bit set) + malformed closure entries.
    let (m0, lam0) = build_escaping_lambda_module(&mut interner, 0)?;
    let (base_plan, rc0) = plan_reuse_loop(&m0, &interner)?;

    // Out-of-range bit (>= param_count)
    let mut p_mask = base_plan.clone();
    p_mask.func_escapes[0].nonescaping_fn_params = 1u64 << 5;
    assert!(matches!(
        verify_reuse_loop_plan(&m0, &rc0, &p_mask, &interner),
        Err(ReuseLoopError::ForgedNonEscapingMask { .. })
    ));

    // Wrong func_escapes len
    let mut p_len = base_plan.clone();
    p_len.func_escapes.clear();
    assert!(matches!(
        verify_reuse_loop_plan(&m0, &rc0, &p_len, &interner),
        Err(ReuseLoopError::StatsMismatch { .. })
    ));

    // Wrong func id in func_escapes
    let mut p_fid = base_plan.clone();
    p_fid.func_escapes[0].func = FuncId(99);
    assert!(matches!(
        verify_reuse_loop_plan(&m0, &rc0, &p_fid, &interner),
        Err(ReuseLoopError::ForgedNonEscapingMask { .. })
    ));

    // HeapRc carrying spurious REFCOUNT_FRAME sentinel
    let mut p_sent = base_plan.clone();
    p_sent.closure_sites[0].refcount_sentinel = Some(REFCOUNT_FRAME);
    assert!(matches!(
        verify_reuse_loop_plan(&m0, &rc0, &p_sent, &interner),
        Err(ReuseLoopError::EscapingFrameCallable { .. })
    ));

    // Missing closure site entry
    let mut p_miss = base_plan.clone();
    p_miss.closure_sites.clear();
    assert!(matches!(
        verify_reuse_loop_plan(&m0, &rc0, &p_miss, &interner),
        Err(ReuseLoopError::EscapingFrameCallable { .. })
    ));

    // Duplicate closure site entry
    let mut p_dup = base_plan.clone();
    let dup = p_dup.closure_sites[0];
    p_dup.closure_sites.push(dup);
    assert!(matches!(
        verify_reuse_loop_plan(&m0, &rc0, &p_dup, &interner),
        Err(ReuseLoopError::EscapingFrameCallable { .. })
    ));

    // Out-of-bounds lambda_node and mismatched lambda_value
    let mut p_oob = base_plan.clone();
    p_oob.closure_sites[0].lambda_node = NodeId(999);
    assert!(matches!(
        verify_reuse_loop_plan(&m0, &rc0, &p_oob, &interner),
        Err(ReuseLoopError::EscapingFrameCallable { .. })
    ));

    let mut p_badv = base_plan.clone();
    p_badv.closure_sites[0].lambda_value = ValueId(999);
    assert!(matches!(
        verify_reuse_loop_plan(&m0, &rc0, &p_badv, &interner),
        Err(ReuseLoopError::EscapingFrameCallable { .. })
    ));

    let mut p_badr = base_plan.clone();
    p_badr.closure_sites[0].region = RegionId(999);
    assert!(matches!(
        verify_reuse_loop_plan(&m0, &rc0, &p_badr, &interner),
        Err(ReuseLoopError::EscapingFrameCallable { .. })
    ));

    // FrameCallable missing REFCOUNT_FRAME sentinel
    let f_ok = interner.intern("ok_fc");
    let mut bf = ModuleBuilder::new();
    let (fid, rid, ps) = bf.begin_function(f_ok, &[ParamSpec::new(f_int())], true, sp())?;
    bf.set_entry(fid);
    let (lr, lp) = bf.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    bf.set_region_results(lr, &[lp[0]])?;
    let (_, lv) = bf.emit_lambda(rid, lr, 1, 1, &[], f_fn_int(), sp())?;
    let (_, rv) = bf.emit_apply(rid, ApplyTarget::Indirect, &[lv, ps[0]], &[f_int()], sp())?;
    bf.set_region_results(rid, &[rv[0]])?;
    let mf = bf.finish();
    let (mut pf, rcf) = plan_reuse_loop(&mf, &interner)?;
    pf.closure_sites[0].refcount_sentinel = None;
    assert!(matches!(
        verify_reuse_loop_plan(&mf, &rcf, &pf, &interner),
        Err(ReuseLoopError::EscapingFrameCallable { .. })
    ));
    let _ = lam0;
    Ok(())
}

#[test]
fn rejects_forged_unique_reuse_invalid_sites_bad_trmc_rc_leak_and_bad_codec() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("dyn_reuse");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_tup2())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    // Branch 0 returns `ps[1]` unchanged (forcing `Owned` param mode);
    // Branch 1 dismantles & rebuilds `ps[1]` -> `DynamicCheckRcOne` reuse on exported param.
    let (br_keep, kp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_tup2())])?;
    b.set_region_results(br_keep, &[kp[0]])?;
    let (br_upd, up) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_tup2())])?;
    let (_, x) = b.emit_prim(br_upd, PrimOp::TupleGet(0), &[up[0]], f_int(), sp())?;
    let (_, y) = b.emit_prim(br_upd, PrimOp::TupleGet(1), &[up[0]], f_int(), sp())?;
    let (_, one) = b.emit_const(br_upd, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, x2) = b.emit_prim(br_upd, PrimOp::Add, &[x, one], f_int(), sp())?;
    let (_, t2) = b.emit_prim(br_upd, PrimOp::TupleMake, &[x2, y], f_tup2(), sp())?;
    b.set_region_results(br_upd, &[t2])?;
    let (_, g) = b.emit_gamma(rid, ps[0], &[ps[1]], &[br_keep, br_upd], &[f_tup2()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    let m = b.finish();
    let (plan, rc) = plan_reuse_loop(&m, &interner)?;
    assert_eq!(plan.reuse_sites.len(), 1);
    assert_eq!(
        plan.reuse_sites[0].dispatch,
        ReuseDispatchKind::DynamicCheckRcOne
    );

    // 1. Forge StaticUnconditionalInPlace on exported param -> ForgedUniqueReuse!
    let mut p_uniq = plan.clone();
    p_uniq.reuse_sites[0].dispatch = ReuseDispatchKind::StaticUnconditionalInPlace;
    assert!(matches!(
        verify_reuse_loop_plan(&m, &rc, &p_uniq, &interner),
        Err(ReuseLoopError::ForgedUniqueReuse { .. })
    ));

    // 2. Invalid ReuseSitePlan mutations: OOB target, wrong region, duplicate target,
    //    wrong layout, wrong scope, wrong dismantle, wrong restitution, missing rc_plan TryReuse.
    let mut p_oob = plan.clone();
    p_oob.reuse_sites[0].target_node = NodeId(999);
    assert!(matches!(
        verify_reuse_loop_plan(&m, &rc, &p_oob, &interner),
        Err(ReuseLoopError::InvalidReuseSite { .. })
    ));

    let mut p_reg = plan.clone();
    p_reg.reuse_sites[0].region = RegionId(999);
    assert!(matches!(
        verify_reuse_loop_plan(&m, &rc, &p_reg, &interner),
        Err(ReuseLoopError::InvalidReuseSite { .. })
    ));

    let mut p_dup = plan.clone();
    let s0 = p_dup.reuse_sites[0];
    p_dup.reuse_sites.push(s0);
    assert!(matches!(
        verify_reuse_loop_plan(&m, &rc, &p_dup, &interner),
        Err(ReuseLoopError::InvalidReuseSite { .. })
    ));

    let mut p_lay = plan.clone();
    p_lay.reuse_sites[0].from_layout = ReuseLayout::Tuple(3);
    assert!(matches!(
        verify_reuse_loop_plan(&m, &rc, &p_lay, &interner),
        Err(ReuseLoopError::InvalidReuseSite { .. })
    ));

    let mut p_sc = plan.clone();
    p_sc.reuse_sites[0].scope = ReuseScope::ThetaLoop;
    assert!(matches!(
        verify_reuse_loop_plan(&m, &rc, &p_sc, &interner),
        Err(ReuseLoopError::InvalidReuseSite { .. })
    ));

    let mut p_dis = plan.clone();
    p_dis.reuse_sites[0].composes_with_dismantle = !p_dis.reuse_sites[0].composes_with_dismantle;
    assert!(matches!(
        verify_reuse_loop_plan(&m, &rc, &p_dis, &interner),
        Err(ReuseLoopError::InvalidReuseSite { .. })
    ));

    let mut p_res = plan.clone();
    p_res.reuse_sites[0].respects_restitution = true;
    assert!(matches!(
        verify_reuse_loop_plan(&m, &rc, &p_res, &interner),
        Err(ReuseLoopError::InvalidReuseSite { .. })
    ));

    let mut p_from = plan.clone();
    p_from.reuse_sites[0].from = ValueId(999);
    assert!(matches!(
        verify_reuse_loop_plan(&m, &rc, &p_from, &interner),
        Err(ReuseLoopError::InvalidReuseSite { .. })
    ));

    // 3. Stats mismatch & digest mismatch.
    let mut p_st = plan.clone();
    p_st.stats.total_reuse_sites = 99;
    assert!(matches!(
        verify_reuse_loop_plan(&m, &rc, &p_st, &interner),
        Err(ReuseLoopError::StatsMismatch { .. })
    ));

    let mut p_dig = plan.clone();
    p_dig.digest = Digest::ZERO;
    assert!(matches!(
        verify_reuse_loop_plan(&m, &rc, &p_dig, &interner),
        Err(ReuseLoopError::DigestMismatch)
    ));

    // 4. Tampered RC plan (leaked value / dropped TryReuse) -> RcBalance error!
    let mut bad_rc = rc.clone();
    if let Some(nops) = bad_rc.node_ops.get_mut(plan.reuse_sites[0].target_node) {
        nops.pre.retain(|op| !matches!(op, RcOp::TryReuse { .. }));
    }
    assert!(matches!(
        verify_reuse_loop_plan(&m, &bad_rc, &plan, &interner),
        Err(ReuseLoopError::RcBalance(_))
    ));

    // 5. Invalid TRMC plans: OOB func, non-Theta node, OOB hole index, abort_drop_safe=false,
    //    duplicate func, and un-lowered self-call still present!
    let bad_trmc_cases = [
        TrmcLoweredFunc {
            func: FuncId(99),
            theta_node: NodeId(0),
            constructor_layout: ReuseLayout::Tuple(2),
            hole_field_index: 1,
            zero_init_op: TrmcHoleOp::BoxAllocZeroed,
            write_hole_op: TrmcHoleOp::WriteHoleSlot,
            abort_drop_safe: true,
        },
        TrmcLoweredFunc {
            func: fid,
            theta_node: NodeId(999),
            constructor_layout: ReuseLayout::Tuple(2),
            hole_field_index: 1,
            zero_init_op: TrmcHoleOp::BoxAllocZeroed,
            write_hole_op: TrmcHoleOp::WriteHoleSlot,
            abort_drop_safe: true,
        },
        TrmcLoweredFunc {
            func: fid,
            theta_node: NodeId(0), // not a Theta!
            constructor_layout: ReuseLayout::Tuple(2),
            hole_field_index: 1,
            zero_init_op: TrmcHoleOp::BoxAllocZeroed,
            write_hole_op: TrmcHoleOp::WriteHoleSlot,
            abort_drop_safe: true,
        },
    ];
    for tf in bad_trmc_cases {
        let mut pt = plan.clone();
        pt.trmc_funcs = vec![tf];
        assert!(matches!(
            verify_reuse_loop_plan(&m, &rc, &pt, &interner),
            Err(ReuseLoopError::InvalidTrmcPlan { .. })
        ));
    }

    // Valid TRMC lowered module with tampered hole_field_index / abort_drop_safe / duplicate!
    let nil = interner.intern("nil");
    let f_tr = interner.intern("trmc_neg");
    let mut bt = ModuleBuilder::new();
    let (tid, tr, tp) = bt.begin_function(f_tr, &[ParamSpec::new(f_unk())], true, sp())?;
    bt.set_entry(tid);
    let (_, is_n) = bt.emit_prim(tr, PrimOp::AtomIs(nil), &[tp[0]], f_bool(), sp())?;
    let (br_r, rp) = bt.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, h) = bt.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = bt.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, rec) = bt.emit_apply(br_r, ApplyTarget::Direct(tid), &[tl], &[f_unk()], sp())?;
    let (_, c) = bt.emit_prim(br_r, PrimOp::TupleMake, &[h, rec[0]], f_unk(), sp())?;
    bt.set_region_results(br_r, &[c])?;
    let (br_b, _) = bt.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nv) = bt.emit_const(br_b, ConstVal::Atom(nil), f_unk(), sp())?;
    bt.set_region_results(br_b, &[nv])?;
    let (_, go) = bt.emit_gamma(tr, is_n, &[tp[0]], &[br_r, br_b], &[f_unk()], sp())?;
    bt.set_region_results(tr, &[go[0]])?;
    let m_tr = bt.finish();
    let (lm, tfs) = lower_trmc_module(&m_tr)?;
    let (lplan, lrc) = plan_reuse_loop_with_trmc(&lm, tfs, &interner)?;
    for mut_kind in 0..6u8 {
        let mut bad = lplan.clone();
        match mut_kind {
            0 => bad.trmc_funcs[0].hole_field_index = 2,
            1 => bad.trmc_funcs[0].abort_drop_safe = false,
            2 => bad.trmc_funcs[0].zero_init_op = TrmcHoleOp::FrameStackCapture,
            3 => bad.trmc_funcs[0].write_hole_op = TrmcHoleOp::ReverseReconstruct,
            4 => bad.trmc_funcs[0].constructor_layout = ReuseLayout::AtomPayload,
            _ => {
                let dup = bad.trmc_funcs[0];
                bad.trmc_funcs.push(dup);
            }
        }
        assert!(matches!(
            verify_reuse_loop_plan(&lm, &lrc, &bad, &interner),
            Err(ReuseLoopError::InvalidTrmcPlan { .. })
        ));
    }

    // 6. Anti-OOM & malformed binary codec negative controls!
    let mut rich = lplan.clone();
    rich.reuse_sites.push(ReuseSitePlan {
        region: RegionId(0),
        from: ValueId(0),
        target_node: NodeId(0),
        from_layout: ReuseLayout::Range,
        target_layout: ReuseLayout::Range,
        size_class: ReuseSizeClass::Range,
        scope: ReuseScope::AcyclicRegion,
        dispatch: ReuseDispatchKind::DynamicCheckRcOne,
        composes_with_dismantle: false,
        respects_restitution: false,
    });
    rich.reuse_sites.push(ReuseSitePlan {
        region: RegionId(0),
        from: ValueId(0),
        target_node: NodeId(1),
        from_layout: ReuseLayout::Closure(2),
        target_layout: ReuseLayout::Closure(2),
        size_class: ReuseSizeClass::ClosureWords(2),
        scope: ReuseScope::RecursiveFunc,
        dispatch: ReuseDispatchKind::StaticUnconditionalInPlace,
        composes_with_dismantle: true,
        respects_restitution: false,
    });
    rich.reuse_sites.push(ReuseSitePlan {
        region: RegionId(0),
        from: ValueId(0),
        target_node: NodeId(2),
        from_layout: ReuseLayout::Array(1),
        target_layout: ReuseLayout::AtomPayload,
        size_class: ReuseSizeClass::WordSeq(1),
        scope: ReuseScope::ThetaLoop,
        dispatch: ReuseDispatchKind::DynamicCheckRcOne,
        composes_with_dismantle: false,
        respects_restitution: true,
    });
    rich.closure_sites.push(FrameCallableSite {
        region: RegionId(0),
        lambda_node: NodeId(0),
        lambda_value: ValueId(0),
        alloc_mode: ClosureAllocMode::FrameCallable,
        refcount_sentinel: Some(REFCOUNT_FRAME),
    });
    let good_bytes = encode_reuse_loop_plan(&rich);
    let round = decode_reuse_loop_plan(&good_bytes)?;
    assert_eq!(round.reuse_sites, rich.reuse_sites);
    assert_eq!(round.trmc_funcs, rich.trmc_funcs);
    assert_eq!(round.closure_sites, rich.closure_sites);

    // Bad magic, bad version, truncated, anti-OOM huge count, trailing byte, bad bool/tags!
    let mut bad_magic = good_bytes.clone();
    bad_magic[0] = b'X';
    assert!(matches!(
        decode_reuse_loop_plan(&bad_magic),
        Err(ReuseLoopError::Codec { .. })
    ));

    let mut bad_ver = good_bytes.clone();
    bad_ver[4] = 99;
    assert!(matches!(
        decode_reuse_loop_plan(&bad_ver),
        Err(ReuseLoopError::Codec { .. })
    ));

    assert!(matches!(
        decode_reuse_loop_plan(&good_bytes[..10]),
        Err(ReuseLoopError::Codec { .. })
    ));

    let mut huge_len = Vec::from(REUSE_LOOP_CODEC_MAGIC);
    huge_len.extend_from_slice(&1u16.to_le_bytes());
    huge_len.extend_from_slice(&u32::MAX.to_le_bytes());
    assert!(matches!(
        decode_reuse_loop_plan(&huge_len),
        Err(ReuseLoopError::Codec { .. })
    ));

    let mut trailing = good_bytes.clone();
    trailing.push(0);
    assert!(matches!(
        decode_reuse_loop_plan(&trailing),
        Err(ReuseLoopError::Codec { .. })
    ));

    // Exhaustive truncation & tag-corruption negative controls over `good_bytes`:
    for cut in 0..good_bytes.len() {
        assert!(
            matches!(
                decode_reuse_loop_plan(&good_bytes[..cut]),
                Err(ReuseLoopError::Codec { .. })
            ),
            "truncated payload of len {cut} must fail"
        );
    }
    // Single-site, single-trmc, single-closure plan with deterministic tag offsets:
    let mut one_each = plan.clone();
    one_each.reuse_sites = vec![ReuseSitePlan {
        region: RegionId(0),
        from: ValueId(0),
        target_node: NodeId(1),
        from_layout: ReuseLayout::Range,
        target_layout: ReuseLayout::Range,
        size_class: ReuseSizeClass::WordSeq(2),
        scope: ReuseScope::AcyclicRegion,
        dispatch: ReuseDispatchKind::DynamicCheckRcOne,
        composes_with_dismantle: false,
        respects_restitution: false,
    }];
    one_each.trmc_funcs = vec![TrmcLoweredFunc {
        func: FuncId(0),
        theta_node: NodeId(0),
        constructor_layout: ReuseLayout::Tuple(2),
        hole_field_index: 1,
        zero_init_op: TrmcHoleOp::BoxAllocZeroed,
        write_hole_op: TrmcHoleOp::WriteHoleSlot,
        abort_drop_safe: true,
    }];
    one_each.func_escapes.clear();
    one_each.closure_sites = vec![FrameCallableSite {
        region: RegionId(0),
        lambda_node: NodeId(0),
        lambda_value: ValueId(0),
        alloc_mode: ClosureAllocMode::FrameCallable,
        refcount_sentinel: Some(REFCOUNT_FRAME),
    }];
    let one_b = encode_reuse_loop_plan(&one_each);
    let one_dec = decode_reuse_loop_plan(&one_b)?;
    assert_eq!(one_dec.reuse_sites, one_each.reuse_sites);
    assert_eq!(one_dec.trmc_funcs, one_each.trmc_funcs);
    assert_eq!(one_dec.closure_sites, one_each.closure_sites);
    // Exact tag byte offsets:
    // header(6) + reuse_len(4) + [reg(4)+from(4)+tgt(4)+from_lay(5)+tgt_lay(5)+sc(5)+scope(1)+disp(1)+dis(1)+res(1)] = 41
    // trmc_len(4) + [func(4)+theta(4)+lay(5)+hole(4)+zop(1)+wop(1)+safe(1)] = 65
    // esc_len(4) = 69
    // cls_len(4) + [reg(4)+ln(4)+lv(4)+mode(1)+sent(1)] = 87
    for &tag_off in &[22usize, 27, 32, 37, 38, 39, 40, 53, 62, 63, 64, 85, 86] {
        let mut mut_b = one_b.clone();
        mut_b[tag_off] = 99;
        assert!(
            matches!(
                decode_reuse_loop_plan(&mut_b),
                Err(ReuseLoopError::Codec { .. })
            ),
            "corrupted tag at byte offset {tag_off} must fail"
        );
    }

    // Bad enum tag in reuse_sites & bad bool byte on `good_bytes`:
    let mut bad_tag = good_bytes.clone();
    bad_tag[22] = 99;
    assert!(matches!(
        decode_reuse_loop_plan(&bad_tag),
        Err(ReuseLoopError::Codec { .. })
    ));

    let mut bad_bool = good_bytes;
    bad_bool[39] = 2;
    assert!(matches!(
        decode_reuse_loop_plan(&bad_bool),
        Err(ReuseLoopError::Codec { .. })
    ));
    Ok(())
}

#[test]
fn rejects_frame_reuse_restitute_alias_nonalloc_and_unlowered_trmc() -> TestRes {
    let mut interner = Interner::new();
    let oob = interner.intern("outOfBounds");
    let nil = interner.intern("nil");

    // 1. Unscrubbed TryReuse on a FrameCallable closure -> verify_closure_sites rejects it!
    let f_fc = interner.intern("fc_unscrubbed");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f_fc, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr, &[lp[0]])?;
    let (_, lam_v) = b.emit_lambda(rid, lr, 1, 1, &[], f_fn_int(), sp())?;
    let (add_n, _rv) = b.emit_apply(
        rid,
        ApplyTarget::Indirect,
        &[lam_v, ps[0]],
        &[f_int()],
        sp(),
    )?;
    let (lr2, lp2) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr2, &[lp2[0]])?;
    let (lam2_n, lam2_v) = b.emit_lambda(rid, lr2, 1, 1, &[], f_fn_int(), sp())?;
    b.set_region_results(rid, &[lam2_v])?;
    let m_fc = b.finish();
    let (plan_fc, rc_fc) = plan_reuse_loop(&m_fc, &interner)?;
    // Move Drop(lam_v) into compatible Closure(0)->Closure(0) TryReuse on lam2_n.pre!
    let mut rc_unscrub = rc_fc.clone();
    let mut removed = false;
    for (_, nops) in rc_unscrub.node_ops.iter_mut() {
        let before_pre = nops.pre.len();
        nops.pre.retain(|op| *op != RcOp::Drop(lam_v));
        let before_post = nops.post.len();
        nops.post.retain(|op| *op != RcOp::Drop(lam_v));
        if nops.pre.len() < before_pre || nops.post.len() < before_post {
            removed = true;
        }
    }
    assert!(removed, "expected Drop(lam_v) in rc_fc");
    if let Some(nops) = rc_unscrub.node_ops.get_mut(lam2_n) {
        nops.pre.push(RcOp::TryReuse {
            from: lam_v,
            target_node: lam2_n,
        });
    }
    assert!(matches!(
        verify_reuse_loop_plan(&m_fc, &rc_unscrub, &plan_fc, &interner),
        Err(ReuseLoopError::EscapingFrameCallable { .. })
    ));

    // 2. ReuseSitePlan targeting a FrameCallable, a non-layout Int, a non-alloc node, or an input alias!
    // Build a valid pair where `t1 = TupleMake(ps[0], ps[0])` is dropped at `t2 = TupleMake(x, y)`.
    let f_site = interner.intern("site_checks");
    let mut bs = ModuleBuilder::new();
    let (sfid, srid, sps) = bs.begin_function(f_site, &[ParamSpec::new(f_int())], true, sp())?;
    bs.set_entry(sfid);
    let (n_add, sum_i) = bs.emit_prim(srid, PrimOp::Add, &[sps[0], sps[0]], f_int(), sp())?;
    let (_, t1) = bs.emit_prim(srid, PrimOp::TupleMake, &[sum_i, sps[0]], f_tup2(), sp())?;
    let (_, x) = bs.emit_prim(srid, PrimOp::TupleGet(0), &[t1], f_int(), sp())?;
    let (n_t2, t2) = bs.emit_prim(srid, PrimOp::TupleMake, &[x, sum_i], f_tup2(), sp())?;
    bs.set_region_results(srid, &[t2])?;
    let m_s = bs.finish();
    let (plan_s, rc_s) = plan_reuse_loop(&m_s, &interner)?;

    // (a) `from` is a non-layout Int (`sum_i`) injected as TryReuse (fails InvalidReuseSite or RcBalance).
    let mut rc_int = rc_s.clone();
    if let Some(nops) = rc_int.node_ops.get_mut(n_t2) {
        nops.pre.push(RcOp::TryReuse {
            from: sum_i,
            target_node: n_t2,
        });
    }
    let mut p_int = plan_s.clone();
    p_int.reuse_sites[0].from = sum_i;
    assert!(verify_reuse_loop_plan(&m_s, &rc_int, &p_int, &interner).is_err());

    // (b) `target_node` is non-alloc (`n_add`).
    let mut p_nalloc = plan_s.clone();
    p_nalloc.reuse_sites[0].target_node = n_add;
    assert!(matches!(
        verify_reuse_loop_plan(&m_s, &rc_s, &p_nalloc, &interner),
        Err(ReuseLoopError::InvalidReuseSite { .. })
    ));

    // (c) `from` aliases an input of `target_node` (`t_alias` passed into `TupleMake(t_alias, ...)`).
    let f_al = interner.intern("alias_input");
    let mut ba = ModuleBuilder::new();
    let (afid, arid, aps) = ba.begin_function(f_al, &[ParamSpec::new(f_int())], true, sp())?;
    ba.set_entry(afid);
    let (_, ta) = ba.emit_prim(arid, PrimOp::TupleMake, &[aps[0], aps[0]], f_tup2(), sp())?;
    let (nt_outer, to) = ba.emit_prim(arid, PrimOp::TupleMake, &[ta, aps[0]], f_unk(), sp())?;
    ba.set_region_results(arid, &[to])?;
    let m_al = ba.finish();
    let (mut p_al, mut rc_al) = plan_reuse_loop(&m_al, &interner)?;
    // Inject balanced TryReuse on `ta` at `nt_outer` where `ta` is an input of `nt_outer`!
    if let Some(nops) = rc_al.node_ops.get_mut(nt_outer) {
        nops.pre.push(RcOp::Dup(ta));
        nops.pre.push(RcOp::TryReuse {
            from: ta,
            target_node: nt_outer,
        });
    }
    p_al.reuse_sites.push(ReuseSitePlan {
        region: arid,
        from: ta,
        target_node: nt_outer,
        from_layout: ReuseLayout::Tuple(2),
        target_layout: ReuseLayout::Tuple(2),
        size_class: ReuseSizeClass::WordSeq(2),
        scope: ReuseScope::AcyclicRegion,
        dispatch: ReuseDispatchKind::DynamicCheckRcOne,
        composes_with_dismantle: false,
        respects_restitution: false,
    });
    assert!(verify_reuse_loop_plan(&m_al, &rc_al, &p_al, &interner).is_err());

    // 3. ReuseSitePlan targeting a §2.4.1 restitutable value -> InvalidReuseSite!
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let f_arr = EdgeFact::typed(arr_t.clone());
    let f_set = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));
    let f_oob = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let f_rest = interner.intern("rest_reuse_forbid");
    let mut br = ModuleBuilder::new();
    let (rfid, rrid, rps) = br.begin_function(
        f_rest,
        &[ParamSpec::new(f_arr.clone()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    br.set_entry(rfid);
    let (eb, _) = br.create_region(RegionKind::ElseBody, &[])?;
    let (n_arr, _a_tmp) = br.emit_prim(eb, PrimOp::ArrayMake, &[rps[1]], f_arr.clone(), sp())?;
    let (_, sv) = br.emit_prim(eb, PrimOp::ArraySet, &[rps[0], rps[1], rps[1]], f_set, sp())?;
    br.set_region_results(eb, &[sv])?;
    let (eh, _) = br.create_region(RegionKind::ElseHandler, &[ParamSpec::new(f_oob)])?;
    br.set_region_results(eh, &[rps[0]])?;
    let (_, eho) = br.emit_else_handle(
        rrid,
        eb,
        &[zed_zir::ElseArm {
            atom: oob,
            handler: eh,
        }],
        None,
        &[],
        &[f_arr],
        sp(),
    )?;
    br.set_region_results(rrid, &[eho[0]])?;
    let m_rest = br.finish();
    let (mut p_rest, mut rc_rest) = plan_reuse_loop(&m_rest, &interner)?;
    if let Some(nops) = rc_rest.node_ops.get_mut(n_arr) {
        nops.pre.push(RcOp::Dup(rps[0]));
        nops.pre.push(RcOp::TryReuse {
            from: rps[0],
            target_node: n_arr,
        });
    }
    p_rest.reuse_sites.push(ReuseSitePlan {
        region: eb,
        from: rps[0],
        target_node: n_arr,
        from_layout: ReuseLayout::Array(1),
        target_layout: ReuseLayout::Array(1),
        size_class: ReuseSizeClass::WordSeq(1),
        scope: ReuseScope::AcyclicRegion,
        dispatch: ReuseDispatchKind::DynamicCheckRcOne,
        composes_with_dismantle: false,
        respects_restitution: true,
    });
    assert!(verify_reuse_loop_plan(&m_rest, &rc_rest, &p_rest, &interner).is_err());

    // 4. Forged TrmcLoweredFunc pointing to a function with a Theta AND still a self-call -> InvalidTrmcPlan!
    let f_still_rec = interner.intern("still_rec_trmc");
    let mut bt = ModuleBuilder::new();
    let (tfid, tr, tp) = bt.begin_function(f_still_rec, &[ParamSpec::new(f_unk())], true, sp())?;
    bt.set_entry(tfid);
    let (tb, tbp) = bt.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
    let (_, cf) = bt.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, rec_o) = bt.emit_apply(tb, ApplyTarget::Direct(tfid), &[tbp[0]], &[f_unk()], sp())?;
    bt.set_region_results(tb, &[cf, rec_o[0]])?;
    let (th_n, th_o) = bt.emit_theta(tr, tb, &[tp[0]], &[f_unk()], sp())?;
    bt.set_region_results(tr, &[th_o[0]])?;
    let m_sr = bt.finish();
    let (mut p_sr, rc_sr) = plan_reuse_loop(&m_sr, &interner)?;
    p_sr.trmc_funcs.push(TrmcLoweredFunc {
        func: tfid,
        theta_node: th_n,
        constructor_layout: ReuseLayout::Tuple(2),
        hole_field_index: 1,
        zero_init_op: TrmcHoleOp::BoxAllocZeroed,
        write_hole_op: TrmcHoleOp::WriteHoleSlot,
        abort_drop_safe: true,
    });
    assert!(matches!(
        verify_reuse_loop_plan(&m_sr, &rc_sr, &p_sr, &interner),
        Err(ReuseLoopError::InvalidTrmcPlan { .. })
    ));
    let enc_sr = encode_reuse_loop_plan(&p_sr);
    let dec_sr = decode_reuse_loop_plan(&enc_sr)?;
    assert_eq!(dec_sr.trmc_funcs, p_sr.trmc_funcs);
    let _ = (add_n, nil);
    Ok(())
}

#[test]
fn trmc_rejects_transitive_impure_indirect_and_post_call_may_fail() -> TestRes {
    use zed_zir::detect_trmc_candidates;

    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let io_port = interner.intern("io");
    let f_st = EdgeFact::typed(ZirType::State(io_port));

    // Mode 0: transitive impure callee inside rec_br (`f -> impure_helper -> PortCall`)
    // Mode 1: `ApplyTarget::Indirect` inside rec_br
    // Mode 2: post-call `MayFailPure` `Div` after self-call before `TupleMake`
    for mode in 0..3u8 {
        let mut b = ModuleBuilder::new();
        let helper = {
            let hn = interner.intern(&format!("impure_helper_{mode}"));
            let (hfid, hrid, hps) = b.begin_function(
                hn,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_st.clone())],
                false,
                sp(),
            )?;
            let (_, po) = b.emit_port_call(
                hrid,
                io_port,
                PortOp::Read,
                &[hps[1]],
                &[f_int(), f_st.clone()],
                sp(),
            )?;
            let (_, sum) = b.emit_prim(hrid, PrimOp::Add, &[hps[0], po[0]], f_int(), sp())?;
            b.set_region_results(hrid, &[sum, po[1]])?;
            hfid
        };
        let fn_name = interner.intern(&format!("bad_trmc_{mode}"));
        let params = match mode {
            0 => vec![ParamSpec::new(f_unk()), ParamSpec::new(f_st.clone())],
            1 => vec![
                ParamSpec::new(f_unk()),
                ParamSpec::new(EdgeFact::typed(ZirType::Function {
                    params: vec![ZirType::Int],
                    results: vec![ZirType::Int],
                })),
            ],
            _ => vec![ParamSpec::new(f_unk())],
        };
        let (fid, rid, ps) = b.begin_function(fn_name, &params, true, sp())?;
        b.set_entry(fid);
        let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
        let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &params)?;
        let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
        let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
        let call_args: Vec<_> = if mode == 1 { vec![tl, rp[1]] } else { vec![tl] };
        let (head_val, rec_out) = match mode {
            0 => {
                let (_, hv) = b.emit_apply(
                    br_r,
                    ApplyTarget::Direct(helper),
                    &[hd, rp[1]],
                    &[f_int(), f_st.clone()],
                    sp(),
                )?;
                let (_, ro) = b.emit_apply(
                    br_r,
                    ApplyTarget::Direct(fid),
                    &[tl, hv[1]],
                    &[f_unk()],
                    sp(),
                )?;
                (hv[0], ro[0])
            }
            1 => {
                let (_, hv) =
                    b.emit_apply(br_r, ApplyTarget::Indirect, &[rp[1], hd], &[f_int()], sp())?;
                let (_, ro) =
                    b.emit_apply(br_r, ApplyTarget::Direct(fid), &call_args, &[f_unk()], sp())?;
                (hv[0], ro[0])
            }
            _ => {
                let (_, ro) =
                    b.emit_apply(br_r, ApplyTarget::Direct(fid), &call_args, &[f_unk()], sp())?;
                let (_, c10) = b.emit_const(br_r, ConstVal::Int(Int::from(10)), f_int(), sp())?;
                // Post-call `Div` would be hoisted ahead of the recursive call if lowered!
                let (_, hv) = b.emit_prim(br_r, PrimOp::Div, &[c10, hd], f_int(), sp())?;
                (hv, ro[0])
            }
        };
        let (_, cell) =
            b.emit_prim(br_r, PrimOp::TupleMake, &[head_val, rec_out], f_unk(), sp())?;
        b.set_region_results(br_r, &[cell])?;
        let (br_b, _) = b.create_region(RegionKind::GammaBranch, &params)?;
        let (_, nv) = b.emit_const(br_b, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(br_b, &[nv])?;
        let (_, g) = b.emit_gamma(rid, is_n, &ps, &[br_r, br_b], &[f_unk()], sp())?;
        b.set_region_results(rid, &[g[0]])?;
        let m = b.finish();
        assert!(
            detect_trmc_candidates(&m).is_empty(),
            "TRMC mode={mode} must be refused (transitive impure / indirect / post-call may-fail)"
        );
        let (_, lowered) = lower_trmc_module(&m)?;
        assert!(lowered.is_empty());
    }
    Ok(())
}
