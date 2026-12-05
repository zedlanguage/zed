//! Round-10 `#1077` regressions for `R10-U5` (exit-peeling chained loops & joins)
//! and `R10-U6` (Contify S1 guard terms `C4`, `C8`, `C11`, and non-tail loops
//! inside `State`-carrying joins).

#![forbid(unsafe_code)]

mod common;

use std::error::Error;
use std::slice::from_ref;

use common::{EvalVal, assert_contify_contract, count_kind};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, ContifyDecision, ContifySkipReason, EdgeFact, ModuleBuilder, NodeKind,
    ParamSpec, PortOp, PrimOp, RegionKind, ZirError, ZirModule, ZirType, analyze_contification,
    contify_module, plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

/// Builds `n` self-recursive loops `L_0..L_{n-1}` where `L_k(self, acc, rem)` loops `rem`
/// times adding `(k + 1)` each step, then in its exit branch defines and tail-calls `L_{k+1}`.
fn build_chained_counted_loops(n: usize) -> Result<(ZirModule, Interner), ZirError> {
    let mut i = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        i.intern("chained_loops"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp(),
    )?;
    b.set_entry(fid);

    let mut host = r0;
    let mut init_acc = b
        .emit_const(r0, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?
        .1;
    let mut loop_data = Vec::with_capacity(n);
    for k in 0..n {
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(unk_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
        )?;
        let (_, z) = b.emit_const(lr, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;
        let (_, done) = b.emit_prim(lr, PrimOp::Eq, &[lp[2], z], bool_f.clone(), sp())?;
        let (b_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, step) = b.emit_const(
            b_rec,
            ConstVal::Int(Int::from(k as i64 + 1)),
            int_f.clone(),
            sp(),
        )?;
        let (_, one) = b.emit_const(b_rec, ConstVal::Int(Int::from(1)), int_f.clone(), sp())?;
        let (_, next_acc) = b.emit_prim(b_rec, PrimOp::Add, &[lp[1], step], int_f.clone(), sp())?;
        let (_, next_rem) = b.emit_prim(b_rec, PrimOp::Sub, &[lp[2], one], int_f.clone(), sp())?;
        let (_, rec_call) = b.emit_apply(
            b_rec,
            ApplyTarget::Indirect,
            &[lp[0], lp[0], next_acc, next_rem],
            from_ref(&int_f),
            sp(),
        )?;
        b.set_region_results(b_rec, &rec_call)?;
        let (b_exit, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        loop_data.push((host, init_acc, lr, done, b_rec, b_exit, lp[1]));
        host = b_exit;
        init_acc = lp[1];
    }
    b.set_region_results(host, &[init_acc])?;

    for &(host_r, acc_v, lr, done, b_rec, b_exit, _) in loop_data.iter().rev() {
        let (_, g) = b.emit_gamma(lr, done, &[], &[b_rec, b_exit], from_ref(&int_f), sp())?;
        b.set_region_results(lr, &g)?;
        let (_, lv) = b.emit_lambda(host_r, lr, 3, 1, &[], unk_f.clone(), sp())?;
        let (_, entry) = b.emit_apply(
            host_r,
            ApplyTarget::Indirect,
            &[lv, lv, acc_v, ps[0]],
            from_ref(&int_f),
            sp(),
        )?;
        b.set_region_results(host_r, &entry)?;
    }
    Ok((b.finish(), i))
}

/// Builds a 3-way loop `L0` hosting a multi-entry `L1` directly on `L0.body` (exercising
/// `emit_guarded_loop_entry` peeling) AND a 2-branch `!has_direct` multi-entry `ThetaLoop`
/// inside an outer `GammaJoin` with `has_direct_exit` (exercising `WrapStep::Enter` peeling
/// and `dispatch_host_group` peeling).
#[test]
fn r10_u5_chained_loops_and_peeling_paths_semantic_parity() -> TestRes {
    // 1. 4 chained single-entry loops: sum_{k=1..=4} k * rem = 10 * rem.
    let (m4, i4) = build_chained_counted_loops(4)?;
    let (_, stats4) = assert_contify_contract(
        &m4,
        &i4,
        0,
        &[
            vec![EvalVal::Int(0)],
            vec![EvalVal::Int(1)],
            vec![EvalVal::Int(3)],
            vec![EvalVal::Int(5)],
        ],
    )?;
    assert_eq!(stats4.theta_loops_created, 4);
    assert_eq!(stats4.lambdas_kept, 0);

    // 2. Output node linearity check (`n=20` vs `n=80`, 4x input => < 5x output nodes).
    let (m20, _) = build_chained_counted_loops(20)?;
    let (m80, _) = build_chained_counted_loops(80)?;
    let (a20, s20) = contify_module(&m20)?;
    let (a80, s80) = contify_module(&m80)?;
    assert_eq!(s20.theta_loops_created, 20);
    assert_eq!(s80.theta_loops_created, 80);
    assert!(
        a80.nodes.len() <= a20.nodes.len() * 5,
        "chained loops output nodes grew super-linearly: n=20 -> {}, n=80 -> {}",
        a20.nodes.len(),
        a80.nodes.len()
    );

    // 3. Outer `GammaJoin` (`has_direct_exit == true`, `J0`) whose direct-exit branch
    //    hosts a multi-entry `!has_direct` `ThetaLoop` `L1`, and `L1.body` hosts a
    //    multi-entry `has_direct` `ThetaLoop` `L2` (hits `Enter` + `Loop` peeling in
    //    `push_mapped_child`, `dispatch_host_group`, and `emit_guarded_loop_entry`).
    let mut i = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        i.intern("peel_all_paths"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    // J0(x) = x + 100
    let (j0r, j0p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c100) = b.emit_const(j0r, ConstVal::Int(Int::from(100)), int_f.clone(), sp())?;
    let (_, j0o) = b.emit_prim(j0r, PrimOp::Add, &[j0p[0], c100], int_f.clone(), sp())?;
    b.set_region_results(j0r, &[j0o])?;
    let (_, j0v) = b.emit_lambda(r0, j0r, 1, 1, &[], unk_f.clone(), sp())?;

    // Outer Gamma in r0: arm 0 -> J0(x), arm 1 -> J0(x+1), arm 2 -> multi-entry L1
    let (a0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ca0) = b.emit_apply(
        a0,
        ApplyTarget::Indirect,
        &[j0v, ps[2]],
        from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(a0, &ca0)?;
    let (a1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1a) = b.emit_const(a1, ConstVal::Int(Int::from(1)), int_f.clone(), sp())?;
    let (_, xp1) = b.emit_prim(a1, PrimOp::Add, &[ps[2], c1a], int_f.clone(), sp())?;
    let (_, ca1) = b.emit_apply(
        a1,
        ApplyTarget::Indirect,
        &[j0v, xp1],
        from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(a1, &ca1)?;

    // arm 2 (direct exit of J0): hosts multi-entry !has_direct ThetaLoop L1
    let (a2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (l1r, l1p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    // L2 hosted directly on l1r (multi-entry with direct exit): L2(self, k) counts to 0
    let (l2r, l2p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, l2z) = b.emit_const(l2r, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;
    let (_, l2d) = b.emit_prim(l2r, PrimOp::Eq, &[l2p[1], l2z], bool_f.clone(), sp())?;
    let (l2_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, l21) = b.emit_const(l2_rec, ConstVal::Int(Int::from(1)), int_f.clone(), sp())?;
    let (_, l2n) = b.emit_prim(l2_rec, PrimOp::Sub, &[l2p[1], l21], int_f.clone(), sp())?;
    let (_, l2c) = b.emit_apply(
        l2_rec,
        ApplyTarget::Indirect,
        &[l2p[0], l2p[0], l2n],
        from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(l2_rec, &l2c)?;
    let (l2_ex, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c7) = b.emit_const(l2_ex, ConstVal::Int(Int::from(7)), int_f.clone(), sp())?;
    b.set_region_results(l2_ex, &[c7])?;
    let (_, l2g) = b.emit_gamma(l2r, l2d, &[], &[l2_rec, l2_ex], from_ref(&int_f), sp())?;
    b.set_region_results(l2r, &l2g)?;
    let (_, l2v) = b.emit_lambda(l1r, l2r, 2, 1, &[], unk_f.clone(), sp())?;

    // L1 body: 3-arm Gamma (arm 0 loops L1, arm 1 calls L2(1), arm 2 calls L2(2))
    let (l1_b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, l1_1) = b.emit_const(l1_b0, ConstVal::Int(Int::from(1)), int_f.clone(), sp())?;
    let (_, l1_sub) = b.emit_prim(l1_b0, PrimOp::Sub, &[l1p[1], l1_1], int_f.clone(), sp())?;
    let (_, l1_rc) = b.emit_apply(
        l1_b0,
        ApplyTarget::Indirect,
        &[l1p[0], l1p[0], l1_sub],
        from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(l1_b0, &l1_rc)?;
    let (l1_b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, k1) = b.emit_const(l1_b1, ConstVal::Int(Int::from(1)), int_f.clone(), sp())?;
    let (_, l1_c1) = b.emit_apply(
        l1_b1,
        ApplyTarget::Indirect,
        &[l2v, l2v, k1],
        from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(l1_b1, &l1_c1)?;
    let (l1_b2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, k2) = b.emit_const(l1_b2, ConstVal::Int(Int::from(2)), int_f.clone(), sp())?;
    let (_, l1_c2) = b.emit_apply(
        l1_b2,
        ApplyTarget::Indirect,
        &[l2v, l2v, k2],
        from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(l1_b2, &l1_c2)?;
    let (_, l1g) = b.emit_gamma(
        l1r,
        l1p[1],
        &[],
        &[l1_b1, l1_b2, l1_b0],
        from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(l1r, &l1g)?;
    let (_, l1v) = b.emit_lambda(a2, l1r, 2, 1, &[], unk_f, sp())?;
    let (e0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ec0) = b.emit_apply(
        e0,
        ApplyTarget::Indirect,
        &[l1v, l1v, ps[2]],
        from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(e0, &ec0)?;
    let (e1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ec1) = b.emit_apply(
        e1,
        ApplyTarget::Indirect,
        &[l1v, l1v, ps[2]],
        from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(e1, &ec1)?;
    let (_, a2g) = b.emit_gamma(a2, ps[1], &[], &[e0, e1], from_ref(&int_f), sp())?;
    b.set_region_results(a2, &a2g)?;

    let (_, top_g) = b.emit_gamma(r0, ps[0], &[], &[a0, a1, a2], from_ref(&int_f), sp())?;
    b.set_region_results(r0, &top_g)?;
    let m_peel = b.finish();
    let (_, st_peel) = assert_contify_contract(
        &m_peel,
        &i,
        0,
        &[
            vec![EvalVal::Int(0), EvalVal::Bool(false), EvalVal::Int(5)],
            vec![EvalVal::Int(1), EvalVal::Bool(false), EvalVal::Int(5)],
            vec![EvalVal::Int(2), EvalVal::Bool(false), EvalVal::Int(2)],
            vec![EvalVal::Int(2), EvalVal::Bool(true), EvalVal::Int(0)],
        ],
    )?;
    assert_eq!(st_peel.theta_loops_created, 2);
    assert_eq!(st_peel.join_points_lowered, 1);
    Ok(())
}

/// `#1077` regressions killing `R10-C3` guard terms `C4`, `C8`, `C11` plus validating
/// that a non-tail pure-`Int` `ThetaLoop` inside a `State`-carrying `GammaJoin` contifies.
#[test]
fn r10_u6_contify_s1_guard_c4_c8_c11_and_non_tail_loop() -> TestRes {
    let mut i = Interner::new();
    let io = i.intern("io");
    let st_f = EdgeFact::typed(ZirType::State(io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);
    let unk_f = EdgeFact::unknown();

    // 1. C4: cross-calling 2-member `ThetaLoop` (`has_internal_edge == true`,
    //    `has_direct_exit == false`) with identical `State(io)` params on both members.
    //    Kills removing `kind == HostGroupKind::ThetaLoop` from `needs_sent`.
    {
        let fn_st = EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::State(io)],
            results: vec![ZirType::Int],
        });
        let mut b = ModuleBuilder::new();
        let (fid, r, ps) = b.begin_function(
            i.intern("c4_theta_state_param"),
            &[
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(st_f.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        // L2(s: State(io)) -> Int
        let (l2r, l2p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(st_f.clone())])?;
        let (_, k7) = b.emit_const(l2r, ConstVal::Int(Int::from(7)), int_f.clone(), sp())?;
        b.emit_port_call(l2r, io, PortOp::Push, &[l2p[0], k7], from_ref(&st_f), sp())?;
        let (_, z2) = b.emit_const(l2r, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;
        b.set_region_results(l2r, &[z2])?;
        let (l2n, l2v) = b.emit_lambda(r, l2r, 1, 1, &[], fn_st.clone(), sp())?;
        // L1(s: State(io)) [L2] -> L2(s)  (creates `has_internal_edge == true` => ThetaLoop)
        let (l1r, l1p) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(st_f.clone()), ParamSpec::new(fn_st.clone())],
        )?;
        let (_, c12) = b.emit_apply(
            l1r,
            ApplyTarget::Indirect,
            &[l1p[1], l1p[0]],
            from_ref(&int_f),
            sp(),
        )?;
        b.set_region_results(l1r, &c12)?;
        let (l1n, l1v) = b.emit_lambda(r, l1r, 1, 1, &[l2v], fn_st, sp())?;
        // All 4 paths call L1 or L2 (`has_direct_exit == false`), LCA = r.
        let mut top_brs = Vec::new();
        for flip in [false, true] {
            let (ob, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (s0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let t0 = if flip { l2v } else { l1v };
            let (_, c0) = b.emit_apply(
                s0,
                ApplyTarget::Indirect,
                &[t0, ps[2]],
                from_ref(&int_f),
                sp(),
            )?;
            b.set_region_results(s0, &c0)?;
            let (s1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let t1 = if flip { l1v } else { l2v };
            let (_, c1) = b.emit_apply(
                s1,
                ApplyTarget::Indirect,
                &[t1, ps[2]],
                from_ref(&int_f),
                sp(),
            )?;
            b.set_region_results(s1, &c1)?;
            let (_, sg) = b.emit_gamma(ob, ps[1], &[], &[s0, s1], from_ref(&int_f), sp())?;
            b.set_region_results(ob, &sg)?;
            top_brs.push(ob);
        }
        let (_, tg) = b.emit_gamma(r, ps[0], &[], &top_brs, from_ref(&int_f), sp())?;
        b.set_region_results(r, &tg)?;
        let m = b.finish();
        validate_module(&m)?;
        let plan = analyze_contification(&m)?;
        assert_eq!(
            plan.decision(l1n),
            Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
        );
        assert_eq!(
            plan.decision(l2n),
            Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
        );
        let (after, stats) = contify_module(&m)?;
        assert_eq!(stats.lambdas_contified, 0);
        validate_module(&after)?;
    }

    // 2. C8: 2-member `!has_direct_exit` `GammaJoin` `{L1(State(io)) -> Str, L2() -> Str}`.
    //    All slot-0 types present are `State(io)` (`all_eq == true`), `needs_sent == false`,
    //    `any_unk == false`, ONLY `!all_present` rejects it!
    {
        let mut b = ModuleBuilder::new();
        let (fid, r, ps) = b.begin_function(
            i.intern("c8_unequal_arity_state_join"),
            &[
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(st_f.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let fn1 = EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::State(io)],
            results: vec![ZirType::Str],
        });
        let fn2 = EdgeFact::typed(ZirType::Function {
            params: Vec::new(),
            results: vec![ZirType::Str],
        });
        let (l1r, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(st_f.clone())])?;
        let (_, s1) = b.emit_const(l1r, ConstVal::Str("a".to_string()), str_f.clone(), sp())?;
        b.set_region_results(l1r, &[s1])?;
        let (l1n, l1v) = b.emit_lambda(r, l1r, 1, 1, &[], fn1, sp())?;
        let (l2r, _) = b.create_region(RegionKind::Lambda, &[])?;
        let (_, s2) = b.emit_const(l2r, ConstVal::Str("b".to_string()), str_f.clone(), sp())?;
        b.set_region_results(l2r, &[s2])?;
        let (l2n, l2v) = b.emit_lambda(r, l2r, 0, 1, &[], fn2, sp())?;
        let mut top_brs = Vec::new();
        for flip in [false, true] {
            let (outer_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (sub0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let args0: Vec<_> = if flip { vec![l2v] } else { vec![l1v, ps[2]] };
            let (_, c0) =
                b.emit_apply(sub0, ApplyTarget::Indirect, &args0, from_ref(&str_f), sp())?;
            b.set_region_results(sub0, &c0)?;
            let (sub1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let args1: Vec<_> = if flip { vec![l1v, ps[2]] } else { vec![l2v] };
            let (_, c1) =
                b.emit_apply(sub1, ApplyTarget::Indirect, &args1, from_ref(&str_f), sp())?;
            b.set_region_results(sub1, &c1)?;
            let (_, sg) =
                b.emit_gamma(outer_b, ps[1], &[], &[sub0, sub1], from_ref(&str_f), sp())?;
            b.set_region_results(outer_b, &sg)?;
            top_brs.push(outer_b);
        }
        let (_, tg) = b.emit_gamma(r, ps[0], &[], &top_brs, from_ref(&str_f), sp())?;
        b.set_region_results(r, &tg)?;
        let m = b.finish();
        validate_module(&m)?;
        let plan = analyze_contification(&m)?;
        assert_eq!(
            plan.decision(l1n),
            Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
        );
        assert_eq!(
            plan.decision(l2n),
            Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
        );
        let (after, stats) = contify_module(&m)?;
        assert_eq!(stats.lambdas_contified, 0);
        validate_module(&after)?;
    }

    // 3. C11: `direct_exit` `GammaJoin` with `Int`-only param and concrete `State(io)` result.
    //    Kills removing `type_has_state(&f.ty)` from `group_results_risky`.
    {
        let fn_gen = EdgeFact::typed(ZirType::Function {
            params: Vec::new(),
            results: vec![ZirType::State(io)],
        });
        let mut b = ModuleBuilder::new();
        let (fid, r, ps) = b.begin_function(
            i.intern("c11_int_param_state_result"),
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(fn_gen)],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (jr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
        let (_, js) = b.emit_apply(jr, ApplyTarget::Indirect, &[ps[1]], from_ref(&st_f), sp())?;
        b.set_region_results(jr, &js)?;
        let j_ty = EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::State(io)],
        });
        let (jn, jv) = b.emit_lambda(r, jr, 1, 1, &[], j_ty, sp())?;
        let mut brs = Vec::new();
        for k in 1..=2i64 {
            let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, ck) = b.emit_const(br, ConstVal::Int(Int::from(k)), int_f.clone(), sp())?;
            let (_, c) =
                b.emit_apply(br, ApplyTarget::Indirect, &[jv, ck], from_ref(&st_f), sp())?;
            b.set_region_results(br, &c)?;
            brs.push(br);
        }
        let (b2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, dir) = b.emit_apply(b2, ApplyTarget::Indirect, &[ps[1]], from_ref(&st_f), sp())?;
        b.set_region_results(b2, &dir)?;
        brs.push(b2);
        let (_, g) = b.emit_gamma(r, ps[0], &[], &brs, from_ref(&st_f), sp())?;
        b.set_region_results(r, &g)?;
        let m = b.finish();
        validate_module(&m)?;
        assert_eq!(
            analyze_contification(&m)?.decision(jn),
            Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
        );
        let (after, stats) = contify_module(&m)?;
        assert_eq!(stats.lambdas_contified, 0);
        validate_module(&after)?;
    }

    // 4. Positive control for removing `ancestor_carries_state`: a pure-`Int` `ThetaLoop`
    //    hosted inside a `State(io)`-carrying `!has_direct` `GammaJoin`'s member body
    //    (whose `parent_region` is `r`) contifies BOTH cleanly and passes validation + RC!
    {
        let mut b = ModuleBuilder::new();
        let (fid, r, ps) = b.begin_function(
            i.intern("member_loop_under_state_join"),
            &[
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(st_f.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let fn_st = EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::State(io)],
            results: vec![ZirType::Int],
        });
        let (jr, jp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(st_f)])?;
        b.emit_port_call(
            jr,
            io,
            PortOp::Push,
            &[jp[0], ps[1]],
            &[EdgeFact::typed(ZirType::State(io))],
            sp(),
        )?;
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
        )?;
        let (l_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, lc) = b.emit_apply(
            l_rec,
            ApplyTarget::Indirect,
            &[lp[0], lp[0], lp[1]],
            from_ref(&int_f),
            sp(),
        )?;
        b.set_region_results(l_rec, &lc)?;
        let (l_ex, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(l_ex, &[lp[1]])?;
        let (_, lg) = b.emit_gamma(lr, ps[0], &[], &[l_rec, l_ex], from_ref(&int_f), sp())?;
        b.set_region_results(lr, &lg)?;
        let (_, lv) = b.emit_lambda(jr, lr, 2, 1, &[], unk_f, sp())?;
        let (_, lcall) = b.emit_apply(
            jr,
            ApplyTarget::Indirect,
            &[lv, lv, ps[1]],
            from_ref(&int_f),
            sp(),
        )?;
        b.set_region_results(jr, &lcall)?;
        let (_, jv) = b.emit_lambda(r, jr, 1, 1, &[], fn_st, sp())?;
        let mut brs = Vec::new();
        for _ in 0..2 {
            let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, jc) = b.emit_apply(
                br,
                ApplyTarget::Indirect,
                &[jv, ps[2]],
                from_ref(&int_f),
                sp(),
            )?;
            b.set_region_results(br, &jc)?;
            brs.push(br);
        }
        let (_, tg) = b.emit_gamma(r, ps[0], &[], &brs, from_ref(&int_f), sp())?;
        b.set_region_results(r, &tg)?;
        let m = b.finish();
        validate_module(&m)?;
        let (after, stats) = contify_module(&m)?;
        assert_eq!(stats.theta_loops_created, 1);
        assert_eq!(stats.join_points_lowered, 1);
        assert_eq!(stats.lambdas_kept, 0);
        assert_eq!(
            count_kind(&after, |k| matches!(k, NodeKind::Lambda { .. })),
            0
        );
        validate_module(&after)?;
        let rc = plan_module_rc(&after)?;
        verify_rc_balance(&after, &rc)?;
    }
    Ok(())
}

/// `R11-U2` regression (`#1077`) for `RegionFrame::in_capture` (`!rf.in_capture` in `step_return`).
/// A self-recursive loop whose peeled exit `GammaBranch` emits an explicit `NodeKind::Return([k42])`
/// must suppress that `Return` inside the `WrapExit`-expanded branch so the lowered `ThetaBody`
/// preserves region arity and exact interpreter parity with zero retained `Return` nodes.
#[test]
fn r11_u2_peeled_exit_branch_explicit_return_preserves_arity() -> TestRes {
    let mut i = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        i.intern("peeled_exit_explicit_return"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp(),
    )?;
    b.set_entry(fid);

    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, z) = b.emit_const(lr, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;
    let (_, done) = b.emit_prim(lr, PrimOp::Eq, &[lp[1], z], bool_f, sp())?;

    let (b_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, one) = b.emit_const(b_rec, ConstVal::Int(Int::from(1)), int_f.clone(), sp())?;
    let (_, next_n) = b.emit_prim(b_rec, PrimOp::Sub, &[lp[1], one], int_f.clone(), sp())?;
    let (_, rec) = b.emit_apply(
        b_rec,
        ApplyTarget::Indirect,
        &[lp[0], lp[0], next_n],
        from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(b_rec, &rec)?;

    let (b_ex, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, k42) = b.emit_const(b_ex, ConstVal::Int(Int::from(42)), int_f.clone(), sp())?;
    let (_, out_v) = b.emit_prim(b_ex, PrimOp::Add, &[lp[1], k42], int_f.clone(), sp())?;
    b.emit_return(b_ex, &[out_v], sp())?;
    b.set_region_results(b_ex, &[out_v])?;

    let (_, lg) = b.emit_gamma(lr, done, &[], &[b_rec, b_ex], from_ref(&int_f), sp())?;
    b.set_region_results(lr, &lg)?;
    let (_, lv) = b.emit_lambda(r0, lr, 2, 1, &[], unk_f, sp())?;
    let (_, call) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[lv, lv, ps[0]],
        from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(r0, &call)?;
    let m = b.finish();

    let inputs: Vec<Vec<EvalVal>> = (0..=4).map(|v| vec![EvalVal::Int(v)]).collect();
    let (after, stats) = assert_contify_contract(&m, &i, 0, &inputs)?;
    assert_eq!(stats.theta_loops_created, 1);
    assert_eq!(stats.lambdas_kept, 0);
    assert_eq!(count_kind(&after, |k| matches!(k, NodeKind::Return)), 0);
    Ok(())
}

/// `R11-U4` regression (`#1077`) for the `SingleCall` edge of `TailReachIndex::build`.
/// Join `J(x) = x - x` lives in the function region and has two tail calls: one in the
/// first branch of the outer `Gamma`, and one inside the body of `S`, a lambda defined in
/// the second branch and tail-called once from a nested `Gamma` branch. The branch hosting
/// `S` reaches `J` only through the inlined body of `S`, so the forest must link a
/// `SingleCall` body under its call-site region; without that edge the rewrite peels the
/// exit of `J` in that branch and fails with a scope violation.
#[test]
fn r11_u4_single_call_body_tail_calling_outer_join_keeps_join_exit() -> TestRes {
    let mut i = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        i.intern("single_call_into_join"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let n = ps[0];

    let (jr, jp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, jz) = b.emit_prim(jr, PrimOp::Sub, &[jp[0], jp[0]], int_f.clone(), sp())?;
    b.set_region_results(jr, &[jz])?;
    let (_, jv) = b.emit_lambda(r0, jr, 1, 1, &[], fn_f.clone(), sp())?;

    let (br_a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, one) = b.emit_const(br_a, ConstVal::Int(Int::from(1)), int_f.clone(), sp())?;
    let (_, n1) = b.emit_prim(br_a, PrimOp::Add, &[n, one], int_f.clone(), sp())?;
    let (_, ca) = b.emit_apply(
        br_a,
        ApplyTarget::Indirect,
        &[jv, n1],
        from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(br_a, &ca)?;

    let (br_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (sr, sp_) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, sy) = b.emit_prim(sr, PrimOp::Add, &[sp_[0], n], int_f.clone(), sp())?;
    let (_, cs) = b.emit_apply(sr, ApplyTarget::Indirect, &[jv, sy], from_ref(&int_f), sp())?;
    b.set_region_results(sr, &cs)?;
    let (_, sv) = b.emit_lambda(br_b, sr, 1, 1, &[], fn_f, sp())?;
    let (br_c, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, two) = b.emit_const(br_c, ConstVal::Int(Int::from(2)), int_f.clone(), sp())?;
    let (_, n2) = b.emit_prim(br_c, PrimOp::Add, &[n, two], int_f.clone(), sp())?;
    b.set_region_results(br_c, &[n2])?;
    let (br_d, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cd) = b.emit_apply(
        br_d,
        ApplyTarget::Indirect,
        &[sv, n],
        from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(br_d, &cd)?;
    let (_, k2) = b.emit_const(br_b, ConstVal::Int(Int::from(2)), int_f.clone(), sp())?;
    let (_, q) = b.emit_prim(br_b, PrimOp::Eq, &[n, k2], bool_f.clone(), sp())?;
    let (_, gb) = b.emit_gamma(br_b, q, &[], &[br_c, br_d], from_ref(&int_f), sp())?;
    b.set_region_results(br_b, &gb)?;

    let (_, k3) = b.emit_const(r0, ConstVal::Int(Int::from(3)), int_f.clone(), sp())?;
    let (_, p) = b.emit_prim(r0, PrimOp::Lt, &[n, k3], bool_f, sp())?;
    let (_, g) = b.emit_gamma(r0, p, &[], &[br_a, br_b], from_ref(&int_f), sp())?;
    b.set_region_results(r0, &g)?;
    let m = b.finish();

    let inputs: Vec<Vec<EvalVal>> = (0..6).map(|v| vec![EvalVal::Int(v)]).collect();
    let (_, stats) = assert_contify_contract(&m, &i, 0, &inputs)?;
    assert_eq!(stats.join_points_lowered, 1);
    assert_eq!(stats.single_call_inlined, 1);
    assert_eq!(stats.lambdas_kept, 0);
    Ok(())
}
