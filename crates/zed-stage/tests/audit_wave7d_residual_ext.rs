//! Extended Wave 7d `ResidualZir` regression tests covering invalid-ZIR
//! error propagation, settled 0-arg edge cases, direct-call memoization,
//! `#stackOverflow` purity exclusion, non-spliced `LoadParam`, `ApplyTarget::Indirect`,
//! and remap/keypath metadata filtering.

use zed_benchkit::{CountingAllocator, allocated_bytes, black_box};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_stage::{
    StageError, StageLimits, StageTag, build_residual_zir, build_residual_zir_with_limits,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeKind, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp, PrimOp,
    RegionKind, ValueKeyPath, ZirModule, ZirRemapOp, ZirType,
};

#[test]
fn residual_invalid_zir_and_settled_zero_arg_edges() {
    let mut interner = Interner::new();
    let bad = ZirModule {
        entry: Some(FuncId(99)),
        ..ZirModule::default()
    };
    assert!(matches!(
        build_residual_zir(&bad, &FastHashMap::default(), &interner),
        Err(StageError::InvalidZir(_))
    ));

    let int_f = EdgeFact::typed(ZirType::Int);
    let port_sym = interner.intern("io");
    let state_f = EdgeFact::typed(ZirType::State(port_sym));
    let mut b = ModuleBuilder::new();

    // f0: settled 0-arg pure fn with explicit Return node.
    let (f0, b0, _) = b
        .begin_function(interner.intern("zero_ret"), &[], true, Span::synthetic())
        .expect("f0");
    let (_, c10) = b
        .emit_const(
            b0,
            ConstVal::Int(Int::from(10)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("c10");
    let _ = b.emit_return(b0, &[c10], Span::synthetic()).expect("ret");
    b.set_region_results(b0, &[c10]).expect("r0");

    // f1: 1-arg pure fn (should ignore settled_fn_consts entry since params non-empty).
    let (f1, b1, p1) = b
        .begin_function(
            interner.intern("one_arg"),
            &[ParamSpec::new(int_f.clone())],
            true,
            Span::synthetic(),
        )
        .expect("f1");
    let (_, lp1) = b
        .emit_load_param(b1, 0, int_f.clone(), Span::synthetic())
        .expect("lp1");
    let _ = b.emit_return(b1, &[lp1], Span::synthetic()).expect("ret1");
    b.set_region_results(b1, &[lp1]).expect("r1");

    // f2: impure 0-arg fn calling port push (must ignore settled_fn_consts entry).
    let (f2, b2, p2) = b
        .begin_function(
            interner.intern("impure_port"),
            &[ParamSpec::new(state_f.clone())],
            false,
            Span::synthetic(),
        )
        .expect("f2");
    let (_, c1) = b
        .emit_const(
            b2,
            ConstVal::Int(Int::from(1)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("c1");
    let (_, st_out) = b
        .emit_port_call(
            b2,
            port_sym,
            PortOp::Push,
            &[p2[0], c1],
            std::slice::from_ref(&state_f),
            Span::synthetic(),
        )
        .expect("push");
    b.set_region_results(b2, &st_out).expect("r2");

    // f3: transitive caller of f2 (marks f3 impure via reverse BFS).
    let (f3, b3, p3) = b
        .begin_function(
            interner.intern("calls_impure"),
            &[ParamSpec::new(state_f.clone())],
            false,
            Span::synthetic(),
        )
        .expect("f3");
    let (_, a3) = b
        .emit_apply(
            b3,
            ApplyTarget::Direct(f2),
            &[p3[0]],
            &[state_f],
            Span::synthetic(),
        )
        .expect("a3");
    b.set_region_results(b3, &a3).expect("r3");

    // f4: calls f0 (hits settled_fn_consts inside direct call) + forwards const into spliced & dynamic gammas.
    let (_, b4, p4) = b
        .begin_function(
            interner.intern("gammas_and_indirect"),
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
                ParamSpec::new(EdgeFact::typed(ZirType::Function {
                    params: vec![ZirType::Int],
                    results: vec![ZirType::Int],
                })),
            ],
            true,
            Span::synthetic(),
        )
        .expect("f4");
    let (_, c_true) = b
        .emit_const(
            b4,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .expect("ct");
    let (_, c5) = b
        .emit_const(
            b4,
            ConstVal::Int(Int::from(5)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("c5");
    // Spliced gamma with const forwarded param.
    let (se_r, _) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("se");
    let (_, dead_v) = b
        .emit_const(
            se_r,
            ConstVal::Int(Int::from(0)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("dv");
    b.set_region_results(se_r, &[dead_v]).expect("ser");
    let (st_r, st_ps) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("st");
    b.set_region_results(st_r, &[st_ps[0]]).expect("str");
    let (_, sg_out) = b
        .emit_gamma(
            b4,
            c_true,
            &[c5],
            &[se_r, st_r],
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )
        .expect("sg");
    // Dynamic gamma with const forwarded param + non-spliced LoadParam.
    let (de_r, de_ps) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("de");
    let (_, dlp) = b
        .emit_load_param(de_r, 0, int_f.clone(), Span::synthetic())
        .expect("dlp");
    b.set_region_results(de_r, &[dlp]).expect("der");
    let (dt_r, dt_ps) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("dt");
    b.set_region_results(dt_r, &[dt_ps[0]]).expect("dtr");
    let (_, dg_out) = b
        .emit_gamma(
            b4,
            p4[0],
            &[sg_out[0]],
            &[de_r, dt_r],
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )
        .expect("dg");
    // Indirect apply passthrough + remap node metadata passthrough.
    let (_, ind_out) = b
        .emit_apply(
            b4,
            ApplyTarget::Indirect,
            &[p4[1], dg_out[0]],
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )
        .expect("ind");
    let (grp_nid, _grp_out) = b
        .emit_prim(
            b4,
            PrimOp::Group,
            &[ind_out[0], p4[1]],
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("grp");
    b.attach_remap(NodeRemapInfo {
        node: grp_nid,
        op: ZirRemapOp::Group,
        cert: None,
        lineage: LineageTransform::Widen,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    })
    .expect("remap");
    // Keypath on pruned value (skipped), duplicate keypath on collapsed output
    // (`c5` + `sg_out[0]` both map to `new_c5`), and static Field step (kept).
    let fld = interner.intern("k");
    b.attach_keypath(ValueKeyPath::derived(
        dead_v,
        c5,
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::Field(fld)]),
        OriginDescriptor::synthetic(),
    ))
    .expect("kp_dead");
    b.attach_keypath(ValueKeyPath::root(
        c5,
        KeyPath::from_steps(vec![KeyStep::Field(fld)]),
        OriginDescriptor::synthetic(),
    ))
    .expect("kp_c5_root");
    b.attach_keypath(ValueKeyPath::derived(
        sg_out[0],
        c5,
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::Field(fld)]),
        OriginDescriptor::synthetic(),
    ))
    .expect("kp_sg_dup");
    b.attach_keypath(ValueKeyPath::derived(
        ind_out[0],
        c5,
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::Field(fld)]),
        OriginDescriptor::synthetic(),
    ))
    .expect("kp_static");
    b.set_region_results(b4, &ind_out).expect("r4");
    let _ = (p1, de_ps);
    let module = b.finish();

    let mut settled = FastHashMap::default();
    settled.insert(f0, ConstVal::Int(Int::from(10)));
    settled.insert(f1, ConstVal::Int(Int::from(99)));
    settled.insert(f3, ConstVal::Int(Int::from(0)));

    let res = build_residual_zir(&module, &settled, &interner).expect("build ok");
    assert_eq!(res.residual_module.remaps.len(), 1);
    assert_eq!(res.side_table.get(dead_v), Some(&StageTag::Pruned));
    assert!(res.residual_module.nodes.values().any(|n| matches!(
        n.kind,
        NodeKind::Apply {
            target: ApplyTarget::Indirect
        }
    )));

    // Tight memory budget forces settled 0-arg body to stay dynamic.
    let tiny = StageLimits {
        work_limit: 100,
        mem_limit_bytes: 1,
    };
    let res_tiny = build_residual_zir_with_limits(&module, &settled, &interner, tiny)
        .expect("tiny mem succeeds dynamically");
    assert_eq!(res_tiny.folded_values, 0);
}

#[test]
fn residual_direct_fold_covers_load_param_settled_callee_memo_mem_and_unsupported_nodes() {
    let mut interner = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();

    // f0: 0-arg settled const.
    let (f0, b0, _) = b
        .begin_function(interner.intern("base"), &[], true, Span::synthetic())
        .expect("f0");
    let (_, c7) = b
        .emit_const(
            b0,
            ConstVal::Int(Int::from(7)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("c7");
    b.set_region_results(b0, &[c7]).expect("r0");

    // f1: 1-arg pure fn using LoadParam + calling f0 + explicit Return.
    let (f1, b1, _) = b
        .begin_function(
            interner.intern("add_base"),
            &[ParamSpec::new(int_f.clone())],
            true,
            Span::synthetic(),
        )
        .expect("f1");
    let (_, lp) = b
        .emit_load_param(b1, 0, int_f.clone(), Span::synthetic())
        .expect("lp");
    let (_, c0) = b
        .emit_apply(
            b1,
            ApplyTarget::Direct(f0),
            &[],
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )
        .expect("call f0");
    let (_, sum) = b
        .emit_prim(
            b1,
            PrimOp::Add,
            &[lp, c0[0]],
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("sum");
    let _ = b.emit_return(b1, &[sum], Span::synthetic()).expect("ret");
    b.set_region_results(b1, &[sum]).expect("r1");

    // f2: pure fn containing a Theta loop (unsupported by direct-call folder -> stays dynamic).
    let (f2, b2, p2) = b
        .begin_function(
            interner.intern("with_theta"),
            &[ParamSpec::new(int_f.clone())],
            true,
            Span::synthetic(),
        )
        .expect("f2");
    let (th_r, th_ps) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
        .expect("th");
    let (_, cf) = b
        .emit_const(
            th_r,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .expect("cf");
    b.set_region_results(th_r, &[cf, th_ps[0]]).expect("thr");
    let (_, th_out) = b
        .emit_theta(
            b2,
            th_r,
            &[p2[0]],
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )
        .expect("theta");
    b.set_region_results(b2, &th_out).expect("r2");

    // f3: calls f1(5) twice (second hits FoldCache memo!) + calls f2(5) (returns None).
    let (_, b3, _) = b
        .begin_function(interner.intern("driver"), &[], true, Span::synthetic())
        .expect("f3");
    let (_, c5) = b
        .emit_const(
            b3,
            ConstVal::Int(Int::from(5)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("c5");
    let (_, a1) = b
        .emit_apply(
            b3,
            ApplyTarget::Direct(f1),
            &[c5],
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )
        .expect("a1");
    let (_, a2) = b
        .emit_apply(
            b3,
            ApplyTarget::Direct(f1),
            &[c5],
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )
        .expect("a2");
    let (_, a3) = b
        .emit_apply(
            b3,
            ApplyTarget::Direct(f2),
            &[c5],
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )
        .expect("a3");
    let (_, s1) = b
        .emit_prim(
            b3,
            PrimOp::Add,
            &[a1[0], a2[0]],
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("s1");
    let (_, s2) = b
        .emit_prim(b3, PrimOp::Add, &[s1, a3[0]], int_f, Span::synthetic())
        .expect("s2");
    b.set_region_results(b3, &[s2]).expect("r3");
    let module = b.finish();

    let mut settled = FastHashMap::default();
    settled.insert(f0, ConstVal::Int(Int::from(7)));
    let res = build_residual_zir(&module, &settled, &interner).expect("fold ok");
    assert_eq!(
        res.side_table.get(a1[0]),
        Some(&StageTag::StaticConst(ConstVal::Int(Int::from(12))))
    );
    assert_eq!(
        res.side_table.get(a2[0]),
        Some(&StageTag::StaticConst(ConstVal::Int(Int::from(12))))
    );
    assert_eq!(
        res.side_table.get(s1),
        Some(&StageTag::StaticConst(ConstVal::Int(Int::from(24))))
    );
    assert_eq!(res.side_table.get(a3[0]), Some(&StageTag::Dynamic));

    // Tight mem_limit triggers frame local budget failure inside fold_direct_pure_call cleanly.
    let tight = StageLimits {
        work_limit: 500,
        mem_limit_bytes: 20,
    };
    let res_mem = build_residual_zir_with_limits(&module, &settled, &interner, tight)
        .expect("tight mem leaves callee dynamic");
    assert_eq!(res_mem.side_table.get(a1[0]), Some(&StageTag::Dynamic));
}

#[test]
fn pe_budget_rejects_oversized_const_before_cloning_side_table_or_settled_body() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let str_f = EdgeFact::typed(ZirType::Str);
    let sp = Span::synthetic();

    // f0: zero-arg pure function returning a 64 KiB string literal; settled map also holds
    // a 64 KiB payload exceeding `mem_limit_bytes = 64`.
    let big_payload = "x".repeat(65_536);
    let (f0, r0, _) = b
        .begin_function(interner.intern("big_const"), &[], true, sp)
        .expect("f0");
    let (_, c0) = b
        .emit_const(r0, ConstVal::Str(big_payload.clone()), str_f.clone(), sp)
        .expect("c0");
    b.set_region_results(r0, &[c0]).expect("r0");

    // f1: calls f0() directly so `step_apply` also checks `settled_fn_consts` under budget.
    let (_, r1, _) = b
        .begin_function(interner.intern("caller"), &[], true, sp)
        .expect("f1");
    let (_, call0) = b
        .emit_apply(
            r1,
            ApplyTarget::Direct(f0),
            &[],
            std::slice::from_ref(&str_f),
            sp,
        )
        .expect("call0");
    b.set_region_results(r1, &call0).expect("r1");
    let module = b.finish();

    let mut settled = FastHashMap::default();
    settled.insert(f0, ConstVal::Str(big_payload));

    let tiny = StageLimits {
        work_limit: 1_000,
        mem_limit_bytes: 64,
    };
    let res = build_residual_zir_with_limits(&module, &settled, &interner, tiny)
        .expect("oversized payload rejected cleanly");
    assert_eq!(res.side_table.get(c0), Some(&StageTag::Dynamic));
    assert_eq!(res.side_table.get(call0[0]), Some(&StageTag::Dynamic));
    assert_eq!(res.folded_values, 0);
}

#[test]
fn rejected_repeated_settled_calls_and_big_rat_budget_do_not_clone_payload() {
    let sp = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let payload_len = 131_072usize;
    let payload = "y".repeat(payload_len);

    let build_n_calls = |n_calls: usize, settle: bool| {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (f0, r0, _) = b
            .begin_function(interner.intern("big_fn"), &[], true, sp)
            .expect("f0");
        let (_, c0) = b
            .emit_const(r0, ConstVal::Str(payload.clone()), str_f.clone(), sp)
            .expect("c0");
        b.set_region_results(r0, &[c0]).expect("r0");

        let (_, r1, _) = b
            .begin_function(interner.intern("caller"), &[], true, sp)
            .expect("f1");
        let mut last = c0;
        for _ in 0..n_calls {
            let (_, out) = b
                .emit_apply(
                    r1,
                    ApplyTarget::Direct(f0),
                    &[],
                    std::slice::from_ref(&str_f),
                    sp,
                )
                .expect("call");
            last = out[0];
        }
        b.set_region_results(r1, &[last]).expect("r1");
        let module = b.finish();
        let mut settled = FastHashMap::default();
        if settle {
            settled.insert(f0, ConstVal::Str(payload.clone()));
        }
        (module, settled, interner, last)
    };

    let tiny = StageLimits {
        work_limit: 10_000,
        mem_limit_bytes: 64,
    };

    // Measure 1 call vs 17 calls for both settled and unsettled 0-arg callees:
    // 16 extra rejected calls must NEVER clone the 128 KiB payload (delta << payload_len).
    for settle in [true, false] {
        let (m1, s1, i1, last1) = build_n_calls(1, settle);
        let (m17, s17, i17, last17) = build_n_calls(17, settle);
        let mut best_delta = u64::MAX;
        for _ in 0..3 {
            let b0 = allocated_bytes();
            let r1 = build_residual_zir_with_limits(&m1, &s1, &i1, tiny).expect("r1");
            let a1 = allocated_bytes().saturating_sub(b0);
            assert_eq!(r1.side_table.get(last1), Some(&StageTag::Dynamic));
            assert_eq!(r1.folded_values, 0);
            black_box(r1);

            let b1 = allocated_bytes();
            let r17 = build_residual_zir_with_limits(&m17, &s17, &i17, tiny).expect("r17");
            let a17 = allocated_bytes().saturating_sub(b1);
            assert_eq!(r17.side_table.get(last17), Some(&StageTag::Dynamic));
            assert_eq!(r17.folded_values, 0);
            black_box(r17);

            best_delta = best_delta.min(a17.saturating_sub(a1));
        }
        assert!(
            best_delta < (payload_len as u64) / 2,
            "settle={settle}: 16 extra rejected calls allocated {best_delta} B (expected << {payload_len} B)"
        );
    }

    // Large rational budget check must borrow numerator/denominator with zero heap clones.
    let big_num = Int::from(2)
        .pow_checked(&Int::from(2048), 4096)
        .expect("pow");
    let big_den = big_num.add(&Int::from(1));
    let big_rat = ConstVal::Rat(zed_num::Rat::new(big_num, big_den).expect("rat"));
    let mut min_rat_alloc = u64::MAX;
    for _ in 0..64 {
        let b0 = allocated_bytes();
        let sz = black_box(zed_stage::const_val_mem_bytes(black_box(&big_rat)));
        let delta = allocated_bytes().saturating_sub(b0);
        assert!(sz > 500, "expected large rat byte estimate, got {sz}");
        min_rat_alloc = min_rat_alloc.min(delta);
    }
    assert_eq!(
        min_rat_alloc, 0,
        "const_val_mem_bytes(Rat) must not clone numerator/denominator"
    );

    // Parent-frame return inside nested Gamma must pre-check budget before cloning outer value.
    let build_gamma_parent_ret = |n_calls: usize| {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let (f_gam, rf, _) = b
            .begin_function(interner.intern("gam_parent_ret"), &[], true, sp)
            .expect("f_gam");
        let (_, big_v) = b
            .emit_const(rf, ConstVal::Str(payload.clone()), str_f.clone(), sp)
            .expect("big_v");
        let (_, cond) = b
            .emit_const(rf, ConstVal::Bool(true), bool_f.clone(), sp)
            .expect("cond");
        let (br0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("br0");
        b.set_region_results(br0, &[big_v]).expect("br0_res");
        let (br1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("br1");
        b.set_region_results(br1, &[big_v]).expect("br1_res");
        let (_, g_out) = b
            .emit_gamma(rf, cond, &[], &[br0, br1], std::slice::from_ref(&str_f), sp)
            .expect("gamma");
        b.set_region_results(rf, &[g_out[0]]).expect("rf_res");

        let (_, rc, _) = b
            .begin_function(interner.intern("gam_caller"), &[], true, sp)
            .expect("gam_caller");
        let mut last = g_out[0];
        for _ in 0..n_calls {
            let (_, out) = b
                .emit_apply(
                    rc,
                    ApplyTarget::Direct(f_gam),
                    &[],
                    std::slice::from_ref(&str_f),
                    sp,
                )
                .expect("call");
            last = out[0];
        }
        b.set_region_results(rc, &[last]).expect("rc_res");
        (b.finish(), interner, last)
    };
    let tight_outer = StageLimits {
        work_limit: 10_000,
        mem_limit_bytes: payload_len + 256,
    };
    let (mg1, ig1, lg1) = build_gamma_parent_ret(1);
    let (mg9, ig9, lg9) = build_gamma_parent_ret(9);
    let empty_settled = FastHashMap::default();
    let mut best_g_delta = u64::MAX;
    for _ in 0..3 {
        let b0 = allocated_bytes();
        let rg1 =
            build_residual_zir_with_limits(&mg1, &empty_settled, &ig1, tight_outer).expect("rg1");
        let a1 = allocated_bytes().saturating_sub(b0);
        assert_eq!(rg1.side_table.get(lg1), Some(&StageTag::Dynamic));
        black_box(rg1);
        let b1 = allocated_bytes();
        let rg9 =
            build_residual_zir_with_limits(&mg9, &empty_settled, &ig9, tight_outer).expect("rg9");
        let a9 = allocated_bytes().saturating_sub(b1);
        assert_eq!(rg9.side_table.get(lg9), Some(&StageTag::Dynamic));
        black_box(rg9);
        best_g_delta = best_g_delta.min(a9.saturating_sub(a1));
    }
    assert!(
        best_g_delta < (payload_len as u64) * 2,
        "parent-frame gamma return must not clone oversized outer payload repeatedly: {best_g_delta} B"
    );
}
