//! Unit tests for `middle_end::reactive_pass` covering `@cryptosafe` traversal
//! across all child region kinds (`Theta`, `Lambda`, `Gamma`, `ElseHandle`),
//! `HoistInitOnce` + support-node hoisting, refused/lazy-guarded hoisting,
//! `EmitStaticLut` / `MemoCheckpoint` counting, `extract_port_site_candidates`,
//! and fail-closed error propagation.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_rt::retained_port::{PortRetentionProfile, PortSafety, PortStratum};
use zed_span::Span;
use zed_stage::reactive::{ChangeStratum, ReactivityProfile, WaveRootSpec};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncDef, FuncId, ModuleBuilder, NodeId, ParamSpec, PortOp, PrimOp,
    RegionId, RegionKind, ValueId, ZirModule, ZirType,
};

use super::{
    ReactivePassStats, build_default_wave_spec, change_to_port_stratum,
    classify_port_payload_strata, collect_hoist_support_nodes, extract_port_site_candidates,
    mark_cryptosafe_nodes, port_profile_for_reactivity, run_reactive_middle_end_pass,
};

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn int_c(b: &mut ModuleBuilder, r: RegionId, n: i64, sp: Span) -> ValueId {
    b.emit_const(r, ConstVal::Int(n.into()), int_f(), sp)
        .expect("int const")
        .1
}

fn bool_c(b: &mut ModuleBuilder, r: RegionId, v: bool, sp: Span) -> ValueId {
    b.emit_const(r, ConstVal::Bool(v), EdgeFact::typed(ZirType::Bool), sp)
        .expect("bool const")
        .1
}

fn const_region(
    b: &mut ModuleBuilder,
    kind: RegionKind,
    params: &[ParamSpec],
    n: i64,
    sp: Span,
) -> RegionId {
    let (r, _) = b.create_region(kind, params).expect("region");
    let v = int_c(b, r, n, sp);
    b.set_region_results(r, &[v]).expect("res");
    r
}

#[test]
fn reactive_pass_helpers_and_cryptosafe_region_walk_cover_all_branches() {
    let zero = ReactivePassStats::default();
    assert!(!zero.has_remarks());
    for stats in [
        ReactivePassStats {
            hoisted_nodes: 1,
            ..zero
        },
        ReactivePassStats {
            static_luts: 1,
            ..zero
        },
        ReactivePassStats {
            memo_checkpoints: 1,
            ..zero
        },
        ReactivePassStats {
            retained_ports_admitted: 1,
            ..zero
        },
    ] {
        assert!(stats.has_remarks());
    }

    assert_eq!(
        change_to_port_stratum(ChangeStratum::Static),
        PortStratum::Static
    );
    assert_eq!(
        change_to_port_stratum(ChangeStratum::InitOnce),
        PortStratum::InitOnce
    );
    assert_eq!(
        change_to_port_stratum(ChangeStratum::LoopInvariant(3)),
        PortStratum::LoopInvariant(3)
    );
    assert_eq!(
        change_to_port_stratum(ChangeStratum::WaveReactive(2)),
        PortStratum::WaveReactive(2)
    );
    assert_eq!(
        change_to_port_stratum(ChangeStratum::HotTransient),
        PortStratum::HotTransient
    );
    for prof in [
        ReactivityProfile::tiny(),
        ReactivityProfile::balanced(),
        ReactivityProfile::throughput(),
        ReactivityProfile::playground(),
        ReactivityProfile::balanced().with_budgets(10_000, 4_096, 2_048, 2),
    ] {
        assert!(port_profile_for_reactivity(prof).port_resource_budget >= 1_024);
    }

    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let (f_sec, a_err) = (interner.intern("crypto_fn"), interner.intern("ioError"));
    let (p_dom, p_ret, p_other) = (
        interner.intern("dom"),
        interner.intern("retained_gpu"),
        interner.intern("custom_io"),
    );

    let mut b = ModuleBuilder::new();
    let (fid, r_fn, _) = b.begin_function(f_sec, &[], true, sp).expect("fn");
    let c0 = int_c(&mut b, r_fn, 1, sp);
    let cb = bool_c(&mut b, r_fn, true, sp);

    // Theta, Lambda, Gamma, ElseHandle (with arm + default_arm).
    let (r_th, th_p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("th");
    let tc = bool_c(&mut b, r_th, false, sp);
    b.set_region_results(r_th, &[tc, th_p[0]]).expect("res th");
    let _ = b.emit_theta(r_fn, r_th, &[c0], &[int_f()], sp).expect("th");

    let r_lam = const_region(&mut b, RegionKind::Lambda, &[], 2, sp);
    let _ = b
        .emit_lambda(r_fn, r_lam, 0, 1, &[], int_f(), sp)
        .expect("lam");

    let r_g0 = const_region(&mut b, RegionKind::GammaBranch, &[], 3, sp);
    let r_g1 = const_region(&mut b, RegionKind::GammaBranch, &[], 4, sp);
    let _ = b
        .emit_gamma(r_fn, cb, &[], &[r_g0, r_g1], &[int_f()], sp)
        .expect("gamma");

    let atom_p = [ParamSpec::typed(None, ZirType::Atom(None))];
    let r_eb = const_region(&mut b, RegionKind::ElseBody, &[], 5, sp);
    let r_ea = const_region(&mut b, RegionKind::ElseHandler, &atom_p, 6, sp);
    let r_ed = const_region(&mut b, RegionKind::ElseHandler, &atom_p, 7, sp);
    let _ = b
        .emit_else_handle(
            r_fn,
            r_eb,
            &[ElseArm {
                atom: a_err,
                handler: r_ea,
            }],
            Some(r_ed),
            &[],
            &[int_f()],
            sp,
        )
        .expect("else");

    // PortCalls covering Read (val, state), Push (state), Sync (state, val).
    let u_f = EdgeFact::typed(ZirType::Unit);
    let (_, c_st0) = b
        .emit_const(r_fn, ConstVal::Unit, u_f.clone(), sp)
        .expect("s0");
    let (_, c_st1) = b
        .emit_const(r_fn, ConstVal::Unit, u_f.clone(), sp)
        .expect("s1");
    let (_, c_st2) = b.emit_const(r_fn, ConstVal::Unit, u_f, sp).expect("s2");
    let (pc_read, _) = b
        .emit_port_call(
            r_fn,
            p_dom,
            PortOp::Read,
            &[c_st0],
            &[int_f(), EdgeFact::typed(ZirType::State(p_dom))],
            sp,
        )
        .expect("read");
    let (pc_push, _) = b
        .emit_port_call(
            r_fn,
            p_ret,
            PortOp::Push,
            &[c_st1, c0],
            &[EdgeFact::typed(ZirType::State(p_ret))],
            sp,
        )
        .expect("push");
    let (pc_sync, _) = b
        .emit_port_call(
            r_fn,
            p_other,
            PortOp::Sync,
            &[c_st2, c0, cb],
            &[EdgeFact::typed(ZirType::State(p_other)), int_f()],
            sp,
        )
        .expect("sync");
    assert_eq!(
        classify_port_payload_strata(&[], &[]),
        (
            PortStratum::HotTransient,
            PortStratum::HotTransient,
            PortStratum::HotTransient
        )
    );
    b.set_region_results(r_fn, &[c0]).expect("res fn");
    b.record_cryptosafe(fid);
    let mut module = b.finish();
    module.cryptosafe_funcs.push(FuncId(999));

    let spec = build_default_wave_spec(&module);
    assert!(spec.secret_nodes.contains(&pc_read) && spec.impure_nodes.contains(&pc_sync));

    module.cryptosafe_funcs.clear();
    let mut mixed_spec = WaveRootSpec::default();
    mixed_spec.secret_nodes.insert(pc_read);
    mixed_spec.untrusted_nodes.insert(pc_push);
    let out = run_reactive_middle_end_pass(
        &module,
        &interner,
        Some(&mixed_spec),
        ReactivityProfile::balanced(),
        PortRetentionProfile::balanced(),
        &[],
    )
    .expect("pass ok");
    let cands = extract_port_site_candidates(&module, &out.reactivity_plan, &mixed_spec, &interner);
    assert_eq!(cands.len(), 3);
    assert_eq!(cands[0].safety, PortSafety::SecretOrCryptosafe);
    assert_eq!(cands[1].safety, PortSafety::Untrusted);
    assert_eq!(cands[2].safety, PortSafety::Clean);
    assert!(cands[0].adapter_verified && cands[1].adapter_verified && !cands[2].adapter_verified);
}

#[test]
fn run_reactive_pass_covers_hoist_support_lut_memo_and_error_paths() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_main = interner.intern("main");
    let ip = ParamSpec::typed(None, ZirType::Int);

    // Build Theta loop with FoldStatic const feeding InitOnce mul + EmitStaticLut + MemoCheckpoint.
    let mut b = ModuleBuilder::new();
    let (fid, r_fn, params) = b
        .begin_function(f_main, &[ip.clone(), ip.clone()], true, sp)
        .expect("fn");
    let (p0, p1) = (params[0], params[1]);
    let (c_init_i, c_one, c_ten) = (
        int_c(&mut b, r_fn, 0, sp),
        int_c(&mut b, r_fn, 1, sp),
        int_c(&mut b, r_fn, 10, sp),
    );
    let (lut_nid, _) = b
        .emit_prim(r_fn, PrimOp::Mul, &[c_one, c_ten], int_f(), sp)
        .expect("lut");
    let (memo_nid, memo_v) = b
        .emit_prim(r_fn, PrimOp::Add, &[p1, c_ten], int_f(), sp)
        .expect("memo");

    let (r_th, th_p) = b
        .create_region(RegionKind::ThetaBody, &[ip.clone(), ip.clone(), ip.clone()])
        .expect("th");
    let c_k = int_c(&mut b, r_th, 7, sp);
    let (mul_inv_nid, mul_inv_v) = b
        .emit_prim(r_th, PrimOp::Mul, &[th_p[2], c_k], int_f(), sp)
        .expect("mul_inv");
    let (_, next_acc) = b
        .emit_prim(r_th, PrimOp::Add, &[th_p[1], mul_inv_v], int_f(), sp)
        .expect("acc");
    let c_step = int_c(&mut b, r_th, 1, sp);
    let (_, next_i) = b
        .emit_prim(r_th, PrimOp::Add, &[th_p[0], c_step], int_f(), sp)
        .expect("ni");
    let c_lim = int_c(&mut b, r_th, 5, sp);
    let (_, cond) = b
        .emit_prim(
            r_th,
            PrimOp::Lt,
            &[next_i, c_lim],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("cond");
    b.set_region_results(r_th, &[cond, next_i, next_acc, th_p[2]])
        .expect("res th");
    let (theta_nid, th_outs) = b
        .emit_theta(
            r_fn,
            r_th,
            &[c_init_i, memo_v, p0],
            &[int_f(), int_f(), int_f()],
            sp,
        )
        .expect("theta");
    b.set_region_results(r_fn, &[th_outs[1]]).expect("res fn");
    b.set_entry(fid);
    let module = b.finish();

    let mut spec = WaveRootSpec::default();
    spec.init_once_values.insert(p0);
    spec.wave_values.insert(p1);
    spec.narrow_waist_nodes.insert(memo_nid);
    spec.explicit_node_costs.insert(lut_nid, 2_000);
    spec.explicit_node_costs.insert(memo_nid, 5_000);
    spec.explicit_node_costs.insert(mul_inv_nid, 2_000);
    spec.loop_min_trips.insert(theta_nid, 1);
    spec.loop_min_trips.insert(NodeId(0), 0);

    let out = run_reactive_middle_end_pass(
        &module,
        &interner,
        Some(&spec),
        ReactivityProfile::throughput(),
        PortRetentionProfile::throughput(),
        &[],
    )
    .expect("hoist + lut + memo");
    assert!(out.rewritten.is_some());
    assert!(
        out.stats.hoisted_nodes >= 1
            && out.stats.static_luts >= 1
            && out.stats.memo_checkpoints >= 1
    );

    let out_def = run_reactive_middle_end_pass(
        &module,
        &interner,
        None,
        ReactivityProfile::balanced(),
        PortRetentionProfile::balanced(),
        &[],
    )
    .expect("default spec");
    assert_eq!(
        out_def.reactivity_plan.node_actions.len(),
        module.nodes.len()
    );

    // Fallible Div inside 0-trip Theta with zero FoldStatic support -> lazy-guarded, rewritten == None.
    let bp = ParamSpec::typed(None, ZirType::Bool);
    let mut b_div = ModuleBuilder::new();
    let (fid_d, r_df, dp) = b_div
        .begin_function(f_main, &[ip.clone(), bp.clone()], true, sp)
        .expect("df");
    let d0 = int_c(&mut b_div, r_df, 0, sp);
    let (r_dt, dtp) = b_div
        .create_region(RegionKind::ThetaBody, &[ip.clone(), ip, bp])
        .expect("dt");
    let (div_nid, div_v) = b_div
        .emit_prim(r_dt, PrimOp::Div, &[dtp[1], dtp[1]], int_f(), sp)
        .expect("div");
    b_div
        .set_region_results(r_dt, &[dtp[2], div_v, dtp[1], dtp[2]])
        .expect("res dt");
    let (_, dt_outs) = b_div
        .emit_theta(
            r_df,
            r_dt,
            &[d0, dp[0], dp[1]],
            &[int_f(), int_f(), EdgeFact::typed(ZirType::Bool)],
            sp,
        )
        .expect("dtheta");
    b_div.set_region_results(r_df, &[dt_outs[0]]).expect("rdf");
    b_div.set_entry(fid_d);
    let div_mod = b_div.finish();
    let mut div_spec = WaveRootSpec::default();
    div_spec.init_once_values.insert(dp[0]);
    div_spec.explicit_node_costs.insert(div_nid, 2_000);
    let div_out = run_reactive_middle_end_pass(
        &div_mod,
        &interner,
        Some(&div_spec),
        ReactivityProfile::throughput(),
        PortRetentionProfile::throughput(),
        &[],
    )
    .expect("lazy guard");
    assert!(div_out.hoist_report.is_some() && div_out.rewritten.is_none());

    // Defensive edges: invalid region in mark_cryptosafe_nodes, OOB node in collect_hoist_support_nodes,
    // and plan_reactivity error propagation.
    let mut bad_mod = ZirModule::new();
    bad_mod.funcs.push(FuncDef {
        name: f_main,
        body: RegionId(99),
        exported: true,
        span: sp,
    });
    let mut tmp_spec = WaveRootSpec::default();
    mark_cryptosafe_nodes(&bad_mod, &[FuncId(0)], &mut tmp_spec);
    let mut queued = vec![false; div_mod.nodes.len()];
    let _ = collect_hoist_support_nodes(
        &div_mod,
        &div_out.reactivity_plan,
        &[(NodeId(999), zed_opt::hoist::HoistKind::InitOnce)],
        &mut queued,
    );
    assert!(
        run_reactive_middle_end_pass(
            &bad_mod,
            &interner,
            None,
            ReactivityProfile::balanced(),
            PortRetentionProfile::balanced(),
            &[],
        )
        .is_err()
    );
}
