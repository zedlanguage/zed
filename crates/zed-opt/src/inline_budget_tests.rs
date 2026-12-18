//! Unit tests for `inline_budget.rs`: per-caller total node-growth cap,
//! cold `ElseHandle` no-inline guard, non-loop multi-use guard, and hot-loop
//! SROA / leaf inlining preservation.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirType, validate_module,
};

use super::*;
use crate::inline_leaf::inline_small_leaf_calls;
use crate::inline_small::{InlineSmallConfig, inline_small_helpers};

type TRes = Result<(), Box<dyn std::error::Error>>;

fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn ps() -> ParamSpec {
    ParamSpec::new(fi())
}

fn add_chain_fn(
    mb: &mut ModuleBuilder,
    it: &mut Interner,
    name: &str,
    steps: usize,
) -> Result<FuncId, Box<dyn std::error::Error>> {
    let sp = Span::synthetic();
    let (fid, rid, params) = mb.begin_function(it.intern(name), &[ps()], false, sp)?;
    let mut acc = params[0];
    for k in 1..=steps {
        let (_, c) = mb.emit_const(rid, ConstVal::Int((k as i64).into()), fi(), sp)?;
        acc = mb.emit_prim(rid, PrimOp::Add, &[acc, c], fi(), sp)?.1;
    }
    mb.set_region_results(rid, &[acc])?;
    Ok(fid)
}

fn call1(
    mb: &mut ModuleBuilder,
    r: RegionId,
    f: FuncId,
    arg: ValueId,
) -> Result<ValueId, Box<dyn std::error::Error>> {
    Ok(mb
        .emit_apply(
            r,
            ApplyTarget::Direct(f),
            &[arg],
            &[fi()],
            Span::synthetic(),
        )?
        .1[0])
}

#[test]
fn policy_matrix_covers_cold_else_multiuse_growth_and_total_caps() {
    let base = SitePolicyInput {
        node_count: 10,
        loop_depth: 0,
        is_cold_else: false,
        call_count: 2,
        returns_aggregate: false,
        caller_nodes: 100,
        caller_growth: 0,
        caller_growth_cap: DEFAULT_MAX_CALLER_GROWTH,
        caller_total_cap: MAX_CALLER_TOTAL_NODES,
    };
    assert!(allow_site_inline(base));

    // Cold ElseHandle handler: tiny <= 4-node callee allowed, multi-node blocked.
    assert!(allow_site_inline(SitePolicyInput {
        node_count: MAX_COLD_ELSE_INLINE_NODES,
        is_cold_else: true,
        ..base
    }));
    assert!(!allow_site_inline(SitePolicyInput {
        node_count: MAX_COLD_ELSE_INLINE_NODES + 1,
        is_cold_else: true,
        ..base
    }));

    // Cold non-loop multi-use > MAX_COLD_MULTIUSE_NODES blocked unless single-use or aggregate.
    let large_cold = SitePolicyInput {
        node_count: MAX_COLD_MULTIUSE_NODES + 4,
        loop_depth: 0,
        call_count: 3,
        ..base
    };
    assert!(!allow_site_inline(large_cold));
    assert!(allow_site_inline(SitePolicyInput {
        call_count: 1,
        ..large_cold
    }));
    assert!(allow_site_inline(SitePolicyInput {
        returns_aggregate: true,
        ..large_cold
    }));
    assert!(allow_site_inline(SitePolicyInput {
        loop_depth: 1,
        ..large_cold
    }));

    // Per-caller net growth cap blocks once exceeded.
    assert!(!allow_site_inline(SitePolicyInput {
        caller_growth: DEFAULT_MAX_CALLER_GROWTH - 4,
        node_count: 10,
        ..base
    }));

    // Per-caller total node ceiling blocks regular multi-use calls, while hot small/SROA
    // helpers and single-use callees receive the bounded reserve.
    assert!(!allow_site_inline(SitePolicyInput {
        caller_nodes: MAX_CALLER_TOTAL_NODES,
        node_count: 10,
        loop_depth: 0,
        call_count: 3,
        ..base
    }));
    assert!(allow_site_inline(SitePolicyInput {
        caller_nodes: MAX_CALLER_TOTAL_NODES,
        node_count: HOT_SMALL_RESERVE_NODES,
        loop_depth: 1,
        call_count: 3,
        ..base
    }));
    assert!(allow_site_inline(SitePolicyInput {
        caller_nodes: MAX_CALLER_TOTAL_NODES,
        node_count: 20,
        loop_depth: 1,
        call_count: 3,
        returns_aggregate: true,
        ..base
    }));
    assert!(!allow_site_inline(SitePolicyInput {
        caller_nodes: MAX_CALLER_TOTAL_NODES + HOT_OR_SINGLE_USE_RESERVE,
        node_count: 4,
        loop_depth: 1,
        call_count: 1,
        ..base
    }));
}

#[test]
fn cold_else_handler_blocks_multi_node_callee_while_body_and_theta_inline() -> TRes {
    let (mut it, sp, mut mb) = (Interner::new(), Span::synthetic(), ModuleBuilder::new());
    let f_hot_leaf = add_chain_fn(&mut mb, &mut it, "hot_leaf", 2)?; // 4 nodes
    let f_cold_err = add_chain_fn(&mut mb, &mut it, "cold_err_helper", 5)?; // 10 nodes (> 4)
    let f_tiny_err = add_chain_fn(&mut mb, &mut it, "tiny_err_helper", 1)?; // 2 nodes (<= 4)

    let (f_main, r_main, mp) = mb.begin_function(it.intern("main"), &[ps()], true, sp)?;
    let (tb, tps) = mb.create_region(RegionKind::ThetaBody, &[ps()])?;
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    let hot_out = call1(&mut mb, eb, f_hot_leaf, tps[0])?;
    mb.set_region_results(eb, &[hot_out])?;

    let (eh, _) = mb.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    let err_out = call1(&mut mb, eh, f_cold_err, tps[0])?;
    mb.set_region_results(eh, &[err_out])?;

    let (def_h, _) = mb.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    let def_big = call1(&mut mb, def_h, f_cold_err, tps[0])?;
    let def_tiny = call1(&mut mb, def_h, f_tiny_err, def_big)?;
    mb.set_region_results(def_h, &[def_tiny])?;

    let arm = ElseArm {
        atom: it.intern("outOfBounds"),
        handler: eh,
    };
    let (_, handled) = mb.emit_else_handle(tb, eb, &[arm], Some(def_h), &[], &[fi()], sp)?;
    let (_, cond) = mb.emit_const(
        tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(tb, &[cond, handled[0]])?;
    let (_, tout) = mb.emit_theta(r_main, tb, &[mp[0]], &[fi()], sp)?;
    mb.set_region_results(r_main, &tout)?;
    mb.set_entry(f_main);

    let mut zir = mb.finish();
    let visits = collect_func_regions_classified(&zir, r_main);
    let eh_visit = visits.iter().find(|v| v.rid == eh).copied();
    let def_visit = visits.iter().find(|v| v.rid == def_h).copied();
    let eb_visit = visits.iter().find(|v| v.rid == eb).copied();
    assert_eq!(
        eh_visit.map(|v| (v.loop_depth, v.is_cold_else)),
        Some((0, true))
    );
    assert_eq!(
        def_visit.map(|v| (v.loop_depth, v.is_cold_else)),
        Some((0, true))
    );
    assert_eq!(
        eb_visit.map(|v| (v.loop_depth, v.is_cold_else)),
        Some((2, false))
    );

    let mut zir_leaf = zir.clone();
    let st = inline_small_helpers(&mut zir, &InlineSmallConfig::default());
    assert_eq!(
        st.inlined_in_theta, 1,
        "hot ElseBody call must inline in Theta"
    );
    assert_eq!(
        st.inlined_calls, 2,
        "hot_leaf + tiny_err_helper inline; cold_err_helper blocked"
    );
    assert!(
        st.skipped_budget >= 2,
        "both cold ElseHandle calls must be skipped: {st:?}"
    );
    validate_module(&zir)?;

    let rep = inline_small_leaf_calls(&mut zir_leaf);
    assert_eq!(
        rep.calls_inlined, 2,
        "leaf inliner must also block multi-node cold ElseHandle"
    );
    validate_module(&zir_leaf)?;
    Ok(())
}

#[test]
fn per_caller_growth_cap_bounds_repeated_calls_in_small_and_leaf_inliners() -> TRes {
    let (mut it, sp, mut mb) = (Interner::new(), Span::synthetic(), ModuleBuilder::new());
    let f_work = add_chain_fn(&mut mb, &mut it, "step_helper", 10)?; // 20 nodes
    let (f_main, r_main, mp) = mb.begin_function(it.intern("giant_step"), &[ps()], true, sp)?;
    let mut v = mp[0];
    for _ in 0..40 {
        v = call1(&mut mb, r_main, f_work, v)?;
    }
    mb.set_region_results(r_main, &[v])?;
    mb.set_entry(f_main);
    let zir_orig = mb.finish();

    let mut zir_small = zir_orig.clone();
    let st = inline_small_helpers(&mut zir_small, &InlineSmallConfig::default());
    assert!(st.inlined_calls > 0 && st.inlined_calls <= 20, "st={st:?}");
    assert!(
        st.skipped_budget > 0,
        "per-caller cap must skip excess calls"
    );
    assert!(
        count_func_nodes(
            &zir_small,
            zir_small.funcs.get(f_main).ok_or("missing main")?.body
        ) <= MAX_CALLER_TOTAL_NODES
    );
    validate_module(&zir_small)?;

    let mut zir_leaf = zir_orig;
    let rep = inline_small_leaf_calls(&mut zir_leaf);
    assert!(
        rep.calls_inlined > 0 && rep.calls_inlined <= 15,
        "rep={rep:?}"
    );
    assert!(
        count_func_nodes(
            &zir_leaf,
            zir_leaf.funcs.get(f_main).ok_or("missing main")?.body
        ) <= MAX_LEAF_CALLER_TOTAL_NODES
    );
    validate_module(&zir_leaf)?;
    Ok(())
}

#[test]
fn budget_helpers_cover_aggregate_return_oob_and_nested_control_flow() -> TRes {
    let (mut it, sp, mut mb) = (Interner::new(), Span::synthetic(), ModuleBuilder::new());
    let (f_tup, r_tup, tp) = mb.begin_function(it.intern("mk_tup"), &[ps()], false, sp)?;
    let (_, mk) = mb.emit_prim(
        r_tup,
        PrimOp::TupleMake,
        &[tp[0], tp[0]],
        EdgeFact::default(),
        sp,
    )?;
    mb.set_region_results(r_tup, &[mk])?;

    let (f_typed_tup, r_tt, ttp) =
        mb.begin_function(it.intern("mk_typed_tup"), &[ps()], false, sp)?;
    let tup_fact = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let (_, mk2) = mb.emit_prim(r_tt, PrimOp::TupleMake, &[ttp[0], ttp[0]], tup_fact, sp)?;
    mb.set_region_results(r_tt, &[mk2])?;

    let (f_int, r_int, ip) = mb.begin_function(it.intern("id_int"), &[ps()], false, sp)?;
    mb.set_region_results(r_int, &[ip[0]])?;

    let (lam_r, lp) = mb.create_region(RegionKind::Lambda, &[ps()])?;
    let lo = call1(&mut mb, lam_r, f_int, lp[0])?;
    mb.set_region_results(lam_r, &[lo])?;

    let (g0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, k0) = mb.emit_const(g0, ConstVal::Int(0.into()), fi(), sp)?;
    mb.set_region_results(g0, &[k0])?;

    let (_, r_main, mp) = mb.begin_function(it.intern("main"), &[ps()], true, sp)?;
    let _ = mb.emit_lambda(r_main, lam_r, 1, 1, &[], fi(), sp)?;
    let (_, cond) = mb.emit_const(
        r_main,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, go) = mb.emit_gamma(r_main, cond, &[], &[g0, g0], &[fi()], sp)?;
    let _ = mb.emit_apply(
        r_main,
        ApplyTarget::Direct(f_tup),
        &[mp[0]],
        &[EdgeFact::default()],
        sp,
    )?;
    mb.set_region_results(r_main, &go)?;

    let mut zir = mb.finish();
    assert!(callee_returns_aggregate(&zir, f_tup));
    assert!(callee_returns_aggregate(&zir, f_typed_tup));
    assert!(!callee_returns_aggregate(&zir, f_int));
    assert!(!callee_returns_aggregate(&zir, FuncId(999)));

    let counts = count_direct_call_sites(&zir);
    assert_eq!(counts[f_tup.index()], 1);
    assert_eq!(counts[f_int.index()], 1);
    assert_eq!(count_func_nodes(&zir, RegionId(999)), 0);

    // Defensive OOB node/region coverage inside budget helpers.
    if let Some(reg) = zir.regions.get_mut(r_main) {
        reg.nodes.push(zed_zir::NodeId(9999));
    }
    let visits = collect_func_regions_classified(&zir, r_main);
    assert!(visits.iter().any(|v| v.rid == lam_r));
    assert!(visits.iter().any(|v| v.rid == g0));
    let mut state = InlineBudgetState::new(&zir, 0);
    assert!(state.has_module_budget(true));
    assert!(state.has_module_budget(false));
    state.record_inline(0, state.hot_module_budget);
    assert!(!state.has_module_budget(true));
    assert!(!state.has_module_budget(false));
    Ok(())
}
