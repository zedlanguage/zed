#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, IdSpan, ModuleBuilder, NodeKind, ParamSpec,
    PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType, validate_module,
};

use crate::inline_small::{InlineSmallConfig, inline_small_helpers};

fn i_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn pspec(interner: &mut Interner, name: &str) -> ParamSpec {
    ParamSpec {
        name: Some(interner.intern(name)),
        fact: i_fact(),
    }
}

fn call1(mb: &mut ModuleBuilder, r: RegionId, f: FuncId, arg: ValueId, sp: Span) -> ValueId {
    mb.emit_apply(r, ApplyTarget::Direct(f), &[arg], &[i_fact()], sp)
        .expect("call1")
        .1[0]
}

fn add_const_fn(mb: &mut ModuleBuilder, it: &mut Interner, name: &str, k: i64, sp: Span) -> FuncId {
    let p = pspec(it, "x");
    let (fid, r, ps) = mb
        .begin_function(it.intern(name), &[p], false, sp)
        .expect(name);
    let (_, c) = mb
        .emit_const(r, ConstVal::Int(k.into()), i_fact(), sp)
        .expect("c");
    let (_, sum) = mb
        .emit_prim(r, PrimOp::Add, &[ps[0], c], i_fact(), sp)
        .expect("add");
    mb.set_region_results(r, &[sum]).expect("res");
    fid
}

#[test]
fn inline_small_empty_module_returns_zero_stats() {
    let mut zir = ZirModule::default();
    let stats = inline_small_helpers(&mut zir, &InlineSmallConfig::default());
    assert_eq!(stats.inlined_calls, 0);
    assert_eq!(stats.skipped_budget, 0);
}

#[test]
fn inline_small_skips_mutual_recursion_and_recursive_caller_with_direct_callee() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let p_a = pspec(&mut it, "a");
    let f_leaf = add_const_fn(&mut mb, &mut it, "leaf", 1, sp);

    let (f_mid, r_mid, mp) = mb
        .begin_function(it.intern("mid"), std::slice::from_ref(&p_a), false, sp)
        .expect("mid");
    let mid_out = call1(&mut mb, r_mid, f_leaf, mp[0], sp);
    mb.set_region_results(r_mid, &[mid_out]).expect("res_mid");

    // Mutual recursion: f_even <-> f_odd; f_even also calls f_mid (eligible with direct calls).
    let (f_even, r_even, ep) = mb
        .begin_function(it.intern("even"), std::slice::from_ref(&p_a), false, sp)
        .expect("even");
    let (f_odd, r_odd, op) = mb
        .begin_function(it.intern("odd"), &[p_a], false, sp)
        .expect("odd");
    let m_res = call1(&mut mb, r_even, f_mid, ep[0], sp);
    let o_res = call1(&mut mb, r_even, f_odd, m_res, sp);
    mb.set_region_results(r_even, &[o_res]).expect("res_even");
    let e_res = call1(&mut mb, r_odd, f_even, op[0], sp);
    mb.set_region_results(r_odd, &[e_res]).expect("res_odd");

    let mut zir = mb.finish();
    let stats = inline_small_helpers(&mut zir, &InlineSmallConfig::default());
    assert!(stats.skipped_recursive >= 3, "stats={stats:?}");
    assert_eq!(stats.inlined_calls, 1);
}

fn build_guard_module() -> (ZirModule, FuncId, FuncId) {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let p_x = pspec(&mut it, "x");
    let f_ok = add_const_fn(&mut mb, &mut it, "ok_fn", 2, sp);

    let (f_spec, r_spec, sp_p) = mb
        .begin_function(it.intern("spec_fn"), std::slice::from_ref(&p_x), false, sp)
        .expect("spec");
    mb.set_region_results(r_spec, &[sp_p[0]]).expect("res_spec");

    let (f_imp, r_imp, ip) = mb
        .begin_function(it.intern("imp_fn"), std::slice::from_ref(&p_x), false, sp)
        .expect("imp");
    let _ = mb.emit_return(r_imp, &[ip[0]], sp).expect("ret");
    mb.set_region_results(r_imp, &[ip[0]]).expect("res_imp");

    let (f_crypto, r_crypto, cp) = mb
        .begin_function(
            it.intern("crypto_caller"),
            std::slice::from_ref(&p_x),
            false,
            sp,
        )
        .expect("crypto");
    let cr = call1(&mut mb, r_crypto, f_ok, cp[0], sp);
    mb.set_region_results(r_crypto, &[cr]).expect("res_cr");

    let (_, r_main, mp) = mb
        .begin_function(it.intern("main"), &[p_x], true, sp)
        .expect("main");
    let s1 = call1(&mut mb, r_main, f_spec, mp[0], sp);
    let s2 = call1(&mut mb, r_main, f_imp, s1, sp);
    let (_, bad_ar) = mb
        .emit_apply(
            r_main,
            ApplyTarget::Direct(f_ok),
            &[s2, mp[0]],
            &[i_fact()],
            sp,
        )
        .expect("bad_ar");
    let ok1 = call1(&mut mb, r_main, f_ok, bad_ar[0], sp);
    let ok2 = call1(&mut mb, r_main, f_ok, ok1, sp);
    mb.set_region_results(r_main, &[ok2]).expect("res_main");
    (mb.finish(), f_spec, f_crypto)
}

#[test]
fn inline_small_respects_cryptosafe_special_impure_budget_and_arity_guards() {
    let (mut zir, f_spec, f_crypto) = build_guard_module();
    zir.memoized_funcs.push(f_spec);
    zir.cryptosafe_funcs.push(f_crypto);
    zir.cryptosafe_funcs.push(FuncId::from_u32(999));

    let cfg = InlineSmallConfig {
        max_module_growth: 2,
        ..InlineSmallConfig::default()
    };
    let stats = inline_small_helpers(&mut zir, &cfg);
    assert_eq!(stats.skipped_cryptosafe, 1);
    assert_eq!(stats.skipped_impure_or_ports, 2);
    assert_eq!(stats.inlined_calls, 1);
    assert_eq!(stats.skipped_budget, 1);
}

fn build_else_pair_callee(
    mb: &mut ModuleBuilder,
    it: &mut Interner,
    p_x: ParamSpec,
    sp: Span,
) -> FuncId {
    let (f_mk, r_mk, mkp) = mb
        .begin_function(it.intern("mk_pair"), &[p_x], false, sp)
        .expect("mk_pair");
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[]).expect("eb");
    mb.set_region_results(eb, &[mkp[0]]).expect("eb_res");
    let (eh, _) = mb
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::default())],
        )
        .expect("eh");
    let (_, c0) = mb
        .emit_const(eh, ConstVal::Int(0.into()), i_fact(), sp)
        .expect("c0");
    mb.set_region_results(eh, &[c0]).expect("eh_res");
    let oob = it.intern("outOfBounds");
    let (_, handled) = mb
        .emit_else_handle(
            r_mk,
            eb,
            &[ElseArm {
                atom: oob,
                handler: eh,
            }],
            None,
            &[],
            &[i_fact()],
            sp,
        )
        .expect("else_handle");
    let (_, pair) = mb
        .emit_prim(
            r_mk,
            PrimOp::TupleMake,
            &[handled[0], mkp[0]],
            EdgeFact::default(),
            sp,
        )
        .expect("pair");
    mb.set_region_results(r_mk, &[pair]).expect("mk_res");
    f_mk
}

#[test]
fn inline_small_inlines_in_theta_with_else_handle_and_projection_folding() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let p_x = pspec(&mut it, "x");
    let f_mk = build_else_pair_callee(&mut mb, &mut it, p_x.clone(), sp);

    let (_, r_main, mp) = mb
        .begin_function(it.intern("main"), &[p_x], true, sp)
        .expect("main");
    let (tb, tps) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(i_fact()), ParamSpec::new(i_fact())],
        )
        .expect("tb");
    let (_, tup) = mb
        .emit_apply(
            tb,
            ApplyTarget::Direct(f_mk),
            &[tps[1]],
            &[EdgeFact::default()],
            sp,
        )
        .expect("call_mk");
    let (_, first) = mb
        .emit_prim(tb, PrimOp::TupleGet(0), &[tup[0]], i_fact(), sp)
        .expect("tg0");
    let (_, step) = mb
        .emit_const(tb, ConstVal::Int(1.into()), i_fact(), sp)
        .expect("step");
    let (_, next_i) = mb
        .emit_prim(tb, PrimOp::Add, &[tps[0], step], i_fact(), sp)
        .expect("next_i");
    let (_, lim) = mb
        .emit_const(tb, ConstVal::Int(4.into()), i_fact(), sp)
        .expect("lim");
    let (_, cont) = mb
        .emit_prim(
            tb,
            PrimOp::Lt,
            &[next_i, lim],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("cont");
    mb.set_region_results(tb, &[cont, next_i, first])
        .expect("tb_res");
    let (_, zero) = mb
        .emit_const(r_main, ConstVal::Int(0.into()), i_fact(), sp)
        .expect("zero");
    let (_, tout) = mb
        .emit_theta(r_main, tb, &[zero, mp[0]], &[i_fact(), i_fact()], sp)
        .expect("theta");
    mb.set_region_results(r_main, &[tout[1]]).expect("main_res");

    let mut zir = mb.finish();
    let stats = inline_small_helpers(&mut zir, &InlineSmallConfig::default());
    assert_eq!(stats.inlined_calls, 1);
    assert_eq!(stats.inlined_in_theta, 1);
    assert_eq!(stats.folded_tuple_gets, 1);
    validate_module(&zir).expect("valid ZIR after theta inline + fold");
}

fn inject_defensive_oob_nodes(zir: &mut ZirModule, r_gam: RegionId, r_main: RegionId) {
    let oob_node = zir.nodes.push(zed_zir::Node {
        kind: NodeKind::Apply {
            target: ApplyTarget::Direct(FuncId(999)),
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: r_main,
    });
    let oob_gam = zir.nodes.push(zed_zir::Node {
        kind: NodeKind::Gamma {
            branches: IdSpan { start: 999, len: 1 },
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: r_gam,
    });
    let oob_else = zir.nodes.push(zed_zir::Node {
        kind: NodeKind::ElseHandle {
            body: RegionId(9999),
            arms: IdSpan { start: 999, len: 1 },
            default_arm: Some(RegionId(9998)),
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: r_gam,
    });
    if let Some(reg) = zir.regions.get_mut(r_gam) {
        reg.nodes.extend([zed_zir::NodeId(9999), oob_gam, oob_else]);
    }
    if let Some(reg) = zir.regions.get_mut(r_main) {
        reg.nodes.extend([zed_zir::NodeId(9999), oob_node]);
    }
}

#[test]
fn inline_small_covers_gamma_too_large_and_defensive_oob_ids() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let p_b = ParamSpec::new(EdgeFact::typed(ZirType::Bool));
    let p_x = ParamSpec::new(i_fact());

    let (f_gam, r_gam, gp) = mb
        .begin_function(
            it.intern("with_gamma"),
            &[p_b.clone(), p_x.clone()],
            false,
            sp,
        )
        .expect("f_gam");
    let (b0, _) = mb.create_region(RegionKind::GammaBranch, &[]).expect("b0");
    let (_, k1) = mb
        .emit_const(b0, ConstVal::Int(1.into()), i_fact(), sp)
        .expect("k1");
    mb.set_region_results(b0, &[k1]).expect("b0_res");
    let (b1, _) = mb.create_region(RegionKind::GammaBranch, &[]).expect("b1");
    mb.set_region_results(b1, &[gp[1]]).expect("b1_res");
    let (_, g_out) = mb
        .emit_gamma(r_gam, gp[0], &[], &[b0, b1], &[i_fact()], sp)
        .expect("gamma");
    mb.set_region_results(r_gam, &[g_out[0]])
        .expect("r_gam_res");

    let (_, r_main, mp) = mb
        .begin_function(it.intern("main"), &[p_b, p_x], true, sp)
        .expect("main");
    let (_, g_res) = mb
        .emit_apply(
            r_main,
            ApplyTarget::Direct(f_gam),
            &[mp[0], mp[1]],
            &[i_fact()],
            sp,
        )
        .expect("call_gam");
    mb.set_region_results(r_main, &[g_res[0]])
        .expect("main_res");

    let mut zir = mb.finish();
    inject_defensive_oob_nodes(&mut zir, r_gam, r_main);
    let cfg = InlineSmallConfig {
        max_gamma_nodes: 0,
        ..InlineSmallConfig::default()
    };
    let stats = inline_small_helpers(&mut zir, &cfg);
    assert_eq!(stats.inlined_calls, 0);
    assert!(stats.skipped_too_large >= 1);
}
