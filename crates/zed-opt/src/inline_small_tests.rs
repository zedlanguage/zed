#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IdSpan, IntInterval,
    ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
    plan_module_rc, validate_module, verify_rc_balance,
};

use crate::inline_leaf::inline_small_leaf_calls;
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

fn emit_two_gamma_checked_map(
    b: &mut ModuleBuilder,
    it: &mut Interner,
    nf: zed_intern::SymId,
    sig: &[ParamSpec; 3],
    out_f: &EdgeFact,
) -> Result<FuncId, Box<dyn std::error::Error>> {
    let (sp, map_f, bool_f, nf_f) = (
        Span::synthetic(),
        sig[0].fact.clone(),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::Atom(Some(nf))),
    );
    let (f_chk, r_chk, ps) = b.begin_function(it.intern("update_checked"), sig, false, sp)?;
    let (_, z0) = b.emit_const(r_chk, ConstVal::Int(0.into()), sig[1].fact.clone(), sp)?;
    let (_, neg) = b.emit_prim(r_chk, PrimOp::Lt, &[ps[1], z0], bool_f.clone(), sp)?;
    let (b_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, has_k) = b.emit_prim(b_ok, PrimOp::MapContains, &ps[..2], bool_f, sp)?;
    let (b_miss, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_nf1) = b.emit_const(b_miss, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(b_miss, &[c_nf1])?;
    let (b_hit, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, m2) = b.emit_prim(b_hit, PrimOp::MapSet, &ps, map_f, sp)?;
    b.set_region_results(b_hit, &[m2])?;
    let out_s = std::slice::from_ref(out_f);
    let (_, inner_g) = b.emit_gamma(b_ok, has_k, &[], &[b_miss, b_hit], out_s, sp)?;
    b.set_region_results(b_ok, &inner_g)?;
    let (b_neg, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_nf2) = b.emit_const(b_neg, ConstVal::Atom(nf), nf_f, sp)?;
    b.set_region_results(b_neg, &[c_nf2])?;
    let (_, outer_g) = b.emit_gamma(r_chk, neg, &[], &[b_ok, b_neg], out_s, sp)?;
    b.set_region_results(r_chk, &outer_g)?;
    Ok(f_chk)
}

#[test]
fn inline_small_and_leaf_inline_passthrough_wrapper_and_preserve_restitution()
-> Result<(), Box<dyn std::error::Error>> {
    let (mut it, sp, mut b) = (Interner::new(), Span::synthetic(), ModuleBuilder::new());
    let nf = it.intern("notFound");
    let map_ty = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let map_f = EdgeFact::typed(map_ty.clone());
    let int_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed((-8).into(), 64.into()),
    ));
    let i_ps = ParamSpec::new(int_f);
    let sig = [ParamSpec::new(map_f.clone()), i_ps.clone(), i_ps];
    let out_f = EdgeFact::typed(ZirType::Union(vec![map_ty, ZirType::Atom(Some(nf))]));
    let f_chk = emit_two_gamma_checked_map(&mut b, &mut it, nf, &sig, &out_f)?;
    let out_s = std::slice::from_ref(&out_f);

    let (f_wrap, r_wrap, wp) = b.begin_function(it.intern("wrap_update"), &sig, false, sp)?;
    let (_, wo) = b.emit_apply(r_wrap, ApplyTarget::Direct(f_chk), &wp, out_s, sp)?;
    b.set_region_results(r_wrap, &wo)?;

    let (_, r_c1, p1) = b.begin_function(it.intern("caller_else"), &sig, true, sp)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ebo) = b.emit_apply(eb, ApplyTarget::Direct(f_wrap), &p1, out_s, sp)?;
    b.set_region_results(eb, &ebo)?;
    let nf_ps = [ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(nf))))];
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &nf_ps)?;
    b.set_region_results(eh, &[p1[0]])?;
    let arm = ElseArm {
        atom: nf,
        handler: eh,
    };
    let map_s = std::slice::from_ref(&map_f);
    let (_, r1) = b.emit_else_handle(r_c1, eb, &[arm], None, &[], map_s, sp)?;
    b.set_region_results(r_c1, &r1)?;

    let (f_c2, r_c2, p2) = b.begin_function(it.intern("caller_gamma"), &sig, true, sp)?;
    let (_, go_call) = b.emit_apply(r_c2, ApplyTarget::Direct(f_wrap), &p2, out_s, sp)?;
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (_, is_nf) = b.emit_prim(r_c2, PrimOp::AtomIs(nf), &go_call, bool_f, sp)?;
    let (gb_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb_ok, &go_call)?;
    let (gb_err, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb_err, &[p2[0]])?;
    let (_, r2) = b.emit_gamma(r_c2, is_nf, &[], &[gb_ok, gb_err], map_s, sp)?;
    b.set_region_results(r_c2, &r2)?;
    b.set_entry(f_c2);

    let mut zir = b.finish();
    let cfg = InlineSmallConfig {
        max_gamma_nodes: 1,
        ..InlineSmallConfig::default()
    };
    assert_eq!(inline_small_helpers(&mut zir, &cfg).inlined_calls, 2);
    assert_eq!(inline_small_leaf_calls(&mut zir).calls_inlined, 1);
    validate_module(&zir)?;
    let rc = plan_module_rc(&zir)?;
    verify_rc_balance(&zir, &rc)?;
    assert_eq!(rc.restitute_count(), 2);
    Ok(())
}

#[test]
fn hot_theta_loop_inlining_not_starved_by_cold_siblings() -> Result<(), Box<dyn std::error::Error>>
{
    let (mut it, sp, mut mb) = (Interner::new(), Span::synthetic(), ModuleBuilder::new());
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let ps1 = [ParamSpec::new(fi.clone())];
    let (f_leaf, r_leaf, lp) = mb.begin_function(it.intern("leaf_inc"), &ps1, false, sp)?;
    let (_, c1) = mb.emit_const(r_leaf, ConstVal::Int(1.into()), fi.clone(), sp)?;
    let (_, add) = mb.emit_prim(r_leaf, PrimOp::Add, &[lp[0], c1], fi.clone(), sp)?;
    mb.set_region_results(r_leaf, &[add])?;
    for k in 0..84 {
        let (_, rc, cp) = mb.begin_function(it.intern(&format!("cold_{k}")), &ps1, false, sp)?;
        let o1 = call1(&mut mb, rc, f_leaf, cp[0], sp);
        let o2 = call1(&mut mb, rc, f_leaf, o1, sp);
        mb.set_region_results(rc, &[o2])?;
    }
    let (f_hot, r_hot, hp) = mb.begin_function(it.intern("hot_main"), &ps1, true, sp)?;
    let (tb, tp) = mb.create_region(RegionKind::ThetaBody, &ps1)?;
    let next = call1(&mut mb, tb, f_leaf, tp[0], sp);
    let (_, cond) = mb.emit_const(tb, ConstVal::Bool(false), fb, sp)?;
    mb.set_region_results(tb, &[cond, next])?;
    let (_, to) = mb.emit_theta(r_hot, tb, &[hp[0]], &[fi], sp)?;
    mb.set_region_results(r_hot, &to)?;
    mb.set_entry(f_hot);
    let mut zir = mb.finish();
    let cfg = InlineSmallConfig {
        max_module_growth: 16,
        ..InlineSmallConfig::default()
    };
    let mut zir_leaf = zir.clone();
    assert!(inline_small_leaf_calls(&mut zir_leaf).calls_inlined >= 1);
    let st = inline_small_helpers(&mut zir, &cfg);
    assert_eq!(st.inlined_in_theta, 1);
    assert!(st.skipped_budget > 0);
    validate_module(&zir)?;
    Ok(())
}
