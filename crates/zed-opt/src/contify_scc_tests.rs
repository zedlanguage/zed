//! Targeted unit tests sealing `>= 95.0%` R/F/L coverage across `contify_scc*.rs`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, CpuTierSpec, DdgEdgeRank, EdgeFact, ElseArm, EmptyLevelPolicy, FuncId,
    IntrinsicId, IntrinsicTag, KeyPath, LineageTransform, ModuleBuilder, NodeId, NodeRemapInfo,
    OriginDescriptor, ParForkPlan, ParamSpec, PatchDomainPrune, PatchOpKind, PatchPlan,
    PatchTargetKind, PortOp, PrimOp, RegionKind, SplicePlan, StreamPlan, TargetArch,
    TierVariantEntry, ValueDdgRank, ValueId, ValueKeyPath, VersionRank, ZirAdKind, ZirAdSite,
    ZirCExport, ZirLinalgOp, ZirLinalgTag, ZirModule, ZirRemapOp, ZirType,
};

use super::{ContifySccConfig, contify_scc_module};
use crate::contify_scc_analyze::analyze_contify_sccs;
use crate::contify_scc_lower::inline_straight_line_body;
use crate::contify_scc_slots::unify_result_facts;

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn contify_deterministic_chain_3way_and_budget_and_cryptosafe_guards() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let x = it.intern("x");
    let ps = [ParamSpec {
        name: Some(x),
        fact: f_int(),
    }];

    // 3-way deterministic chain: h(x) -> m1(x - 1) -> m2(x + 1) -> h(x - 2).
    let (fh, rh, ph) = b.begin_function(it.intern("h"), &ps, true, sp())?;
    let (fm1, rm1, pm1) = b.begin_function(it.intern("m1"), &ps, false, sp())?;
    let (fm2, rm2, pm2) = b.begin_function(it.intern("m2"), &ps, false, sp())?;
    b.set_entry(fh);

    let (_, z) = b.emit_const(rh, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, cond) = b.emit_prim(rh, PrimOp::Le, &[ph[0], z], f_bool(), sp())?;
    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, c0) = b.emit_const(br0, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    b.set_region_results(br0, &[c0])?;
    let (br1, br1_ps) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let b1p = br1_ps[0];
    let (_, one) = b.emit_const(br1, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, dec) = b.emit_prim(br1, PrimOp::Sub, &[b1p, one], f_int(), sp())?;
    let (_, call1) = b.emit_apply(br1, ApplyTarget::Direct(fm1), &[dec], &[f_int()], sp())?;
    b.set_region_results(br1, &call1)?;
    let (_, g_out) = b.emit_gamma(rh, cond, &[ph[0]], &[br0, br1], &[f_int()], sp())?;
    b.set_region_results(rh, &g_out)?;

    // m1 uses LoadParam + Add -> calls m2
    let (_, lp1) = b.emit_load_param(rm1, 0, f_int(), sp())?;
    let (_, one1) = b.emit_const(rm1, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, inc1) = b.emit_prim(rm1, PrimOp::Add, &[lp1, one1], f_int(), sp())?;
    let (_, call2) = b.emit_apply(rm1, ApplyTarget::Direct(fm2), &[inc1], &[f_int()], sp())?;
    b.set_region_results(rm1, &call2)?;
    let _ = pm1;

    // m2 calls h
    let (_, two) = b.emit_const(rm2, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, sub2) = b.emit_prim(rm2, PrimOp::Sub, &[pm2[0], two], f_int(), sp())?;
    let (_, callh) = b.emit_apply(rm2, ApplyTarget::Direct(fh), &[sub2], &[f_int()], sp())?;
    b.set_region_results(rm2, &callh)?;

    let m = b.finish();
    let res = contify_scc_module(&m, &it, &ContifySccConfig::default())?;
    assert_eq!(res.stats.sccs_contified, 1);
    assert_eq!(res.stats.chain_cycles_fused, 1);
    assert_eq!(res.stats.funcs_fused, 3);

    // Budget exceeded -> skipped cleanly
    let tiny = ContifySccConfig {
        max_scc_nodes: 2,
        verify_after: true,
    };
    let res_tiny = contify_scc_module(&m, &it, &tiny)?;
    assert_eq!(res_tiny.stats.sccs_contified, 0);

    // Cryptosafe member -> skipped cleanly
    let mut m_ct = m.clone();
    m_ct.cryptosafe_funcs.push(fh);
    let res_ct = contify_scc_module(&m_ct, &it, &ContifySccConfig::default())?;
    assert_eq!(res_ct.stats.sccs_contified, 0);
    Ok(())
}

#[test]
fn contify_state_machine_asymmetric_heap_slot_and_unify_result_facts() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let x = it.intern("x");
    let arr = it.intern("arr");
    // f0(x: int, arr: [int]) -> if x <= 0 { 1 } else { f1(x - 1) }
    // f1(x: int) -> if x <= 0 { 2 } else { f0(x - 1, []) }
    let (f0, r0, p0) = b.begin_function(
        it.intern("f0"),
        &[
            ParamSpec {
                name: Some(x),
                fact: f_int(),
            },
            ParamSpec {
                name: Some(arr),
                fact: f_arr_int(),
            },
        ],
        true,
        sp(),
    )?;
    let (f1, r1, p1) = b.begin_function(
        it.intern("f1"),
        &[ParamSpec {
            name: Some(x),
            fact: f_int(),
        }],
        true,
        sp(),
    )?;
    b.set_entry(f0);

    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];
    let (_, z0) = b.emit_const(r0, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c0) = b.emit_prim(r0, PrimOp::Le, &[p0[0], z0], f_bool(), sp())?;
    let (b0a, _) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, v1) = b.emit_const(b0a, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b.set_region_results(b0a, &[v1])?;
    let (b0b, b0b_ps) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let p0b = b0b_ps[0];
    let (_, o0) = b.emit_const(b0b, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, d0) = b.emit_prim(b0b, PrimOp::Sub, &[p0b, o0], f_int(), sp())?;
    let (_, k1) = b.emit_apply(b0b, ApplyTarget::Direct(f1), &[d0], &[f_int()], sp())?;
    b.set_region_results(b0b, &k1)?;
    let (_, g0) = b.emit_gamma(r0, c0, &[p0[0]], &[b0a, b0b], &[f_int()], sp())?;
    b.set_region_results(r0, &g0)?;

    let (_, z1) = b.emit_const(r1, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c1) = b.emit_prim(r1, PrimOp::Le, &[p1[0], z1], f_bool(), sp())?;
    let (b1a, _) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, v2) = b.emit_const(b1a, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    b.set_region_results(b1a, &[v2])?;
    let (b1b, b1b_ps) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let p1b = b1b_ps[0];
    let (_, o1) = b.emit_const(b1b, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, d1) = b.emit_prim(b1b, PrimOp::Sub, &[p1b, o1], f_int(), sp())?;
    let (_, empty_arr) = b.emit_prim(b1b, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, k0) = b.emit_apply(
        b1b,
        ApplyTarget::Direct(f0),
        &[d1, empty_arr],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(b1b, &k0)?;
    let (_, g1) = b.emit_gamma(r1, c1, &[p1[0]], &[b1a, b1b], &[f_int()], sp())?;
    b.set_region_results(r1, &g1)?;

    let m = b.finish();
    let res = contify_scc_module(&m, &it, &ContifySccConfig::default())?;
    assert_eq!(res.stats.sccs_contified, 1);
    assert_eq!(res.stats.state_machines_fused, 1);
    Ok(())
}

#[test]
fn contify_unify_result_facts_widening_and_reject() -> Res {
    let mut it = Interner::new();
    let mut b2 = ModuleBuilder::new();
    let (fa, ra, _) = b2.begin_function(it.intern("fa"), &[], false, sp())?;
    let (_, ca) = b2.emit_const(ra, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b2.set_region_results(ra, &[ca])?;
    let (fb, rb, _) = b2.begin_function(it.intern("fb"), &[], false, sp())?;
    let (_, cb) = b2.emit_const(rb, ConstVal::Bool(true), f_bool(), sp())?;
    b2.set_region_results(rb, &[cb])?;
    let (fc, rc, _) = b2.begin_function(it.intern("fc"), &[], false, sp())?;
    let (_, cc) = b2.emit_prim(rc, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    b2.set_region_results(rc, &[cc])?;
    let m2 = b2.finish();
    let uni_ib = unify_result_facts(&m2, &[fa, fb], 1).expect("int+bool widens");
    assert_eq!(uni_ib[0].ty, ZirType::Unknown);
    assert!(unify_result_facts(&m2, &[fb, fc], 1).is_none());
    assert!(unify_result_facts(&m2, &[fc, fb], 1).is_none());
    Ok(())
}

fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn build_chain_with_aux(
    it: &mut Interner,
) -> Result<(ZirModule, FuncId, FuncId, FuncId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let ps = [p(f_int())];
    let (fh, rh, ph) = b.begin_function(it.intern("h"), &ps, true, sp())?;
    let (fm1, rm1, _) = b.begin_function(it.intern("m1"), &ps, false, sp())?;
    let (faux, raux, paux) = b.begin_function(it.intern("aux"), &ps, false, sp())?;
    b.set_entry(fh);

    let (_, z) = b.emit_const(rh, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, cond) = b.emit_prim(rh, PrimOp::Le, &[ph[0], z], f_bool(), sp())?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &ps)?;
    let (_, c0) = b.emit_const(b0, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    b.set_region_results(b0, &[c0])?;
    let (b1, p1) = b.create_region(RegionKind::GammaBranch, &ps)?;
    let (_, one) = b.emit_const(b1, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, dec) = b.emit_prim(b1, PrimOp::Sub, &[p1[0], one], f_int(), sp())?;
    let (_, call1) = b.emit_apply(b1, ApplyTarget::Direct(fm1), &[dec], &[f_int()], sp())?;
    b.set_region_results(b1, &call1)?;
    let (_, go) = b.emit_gamma(rh, cond, &[ph[0]], &[b0, b1], &[f_int()], sp())?;
    b.set_region_results(rh, &go)?;

    let (_, lp) = b.emit_load_param(rm1, 0, f_int(), sp())?;
    let (_, callh) = b.emit_apply(rm1, ApplyTarget::Direct(fh), &[lp], &[f_int()], sp())?;
    b.emit_return(rm1, &callh, sp())?;
    b.set_region_results(rm1, &callh)?;

    let (_, one2) = b.emit_const(raux, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, a_out) = b.emit_prim(raux, PrimOp::Add, &[paux[0], one2], f_int(), sp())?;
    b.set_region_results(raux, &[a_out])?;
    Ok((b.finish(), fh, fm1, faux))
}

fn build_sm_pair(it: &mut Interner) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let ps = [p(f_int())];
    let (f0, r0, p0) = b.begin_function(it.intern("s0"), &ps, true, sp())?;
    let (f1, r1, p1) = b.begin_function(it.intern("s1"), &ps, false, sp())?;
    b.set_entry(f0);
    for (rid, pv, other) in [(r0, p0[0], f1), (r1, p1[0], f0)] {
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::from(0)), f_int(), sp())?;
        let (_, c) = b.emit_prim(rid, PrimOp::Le, &[pv, z], f_bool(), sp())?;
        let (ga, _) = b.create_region(RegionKind::GammaBranch, &ps)?;
        let (_, cz) = b.emit_const(ga, ConstVal::Int(Int::from(0)), f_int(), sp())?;
        b.set_region_results(ga, &[cz])?;
        let (gb, pb) = b.create_region(RegionKind::GammaBranch, &ps)?;
        let (_, o) = b.emit_const(gb, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, d) = b.emit_prim(gb, PrimOp::Sub, &[pb[0], o], f_int(), sp())?;
        let (_, k) = b.emit_apply(gb, ApplyTarget::Direct(other), &[d], &[f_int()], sp())?;
        b.set_region_results(gb, &k)?;
        let (_, go) = b.emit_gamma(rid, c, &[pv], &[ga, gb], &[f_int()], sp())?;
        b.set_region_results(rid, &go)?;
    }
    Ok(b.finish())
}

#[test]
fn contify_scc_blocking_tables_reject() -> Res {
    let mut it = Interner::new();
    let cfg = ContifySccConfig::default();
    let mut b1 = ModuleBuilder::new();
    let (_, r1, p1) = b1.begin_function(it.intern("solo"), &[p(f_int())], true, sp())?;
    b1.set_region_results(r1, &p1)?;
    assert!(analyze_contify_sccs(&b1.finish(), &cfg).is_empty());

    let (chain, fh, fm1, _) = build_chain_with_aux(&mut it)?;
    let (z_int, prune) = (ZirType::Int, PatchDomainPrune::pruned_all());
    let mut blk = vec![chain; 8];
    blk[0].patch_plans.push(PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        z_int.clone(),
        z_int.clone(),
        None,
        prune,
        vec![],
        None,
        sp(),
        &it,
    ));
    blk[1].splice_plans.push(SplicePlan::new(
        PatchTargetKind::Seq,
        z_int.clone(),
        z_int,
        None,
        prune,
        vec![],
        None,
        sp(),
        &it,
    ));
    blk[2].stream_plans.push(StreamPlan::default());
    blk[3].par_fork_plans.push(ParForkPlan {
        node: NodeId(0),
        branch_quanta: vec![],
        guard: None,
        spec_mem_headroom_pct: 0,
        cryptosafe: false,
    });
    blk[4].ddg_ranks.push(ValueDdgRank::new(
        ValueId(0),
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    blk[5].keypaths.push(ValueKeyPath::root(
        ValueId(0),
        KeyPath::from_steps(vec![]),
        OriginDescriptor::synthetic(),
    ));
    blk[6].remaps.push(NodeRemapInfo {
        node: NodeId(0),
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    blk[7].tier_variants.push(TierVariantEntry {
        base_func: fh,
        tier_idx: 0,
        variant_func: fm1,
    });
    for m_blk in &blk {
        assert!(analyze_contify_sccs(m_blk, &cfg).is_empty());
    }
    Ok(())
}

#[test]
fn contify_scc_extra_tables_and_straight_line_none() -> Res {
    let mut it = Interner::new();
    let cfg = ContifySccConfig::default();
    let (chain, _, _, faux) = build_chain_with_aux(&mut it)?;
    let mut chain_ct = chain.clone();
    chain_ct
        .cpu_tiers
        .push(CpuTierSpec::baseline(TargetArch::X86_64));
    let res = contify_scc_module(&chain_ct, &it, &cfg)?;
    assert_eq!(
        (res.stats.chain_cycles_fused, res.module.cpu_tiers.len()),
        (1, 1)
    );
    let mut sm_ct = build_sm_pair(&mut it)?;
    sm_ct
        .cpu_tiers
        .push(CpuTierSpec::baseline(TargetArch::X86_64));
    assert!(analyze_contify_sccs(&sm_ct, &cfg).is_empty());
    let mut b_tmp = ModuleBuilder::new();
    let (_, dst_r, dst_p) = b_tmp.begin_function(it.intern("dst"), &[p(f_int())], true, sp())?;
    assert!(inline_straight_line_body(&chain, &mut b_tmp, faux, dst_r, &dst_p)?.is_empty());
    Ok(())
}

#[test]
fn contify_scc_protected_tables_reject_scc() -> Res {
    let mut it = Interner::new();
    let sym = it.intern("sym");
    let cfg = ContifySccConfig::default();
    let (chain, fh, fm1, _) = build_chain_with_aux(&mut it)?;
    let mut prot = vec![chain; 6];
    prot[0].cryptosafe_funcs.push(fh);
    prot[1].memoized_funcs.push(fh);
    prot[2].intrinsics.push(IntrinsicTag {
        func: fh,
        id: IntrinsicId::BitPopcount,
    });
    prot[3].c_exports.push(ZirCExport {
        func: fh,
        c_symbol: "c".into(),
        zed_name: "h".into(),
        arena_mode: false,
    });
    prot[4].linalg_tags.push(ZirLinalgTag {
        func: fh,
        op: ZirLinalgOp::MatvecDense { m: None, k: None },
        layout: None,
        dim_mismatch_atom: sym,
        singular_atom: sym,
    });
    prot[5].ad_sites.push(ZirAdSite {
        func: fh,
        primal_func: fm1,
        kind: ZirAdKind::Jvp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    for mp in &prot {
        assert!(analyze_contify_sccs(mp, &cfg).is_empty());
    }
    Ok(())
}

#[test]
fn contify_scc_escaped_unsupported_nontail_and_arity_rejects() -> Res {
    let mut it = Interner::new();
    let sym = it.intern("sym");
    let mut b = ModuleBuilder::new();
    let ps = [p(f_int())];
    let (f0, r0, p0) = b.begin_function(it.intern("u0"), &ps, true, sp())?;
    let (f1, r1, p1) = b.begin_function(it.intern("u1"), &ps, false, sp())?;
    let (f2, r2, p2) = b.begin_function(it.intern("u2"), &ps, false, sp())?;
    let (f3, r3, p3) = b.begin_function(it.intern("u3"), &ps, false, sp())?;
    let (_, r_esc, p_esc) = b.begin_function(it.intern("esc"), &ps, false, sp())?;

    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &ps)?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb, &[cf, tp[0]])?;
    let (_, to) = b.emit_theta(r0, tb, &[p0[0]], &[f_int()], sp())?;
    let (eb, ep) = b.create_region(RegionKind::ElseBody, &ps)?;
    b.set_region_results(eb, &ep)?;
    let h_ps = [p(EdgeFact::unknown()), p(f_int())];
    let (ea, eap) = b.create_region(RegionKind::ElseHandler, &h_ps)?;
    b.set_region_results(ea, &[eap[1]])?;
    let (ed, edp) = b.create_region(RegionKind::ElseHandler, &h_ps)?;
    b.set_region_results(ed, &[edp[1]])?;
    let (_, eo) = b.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: sym,
            handler: ea,
        }],
        Some(ed),
        &to,
        &[f_int()],
        sp(),
    )?;
    let (_, pc) = b.emit_port_call(r0, sym, PortOp::Sync, &eo, &[f_int()], sp())?;
    let (_, c01) = b.emit_apply(r0, ApplyTarget::Direct(f1), &pc, &[f_int()], sp())?;
    b.set_region_results(r0, &c01)?;

    let (_, c10) = b.emit_apply(r1, ApplyTarget::Direct(f0), &[p1[0]], &[f_int()], sp())?;
    let (_, use_nt) = b.emit_prim(r1, PrimOp::Add, &[c10[0], p1[0]], f_int(), sp())?;
    b.set_region_results(r1, &[use_nt])?;

    let (_, c23) = b.emit_apply(
        r2,
        ApplyTarget::Direct(f3),
        &[p2[0]],
        &[f_int(), f_int()],
        sp(),
    )?;
    b.set_region_results(r2, &[c23[0]])?;
    let (_, c32) = b.emit_apply(r3, ApplyTarget::Direct(f2), &[p3[0]], &[f_int()], sp())?;
    b.set_region_results(r3, &[c32[0], p3[0]])?;

    let (lb, lp) = b.create_region(RegionKind::Lambda, &ps)?;
    let (_, lcall) = b.emit_apply(lb, ApplyTarget::Direct(f2), &lp, &[f_int()], sp())?;
    b.set_region_results(lb, &lcall)?;
    let _ = b.emit_lambda(r_esc, lb, 0, 1, &[], EdgeFact::unknown(), sp())?;
    b.set_region_results(r_esc, &p_esc)?;

    assert!(analyze_contify_sccs(&b.finish(), &ContifySccConfig::default()).is_empty());
    Ok(())
}
