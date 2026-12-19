//! Unit tests for 2-node and 3-node mutually tail-recursive state machines
//! with pure base-case leaf `Gamma`s in [`crate::contify_scc_lower_sm`].

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind,
    ZirType,
};

use crate::contify_scc::{ContifySccConfig, contify_scc_module};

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

#[test]
fn contify_3node_state_machine_keeps_leaf_base_case_gamma_compact() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let n_sym = it.intern("n");
    let acc_sym = it.intern("acc");
    let ps = [
        ParamSpec {
            name: Some(n_sym),
            fact: f_int(),
        },
        ParamSpec {
            name: Some(acc_sym),
            fact: f_int(),
        },
    ];

    // 3-node mutually tail-recursive state machine:
    // s0(n, acc): if n <= 0 { if acc > 10 { acc } else { acc + 1 } } else { s1(n - 1, acc + 3) }
    // s1(n, acc): if n <= 0 { acc } else if (n & 1) == 0 {
    //     s2(n - 1, acc + 5)
    // } else { s0(n - 1, acc + 7) }
    // s2(n, acc): if n <= 0 { acc + 2 } else { s0(n - 1, acc + 11) }
    let (fs0, rs0, ps0) = b.begin_function(it.intern("s0"), &ps, true, sp())?;
    let (fs1, rs1, ps1) = b.begin_function(it.intern("s1"), &ps, false, sp())?;
    let (fs2, rs2, ps2) = b.begin_function(it.intern("s2"), &ps, false, sp())?;
    b.set_entry(fs0);

    // s0 body with nested pure leaf Gamma inside base case (n <= 0)
    let (_, z0) = b.emit_const(rs0, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c0) = b.emit_prim(rs0, PrimOp::Le, &[ps0[0], z0], f_bool(), sp())?;
    let (s0_base, s0_bp) = b.create_region(RegionKind::GammaBranch, &ps)?;
    let (_, ten) = b.emit_const(s0_base, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, gt10) = b.emit_prim(s0_base, PrimOp::Gt, &[s0_bp[1], ten], f_bool(), sp())?;
    let (leaf_t, lp_t) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: None,
            fact: f_int(),
        }],
    )?;
    b.set_region_results(leaf_t, &[lp_t[0]])?;
    let (leaf_f, lp_f) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: None,
            fact: f_int(),
        }],
    )?;
    let (_, one_l) = b.emit_const(leaf_f, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, inc_l) = b.emit_prim(leaf_f, PrimOp::Add, &[lp_f[0], one_l], f_int(), sp())?;
    b.set_region_results(leaf_f, &[inc_l])?;
    let (_, leaf_out) = b.emit_gamma(
        s0_base,
        gt10,
        &[s0_bp[1]],
        &[leaf_f, leaf_t],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(s0_base, &leaf_out)?;

    let (s0_rec, s0_rp) = b.create_region(RegionKind::GammaBranch, &ps)?;
    let (_, one0) = b.emit_const(s0_rec, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, three) = b.emit_const(s0_rec, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, n_dec0) = b.emit_prim(s0_rec, PrimOp::Sub, &[s0_rp[0], one0], f_int(), sp())?;
    let (_, a_inc0) = b.emit_prim(s0_rec, PrimOp::Add, &[s0_rp[1], three], f_int(), sp())?;
    let (_, call_s1) = b.emit_apply(
        s0_rec,
        ApplyTarget::Direct(fs1),
        &[n_dec0, a_inc0],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(s0_rec, &call_s1)?;
    let (_, g0) = b.emit_gamma(
        rs0,
        c0,
        &[ps0[0], ps0[1]],
        &[s0_rec, s0_base],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(rs0, &g0)?;

    // s1 body: branches between s2 and s0 (forces StateMachine lowering, not DeterministicChain!)
    let (_, z1) = b.emit_const(rs1, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c1) = b.emit_prim(rs1, PrimOp::Le, &[ps1[0], z1], f_bool(), sp())?;
    let (s1_base, s1_bp) = b.create_region(RegionKind::GammaBranch, &ps)?;
    b.set_region_results(s1_base, &[s1_bp[1]])?;

    let (s1_rec, s1_rp) = b.create_region(RegionKind::GammaBranch, &ps)?;
    let (_, two1) = b.emit_const(s1_rec, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, rem1) = b.emit_prim(s1_rec, PrimOp::Mod, &[s1_rp[0], two1], f_int(), sp())?;
    let (_, z1b) = b.emit_const(s1_rec, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, is_even) = b.emit_prim(s1_rec, PrimOp::Eq, &[rem1, z1b], f_bool(), sp())?;

    let (s1_ev, s1_ep) = b.create_region(RegionKind::GammaBranch, &ps)?;
    let (_, o_ev) = b.emit_const(s1_ev, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, five) = b.emit_const(s1_ev, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, nd_ev) = b.emit_prim(s1_ev, PrimOp::Sub, &[s1_ep[0], o_ev], f_int(), sp())?;
    let (_, ai_ev) = b.emit_prim(s1_ev, PrimOp::Add, &[s1_ep[1], five], f_int(), sp())?;
    let (_, call_s2) = b.emit_apply(
        s1_ev,
        ApplyTarget::Direct(fs2),
        &[nd_ev, ai_ev],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(s1_ev, &call_s2)?;

    let (s1_od, s1_op) = b.create_region(RegionKind::GammaBranch, &ps)?;
    let (_, o_od) = b.emit_const(s1_od, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, seven) = b.emit_const(s1_od, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, nd_od) = b.emit_prim(s1_od, PrimOp::Sub, &[s1_op[0], o_od], f_int(), sp())?;
    let (_, ai_od) = b.emit_prim(s1_od, PrimOp::Add, &[s1_op[1], seven], f_int(), sp())?;
    let (_, call_s0a) = b.emit_apply(
        s1_od,
        ApplyTarget::Direct(fs0),
        &[nd_od, ai_od],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(s1_od, &call_s0a)?;

    let (_, g1_inner) = b.emit_gamma(
        s1_rec,
        is_even,
        &[s1_rp[0], s1_rp[1]],
        &[s1_od, s1_ev],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(s1_rec, &g1_inner)?;
    let (_, g1) = b.emit_gamma(
        rs1,
        c1,
        &[ps1[0], ps1[1]],
        &[s1_rec, s1_base],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(rs1, &g1)?;

    // s2 body
    let (_, z2) = b.emit_const(rs2, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c2) = b.emit_prim(rs2, PrimOp::Le, &[ps2[0], z2], f_bool(), sp())?;
    let (s2_base, s2_bp) = b.create_region(RegionKind::GammaBranch, &ps)?;
    let (_, two2) = b.emit_const(s2_base, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, b2_val) = b.emit_prim(s2_base, PrimOp::Add, &[s2_bp[1], two2], f_int(), sp())?;
    b.set_region_results(s2_base, &[b2_val])?;
    let (s2_rec, s2_rp) = b.create_region(RegionKind::GammaBranch, &ps)?;
    let (_, one2) = b.emit_const(s2_rec, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, eleven) = b.emit_const(s2_rec, ConstVal::Int(Int::from(11)), f_int(), sp())?;
    let (_, nd2) = b.emit_prim(s2_rec, PrimOp::Sub, &[s2_rp[0], one2], f_int(), sp())?;
    let (_, ai2) = b.emit_prim(s2_rec, PrimOp::Add, &[s2_rp[1], eleven], f_int(), sp())?;
    let (_, call_s0b) = b.emit_apply(
        s2_rec,
        ApplyTarget::Direct(fs0),
        &[nd2, ai2],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(s2_rec, &call_s0b)?;
    let (_, g2) = b.emit_gamma(
        rs2,
        c2,
        &[ps2[0], ps2[1]],
        &[s2_rec, s2_base],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(rs2, &g2)?;

    let m = b.finish();
    let res = contify_scc_module(&m, &it, &ContifySccConfig::default())?;
    assert_eq!(res.stats.sccs_contified, 1);
    assert_eq!(res.stats.state_machines_fused, 1);
    assert_eq!(res.stats.funcs_fused, 3);

    // Verify the pure base-case leaf Gamma inside s0_base stayed a 1-output scalar Gamma
    // rather than expanding into a 5-output (cont, state, slot0, slot1, exit) state-machine Gamma.
    let mut scalar_leaf_gammas = 0usize;
    for (nid, node) in res.module.nodes.iter_enumerated() {
        if matches!(node.kind, NodeKind::Gamma { .. })
            && res
                .module
                .node_outputs(nid)
                .is_some_and(|outs| outs.len() == 1)
        {
            scalar_leaf_gammas += 1;
        }
    }
    assert!(
        scalar_leaf_gammas >= 1,
        "expected pure leaf base-case Gamma to remain a 1-output scalar Gamma"
    );
    Ok(())
}
