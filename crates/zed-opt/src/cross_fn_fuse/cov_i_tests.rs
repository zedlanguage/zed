//! Surgical branch-closure unit tests for [`super::hoist_consumer`] and
//! [`super::hoist_slice`] (`Wave O24`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, IdSpan, NodeId, NodeKind, PortOp, PrimOp,
    RegionId, RegionKind, ValueId, ZirModule, validate_module,
};

use super::clone::{collect_subtree_regions, compute_subtree_uses};
use super::hoist::{ProjectedGammaPlan, RegionSlicePlan};
use super::hoist_consumer::{
    collect_body_elem_reads, match_counted_stream_consumer, verify_step_one_lt_len,
};
use super::hoist_slice::{
    SliceCtx, build_region_slice_plan, clone_consumer_step_slice, clone_projected_gamma,
};
use super::simplify::set_node_input_at;
use super::tests::{TestRes, c_int, f_arr, f_bool, f_int, pspec, sp};
use super::tests_cov_c::add_rich_nested_consumer;

#[test]
fn hoist_consumer_headers_gamma_steps_and_slice_clone_guards() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (id_fn, id_b, id_p) = b.begin_function(SymId(720), &[pspec(1, f_int())], false, sp())?;
    b.set_region_results(id_b, &[id_p[0]])?;

    let (_, rb, rps) = b.begin_function(
        SymId(721),
        &[
            pspec(1, f_arr()),
            pspec(2, f_arr()),
            pspec(3, f_int()),
            pspec(4, f_bool()),
        ],
        true,
        sp(),
    )?;
    let (mid, oth_arr, scale, pred) = (rps[0], rps[1], rps[2], rps[3]);
    let (c0, c1, c2) = (
        c_int(&mut b, rb, 0)?,
        c_int(&mut b, rb, 1)?,
        c_int(&mut b, rb, 2)?,
    );
    let (_, mlen) = b.emit_prim(rb, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
    let (_, mgt) = b.emit_prim(rb, PrimOp::Lt, &[c0, mlen], f_bool(), sp())?;

    let (g1b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g1b, &[c0])?;
    let (g1_n, _) = b.emit_gamma(rb, mgt, &[], &[g1b], &[f_int()], sp())?;

    let (nz, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(nz, &[c0])?;
    let (nr_noth, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(nr_noth, &[c1])?;
    let (g_noth_n, _) = b.emit_gamma(rb, mgt, &[], &[nz, nr_noth], &[f_int()], sp())?;

    let (z1s, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(z1s, &[c0])?;
    let (r1s, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb1s, tp1s) = b.create_region(RegionKind::ThetaBody, &[pspec(5, f_int())])?;
    let (_, cf1s) = b.emit_const(tb1s, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb1s, &[cf1s, tp1s[0]])?;
    let (_, to1s) = b.emit_theta(r1s, tb1s, &[c0], &[f_int()], sp())?;
    b.set_region_results(r1s, &[to1s[0]])?;
    let (g_1slot_n, _) = b.emit_gamma(rb, mgt, &[], &[z1s, r1s], &[f_int()], sp())?;

    let (unfwd_n, ctb_u) = emit_unforwarded_consumer_with_call(
        &mut b,
        rb,
        id_fn,
        (mid, oth_arr, mlen, mgt, scale, c0),
    )?;
    assert_gamma_step_and_slice_negatives(
        b,
        rb,
        (mid, scale, pred, c0, c1, c2),
        (g1_n, g_noth_n, g_1slot_n, unfwd_n),
        ctb_u,
    )
}

fn emit_unforwarded_consumer_with_call(
    b: &mut ModuleBuilder,
    rb: RegionId,
    id_fn: FuncId,
    (mid, oth_arr, mlen, mgt, scale, c0): (ValueId, ValueId, ValueId, ValueId, ValueId, ValueId),
) -> Result<(NodeId, RegionId), Box<dyn Error>> {
    let (cz, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(cz, &[c0, c0])?;
    let (cr, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let tspecs = [
        pspec(6, f_int()),
        pspec(7, f_int()),
        pspec(8, f_arr()),
        pspec(9, f_int()),
        pspec(10, f_int()),
    ];
    let (ctb, ctp) = b.create_region(RegionKind::ThetaBody, &tspecs)?;
    let (_, el) = b.emit_prim(ctb, PrimOp::ArrayGet, &[ctp[2], ctp[0]], f_int(), sp())?;
    let _ = b.emit_prim(ctb, PrimOp::ArrayGet, &[oth_arr, ctp[0]], f_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ag_e) = b.emit_prim(eb, PrimOp::ArrayGet, &[oth_arr, ctp[0]], f_int(), sp())?;
    let (_, ex_e) = b.emit_prim(eb, PrimOp::Add, &[ag_e, c0], f_int(), sp())?;
    b.set_region_results(eb, &[ex_e])?;
    let (hb, _) = b.create_region(RegionKind::ElseHandler, &[pspec(11, EdgeFact::unknown())])?;
    b.set_region_results(hb, &[c0])?;
    let _ = b.emit_else_handle(
        ctb,
        eb,
        &[ElseArm {
            atom: SymId(88),
            handler: hb,
        }],
        None,
        &[],
        &[f_int()],
        sp(),
    )?;
    let (_, called) = b.emit_apply(ctb, ApplyTarget::Direct(id_fn), &[el], &[f_int()], sp())?;
    let (_, sc) = b.emit_prim(ctb, PrimOp::Add, &[called[0], ctp[3]], f_int(), sp())?;
    let (_, na) = b.emit_prim(ctb, PrimOp::Add, &[ctp[4], sc], f_int(), sp())?;
    let o1 = c_int(b, ctb, 1)?;
    let (_, nj) = b.emit_prim(ctb, PrimOp::Add, &[ctp[0], o1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(ctb, PrimOp::Lt, &[nj, ctp[1]], f_bool(), sp())?;
    b.set_region_results(ctb, &[cont, nj, ctp[1], ctp[2], ctp[3], na])?;
    let (_, cto) = b.emit_theta(
        cr,
        ctb,
        &[c0, mlen, mid, scale, c0],
        &[f_int(), f_int(), f_arr(), f_int(), f_int()],
        sp(),
    )?;
    b.set_region_results(cr, &[cto[4], c0])?;
    let (cn, co) = b.emit_gamma(rb, mgt, &[], &[cz, cr], &[f_int(), f_int()], sp())?;
    let _ = b.emit_prim(rb, PrimOp::Add, &[co[0], c0], f_int(), sp())?;
    Ok((cn, ctb))
}

fn assert_gamma_step_and_slice_negatives(
    mut b: ModuleBuilder,
    rb: RegionId,
    (mid, scale, pred, c0, c1, c2): (ValueId, ValueId, ValueId, ValueId, ValueId, ValueId),
    (g1_n, g_noth_n, g_1slot_n, unfwd_n): (NodeId, NodeId, NodeId, NodeId),
    ctb_u: RegionId,
) -> TestRes {
    let (_, bt) = b.emit_const(rb, ConstVal::Bool(true), f_bool(), sp())?;
    let (ga0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ga0, &[bt, c0])?;
    let (ga1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ga1, &[bt, c0])?;
    let (_, ga_o) = b.emit_gamma(rb, pred, &[], &[ga0, ga1], &[f_bool(), f_int()], sp())?;
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb0, &[bt, c0])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb1, &[bt, c0])?;
    let (_, gb_o) = b.emit_gamma(rb, pred, &[], &[gb0, gb1], &[f_bool(), f_int()], sp())?;

    let (th2_b, th2_p) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(12, f_bool()), pspec(13, f_int())],
    )?;
    b.set_region_results(th2_b, &[bt, th2_p[0], th2_p[1]])?;
    let (_, th2_o) = b.emit_theta(rb, th2_b, &[bt, c0], &[f_bool(), f_int()], sp())?;

    let (s1_b, s1_p) = b.create_region(RegionKind::GammaBranch, &[pspec(14, f_int())])?;
    b.set_region_results(s1_b, &[bt, s1_p[0]])?;
    let (_, s1_o) = b.emit_gamma(rb, pred, &[scale], &[s1_b], &[f_bool(), f_int()], sp())?;

    let (_, inl_len) = b.emit_prim(rb, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
    let bspecs = [pspec(15, f_int()), pspec(16, f_int())];
    let (s2_0, sp0) = b.create_region(RegionKind::GammaBranch, &bspecs)?;
    let (_, j_ok) = b.emit_prim(s2_0, PrimOp::Add, &[sp0[0], c1], f_int(), sp())?;
    let (_, k_ok) = b.emit_prim(s2_0, PrimOp::Lt, &[j_ok, sp0[1]], f_bool(), sp())?;
    b.set_region_results(s2_0, &[k_ok, j_ok])?;
    let (s2_1, sp1) = b.create_region(RegionKind::GammaBranch, &bspecs)?;
    let (_, j_bad) = b.emit_prim(s2_1, PrimOp::Add, &[sp1[0], c2], f_int(), sp())?;
    let (_, k_bad) = b.emit_prim(s2_1, PrimOp::Lt, &[j_bad, sp1[1]], f_bool(), sp())?;
    b.set_region_results(s2_1, &[k_bad, j_bad])?;
    let (_, s2_o) = b.emit_gamma(
        rb,
        pred,
        &[scale, inl_len],
        &[s2_0, s2_1],
        &[f_bool(), f_int()],
        sp(),
    )?;

    let (rich_n, rich_tb, _, rich_res) =
        add_rich_nested_consumer(&mut b, rb, mid, scale, c1, (c0, c0))?;
    b.set_region_results(rb, &[rich_res])?;
    let m = b.finish();
    validate_module(&m)?;

    let mid_set: FastHashSet<ValueId> = [mid].into_iter().collect();
    let empty_set = FastHashSet::default();
    for pair in [
        (ga_o[0], gb_o[1]),
        (th2_o[0], th2_o[1]),
        (s1_o[0], s1_o[1]),
        (s2_o[0], s2_o[1]),
    ] {
        assert!(!verify_step_one_lt_len(
            &m, rb, scale, &mid_set, &empty_set, pair, 0
        ));
    }
    assert!(collect_body_elem_reads(&m, RegionId(999), mid, c0, &mid_set).is_none());
    let uses = compute_subtree_uses(&m, &collect_subtree_regions(&m, rb));
    assert_consumer_header_mutations(
        &m,
        &uses,
        (rb, ctb_u),
        &[g1_n, g_noth_n, g_1slot_n],
        unfwd_n,
        (mid, c0),
    )?;
    assert_slice_plan_mutations(&m, &uses, (rb, rich_tb), rich_n, (mid, c0))
}

fn assert_consumer_header_mutations(
    m: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    (rb, ctb_u): (RegionId, RegionId),
    bad_nodes: &[NodeId],
    unfwd_n: NodeId,
    (mid, c0): (ValueId, ValueId),
) -> TestRes {
    for &bad_n in bad_nodes {
        assert!(match_counted_stream_consumer(m, uses, rb, mid, bad_n, &[true, true]).is_none());
    }
    assert!(match_counted_stream_consumer(m, uses, rb, mid, unfwd_n, &[false, false]).is_none());
    assert!(match_counted_stream_consumer(m, uses, rb, mid, unfwd_n, &[true, true]).is_some());

    let u_brs = match m.nodes.get(unfwd_n).ok_or("unfwd")?.kind {
        NodeKind::Gamma { branches } => m.gamma_branches(branches).ok_or("ubr")?.to_vec(),
        _ => Vec::new(),
    };
    let mut m_not_tout = m.clone();
    m_not_tout.regions.get_mut(u_brs[1]).ok_or("cr")?.results[0] = c0;
    assert!(
        match_counted_stream_consumer(&m_not_tout, uses, rb, mid, unfwd_n, &[true, true]).is_none()
    );

    let mut m_dup_slot = m.clone();
    let t4 = m.regions.get(u_brs[1]).ok_or("cr")?.results[0];
    m_dup_slot.regions.get_mut(u_brs[1]).ok_or("cr")?.results[1] = t4;
    let u_outs = m.node_outputs(unfwd_n).ok_or("uo")?.to_vec();
    let mut u_both = uses.clone();
    u_both.insert(u_outs[1], 1);
    assert!(
        match_counted_stream_consumer(&m_dup_slot, &u_both, rb, mid, unfwd_n, &[true, true])
            .is_none()
    );

    let mut m_bad_ag = m.clone();
    let ag0 = m.regions.get(ctb_u).ok_or("ctb")?.nodes[0];
    set_node_input_at(&mut m_bad_ag, ag0, 1, c0);
    assert!(
        match_counted_stream_consumer(&m_bad_ag, uses, rb, mid, unfwd_n, &[true, true]).is_none()
    );
    Ok(())
}

fn assert_slice_plan_mutations(
    m: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    (rb, rich_tb): (RegionId, RegionId),
    rich_n: NodeId,
    (mid, c0): (ValueId, ValueId),
) -> TestRes {
    let mut cons =
        match_counted_stream_consumer(m, uses, rb, mid, rich_n, &[true, true]).ok_or("rc")?;
    let breg = m.regions.get(rich_tb).ok_or("rtb")?;
    let cons_sub: FastHashSet<RegionId> = collect_subtree_regions(m, rich_tb).into_iter().collect();
    let empty_dis = FastHashSet::default();
    let ctx = SliceCtx {
        elem_vals: &cons.elem_vals,
        j_param: breg.params[0],
        disallowed: &empty_dis,
        dead_guard_regs: [RegionId(u32::MAX), RegionId(u32::MAX)],
        cons_subtree: &cons_sub,
    };
    let (mut ui, mut co, mut pc) = (false, Vec::new(), Vec::new());
    assert!(
        build_region_slice_plan(
            m,
            rich_tb,
            &[ValueId(999)],
            ctx,
            0,
            &mut ui,
            &mut co,
            &mut pc
        )
        .is_none()
    );

    let g_nid = breg
        .nodes
        .iter()
        .copied()
        .find(|&n| matches!(m.nodes.get(n).map(|x| x.kind), Some(NodeKind::Gamma { .. })))
        .ok_or("gn")?;
    let mut m_short_in = m.clone();
    if let Some(gn) = m_short_in.nodes.get_mut(g_nid) {
        gn.inputs = IdSpan::new(gn.inputs.start, 1);
    }
    assert!(
        build_region_slice_plan(
            &m_short_in,
            rich_tb,
            &[breg.results[4]],
            ctx,
            0,
            &mut ui,
            &mut co,
            &mut pc,
        )
        .is_none()
    );
    assert_projected_gamma_clone_mutations(m, rb, g_nid, &mut cons, c0)
}

fn assert_projected_gamma_clone_mutations(
    m: &ZirModule,
    rb: RegionId,
    g_nid: NodeId,
    cons: &mut super::hoist::CountedStreamConsumer,
    c0: ValueId,
) -> TestRes {
    let br0 = match m.nodes.get(g_nid).ok_or("gn")?.kind {
        NodeKind::Gamma { branches } => m.gamma_branches(branches).ok_or("brs")?[0],
        _ => RegionId(0),
    };
    let mut m_clr_bp = m.clone();
    m_clr_bp.regions.get_mut(br0).ok_or("br0")?.params.clear();
    let mk_rp = || RegionSlicePlan {
        live_nodes: FastHashSet::default(),
        gammas: FastHashMap::default(),
        used_param_indices: Vec::new(),
    };
    let gp_fwd0 = ProjectedGammaPlan {
        keep_outputs: vec![0],
        keep_fwds: vec![0],
        branch_plans: vec![mk_rp(), mk_rp()],
    };
    assert!(
        clone_projected_gamma(
            &mut m_clr_bp,
            g_nid,
            rb,
            &gp_fwd0,
            &mut FastHashMap::default()
        )
        .is_none()
    );

    cons.slice_plan.gammas.insert(
        g_nid,
        ProjectedGammaPlan {
            keep_outputs: vec![99],
            keep_fwds: Vec::new(),
            branch_plans: Vec::new(),
        },
    );
    assert!(clone_consumer_step_slice(&mut m.clone(), rb, cons, c0, &[c0], Some(c0)).is_none());

    let mut m_port = m.clone();
    if let Some(gn) = m_port.nodes.get_mut(g_nid) {
        gn.kind = NodeKind::PortCall {
            port: SymId(9),
            op: PortOp::Sync,
        };
    }
    cons.slice_plan.gammas.clear();
    assert!(clone_consumer_step_slice(&mut m_port, rb, cons, c0, &[c0], Some(c0)).is_none());
    Ok(())
}
