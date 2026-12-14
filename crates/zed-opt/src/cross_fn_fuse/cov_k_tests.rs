//! Surgical region-branch closure unit tests for [`super::hoist_consumer`]
//! and [`super::hoist_range`] pre-guard / nested-exclusivity edges (`Wave O24`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId,
    ValueOrigin, ZirModule, validate_module,
};

use super::clone::{collect_subtree_regions, compute_subtree_uses, push_value_slice};
use super::hoist::ArrayPushProducer;
use super::hoist_consumer::{
    collect_body_elem_reads, match_counted_stream_consumer, verify_step_one_lt_len,
};
use super::hoist_range::{
    collect_exclusive_consumers, elem_type_cannot_trigger_else, match_consumer_pre_guard,
};
use super::simplify::set_node_input_at;
use super::tests::{TestRes, c_int, f_arr, f_bool, f_int, pspec, sp};
use super::tests_cov_a::emit_local_sum_loop;

fn emit_single_val_else(
    b: &mut ModuleBuilder,
    parent: RegionId,
    fallback: ValueId,
    atom: u32,
    build_eb: impl FnOnce(&mut ModuleBuilder, RegionId) -> Result<ValueId, Box<dyn Error>>,
) -> Result<(NodeId, RegionId), Box<dyn Error>> {
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let ev = build_eb(b, eb)?;
    b.set_region_results(eb, &[ev])?;
    let (hb, _) = b.create_region(RegionKind::ElseHandler, &[pspec(90, EdgeFact::unknown())])?;
    b.set_region_results(hb, &[fallback])?;
    let arm = [ElseArm {
        atom: SymId(atom),
        handler: hb,
    }];
    let (nid, _) = b.emit_else_handle(parent, eb, &arm, None, &[], &[f_int()], sp())?;
    Ok((nid, eb))
}

#[test]
fn hoist_consumer_theta_spans_gamma_steps_and_else_elem_reads() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, rb, rps) = b.begin_function(
        SymId(820),
        &[
            pspec(1, f_arr()),
            pspec(2, f_arr()),
            pspec(3, f_int()),
            pspec(4, f_bool()),
            pspec(5, EdgeFact::unknown()),
        ],
        true,
        sp(),
    )?;
    let (mid, oth_arr, scale, pred, unk_arr) = (rps[0], rps[1], rps[2], rps[3], rps[4]);
    let (c0, c1) = (c_int(&mut b, rb, 0)?, c_int(&mut b, rb, 1)?);
    let lp = emit_local_sum_loop(&mut b, rb, mid, false)?;

    let (_, j_p1) = b.emit_prim(rb, PrimOp::Add, &[scale, c1], f_int(), sp())?;
    let (_, lt_param) = b.emit_prim(rb, PrimOp::Lt, &[j_p1, scale], f_bool(), sp())?;
    let (_, oth_len) = b.emit_prim(rb, PrimOp::ArrayLen, &[oth_arr], f_int(), sp())?;
    let (_, lt_oth_len) = b.emit_prim(rb, PrimOp::Lt, &[j_p1, oth_len], f_bool(), sp())?;
    let (_, mid_len) = b.emit_prim(rb, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
    let (_, lt_bad_lhs) = b.emit_prim(rb, PrimOp::Lt, &[scale, mid_len], f_bool(), sp())?;

    let bspecs = [pspec(6, f_int()), pspec(7, f_int())];
    let (s0, sp0) = b.create_region(RegionKind::GammaBranch, &bspecs)?;
    let (_, j0) = b.emit_prim(s0, PrimOp::Add, &[sp0[0], c1], f_int(), sp())?;
    let (_, k0) = b.emit_prim(s0, PrimOp::Lt, &[j0, sp0[1]], f_bool(), sp())?;
    b.set_region_results(s0, &[k0, j0])?;
    let (s1, sp1) = b.create_region(RegionKind::GammaBranch, &bspecs)?;
    let (_, j1) = b.emit_prim(s1, PrimOp::Add, &[sp1[0], c1], f_int(), sp())?;
    let (_, k1) = b.emit_prim(s1, PrimOp::Lt, &[j1, sp1[1]], f_bool(), sp())?;
    b.set_region_results(s1, &[k1, j1])?;
    let (s2_n, s2_o) = b.emit_gamma(
        rb,
        pred,
        &[scale, mid_len],
        &[s0, s1],
        &[f_bool(), f_int()],
        sp(),
    )?;

    let (erb, eh_ok_n, eb_ok) = emit_else_elem_read_cases(&mut b, rb, (mid, oth_arr, scale, c0))?;
    b.set_region_results(rb, &[lp.res])?;
    let m = b.finish();
    validate_module(&m)?;

    assert_consumer_header_and_theta_spans(&m, rb, mid, lp.loop_nid)?;
    assert_step_and_gamma_step_edges(
        &m,
        (rb, s0),
        scale,
        mid,
        &[(lt_param, j_p1), (lt_oth_len, j_p1), (lt_bad_lhs, j_p1)],
        (s2_n, s2_o[0], s2_o[1]),
    )?;
    assert_else_elem_read_mutations(&m, erb, (eh_ok_n, eb_ok), (mid, unk_arr, scale, c0))
}

fn emit_else_elem_read_cases(
    b: &mut ModuleBuilder,
    rb: RegionId,
    (mid, oth_arr, j_p, c0): (ValueId, ValueId, ValueId, ValueId),
) -> Result<(RegionId, NodeId, RegionId), Box<dyn Error>> {
    let (_, bt) = b.emit_const(rb, ConstVal::Bool(true), f_bool(), sp())?;
    let (erb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (eh_ok_n, eb_ok) = emit_single_val_else(b, erb, c0, 404, |mb, eb| {
        Ok(mb
            .emit_prim(eb, PrimOp::ArrayGet, &[mid, j_p], f_int(), sp())?
            .1)
    })?;
    let _ = emit_single_val_else(b, erb, c0, 405, |mb, eb| {
        Ok(mb.emit_prim(eb, PrimOp::Add, &[j_p, c0], f_int(), sp())?.1)
    })?;
    let _ = emit_single_val_else(b, erb, c0, 406, |mb, eb| {
        Ok(mb
            .emit_prim(eb, PrimOp::ArrayGet, &[oth_arr, j_p], f_int(), sp())?
            .1)
    })?;
    let _ = emit_single_val_else(b, erb, c0, 407, |mb, eb| {
        Ok(mb
            .emit_prim(eb, PrimOp::ArrayGet, &[mid, c0], f_int(), sp())?
            .1)
    })?;
    b.set_region_results(erb, &[c0])?;
    let (erb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(erb2, &[c0])?;
    let _ = b.emit_gamma(rb, bt, &[], &[erb, erb2], &[f_int()], sp())?;
    Ok((erb, eh_ok_n, eb_ok))
}

fn assert_consumer_header_and_theta_spans(
    m: &ZirModule,
    rb: RegionId,
    mid: ValueId,
    cg_n: NodeId,
) -> TestRes {
    let uses = compute_subtree_uses(m, &collect_subtree_regions(m, rb));
    assert!(match_counted_stream_consumer(m, &uses, rb, mid, NodeId(999), &[true]).is_none());

    let br_span = match m.nodes.get(cg_n).ok_or("cg")?.kind {
        NodeKind::Gamma { branches } => branches,
        _ => IdSpan::EMPTY,
    };
    let brs = m.gamma_branches(br_span).ok_or("brs")?;
    let (cz, cr) = (brs[0], brs[1]);
    let ct_n = m.regions.get(cr).ok_or("cr")?.nodes[0];
    let ctb = match m.nodes.get(ct_n).ok_or("ct")?.kind {
        NodeKind::Theta { body } => body,
        _ => RegionId(0),
    };
    let ag_n = m.regions.get(ctb).ok_or("ctb")?.nodes[0];

    let mut m_gb = m.clone();
    m_gb.nodes.get_mut(cg_n).ok_or("cg")?.kind = NodeKind::Gamma {
        branches: IdSpan::new(999, 2),
    };
    let mut m_gi = m.clone();
    m_gi.nodes.get_mut(cg_n).ok_or("cg")?.inputs = IdSpan::new(999, 1);
    let mut m_go = m.clone();
    m_go.nodes.get_mut(cg_n).ok_or("cg")?.outputs = IdSpan::new(999, 1);
    let mut m_ge = m.clone();
    m_ge.nodes.get_mut(cg_n).ok_or("cg")?.inputs = IdSpan::EMPTY;
    let mut m_ti = m.clone();
    m_ti.nodes.get_mut(ct_n).ok_or("ct")?.inputs = IdSpan::new(999, 2);
    let mut m_to = m.clone();
    m_to.nodes.get_mut(ct_n).ok_or("ct")?.outputs = IdSpan::new(999, 2);
    let mut m_tp = m.clone();
    m_tp.regions.get_mut(ctb).ok_or("ctb")?.params.clear();
    let mut m_tr = m.clone();
    m_tr.regions.get_mut(ctb).ok_or("ctb")?.results.clear();
    let mut m_zr = m.clone();
    m_zr.regions.get_mut(cz).ok_or("cz")?.results.clear();
    let mut m_rr = m.clone();
    m_rr.regions.get_mut(cr).ok_or("cr")?.results.clear();
    let mut m_agi = m.clone();
    m_agi.nodes.get_mut(ag_n).ok_or("ag")?.inputs = IdSpan::new(999, 2);
    let mut m_ago = m.clone();
    m_ago.nodes.get_mut(ag_n).ok_or("ag")?.outputs = IdSpan::EMPTY;
    let mut m_ago2 = m.clone();
    m_ago2.nodes.get_mut(ag_n).ok_or("ag")?.outputs = IdSpan::new(999, 1);

    for bad in [
        &m_gb, &m_gi, &m_go, &m_ge, &m_ti, &m_to, &m_tp, &m_tr, &m_zr, &m_rr, &m_agi, &m_ago,
        &m_ago2,
    ] {
        assert!(match_counted_stream_consumer(bad, &uses, rb, mid, cg_n, &[true]).is_none());
    }
    Ok(())
}

fn assert_step_and_gamma_step_edges(
    m: &ZirModule,
    (rb, s0): (RegionId, RegionId),
    scale: ValueId,
    mid: ValueId,
    bad_pairs: &[(ValueId, ValueId)],
    (s2_n, s2_k, s2_j): (NodeId, ValueId, ValueId),
) -> TestRes {
    let mid_set: FastHashSet<ValueId> = [mid].into_iter().collect();
    let empty_set = FastHashSet::default();
    for &pair in bad_pairs {
        assert!(!verify_step_one_lt_len(
            m, rb, scale, &mid_set, &empty_set, pair, 0
        ));
    }
    assert!(verify_step_one_lt_len(
        m,
        rb,
        scale,
        &mid_set,
        &empty_set,
        (s2_k, s2_j),
        0
    ));
    assert!(!verify_step_one_lt_len(
        m,
        RegionId(999),
        scale,
        &mid_set,
        &empty_set,
        (s2_k, s2_j),
        0,
    ));

    let s2_brs = match m.nodes.get(s2_n).ok_or("s2")?.kind {
        NodeKind::Gamma { branches } => branches,
        _ => IdSpan::EMPTY,
    };
    let mut m_gb = m.clone();
    m_gb.nodes.get_mut(s2_n).ok_or("s2")?.kind = NodeKind::Gamma {
        branches: IdSpan::new(999, 2),
    };
    let mut m_gi = m.clone();
    m_gi.nodes.get_mut(s2_n).ok_or("s2")?.inputs = IdSpan::new(999, 2);
    let mut m_br = m.clone();
    m_br.region_pool[s2_brs.start as usize] = RegionId(999);
    let mut m_bp = m.clone();
    m_bp.regions.get_mut(s0).ok_or("s0")?.params.clear();
    let mut m_brs = m.clone();
    m_brs.regions.get_mut(s0).ok_or("s0")?.results.truncate(1);

    for bad in [&m_gb, &m_gi, &m_br, &m_bp, &m_brs] {
        assert!(!verify_step_one_lt_len(
            bad,
            rb,
            scale,
            &mid_set,
            &empty_set,
            (s2_k, s2_j),
            0,
        ));
    }
    Ok(())
}

fn assert_else_elem_read_mutations(
    m: &ZirModule,
    erb: RegionId,
    (eh_ok_n, eb_ok): (NodeId, RegionId),
    (mid, unk_arr, j_p, c0): (ValueId, ValueId, ValueId, ValueId),
) -> TestRes {
    let mid_set: FastHashSet<ValueId> = [mid].into_iter().collect();
    let (els, _) = collect_body_elem_reads(m, erb, mid, j_p, &mid_set).ok_or("ok")?;
    assert_eq!(els.len(), 1);
    let (els_unk, _) = collect_body_elem_reads(m, erb, unk_arr, j_p, &mid_set).ok_or("unk")?;
    assert!(els_unk.is_empty());

    let mut m_in = m.clone();
    let in_sp = push_value_slice(&mut m_in, &[c0]);
    m_in.nodes.get_mut(eh_ok_n).ok_or("eh")?.inputs = in_sp;
    let mut m_ep = m.clone();
    m_ep.regions.get_mut(eb_ok).ok_or("eb")?.params.push(j_p);
    let mut m_er = m.clone();
    m_er.regions.get_mut(eb_ok).ok_or("eb")?.results.clear();
    let mut m_epar = m.clone();
    m_epar.regions.get_mut(eb_ok).ok_or("eb")?.results = vec![j_p];
    for non_match in [&m_in, &m_ep, &m_er, &m_epar] {
        assert!(
            collect_body_elem_reads(non_match, erb, mid, j_p, &mid_set)
                .ok_or("nm")?
                .0
                .is_empty()
        );
    }

    let (arms, def) = match m.nodes.get(eh_ok_n).ok_or("eh")?.kind {
        NodeKind::ElseHandle {
            arms, default_arm, ..
        } => (arms, default_arm),
        _ => (IdSpan::EMPTY, None),
    };
    let mut m_eb = m.clone();
    m_eb.nodes.get_mut(eh_ok_n).ok_or("eh")?.kind = NodeKind::ElseHandle {
        body: RegionId(999),
        arms,
        default_arm: def,
    };
    let mut m_ev = m.clone();
    m_ev.regions.get_mut(eb_ok).ok_or("eb")?.results = vec![ValueId(999)];
    let mut m_eo = m.clone();
    m_eo.nodes.get_mut(eh_ok_n).ok_or("eh")?.outputs = IdSpan::EMPTY;
    let mut m_en = m.clone();
    m_en.regions
        .get_mut(erb)
        .ok_or("erb")?
        .nodes
        .push(NodeId(999));
    for err_m in [&m_eb, &m_ev, &m_eo, &m_en] {
        assert!(collect_body_elem_reads(err_m, erb, mid, j_p, &mid_set).is_none());
    }
    Ok(())
}

#[test]
fn hoist_range_pre_guard_and_nested_exclusivity_edges() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, rb, rps) = b.begin_function(
        SymId(830),
        &[pspec(1, f_int()), pspec(2, f_arr())],
        true,
        sp(),
    )?;
    let (c0, c1) = (c_int(&mut b, rb, 0)?, c_int(&mut b, rb, 1)?);
    let (_, alen) = b.emit_prim(rb, PrimOp::ArrayLen, &[rps[1]], f_int(), sp())?;
    let (lt_n, lt_v) = b.emit_prim(rb, PrimOp::Lt, &[c0, alen], f_bool(), sp())?;
    let (sub_prod, sub_out) = emit_nested_producer_with_outer_init(&mut b, rb, rps[0], (c0, c1))?;
    b.set_region_results(rb, &[sub_out])?;
    let m = b.finish();
    validate_module(&m)?;

    assert!(!elem_type_cannot_trigger_else(
        &m,
        rps[1],
        IdSpan::new(999, 1),
        None
    ));
    assert!(match_consumer_pre_guard(&m, rb, rps[1], ValueId(999)).is_none());
    let mut m_cn = m.clone();
    m_cn.values.get_mut(lt_v).ok_or("lt")?.origin = ValueOrigin::NodeOutput {
        node: NodeId(999),
        index: 0,
    };
    let mut m_ci = m.clone();
    m_ci.nodes.get_mut(lt_n).ok_or("lt")?.inputs = IdSpan::new(999, 2);
    let mut m_lv = m.clone();
    set_node_input_at(&mut m_lv, lt_n, 1, ValueId(999));
    let mut m_ln = m.clone();
    m_ln.values.get_mut(alen).ok_or("al")?.origin = ValueOrigin::NodeOutput {
        node: NodeId(999),
        index: 0,
    };
    for bad in [&m_cn, &m_ci, &m_lv, &m_ln] {
        assert!(match_consumer_pre_guard(bad, rb, rps[1], lt_v).is_none());
    }

    let regs = collect_subtree_regions(&m, rb);
    let uses = compute_subtree_uses(&m, &regs);
    assert_eq!(
        collect_exclusive_consumers(&m, &regs, &uses, &sub_prod, true, &[true])
            .ok_or("sub")?
            .len(),
        1
    );
    Ok(())
}

fn emit_nested_producer_with_outer_init(
    b: &mut ModuleBuilder,
    rb: RegionId,
    hi: ValueId,
    (c0, c1): (ValueId, ValueId),
) -> Result<(ArrayPushProducer, ValueId), Box<dyn Error>> {
    let (_, outer_init) = b.emit_prim(rb, PrimOp::Add, &[hi, c1], f_int(), sp())?;
    let (sub_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (init_n, empty) = b.emit_prim(sub_r, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(10, f_int()), pspec(11, f_arr())],
    )?;
    let (_, pushed) = b.emit_prim(ptb, PrimOp::ArrayPush, &[ptp[1], ptp[0]], f_arr(), sp())?;
    let (_, pni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], c1], f_int(), sp())?;
    let (_, pcont) = b.emit_prim(ptb, PrimOp::Lt, &[pni, hi], f_bool(), sp())?;
    b.set_region_results(ptb, &[pcont, pni, pushed])?;
    let (pt_n, pto) = b.emit_theta(sub_r, ptb, &[c0, empty], &[f_int(), f_arr()], sp())?;

    let (_, mlen) = b.emit_prim(sub_r, PrimOp::ArrayLen, &[pto[1]], f_int(), sp())?;
    let (_, mgt) = b.emit_prim(sub_r, PrimOp::Lt, &[c0, mlen], f_bool(), sp())?;
    let cspecs = [
        pspec(12, f_int()),
        pspec(13, f_int()),
        pspec(14, f_arr()),
        pspec(15, f_int()),
    ];
    let (cz, czp) = b.create_region(RegionKind::GammaBranch, &cspecs)?;
    b.set_region_results(cz, &[czp[3]])?;
    let (cr, crp) = b.create_region(RegionKind::GammaBranch, &cspecs)?;
    let (ctb, ctp) = b.create_region(RegionKind::ThetaBody, &cspecs)?;
    let (_, el) = b.emit_prim(ctb, PrimOp::ArrayGet, &[ctp[2], ctp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(ctb, PrimOp::Add, &[ctp[3], el], f_int(), sp())?;
    let (_, cni) = b.emit_prim(ctb, PrimOp::Add, &[ctp[0], c1], f_int(), sp())?;
    let (_, ccont) = b.emit_prim(ctb, PrimOp::Lt, &[cni, ctp[1]], f_bool(), sp())?;
    b.set_region_results(ctb, &[ccont, cni, ctp[1], ctp[2], na])?;
    let (_, cto) = b.emit_theta(cr, ctb, &crp, &[f_int(), f_int(), f_arr(), f_int()], sp())?;
    b.set_region_results(cr, &[cto[3]])?;
    let (_, cgo) = b.emit_gamma(
        sub_r,
        mgt,
        &[c0, mlen, pto[1], outer_init],
        &[cz, cr],
        &[f_int()],
        sp(),
    )?;
    let _ = b.emit_return(sub_r, &[cgo[0]], sp())?;
    b.set_region_results(sub_r, &[cgo[0]])?;

    let (sub_else, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(sub_else, &[c0])?;
    let (_, bt) = b.emit_const(rb, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, go) = b.emit_gamma(rb, bt, &[], &[sub_r, sub_else], &[f_int()], sp())?;
    Ok((
        ArrayPushProducer {
            region: sub_r,
            outer_node: pt_n,
            init_arr_node: init_n,
            guarded: None,
            prod_theta: pt_n,
            prod_body: ptb,
            theta_arr_slot: 1,
            mid_val: pto[1],
            is_source_free_or_range: true,
        },
        go[0],
    ))
}
