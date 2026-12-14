//! Surgical region-branch closure unit tests for [`super::hoist_range`]
//! scalarization / `RangeGet` spans and [`super::hoist`] (`Wave O24`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, Region, RegionId,
    RegionKind, ValueId, ValueOrigin, ZirModule, ZirType, validate_module,
};

use super::clone::{collect_subtree_regions, compute_subtree_uses};
use super::hoist::{
    find_sole_theta_only, match_array_push_producer, match_empty_array_make_in,
    subtree_is_pure_no_load_param, verify_linear_push_tree,
};
use super::hoist_range::{
    collect_exclusive_range_gets, try_scalarize_range_for, verify_mid_inside_cons_body,
};
use super::simplify::set_node_input_at;
use super::tests::{TestRes, c_int, f_arr, f_bool, f_int, pspec, sp};

fn cloned_with(m: &ZirModule, edit: impl FnOnce(&mut ZirModule)) -> ZirModule {
    let mut mc = m.clone();
    edit(&mut mc);
    mc
}

fn with_node(m: &ZirModule, nid: NodeId, edit: impl FnOnce(&mut Node)) -> ZirModule {
    cloned_with(m, |mc| {
        if let Some(n) = mc.nodes.get_mut(nid) {
            edit(n);
        }
    })
}

fn with_reg(m: &ZirModule, rid: RegionId, edit: impl FnOnce(&mut Region)) -> ZirModule {
    cloned_with(m, |mc| {
        if let Some(r) = mc.regions.get_mut(rid) {
            edit(r);
        }
    })
}

#[test]
fn hoist_range_scalarize_and_range_get_edge_spans() -> TestRes {
    let f_rng = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let (_, rb, rps) = b.begin_function(SymId(835), &[pspec(1, f_int())], true, sp())?;
    let c0 = c_int(&mut b, rb, 0)?;
    let (rng_n, rng) = b.emit_prim(
        rb,
        PrimOp::RangeMake { inclusive: false },
        &[c0, rps[0]],
        f_rng.clone(),
        sp(),
    )?;
    let (rlen_n, rlen) = b.emit_prim(rb, PrimOp::RangeLen, &[rng], f_int(), sp())?;
    let (_, gt0) = b.emit_prim(rb, PrimOp::Lt, &[c0, rlen], f_bool(), sp())?;
    let specs = [pspec(2, f_int()), pspec(3, f_rng.clone())];
    let (bz, pzb) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(bz, &[pzb[0]])?;
    let (br, prb) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (tb, tpb) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let (rg_n, rg) = b.emit_prim(tb, PrimOp::RangeGet, &[tpb[1], tpb[0]], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[rg, rps[0]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, rg, tpb[1]])?;
    let (th_n, touts) = b.emit_theta(br, tb, &prb, &[f_int(), f_rng], sp())?;
    b.set_region_results(br, &[touts[0]])?;
    let (gn, gouts) = b.emit_gamma(rb, gt0, &[c0, rng], &[bz, br], &[f_int()], sp())?;
    b.set_region_results(rb, &[gouts[0]])?;
    let m = b.finish();
    validate_module(&m)?;

    assert_scalarize_slot_spans(&m, (rb, bz, br, tb), (gn, rng_n, rlen_n, th_n))?;
    assert_range_get_and_mid_body_edges(&m, tb, rg_n, tpb[1])
}

fn assert_scalarize_slot_spans(
    m: &ZirModule,
    (rb, bz, br, tb): (RegionId, RegionId, RegionId, RegionId),
    (gn, rng_n, rlen_n, th_n): (NodeId, NodeId, NodeId, NodeId),
) -> TestRes {
    let uses = compute_subtree_uses(m, &collect_subtree_regions(m, rb));
    let mut sub = FastHashMap::default();
    assert!(try_scalarize_range_for(&mut m.clone(), rb, NodeId(999), &uses, &mut sub).is_none());

    let gn_brs = match m.nodes.get(gn).ok_or("gn")?.kind {
        NodeKind::Gamma { branches } => branches,
        _ => IdSpan::EMPTY,
    };
    let bad_span = IdSpan::new(999, 2);
    let cases = [
        with_node(m, gn, |n| n.kind = NodeKind::Gamma { branches: bad_span }),
        with_node(m, gn, |n| n.inputs = bad_span),
        cloned_with(m, |mc| {
            mc.region_pool[gn_brs.start as usize] = RegionId(999)
        }),
        with_node(m, th_n, |n| {
            n.kind = NodeKind::Theta {
                body: RegionId(999),
            };
        }),
        with_node(m, th_n, |n| n.inputs = bad_span),
        with_node(m, th_n, |n| n.outputs = bad_span),
        with_node(m, gn, |n| n.inputs = IdSpan::EMPTY),
        cloned_with(m, |mc| set_node_input_at(mc, gn, 2, ValueId(999))),
        with_node(m, rng_n, |n| n.inputs = bad_span),
        with_node(m, rng_n, |n| n.inputs = IdSpan::EMPTY),
        with_reg(m, bz, |r| r.params.clear()),
        with_reg(m, br, |r| r.params.clear()),
        with_reg(m, tb, |r| r.params.clear()),
        with_node(m, th_n, |n| n.outputs = IdSpan::EMPTY),
        with_node(m, rlen_n, |n| n.outputs = IdSpan::new(999, 1)),
        with_node(m, rlen_n, |n| n.outputs = IdSpan::EMPTY),
    ];
    for mut bad_m in cases {
        assert!(try_scalarize_range_for(&mut bad_m, rb, gn, &uses, &mut sub).is_none());
    }
    Ok(())
}

fn assert_range_get_and_mid_body_edges(
    m: &ZirModule,
    tb: RegionId,
    rg_n: NodeId,
    src_p: ValueId,
) -> TestRes {
    let idx_p = m.regions.get(tb).ok_or("tb")?.params[0];
    let m_n999 = with_reg(m, tb, |r| r.nodes.push(NodeId(999)));
    assert!(collect_exclusive_range_gets(&m_n999, tb, src_p).is_none());
    assert!(verify_mid_inside_cons_body(
        &m_n999,
        tb,
        &FastHashSet::default(),
        &FastHashSet::default()
    ));

    let rg_in = m.nodes.get(rg_n).ok_or("rg")?.inputs;
    for bad in [
        with_node(m, rg_n, |n| n.outputs = IdSpan::new(999, 1)),
        with_node(m, rg_n, |n| n.outputs = IdSpan::EMPTY),
        cloned_with(m, |mc| {
            set_node_input_at(mc, rg_n, 0, idx_p);
            set_node_input_at(mc, rg_n, 1, src_p);
        }),
        with_node(m, rg_n, |n| n.inputs = IdSpan::new(rg_in.start, 1)),
    ] {
        assert!(collect_exclusive_range_gets(&bad, tb, src_p).is_none());
    }
    Ok(())
}

#[test]
fn hoist_matcher_guarded_bare_and_push_tree_edge_spans() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (cal_fn, cal_b, cal_p) = b.begin_function(SymId(840), &[pspec(1, f_int())], false, sp())?;
    b.set_region_results(cal_b, &[cal_p[0]])?;

    let (_, hb, hps) = b.begin_function(
        SymId(841),
        &[pspec(1, f_int()), pspec(2, f_bool())],
        true,
        sp(),
    )?;
    let (c0, c1) = (c_int(&mut b, hb, 0)?, c_int(&mut b, hb, 1)?);
    let (_, called) = b.emit_apply(hb, ApplyTarget::Direct(cal_fn), &[hps[0]], &[f_int()], sp())?;
    let (_, empty) = b.emit_prim(hb, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (_, gt_n) = b.emit_prim(hb, PrimOp::Lt, &[c0, called[0]], f_bool(), sp())?;

    let (pz, pzp) = b.create_region(RegionKind::GammaBranch, &[pspec(3, f_arr())])?;
    b.set_region_results(pz, &[pzp[0]])?;
    let (pr, prp) = b.create_region(RegionKind::GammaBranch, &[pspec(3, f_arr())])?;
    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(4, f_int()), pspec(5, f_arr())],
    )?;
    let (fb0, fp0) = b.create_region(RegionKind::GammaBranch, &[pspec(6, f_arr())])?;
    b.set_region_results(fb0, &[fp0[0]])?;
    let (fb1, fp1) = b.create_region(RegionKind::GammaBranch, &[pspec(6, f_arr())])?;
    let (push_n, pushed) = b.emit_prim(fb1, PrimOp::ArrayPush, &[fp1[0], ptp[0]], f_arr(), sp())?;
    b.set_region_results(fb1, &[pushed])?;
    let (fg_n, fg_o) = b.emit_gamma(ptb, hps[1], &[ptp[1]], &[fb0, fb1], &[f_arr()], sp())?;
    let (_, ni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(ptb, PrimOp::Lt, &[ni, hps[0]], f_bool(), sp())?;
    b.set_region_results(ptb, &[cont, ni, fg_o[0]])?;
    let (pt_n, pto) = b.emit_theta(pr, ptb, &[c0, prp[0]], &[f_int(), f_arr()], sp())?;
    b.set_region_results(pr, &[pto[1]])?;
    let (pg_n, pgo) = b.emit_gamma(hb, gt_n, &[empty], &[pz, pr], &[f_arr()], sp())?;
    let (_, plen) = b.emit_prim(hb, PrimOp::ArrayLen, &[pgo[0]], f_int(), sp())?;

    let (_, empty2) = b.emit_prim(hb, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (btb, btp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(7, f_int()), pspec(8, f_arr())],
    )?;
    let (_, bpushed) = b.emit_prim(btb, PrimOp::ArrayPush, &[btp[1], btp[0]], f_arr(), sp())?;
    let (_, bcf) = b.emit_const(btb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(btb, &[bcf, btp[0], bpushed])?;
    let (bt_n, bto) = b.emit_theta(hb, btb, &[c0, empty2], &[f_int(), f_arr()], sp())?;
    let (_, blen) = b.emit_prim(hb, PrimOp::ArrayLen, &[bto[1]], f_int(), sp())?;
    let (_, tot) = b.emit_prim(hb, PrimOp::Add, &[plen, blen], f_int(), sp())?;
    b.set_region_results(hb, &[tot])?;
    let m = b.finish();
    validate_module(&m)?;

    assert_hoist_producer_match_edges(&m, (hb, pz, pr), (pg_n, pt_n, bt_n), (empty, prp[0]))?;
    assert_verify_push_tree_edges(
        &m,
        (hb, ptb, fb0, fb1),
        (fg_n, push_n),
        (empty, ptp[1], fp1[0], fg_o[0], pushed),
    )
}

fn assert_hoist_producer_match_edges(
    m: &ZirModule,
    (hb, pz, pr): (RegionId, RegionId, RegionId),
    (pg_n, pt_n, bt_n): (NodeId, NodeId, NodeId),
    (empty, pr_param): (ValueId, ValueId),
) -> TestRes {
    assert!(!subtree_is_pure_no_load_param(m, hb, &[]));
    let m_em = cloned_with(m, |mc| {
        if let Some(v) = mc.values.get_mut(empty) {
            v.origin = ValueOrigin::NodeOutput {
                node: NodeId(999),
                index: 0,
            };
        }
    });
    assert!(match_empty_array_make_in(&m_em, hb, empty).is_none());

    let m_th = with_reg(m, pr, |r| r.nodes.push(NodeId(999)));
    assert!(find_sole_theta_only(&m_th, pr).is_none());

    let uses = compute_subtree_uses(m, &collect_subtree_regions(m, hb));
    assert!(match_array_push_producer(m, &uses, hb, pg_n, &[true, true]).is_some());
    assert!(match_array_push_producer(m, &uses, hb, bt_n, &[true, true]).is_some());
    for (vid, cnt) in [(pr_param, 2), (empty, 2)] {
        let mut u = uses.clone();
        u.insert(vid, cnt);
        assert!(match_array_push_producer(m, &u, hb, pg_n, &[true, true]).is_none());
    }

    assert_guarded_and_bare_span_negatives(m, &uses, (hb, pz, pr), (pg_n, pt_n, bt_n), empty)
}

fn assert_guarded_and_bare_span_negatives(
    m: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    (hb, pz, pr): (RegionId, RegionId, RegionId),
    (pg_n, pt_n, bt_n): (NodeId, NodeId, NodeId),
    empty: ValueId,
) -> TestRes {
    let pg_in = m.nodes.get(pg_n).ok_or("pg")?.inputs;
    let bad_span = IdSpan::new(999, 2);
    for bad in [
        with_node(m, pg_n, |n| n.kind = NodeKind::Gamma { branches: bad_span }),
        with_node(m, pg_n, |n| n.inputs = bad_span),
        with_node(m, pg_n, |n| n.inputs = IdSpan::EMPTY),
        with_node(m, pg_n, |n| n.inputs = IdSpan::new(pg_in.start, 1)),
        with_node(m, pg_n, |n| n.outputs = IdSpan::new(999, 1)),
        with_node(m, pt_n, |n| n.inputs = bad_span),
        with_node(m, pt_n, |n| n.outputs = bad_span),
        with_reg(m, pz, |r| r.results.clear()),
        with_reg(m, pz, |r| r.results[0] = empty),
        with_reg(m, pr, |r| r.results.clear()),
        with_reg(m, pr, |r| r.params.clear()),
    ] {
        assert!(match_array_push_producer(&bad, uses, hb, pg_n, &[true, true]).is_none());
    }

    for bad in [
        with_node(m, bt_n, |n| n.inputs = bad_span),
        with_node(m, bt_n, |n| n.outputs = bad_span),
        with_node(m, bt_n, |n| n.inputs = IdSpan::EMPTY),
    ] {
        assert!(match_array_push_producer(&bad, uses, hb, bt_n, &[true, true]).is_none());
    }
    Ok(())
}

fn assert_verify_push_tree_edges(
    m: &ZirModule,
    (hb, ptb, fb0, fb1): (RegionId, RegionId, RegionId, RegionId),
    (fg_n, push_n): (NodeId, NodeId),
    (empty, cur_arr, leaf_arr, fg_out, pushed): (ValueId, ValueId, ValueId, ValueId, ValueId),
) -> TestRes {
    let uses = compute_subtree_uses(m, &collect_subtree_regions(m, hb));
    assert!(verify_linear_push_tree(m, &uses, ptb, cur_arr, ValueId(999), 0).is_none());
    let mut u2 = uses.clone();
    u2.insert(pushed, 2);
    assert!(verify_linear_push_tree(m, &u2, fb1, leaf_arr, pushed, 0).is_none());

    let push_in = m.nodes.get(push_n).ok_or("pn")?.inputs;
    for bad in [
        cloned_with(m, |mc| {
            if let Some(v) = mc.values.get_mut(pushed) {
                v.origin = ValueOrigin::NodeOutput {
                    node: NodeId(999),
                    index: 0,
                };
            }
        }),
        cloned_with(m, |mc| {
            if let Some(v) = mc.values.get_mut(pushed) {
                v.origin = ValueOrigin::NodeOutput {
                    node: push_n,
                    index: 1,
                };
            }
        }),
        with_node(m, push_n, |n| n.inputs = IdSpan::new(999, 2)),
        with_node(m, push_n, |n| n.inputs = IdSpan::new(push_in.start, 1)),
        cloned_with(m, |mc| set_node_input_at(mc, push_n, 0, empty)),
    ] {
        assert!(verify_linear_push_tree(&bad, &uses, fb1, leaf_arr, pushed, 0).is_none());
    }

    let fg_brs = match m.nodes.get(fg_n).ok_or("fg")?.kind {
        NodeKind::Gamma { branches } => branches,
        _ => IdSpan::EMPTY,
    };
    for bad in [
        with_node(m, fg_n, |n| {
            n.kind = NodeKind::Gamma {
                branches: IdSpan::new(999, 2),
            };
        }),
        with_node(m, fg_n, |n| n.inputs = IdSpan::EMPTY),
        cloned_with(m, |mc| {
            mc.region_pool[fg_brs.start as usize] = RegionId(999)
        }),
        with_reg(m, fb0, |r| r.params.clear()),
        with_reg(m, fb0, |r| r.results.clear()),
    ] {
        assert!(verify_linear_push_tree(&bad, &uses, ptb, cur_arr, fg_out, 0).is_none());
    }
    Ok(())
}
