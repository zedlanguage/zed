//! Comprehensive unit tests covering [`super::hoist_range`],
//! [`super::hoist_consumer`], and [`super::hoist_slice`] (`Wave O24`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    EdgeFact, ElseArm, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirType, validate_module,
};

use crate::laws::compact::compact_module;
use crate::laws::index::RewriteBatch;

use super::clone::{collect_subtree_regions, compute_subtree_uses};
use super::hoist::{ProjectedGammaPlan, hoist_stream_producers_in_tree};
use super::hoist_consumer::{match_counted_stream_consumer, verify_step_one_lt_len};
use super::hoist_range::{
    elem_type_cannot_trigger_else, equal_init_vals, match_consumer_pre_guard,
    scalarize_zero_based_for_ranges,
};
use super::hoist_slice::{SliceCtx, build_region_slice_plan, clone_projected_gamma};
use super::lower::count_collection_producers;
use super::tests::{TestRes, c_int, f_arr, f_bool, f_int, pspec, sp};

#[test]
fn hoist_range_else_atom_types_and_scalarize_guards() -> TestRes {
    let mut b = ModuleBuilder::new();
    let f_unk_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)));
    let f_any_atom = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Atom(None))));
    let f_a99 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Atom(Some(SymId(99))))));
    let f_a100 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Atom(Some(SymId(100))))));
    let f_u99 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(SymId(99))),
    ]))));
    let f_u100 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(SymId(100))),
    ]))));
    let (_, rb, rps) = b.begin_function(
        SymId(300),
        &[
            pspec(1, f_int()),
            pspec(2, f_arr()),
            pspec(3, f_unk_arr),
            pspec(4, f_any_atom),
            pspec(5, f_a99),
            pspec(6, f_a100),
            pspec(7, f_u99),
            pspec(8, f_u100),
        ],
        true,
        sp(),
    )?;
    let (c0a, c0b, c1) = (
        c_int(&mut b, rb, 0)?,
        c_int(&mut b, rb, 0)?,
        c_int(&mut b, rb, 1)?,
    );
    let (_, s1) = b.emit_prim(rb, PrimOp::Add, &[rps[0], c1], f_int(), sp())?;
    let (_, s2) = b.emit_prim(rb, PrimOp::Add, &[rps[0], c1], f_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, e_len) = b.emit_prim(eb, PrimOp::ArrayLen, &[rps[1]], f_int(), sp())?;
    let (_, lt_eb) = b.emit_prim(eb, PrimOp::Lt, &[c0a, e_len], f_bool(), sp())?;
    b.set_region_results(eb, &[c0a])?;
    let (hb, _) = b.create_region(RegionKind::ElseHandler, &[pspec(9, EdgeFact::unknown())])?;
    b.set_region_results(hb, &[c0a])?;
    let arm = ElseArm {
        atom: SymId(99),
        handler: hb,
    };
    let (eh_nid, _) = b.emit_else_handle(rb, eb, &[arm], None, &[], &[f_int()], sp())?;
    let (_, eq_v) = b.emit_prim(rb, PrimOp::Eq, &[c0a, c1], f_bool(), sp())?;
    let (_, not_v) = b.emit_prim(rb, PrimOp::Not, &[eq_v], f_bool(), sp())?;
    let (_, lt_bad) = b.emit_prim(rb, PrimOp::Lt, &[c0a, rps[0]], f_bool(), sp())?;
    let (_, lt_add) = b.emit_prim(rb, PrimOp::Lt, &[c0a, s1], f_bool(), sp())?;
    let (_, o_len) = b.emit_prim(rb, PrimOp::ArrayLen, &[rps[2]], f_int(), sp())?;
    let (_, lt_oth) = b.emit_prim(rb, PrimOp::Lt, &[c0a, o_len], f_bool(), sp())?;
    let r_sum = add_range_scalarize_cases(&mut b, rb, rps[0], c0a, c1)?;
    b.set_region_results(rb, &[r_sum])?;

    let mut m = b.finish();
    validate_module(&m)?;
    assert_else_atom_and_init_guards(
        &m,
        rb,
        &rps,
        (c0a, c0b, c1, s1, s2),
        &[rps[0], eq_v, lt_bad, lt_eb, not_v, lt_add, lt_oth],
        (eh_nid, hb),
    )?;

    scalarize_zero_based_for_ranges(&mut m, rb);
    let mut batch = RewriteBatch::new(&m, 0);
    let compacted = compact_module(&mut m, &mut batch)?;
    validate_module(&compacted)?;
    Ok(())
}

fn assert_else_atom_and_init_guards(
    m: &ZirModule,
    rb: RegionId,
    rps: &[ValueId],
    (c0a, c0b, c1, s1, s2): (ValueId, ValueId, ValueId, ValueId, ValueId),
    bad_preds: &[ValueId],
    (eh_nid, hb): (NodeId, RegionId),
) -> TestRes {
    assert!(equal_init_vals(m, c0a, c0a) && equal_init_vals(m, c0a, c0b));
    assert!(!equal_init_vals(m, c0a, c1) && !equal_init_vals(m, rps[0], c0a));
    assert!(!equal_init_vals(m, s1, s2));
    for &bp in bad_preds {
        assert!(match_consumer_pre_guard(m, rb, rps[1], bp).is_none());
    }

    let arms_span = match m.nodes.get(eh_nid).ok_or("eh")?.kind {
        NodeKind::ElseHandle { arms, .. } => arms,
        _ => IdSpan::EMPTY,
    };
    assert!(!elem_type_cannot_trigger_else(m, rps[0], arms_span, None));
    assert!(elem_type_cannot_trigger_else(
        m,
        rps[1],
        arms_span,
        Some(hb)
    ));
    for bad_def in [rps[2], rps[3], rps[4]] {
        assert!(!elem_type_cannot_trigger_else(
            m,
            bad_def,
            arms_span,
            Some(hb)
        ));
    }
    assert!(!elem_type_cannot_trigger_else(m, rps[4], arms_span, None));
    assert!(elem_type_cannot_trigger_else(m, rps[5], arms_span, None));
    assert!(!elem_type_cannot_trigger_else(m, rps[6], arms_span, None));
    assert!(elem_type_cannot_trigger_else(m, rps[7], arms_span, None));
    Ok(())
}

fn add_range_scalarize_cases(
    b: &mut ModuleBuilder,
    rb: RegionId,
    hi: ValueId,
    c0: ValueId,
    c1: ValueId,
) -> Result<ValueId, Box<dyn Error>> {
    let f_rng = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let mut acc = c0;
    for (inc, lo, leak_in_body, dup_rng) in [
        (false, c0, false, false),
        (true, c0, false, false),
        (false, c1, false, false),
        (false, c0, true, false),
        (false, c0, false, true),
    ] {
        let (_, rng) = b.emit_prim(
            rb,
            PrimOp::RangeMake { inclusive: inc },
            &[lo, hi],
            f_rng.clone(),
            sp(),
        )?;
        let (_, rlen) = b.emit_prim(rb, PrimOp::RangeLen, &[rng], f_int(), sp())?;
        if dup_rng {
            let _ = b.emit_prim(rb, PrimOp::RangeLen, &[rng], f_int(), sp())?;
        }
        let (_, gt0) = b.emit_prim(rb, PrimOp::Lt, &[c0, rlen], f_bool(), sp())?;
        let specs = [
            pspec(10, f_int()),
            pspec(11, f_int()),
            pspec(12, f_rng.clone()),
            pspec(13, f_int()),
        ];
        let (bz, pzb) = b.create_region(RegionKind::GammaBranch, &specs)?;
        b.set_region_results(bz, &[pzb[3]])?;
        let (br, prb) = b.create_region(RegionKind::GammaBranch, &specs)?;
        let (tb, tpb) = b.create_region(RegionKind::ThetaBody, &specs)?;
        let (_, rg) = b.emit_prim(tb, PrimOp::RangeGet, &[tpb[2], tpb[0]], f_int(), sp())?;
        let step_v = if leak_in_body {
            let (_, extra) = b.emit_prim(tb, PrimOp::RangeLen, &[tpb[2]], f_int(), sp())?;
            b.emit_prim(tb, PrimOp::Add, &[rg, extra], f_int(), sp())?.1
        } else {
            rg
        };
        let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tpb[3], step_v], f_int(), sp())?;
        let o1 = c_int(b, tb, 1)?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tpb[0], o1], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, tpb[1]], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, tpb[1], tpb[2], na])?;
        let _ = b.emit_return(tb, &[cont, ni, tpb[1], tpb[2], na], sp())?;
        let (_, touts) = b.emit_theta(
            br,
            tb,
            &prb,
            &[f_int(), f_int(), f_rng.clone(), f_int()],
            sp(),
        )?;
        b.set_region_results(br, &[touts[3]])?;
        let (_, gouts) =
            b.emit_gamma(rb, gt0, &[c0, rlen, rng, hi], &[bz, br], &[f_int()], sp())?;
        acc = b
            .emit_prim(rb, PrimOp::Add, &[acc, gouts[0]], f_int(), sp())?
            .1;
    }
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g1, &[c0])?;
    let _ = b.emit_gamma(rb, c0, &[], &[g1], &[f_int()], sp())?;
    let (g2a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g2a, &[c0])?;
    let (g2b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g2b, &[c1])?;
    let (_, eq0) = b.emit_prim(rb, PrimOp::Eq, &[c0, c1], f_bool(), sp())?;
    let _ = b.emit_gamma(rb, eq0, &[], &[g2a, g2b], &[f_int()], sp())?;
    Ok(acc)
}

#[test]
fn hoist_consumer_invariants_commuted_step_and_nested_captures() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, rb, rps) = b.begin_function(
        SymId(310),
        &[pspec(1, f_arr()), pspec(2, f_int()), pspec(3, f_int())],
        true,
        sp(),
    )?;
    let (xs, scale, bias) = (rps[0], rps[1], rps[2]);
    let (c0a, c0b) = (c_int(&mut b, rb, 0)?, c_int(&mut b, rb, 0)?);
    let (_, empty) = b.emit_prim(rb, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (_, xlen) = b.emit_prim(rb, PrimOp::ArrayLen, &[xs], f_int(), sp())?;
    let (_, xgt) = b.emit_prim(rb, PrimOp::Lt, &[c0a, xlen], f_bool(), sp())?;
    let pspecs = [
        pspec(4, f_int()),
        pspec(5, f_int()),
        pspec(6, f_arr()),
        pspec(7, f_arr()),
    ];
    let (pz, pzp) = b.create_region(RegionKind::GammaBranch, &pspecs)?;
    b.set_region_results(pz, &[pzp[3]])?;
    let (pr, prp) = b.create_region(RegionKind::GammaBranch, &pspecs)?;
    let (ptb, ptp) = b.create_region(RegionKind::ThetaBody, &pspecs)?;
    let (_, xel) = b.emit_prim(ptb, PrimOp::ArrayGet, &[ptp[2], ptp[0]], f_int(), sp())?;
    let (_, xpushed) = b.emit_prim(ptb, PrimOp::ArrayPush, &[ptp[3], xel], f_arr(), sp())?;
    let po1 = c_int(&mut b, ptb, 1)?;
    let (_, pni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], po1], f_int(), sp())?;
    let (_, pcont) = b.emit_prim(ptb, PrimOp::Lt, &[pni, ptp[1]], f_bool(), sp())?;
    b.set_region_results(ptb, &[pcont, pni, ptp[1], ptp[2], xpushed])?;
    let (_, ptouts) = b.emit_theta(pr, ptb, &prp, &[f_int(), f_int(), f_arr(), f_arr()], sp())?;
    b.set_region_results(pr, &[ptouts[3]])?;
    let (_, pgouts) = b.emit_gamma(
        rb,
        xgt,
        &[c0a, xlen, xs, empty],
        &[pz, pr],
        &[f_arr()],
        sp(),
    )?;
    let mid = pgouts[0];

    let (cnid, ctb, eh2_v, c_res) =
        add_rich_nested_consumer(&mut b, rb, mid, scale, bias, (c0a, c0b))?;
    b.set_region_results(rb, &[c_res])?;
    let mut m = b.finish();
    validate_module(&m)?;

    check_negative_consumer_and_slice_guards(&mut m.clone(), rb, mid, cnid, ctb, (eh2_v, bias))?;

    let st = hoist_stream_producers_in_tree(&mut m, rb, true, true, &[true]);
    assert_eq!(st.intermediates_eliminated, 1);
    assert_eq!(count_collection_producers(&m, rb), 0);
    let mut batch = RewriteBatch::new(&m, 0);
    let compacted = compact_module(&mut m, &mut batch)?;
    validate_module(&compacted)?;
    Ok(())
}

pub(super) fn add_rich_nested_consumer(
    b: &mut ModuleBuilder,
    rb: RegionId,
    mid: ValueId,
    scale: ValueId,
    bias: ValueId,
    (c0a, c0b): (ValueId, ValueId),
) -> Result<(NodeId, RegionId, ValueId, ValueId), Box<dyn Error>> {
    let (_, mlen) = b.emit_prim(rb, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
    let (_, mgt) = b.emit_prim(rb, PrimOp::Gt, &[mlen, c0a], f_bool(), sp())?;
    let cspecs = [
        pspec(8, f_int()),
        pspec(9, f_arr()),
        pspec(10, f_int()),
        pspec(11, f_int()),
    ];
    let (cz, _) = b.create_region(RegionKind::GammaBranch, &cspecs)?;
    b.set_region_results(cz, &[c0a])?;
    let (cr, crp) = b.create_region(RegionKind::GammaBranch, &cspecs)?;
    let (ctb, ctp) = b.create_region(RegionKind::ThetaBody, &cspecs)?;

    let (eb1, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ag_v) = b.emit_prim(eb1, PrimOp::ArrayGet, &[ctp[1], ctp[0]], f_int(), sp())?;
    b.set_region_results(eb1, &[ag_v])?;
    let _ = b.emit_return(eb1, &[ag_v], sp())?;
    let (hb1, _) = b.create_region(RegionKind::ElseHandler, &[pspec(12, EdgeFact::unknown())])?;
    b.set_region_results(hb1, &[bias])?;
    let arm1 = ElseArm {
        atom: SymId(404),
        handler: hb1,
    };
    let (_, eh1) = b.emit_else_handle(ctb, eb1, &[arm1], None, &[], &[f_int()], sp())?;
    let elem = eh1[0];

    let (_, scaled) = b.emit_prim(ctb, PrimOp::Mul, &[elem, ctp[2]], f_int(), sp())?;
    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, t1) = b.emit_prim(eb2, PrimOp::Add, &[elem, ctp[0]], f_int(), sp())?;
    let (_, t2) = b.emit_prim(eb2, PrimOp::Add, &[t1, scaled], f_int(), sp())?;
    let (_, t3) = b.emit_prim(eb2, PrimOp::Add, &[t2, bias], f_int(), sp())?;
    b.set_region_results(eb2, &[t3])?;
    let (hb2, _) = b.create_region(RegionKind::ElseHandler, &[pspec(13, EdgeFact::unknown())])?;
    b.set_region_results(hb2, &[bias])?;
    let arm2 = ElseArm {
        atom: SymId(405),
        handler: hb2,
    };
    let (_, eh2) = b.emit_else_handle(ctb, eb2, &[arm2], None, &[], &[f_int()], sp())?;

    let cz0 = c_int(b, ctb, 0)?;
    let (_, pos) = b.emit_prim(ctb, PrimOp::Gt, &[elem, cz0], f_bool(), sp())?;
    let (wb0, wp0) = b.create_region(RegionKind::GammaBranch, &[pspec(14, f_int())])?;
    b.set_region_results(wb0, &[wp0[0]])?;
    let (wb1, wp1) = b.create_region(RegionKind::GammaBranch, &[pspec(14, f_int())])?;
    let (_, ws1) = b.emit_prim(wb1, PrimOp::Add, &[wp1[0], eh2[0]], f_int(), sp())?;
    let (_, ws2) = b.emit_prim(wb1, PrimOp::Add, &[ws1, bias], f_int(), sp())?;
    b.set_region_results(wb1, &[ws2])?;
    let (_, next_acc) = b.emit_gamma(ctb, pos, &[ctp[3]], &[wb0, wb1], &[f_int()], sp())?;

    let co1 = c_int(b, ctb, 1)?;
    let (_, next_j) = b.emit_prim(ctb, PrimOp::Add, &[co1, ctp[0]], f_int(), sp())?;
    let (_, cur_len) = b.emit_prim(ctb, PrimOp::ArrayLen, &[ctp[1]], f_int(), sp())?;
    let (_, cont) = b.emit_prim(ctb, PrimOp::Lt, &[next_j, cur_len], f_bool(), sp())?;
    b.set_region_results(ctb, &[cont, next_j, ctp[1], ctp[2], next_acc[0]])?;
    let _ = b.emit_return(ctb, &[cont, next_j, ctp[1], ctp[2], next_acc[0]], sp())?;

    let (_, ctouts) = b.emit_theta(cr, ctb, &crp, &[f_int(), f_arr(), f_int(), f_int()], sp())?;
    b.set_region_results(cr, &[ctouts[3]])?;
    let (cnid, cgouts) = b.emit_gamma(
        rb,
        mgt,
        &[c0a, mid, scale, c0b],
        &[cz, cr],
        &[f_int()],
        sp(),
    )?;
    Ok((cnid, ctb, eh2[0], cgouts[0]))
}

fn check_negative_consumer_and_slice_guards(
    m: &mut ZirModule,
    rb: RegionId,
    mid: ValueId,
    cnid: NodeId,
    ctb: RegionId,
    (eh2_v, bias): (ValueId, ValueId),
) -> TestRes {
    let uses = compute_subtree_uses(m, &collect_subtree_regions(m, rb));
    let first_nid = m.regions.get(rb).ok_or("rb")?.nodes[0];
    assert!(match_counted_stream_consumer(m, &uses, rb, mid, first_nid, &[true]).is_none());
    let cons = match_counted_stream_consumer(m, &uses, rb, mid, cnid, &[true]).ok_or("cons")?;
    assert!(cons.uses_idx && cons.invariant_param_map.len() == 1);

    let breg = m.regions.get(ctb).ok_or("ctb")?.clone();
    let (j_p, tp_mid) = (breg.params[0], breg.params[1]);
    let mid_set: FastHashSet<ValueId> = [mid, tp_mid].into_iter().collect();
    let len_set: FastHashSet<ValueId> = FastHashSet::default();
    assert!(!verify_step_one_lt_len(
        m,
        ctb,
        j_p,
        &mid_set,
        &len_set,
        (breg.results[0], breg.results[1]),
        5
    ));
    assert!(!verify_step_one_lt_len(
        m,
        ctb,
        j_p,
        &mid_set,
        &len_set,
        (j_p, breg.results[1]),
        0
    ));

    let cons_sub: FastHashSet<RegionId> = collect_subtree_regions(m, ctb).into_iter().collect();
    let disallow: FastHashSet<ValueId> = [bias, tp_mid].into_iter().collect();
    let ctx_bad = SliceCtx {
        elem_vals: &cons.elem_vals,
        j_param: j_p,
        disallowed: &disallow,
        dead_guard_regs: [RegionId(u32::MAX), RegionId(u32::MAX)],
        cons_subtree: &cons_sub,
    };
    let (mut ui, mut co, mut pc) = (false, Vec::new(), Vec::new());
    for bad_t in [eh2_v, breg.results[4], tp_mid] {
        assert!(
            build_region_slice_plan(m, ctb, &[bad_t], ctx_bad, 0, &mut ui, &mut co, &mut pc)
                .is_none()
        );
    }
    assert!(
        build_region_slice_plan(m, ctb, &[eh2_v], ctx_bad, 6, &mut ui, &mut co, &mut pc).is_none()
    );
    let empty_gp = ProjectedGammaPlan {
        keep_outputs: Vec::new(),
        keep_fwds: Vec::new(),
        branch_plans: Vec::new(),
    };
    assert!(
        clone_projected_gamma(m, first_nid, rb, &empty_gp, &mut FastHashMap::default()).is_none()
    );
    Ok(())
}
