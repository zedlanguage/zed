//! Additional coverage tests for captured-outer Gamma push trees and zip soundness guards.

use super::tests::{TestRes, c_int, f_arr, f_int, pspec, sp};
use super::tests_cov_n::pf_flags;
use zed_intern::SymId;
use zed_zir::par_fold_flags::{carrier as pf_carrier, op as pf_op};
use zed_zir::{ConstVal, EdgeFact, ElseArm, ModuleBuilder, PrimOp, RegionKind, ValueId, ZirType};

#[test]
fn captured_gamma_push_tree_parfold_and_verify_edges() -> TestRes {
    use super::hoist::hoist_stream_producers_in_tree;
    use super::hoist_emit::{
        rewrite_producer_with_consumers, splice_region_params, verify_linear_push_tree,
    };
    use super::hoist_parfold::ParFoldChain;
    use super::hoist_parfold_emit::rewrite_producer_with_parfold;
    use zed_hash::FastHashMap;
    use zed_zir::{NodeId, RegionId};

    // 1. Captured-outer Gamma filter producer (`if i mod 2 != 0 { out.push(i) }`) -> ParFold ADD.
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b.begin_function(SymId(61), &[pspec(1, f_int())], false, sp())?;
    let z0 = c_int(&mut b, root, 0)?;
    let (_, empty_arr) = b.emit_prim(root, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (_, cond_pos) = b.emit_prim(root, PrimOp::Lt, &[z0, ps[0]], EdgeFact::unknown(), sp())?;
    let (br_z, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_z, &[empty_arr])?;
    let (br_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(2, f_int()), pspec(3, f_arr())],
    )?;
    let k1 = c_int(&mut b, tb, 1)?;
    let kz = c_int(&mut b, tb, 0)?;
    let (_, rem) = b.emit_prim(tb, PrimOp::BitAnd, &[tp[0], k1], f_int(), sp())?;
    let (_, odd) = b.emit_prim(tb, PrimOp::Ne, &[rem, kz], EdgeFact::unknown(), sp())?;
    // Captured-outer Gamma: `tp[1]` is captured directly (not forwarded via Gamma inputs).
    let (gf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gf, &[tp[1]])?;
    let (gt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, pushed) = b.emit_prim(gt, PrimOp::ArrayPush, &[tp[1], tp[0]], f_arr(), sp())?;
    b.set_region_results(gt, &[pushed])?;
    let (_, g_arr) = b.emit_gamma(tb, odd, &[], &[gf, gt], &[f_arr()], sp())?;
    let (_, i_next) = b.emit_prim(tb, PrimOp::Add, &[tp[0], k1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[i_next, ps[0]], EdgeFact::unknown(), sp())?;
    b.set_region_results(tb, &[cont, i_next, g_arr[0]])?;
    let (_, t_outs) = b.emit_theta(br_r, tb, &[z0, empty_arr], &[f_int(), f_arr()], sp())?;
    b.set_region_results(br_r, &[t_outs[1]])?;
    let (_, arr_v) = b.emit_gamma(root, cond_pos, &[], &[br_z, br_r], &[f_arr()], sp())?;
    let fv = c_int(
        &mut b,
        root,
        pf_flags(pf_op::ADD, pf_carrier::INT, false).encode(),
    )?;
    let (_, sum_v) = b.emit_prim(root, PrimOp::ParFold, &[arr_v[0], fv], f_int(), sp())?;
    b.set_region_results(root, &[sum_v])?;
    let mut m = b.finish();
    let n = hoist_stream_producers_in_tree(&mut m, root, true, true, &[]);
    assert!(n.intermediates_eliminated >= 1);

    // 2. Direct negative edges on `verify_linear_push_tree`, `splice_region_params`,
    //    `rewrite_push_tree_region`, and `rewrite_producer_with_parfold`.
    let mut b2 = ModuleBuilder::new();
    let (_, r2, p2) = b2.begin_function(
        SymId(62),
        &[pspec(1, f_int()), pspec(2, f_arr())],
        false,
        sp(),
    )?;
    let (bf, bfp) = b2.create_region(RegionKind::GammaBranch, &[pspec(3, f_arr())])?;
    b2.set_region_results(bf, &[bfp[0]])?;
    let (bt, btp) = b2.create_region(RegionKind::GammaBranch, &[pspec(4, f_arr())])?;
    let (_, bp) = b2.emit_prim(bt, PrimOp::ArrayPush, &[btp[0], p2[0]], f_arr(), sp())?;
    b2.set_region_results(bt, &[bp])?;
    let (_, g_fwd) = b2.emit_gamma(r2, p2[0], &[p2[1]], &[bf, bt], &[f_arr()], sp())?;
    // Captured-outer Gamma where `cf` returns `p2[0]` (bad branch result) and `ct` pushes `p2[1]`.
    let (cf, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_push0) = b2.emit_prim(cf, PrimOp::ArrayPush, &[p2[1], p2[0]], f_arr(), sp())?;
    let (_, c_bad) = b2.emit_prim(cf, PrimOp::Add, &[p2[0], p2[0]], f_int(), sp())?;
    let _ = c_push0;
    b2.set_region_results(cf, &[c_bad])?;
    let (ct, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_push1) = b2.emit_prim(ct, PrimOp::ArrayPush, &[p2[1], p2[0]], f_arr(), sp())?;
    b2.set_region_results(ct, &[c_push1])?;
    let (_, g_cap) = b2.emit_gamma(r2, p2[0], &[], &[cf, ct], &[f_arr()], sp())?;
    let (_, add_n) = b2.emit_prim(r2, PrimOp::Add, &[p2[0], p2[0]], f_int(), sp())?;
    b2.set_region_results(r2, &[add_n])?;
    let mut m2 = b2.finish();

    let mut u2: FastHashMap<ValueId, u32> = FastHashMap::default();
    u2.insert(g_fwd[0], 1);
    u2.insert(p2[1], 2); // Forwarded `cur_arr` with uses == 2 -> None (hoist_emit:427).
    assert_eq!(
        verify_linear_push_tree(&m2, &u2, r2, p2[1], g_fwd[0], 0),
        None
    );
    // Captured-outer Gamma where branch fails verification (hoist_emit:456).
    u2.insert(g_cap[0], 1);
    u2.insert(p2[1], 2);
    assert_eq!(
        verify_linear_push_tree(&m2, &u2, r2, p2[1], g_cap[0], 0),
        None
    );
    // `splice_region_params` invalid region -> None.
    assert!(splice_region_params(&mut m2, RegionId(999), 0, &[f_int()]).is_none());
    // `rewrite_producer_with_consumers` bad prod_body -> false.
    let bad_prod = super::hoist::ArrayPushProducer {
        region: r2,
        init_arr_node: NodeId(0),
        outer_node: NodeId(0),
        prod_theta: NodeId(0),
        prod_body: RegionId(999),
        theta_arr_slot: 0,
        mid_val: p2[1],
        guarded: None,
        is_source_free_or_range: true,
    };
    assert!(!rewrite_producer_with_consumers(&mut m2, r2, bad_prod, &[]));
    // `rewrite_producer_with_parfold` unknown op -> false (hoist_parfold_emit:192).
    let bad_op_chain = ParFoldChain {
        stages: vec![],
        op: 99,
        elem_ty: ZirType::Int,
        empty_const: ConstVal::Int(zed_num::Int::from(0)),
        needs_seen: false,
        terminal_out: add_n,
        dead_nodes: Default::default(),
    };
    let p_ok_body = super::hoist::ArrayPushProducer {
        region: r2,
        init_arr_node: NodeId(0),
        outer_node: NodeId(0),
        prod_theta: NodeId(0),
        prod_body: r2,
        theta_arr_slot: 0,
        mid_val: p2[1],
        guarded: None,
        is_source_free_or_range: true,
    };
    assert!(!rewrite_producer_with_parfold(
        &mut m2,
        r2,
        p_ok_body,
        &bad_op_chain
    ));
    Ok(())
}

#[test]
fn indexable_zip_soundness_and_edge_guards() -> TestRes {
    use super::clone::{collect_subtree_regions, compute_subtree_uses};
    use super::hoist::{ArrayPushProducer, GuardedOuter};
    use super::hoist_zip::try_deforest_indexable_producer;
    use zed_hash::FastHashMap;
    use zed_zir::{KeyPath, OriginDescriptor, ValueKeyPath};

    // Build a guarded 0..<n indexable producer + ElseHandle(ArrayGet) with Unknown fact.
    let build_zip = |extra_outer_out: bool,
                     elem_mode: u8,
                     capture_br_run: bool,
                     param_pred: bool,
                     param_cont: bool|
     -> Result<
        (
            zed_zir::ZirModule,
            zed_zir::RegionId,
            ArrayPushProducer,
            ValueId,
        ),
        Box<dyn std::error::Error>,
    > {
        let mut b = ModuleBuilder::new();
        let (_, root, ps) = b.begin_function(
            SymId(70),
            &[pspec(1, f_int()), pspec(2, EdgeFact::unknown())],
            false,
            sp(),
        )?;
        let z0 = c_int(&mut b, root, 0)?;
        let (init_n, empty_arr) = b.emit_prim(root, PrimOp::ArrayMake, &[], f_arr(), sp())?;
        let pred = if param_pred {
            ps[1]
        } else {
            b.emit_prim(root, PrimOp::Lt, &[z0, ps[0]], EdgeFact::unknown(), sp())?
                .1
        };
        let (br_z, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        if extra_outer_out {
            b.set_region_results(br_z, &[empty_arr, z0])?;
        } else {
            b.set_region_results(br_z, &[empty_arr])?;
        }
        let (br_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let dead_in_br_r = c_int(&mut b, br_r, 42)?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[pspec(3, f_int()), pspec(4, f_arr())],
        )?;
        let k1 = c_int(&mut b, tb, 1)?;
        let elem = if capture_br_run {
            b.emit_prim(tb, PrimOp::Add, &[tp[0], dead_in_br_r], f_int(), sp())?
                .1
        } else if elem_mode == 2 {
            let (ib0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, p1) = b.emit_prim(ib0, PrimOp::Add, &[tp[0], k1], f_int(), sp())?;
            b.set_region_results(ib0, &[p1])?;
            let (ib1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(ib1, &[tp[0]])?;
            b.emit_gamma(tb, ps[1], &[], &[ib0, ib1], &[f_int()], sp())?
                .1[0]
        } else if elem_mode == 1 {
            let (ib0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, lp) = b.emit_load_param(ib0, 0, f_int(), sp())?;
            b.set_region_results(ib0, &[lp])?;
            let (ib1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(ib1, &[tp[0]])?;
            b.emit_gamma(tb, ps[1], &[], &[ib0, ib1], &[f_int()], sp())?
                .1[0]
        } else {
            tp[0]
        };
        let (_, pushed) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], elem], f_arr(), sp())?;
        let (_, i_next) = b.emit_prim(tb, PrimOp::Add, &[tp[0], k1], f_int(), sp())?;
        let cont = if param_cont {
            ps[1]
        } else {
            b.emit_prim(tb, PrimOp::Lt, &[i_next, ps[0]], EdgeFact::unknown(), sp())?
                .1
        };
        b.set_region_results(tb, &[cont, i_next, pushed])?;
        let (t_nid, t_outs) =
            b.emit_theta(br_r, tb, &[z0, empty_arr], &[f_int(), f_arr()], sp())?;
        if extra_outer_out {
            b.set_region_results(br_r, &[t_outs[1], dead_in_br_r])?;
        } else {
            b.set_region_results(br_r, &[t_outs[1]])?;
        }
        let g_facts = if extra_outer_out {
            vec![f_arr(), f_int()]
        } else {
            vec![f_arr()]
        };
        let (g_nid, g_outs) = b.emit_gamma(root, pred, &[], &[br_z, br_r], &g_facts, sp())?;
        let mid = g_outs[0];
        let (_, _len_v) = b.emit_prim(root, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, got) = b.emit_prim(eb, PrimOp::ArrayGet, &[mid, z0], f_int(), sp())?;
        b.set_region_results(eb, &[got])?;
        let (eh, _) = b.create_region(RegionKind::ElseHandler, &[pspec(9, EdgeFact::unknown())])?;
        let hz = c_int(&mut b, eh, 0)?;
        b.set_region_results(eh, &[hz])?;
        let arm = ElseArm {
            atom: SymId(90),
            handler: eh,
        };
        // Output fact is `EdgeFact::unknown()` to exercise `out_fact.ty == Unknown` fallback!
        let (_, e_out) =
            b.emit_else_handle(root, eb, &[arm], None, &[], &[EdgeFact::unknown()], sp())?;
        if extra_outer_out {
            let (_, comb) =
                b.emit_prim(root, PrimOp::Add, &[e_out[0], g_outs[1]], f_int(), sp())?;
            b.set_region_results(root, &[comb])?;
        } else {
            b.set_region_results(root, &[e_out[0]])?;
        }
        let prod = ArrayPushProducer {
            region: root,
            init_arr_node: init_n,
            outer_node: g_nid,
            prod_theta: t_nid,
            prod_body: tb,
            theta_arr_slot: 1,
            mid_val: mid,
            guarded: Some(GuardedOuter {
                gamma_nid: g_nid,
                br_zero: br_z,
                br_run: br_r,
                gamma_out_slot: 0,
                fwd_arr_idx: None,
            }),
            is_source_free_or_range: true,
        };
        Ok((b.finish(), root, prod, mid))
    };

    // 1. Positive path with `out_fact.ty == Unknown` succeeds (hits hoist_zip:492).
    let (mut m_ok, r_ok, p_ok, _) = build_zip(false, 0, false, false, false)?;
    let mut regs_ok = collect_subtree_regions(&m_ok, r_ok);
    let uses_ok = compute_subtree_uses(&m_ok, &regs_ok);
    // Invalid outer_node hits `node_outputs(prod.outer_node)?` None path.
    let (_, _, mut p_bad_outer, _) = build_zip(false, 0, false, false, false)?;
    p_bad_outer.outer_node = zed_zir::NodeId(999);
    assert!(!try_deforest_indexable_producer(
        &mut m_ok,
        r_ok,
        &regs_ok,
        &uses_ok,
        p_bad_outer,
        &[]
    ));
    // Include a dangling RegionId to exercise `.regions.get(r)?` None arms in both scans.
    regs_ok.push(zed_zir::RegionId(999));
    assert!(try_deforest_indexable_producer(
        &mut m_ok,
        r_ok,
        &regs_ok,
        &uses_ok,
        p_ok,
        &[]
    ));

    // 1b. Pure nested Gamma in elem slice succeeds (covers collect_elem_slice_in_body child walk).
    let (mut m_pg, r_pg, p_pg, _) = build_zip(false, 2, false, false, false)?;
    let regs_pg = collect_subtree_regions(&m_pg, r_pg);
    let uses_pg = compute_subtree_uses(&m_pg, &regs_pg);
    assert!(try_deforest_indexable_producer(
        &mut m_pg,
        r_pg,
        &regs_pg,
        &uses_pg,
        p_pg,
        &[]
    ));

    // 2. Extra live outer output -> refused.
    let (mut m_ex, r_ex, p_ex, _) = build_zip(true, 0, false, false, false)?;
    let regs_ex = collect_subtree_regions(&m_ex, r_ex);
    let uses_ex = compute_subtree_uses(&m_ex, &regs_ex);
    assert!(!try_deforest_indexable_producer(
        &mut m_ex,
        r_ex,
        &regs_ex,
        &uses_ex,
        p_ex,
        &[]
    ));

    // 3. Impure child region in elem slice -> refused (hoist_zip:273).
    let (mut m_im, r_im, p_im, _) = build_zip(false, 1, false, false, false)?;
    let regs_im = collect_subtree_regions(&m_im, r_im);
    let uses_im = compute_subtree_uses(&m_im, &regs_im);
    assert!(!try_deforest_indexable_producer(
        &mut m_im,
        r_im,
        &regs_im,
        &uses_im,
        p_im,
        &[]
    ));

    // 4. Elem slice captures dead `br_run` value -> refused.
    let (mut m_br, r_br, p_br, _) = build_zip(false, 0, true, false, false)?;
    let regs_br = collect_subtree_regions(&m_br, r_br);
    let uses_br = compute_subtree_uses(&m_br, &regs_br);
    assert!(!try_deforest_indexable_producer(
        &mut m_br,
        r_br,
        &regs_br,
        &uses_br,
        p_br,
        &[]
    ));

    // 5. `pred` is RegionParam (hoist_zip:119) & `cont` is RegionParam (hoist_zip:210) -> refused.
    let (mut m_pp, r_pp, p_pp, _) = build_zip(false, 0, false, true, false)?;
    let regs_pp = collect_subtree_regions(&m_pp, r_pp);
    let uses_pp = compute_subtree_uses(&m_pp, &regs_pp);
    assert!(!try_deforest_indexable_producer(
        &mut m_pp,
        r_pp,
        &regs_pp,
        &uses_pp,
        p_pp,
        &[]
    ));

    let (mut m_pc, r_pc, p_pc, _) = build_zip(false, 0, false, false, true)?;
    let regs_pc = collect_subtree_regions(&m_pc, r_pc);
    let uses_pc = compute_subtree_uses(&m_pc, &regs_pc);
    assert!(!try_deforest_indexable_producer(
        &mut m_pc,
        r_pc,
        &regs_pc,
        &uses_pc,
        p_pc,
        &[]
    ));

    // 6. `mid` in `module.keypaths` (hoist_zip:296) -> refused.
    let (mut m_kp, r_kp, p_kp, mid_kp) = build_zip(false, 0, false, false, false)?;
    m_kp.keypaths.push(ValueKeyPath::root(
        mid_kp,
        KeyPath::root(),
        OriginDescriptor::synthetic(),
    ));
    let regs_kp = collect_subtree_regions(&m_kp, r_kp);
    let uses_kp = compute_subtree_uses(&m_kp, &regs_kp);
    assert!(!try_deforest_indexable_producer(
        &mut m_kp,
        r_kp,
        &regs_kp,
        &uses_kp,
        p_kp,
        &[]
    ));

    // 7. `mid` returned in `reg.results` (hoist_zip:305) -> refused.
    let (mut m_rr, r_rr, p_rr, mid_rr) = build_zip(false, 0, false, false, false)?;
    if let Some(reg) = m_rr.regions.get_mut(r_rr) {
        reg.results.push(mid_rr);
    }
    let regs_rr = collect_subtree_regions(&m_rr, r_rr);
    let uses_rr = compute_subtree_uses(&m_rr, &regs_rr);
    assert!(!try_deforest_indexable_producer(
        &mut m_rr,
        r_rr,
        &regs_rr,
        &uses_rr,
        p_rr,
        &[]
    ));
    let _ = FastHashMap::<ValueId, u32>::default();
    Ok(())
}
