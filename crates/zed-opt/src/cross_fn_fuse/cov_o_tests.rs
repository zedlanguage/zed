//! Direct guard-matrix coverage tests for `ParFold` and `hoist_zip` (`Wave O24`).

use super::tests::{TestRes, c_int, f_arr, f_int, pspec, sp};
use super::tests_cov_n::{f_map_int, pf_flags};
use zed_intern::SymId;
use zed_zir::par_fold_flags::{carrier as pf_carrier, op as pf_op};
use zed_zir::{ConstVal, EdgeFact, ElseArm, ModuleBuilder, PrimOp, RegionKind, ValueId, ZirType};

#[test]
fn parfold_and_zip_direct_guard_matrix() -> TestRes {
    use super::hoist::{ArrayPushProducer, GuardedOuter};
    use super::hoist_parfold::{ChainStage, ParFoldChain, try_hoist_parfold_chain};
    use super::hoist_parfold_emit::rewrite_producer_with_parfold;
    use super::hoist_zip::try_deforest_indexable_producer;
    use zed_hash::FastHashMap;
    use zed_zir::{NodeId, RegionId};

    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b.begin_function(
        SymId(50),
        &[
            pspec(1, f_int()),
            pspec(2, f_arr()),
            pspec(3, EdgeFact::unknown()),
        ],
        false,
        sp(),
    )?;
    // 1. Bare ParFold with non-const flags + AUTO carrier with unknown fact.
    let (_, pf_bad_flags) = b.emit_prim(root, PrimOp::ParFold, &[ps[2], ps[0]], f_int(), sp())?;
    // 2. Discard with non-lambda arg (ps[0]) and 2-param lambda.
    let (l2, lp2) = b.create_region(RegionKind::Lambda, &[pspec(4, f_int()), pspec(5, f_int())])?;
    b.set_region_results(l2, &[lp2[0]])?;
    let (_, l2_v) = b.emit_lambda(root, l2, 2, 1, &[], EdgeFact::unknown(), sp())?;
    let (_, d_bad1) = b.emit_prim(root, PrimOp::Discard, &[ps[1], ps[0]], f_map_int(), sp())?;
    let (_, d_bad2) = b.emit_prim(root, PrimOp::Discard, &[d_bad1, l2_v], f_map_int(), sp())?;
    // 3. Reindex with non-lambda key, 2-param key, and non-lambda val.
    let (_, r_bad1) = b.emit_prim(
        root,
        PrimOp::Reindex,
        &[d_bad2, ps[0], ps[0]],
        f_map_int(),
        sp(),
    )?;
    let (_, r_bad2) = b.emit_prim(
        root,
        PrimOp::Reindex,
        &[r_bad1, l2_v, ps[0]],
        f_map_int(),
        sp(),
    )?;
    let (id_l, id_p) = b.create_region(RegionKind::Lambda, &[pspec(6, f_int())])?;
    b.set_region_results(id_l, &[id_p[0]])?;
    let (_, id_v) = b.emit_lambda(root, id_l, 1, 1, &[], EdgeFact::unknown(), sp())?;
    let (_, r_bad3) = b.emit_prim(
        root,
        PrimOp::Reindex,
        &[r_bad2, id_v, ps[0]],
        f_map_int(),
        sp(),
    )?;
    // 4. ElseHandle with extra node in body & wrong result.
    let fv_ok = c_int(
        &mut b,
        root,
        pf_flags(pf_op::ADD, pf_carrier::INT, true).encode(),
    )?;
    let (eb_extra, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, pf_in_e) = b.emit_prim(eb_extra, PrimOp::ParFold, &[r_bad3, fv_ok], f_int(), sp())?;
    let (_, add_in_e) = b.emit_prim(eb_extra, PrimOp::Add, &[pf_in_e, ps[0]], f_int(), sp())?;
    b.set_region_results(eb_extra, &[add_in_e])?;
    let (eh_ok, _) = b.create_region(RegionKind::ElseHandler, &[pspec(92, EdgeFact::unknown())])?;
    let hz = c_int(&mut b, eh_ok, 0)?;
    b.set_region_results(eh_ok, &[hz])?;
    let arm_ok = ElseArm {
        atom: SymId(90),
        handler: eh_ok,
    };
    let (_, eh_extra) =
        b.emit_else_handle(root, eb_extra, &[arm_ok], None, &[], &[f_int()], sp())?;
    // 5. ElseHandle whose body returns non-ParFold result and handler returns Add (non-const).
    let (eb_wr, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let _ = b.emit_prim(eb_wr, PrimOp::ParFold, &[eh_extra[0], fv_ok], f_int(), sp())?;
    let k7 = c_int(&mut b, eb_wr, 7)?;
    b.set_region_results(eb_wr, &[k7])?;
    let (eh_add, ehp) = b.create_region(RegionKind::ElseHandler, &[pspec(93, f_int())])?;
    let (_, h_sum) = b.emit_prim(eh_add, PrimOp::Add, &[ehp[0], ps[0]], f_int(), sp())?;
    b.set_region_results(eh_add, &[h_sum])?;
    let arm_add = ElseArm {
        atom: SymId(90),
        handler: eh_add,
    };
    let (_, eh_wr) = b.emit_else_handle(root, eb_wr, &[arm_add], None, &[], &[f_int()], sp())?;
    // 6. ElseHandle with ParFold + non-const handler.
    let (eb_nc, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, pf_nc) = b.emit_prim(eb_nc, PrimOp::ParFold, &[eh_wr[0], fv_ok], f_int(), sp())?;
    b.set_region_results(eb_nc, &[pf_nc])?;
    let (_, eh_nc) = b.emit_else_handle(root, eb_nc, &[arm_add], None, &[], &[f_int()], sp())?;
    // 7. Non-parfold sole user (`ArrayLen`) + duplicate user (`Add`).
    let (_, len_u) = b.emit_prim(root, PrimOp::ArrayLen, &[eh_nc[0]], f_int(), sp())?;
    let (_, dup_u) = b.emit_prim(root, PrimOp::Add, &[len_u, len_u], f_int(), sp())?;
    let (_, tot) = b.emit_prim(root, PrimOp::Add, &[pf_bad_flags, dup_u], f_int(), sp())?;
    b.set_region_results(root, &[tot])?;
    let mut m = b.finish();

    let mk_prod = |region: RegionId, mid_val: ValueId| ArrayPushProducer {
        region,
        init_arr_node: NodeId(0),
        outer_node: NodeId(0),
        prod_theta: NodeId(0),
        prod_body: root,
        theta_arr_slot: 0,
        mid_val,
        guarded: None,
        is_source_free_or_range: true,
    };

    // Exercise `try_hoist_parfold_chain` negative branches.
    let mut uses: FastHashMap<ValueId, u32> = FastHashMap::default();
    for v in [
        ps[0],
        ps[1],
        ps[2],
        d_bad1,
        d_bad2,
        r_bad1,
        r_bad2,
        r_bad3,
        eh_extra[0],
        eh_wr[0],
        eh_nc[0],
        len_u,
        tot,
    ] {
        uses.insert(v, 1);
    }
    assert!(!try_hoist_parfold_chain(
        &mut m,
        root,
        &uses,
        mk_prod(RegionId(999), ps[1]),
        &[]
    ));
    for v in [
        ps[2],
        ps[1],
        d_bad1,
        d_bad2,
        r_bad1,
        r_bad2,
        r_bad3,
        eh_extra[0],
        eh_wr[0],
        eh_nc[0],
        len_u,
        tot,
    ] {
        assert!(!try_hoist_parfold_chain(
            &mut m,
            root,
            &uses,
            mk_prod(root, v),
            &[]
        ));
    }

    // Exercise `rewrite_producer_with_parfold` failure guards (bad region, bad slot, bad op, non-push).
    let bad_chain = ParFoldChain {
        stages: vec![ChainStage::Map(RegionId(999))],
        op: 0,
        elem_ty: ZirType::Int,
        empty_const: ConstVal::Int(zed_num::Int::from(0)),
        needs_seen: false,
        terminal_out: tot,
        dead_nodes: Default::default(),
    };
    let mut p_bad = mk_prod(root, ps[1]);
    p_bad.prod_body = RegionId(999);
    assert!(!rewrite_producer_with_parfold(
        &mut m, root, p_bad, &bad_chain
    ));
    let mut p_slot = mk_prod(root, ps[1]);
    p_slot.theta_arr_slot = 99;
    assert!(!rewrite_producer_with_parfold(
        &mut m, root, p_slot, &bad_chain
    ));
    let p_nonpush = mk_prod(root, ps[1]);
    assert!(!rewrite_producer_with_parfold(
        &mut m, root, p_nonpush, &bad_chain
    ));

    // Exercise `try_deforest_indexable_producer` failure guards.
    let mut p_zip = mk_prod(root, ps[1]);
    p_zip.is_source_free_or_range = false;
    assert!(!try_deforest_indexable_producer(
        &mut m,
        root,
        &[root],
        &FastHashMap::default(),
        p_zip,
        &[]
    ));
    let mut p_nog = mk_prod(root, ps[1]);
    p_nog.guarded = None;
    assert!(!try_deforest_indexable_producer(
        &mut m,
        root,
        &[root],
        &FastHashMap::default(),
        p_nog,
        &[]
    ));
    let mut p_g = mk_prod(root, ps[1]);
    p_g.guarded = Some(GuardedOuter {
        gamma_nid: NodeId(0),
        br_zero: root,
        br_run: root,
        gamma_out_slot: 0,
        fwd_arr_idx: None,
    });
    assert!(!try_deforest_indexable_producer(
        &mut m,
        root,
        &[root],
        &FastHashMap::default(),
        p_g,
        &[]
    ));
    Ok(())
}
