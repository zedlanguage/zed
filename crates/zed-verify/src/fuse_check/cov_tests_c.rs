use super::*;

#[test]
fn cov_verify_exact_region_closure() -> Result<(), ZirError> {
    use super::super::super::analyze::{AnalyzedNode, CountedLoop, LoopRole};
    use super::super::super::analyze_high::{analyze_high_node, lambda_where_map_safe};
    use super::super::super::analyze_loop::{acc_used_only_at_sites, match_source_read};
    use super::super::super::prune::{prune_orphaned_pure_defs, unwrap_non_atom_guards};
    use super::super::super::replay_vert::{keypath_source_uses, replay_vertical};
    use crate::cert::{BuilderKind, FusionCert};
    use zed_zir::{
        AliasClass, IdSpan, KeyPath, KeyStep, LineageTransform, NodeId, OriginDescriptor, RegionId,
        ValueDef, ValueId, ValueKeyPath, ValueOrigin,
    };

    let mut intr = Interner::new();
    let none_s = intr.intern("none");
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let none_f = EdgeFact::typed(ZirType::Atom(Some(none_s)));

    let mut b = ModuleBuilder::new();
    let (_, e, ep) = b.begin_function(
        intr.intern("ver_exact"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(arr_f.clone())],
        true,
        sp,
    )?;
    let (xs, xs_solo) = (ep[0], ep[1]);
    let (bad_len_n, bad_len_v) = b.emit_prim(e, PrimOp::ArrayLen, &[xs], int_f.clone(), sp)?;
    let c0 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(0)), int_f.clone(), sp)?
        .1;
    let c1 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(1)), int_f.clone(), sp)?
        .1;
    let v_none = b.emit_const(e, ConstVal::Atom(none_s), none_f, sp)?.1;
    let (add_n, add_v) = b.emit_prim(e, PrimOp::Add, &[c0, c1], int_f.clone(), sp)?;
    let (_, neg_v) = b.emit_prim(e, PrimOp::Neg, &[c0], int_f.clone(), sp)?;

    let (bad_res_r, bad_res_p) =
        b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(bad_res_r, &[bad_res_p[0]])?;
    let lam_bad_res = b.emit_lambda(e, bad_res_r, 1, 1, &[], int_f.clone(), sp)?.1;

    let (bad_node_r, bad_node_p) =
        b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(bad_node_r, &[bad_node_p[0]])?;
    let lam_bad_node = b
        .emit_lambda(e, bad_node_r, 1, 1, &[], int_f.clone(), sp)?
        .1;

    let (dead_lam_n, _) = b.emit_lambda(e, bad_node_r, 1, 1, &[], int_f.clone(), sp)?;
    let (live_lam_n, live_lam_v) = b.emit_lambda(e, bad_node_r, 1, 1, &[], int_f.clone(), sp)?;
    let (casc_lam_n, casc_lam_v) = b.emit_lambda(e, bad_node_r, 1, 1, &[], int_f.clone(), sp)?;
    let (casc_user_n, _) = b.emit_prim(e, PrimOp::Add, &[casc_lam_v, c0], int_f.clone(), sp)?;
    let (bad_wm_n, _) = b.emit_prim(
        e,
        PrimOp::CollPartWin,
        &[c0, xs, lam_bad_res, v_none],
        arr_f,
        sp,
    )?;

    let bc = b.emit_const(e, ConstVal::Bool(true), bool_f, sp)?.1;
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let c_gb0 = b
        .emit_const(gb0, ConstVal::Int(zed_num::Int::from(7)), int_f.clone(), sp)?
        .1;
    b.set_region_results(gb0, &[c_gb0])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb1, &[c1])?;
    let (g_n, _) = b.emit_gamma(e, bc, &[], &[gb0, gb1], std::slice::from_ref(&int_f), sp)?;
    b.set_region_results(e, &[live_lam_v])?;

    let mut m = b.finish();
    let bad_li_s = m.value_pool.len() as u32;
    m.value_pool.push(c_gb0);
    if let Some(n) = m.nodes.get_mut(bad_len_n) {
        n.inputs = IdSpan {
            start: bad_li_s,
            len: 1,
        };
    }
    let idx = VerifyIndex::build(&m);
    m.funcs.push(zed_zir::FuncDef {
        name: intr.intern("oob_f"),
        body: RegionId(9999),
        exported: false,
        span: sp,
    });
    for oob_n in [live_lam_n, casc_lam_n] {
        if let Some(n) = m.nodes.get_mut(oob_n) {
            n.kind = NodeKind::Lambda {
                body: RegionId(9999),
                param_count: 1,
                result_count: 1,
            };
        }
    }
    if let Some(n) = m.nodes.get_mut(dead_lam_n) {
        n.kind = NodeKind::Lambda {
            body: RegionId(9999),
            param_count: 1,
            result_count: 1,
        };
    }
    if let Some(r) = m.regions.get_mut(bad_res_r) {
        r.results = vec![ValueId(9999)];
    }
    if let Some(r) = m.regions.get_mut(bad_node_r) {
        r.nodes = vec![NodeId(9999)];
    }
    let bogus_v = ValueId(m.values.len() as u32);
    m.values.push(ValueDef {
        region: e,
        origin: ValueOrigin::NodeOutput {
            node: NodeId(9999),
            index: 0,
        },
        name: None,
    });
    m.keypaths.push(ValueKeyPath::root(
        ValueId(9999),
        KeyPath::from_steps(vec![KeyStep::DynamicKey(ValueId(9999))]),
        OriginDescriptor::new(None, sp),
    ));
    m.keypaths.push(ValueKeyPath::derived(
        add_v,
        xs,
        LineageTransform::Preserve,
        KeyPath::root(),
        OriginDescriptor::new(None, sp),
    ));
    let inp_start = m.value_pool.len() as u32;
    m.value_pool.push(bogus_v);
    m.value_pool.push(ValueId(9999));
    if let Some(dn) = m.nodes.get_mut(dead_lam_n) {
        dn.inputs = IdSpan {
            start: inp_start,
            len: 2,
        };
    }

    let ctx = FuseCheckContext::strict();

    // 1. analyze_high.rs L51, L359, L391
    assert!(analyze_high_node(&m, &idx, &ctx, e, bad_wm_n, 0, PrimOp::CollPartWin, 0).is_err());
    assert!(!lambda_where_map_safe(&m, &idx, lam_bad_res, none_s));
    assert!(!lambda_where_map_safe(&m, &idx, lam_bad_node, none_s));

    // 2. analyze_loop.rs L130, L191
    assert!(
        match_source_read(&m, &idx, gb0, m.regions.get(gb0).expect("gb0"), c1, neg_v).is_none()
    );
    assert!(
        match_source_read(
            &m,
            &idx,
            gb0,
            m.regions.get(gb0).expect("gb0"),
            c1,
            bad_len_v
        )
        .is_none()
    );
    assert!(!acc_used_only_at_sites(&m, RegionId(9999), c0, &[], None));

    // 3. prune.rs L67, L105, L144, L184, L190, L237, L248, L257, L324
    let mut batch = EditBatch::new(&m);
    batch.insert_before.push((RegionId(9999), g_n, add_n));
    batch.mark_dead(dead_lam_n);
    batch.mark_dead(casc_user_n);
    prune_orphaned_pure_defs(&m, &mut batch);
    let br_start = m.region_pool.len() as u32;
    m.region_pool.push(RegionId(9999));
    m.region_pool.push(gb1);
    let _ = unwrap_non_atom_guards(
        &m,
        &idx,
        g_n,
        IdSpan {
            start: br_start,
            len: 2,
        },
    );

    // 4. replay_vert.rs L258, L369
    assert_eq!(keypath_source_uses(&m, add_v, xs), 1);
    let bad_loop = CountedLoop {
        region: e,
        outer_node: g_n,
        pos_in_region: 0,
        theta_body: gb0,
        src: c0,
        len_val: c1,
        guard_val: None,
        is_guarded: false,
        elem_val: c1,
        uses_idx_in_body: false,
        skip_nodes: vec![],
        acc_params: vec![c0],
        acc_inits: vec![c0],
        acc_nexts: vec![c0],
        acc_facts: vec![EdgeFact {
            alias: AliasClass::Unique,
            ..int_f.clone()
        }],
        out_vals: vec![c0],
        src_internal_uses: 1,
        role: LoopRole::DictMerger {
            preserves_unique: false,
        },
    };
    let prod_map = zed_hash::FxHashMap::default();
    let mut cons_map = zed_hash::FxHashMap::default();
    cons_map.insert(g_n, AnalyzedNode::Loop(Box::new(bad_loop)));
    let cert = FusionCert {
        builder: BuilderKind::Merger,
        producers: vec![],
        consumers: vec![g_n.0],
        fused: 0,
    };
    assert!(replay_vertical(&m, &idx, &cert, &ctx, &prod_map, &cons_map, 0).is_err());
    // Hit replay_vert.rs L406 (empty acc_facts on valid Array root_src)
    let empty_acc_loop = CountedLoop {
        region: e,
        outer_node: g_n,
        pos_in_region: 0,
        theta_body: gb0,
        src: xs_solo,
        len_val: c1,
        guard_val: None,
        is_guarded: false,
        elem_val: c1,
        uses_idx_in_body: false,
        skip_nodes: vec![],
        acc_params: vec![],
        acc_inits: vec![],
        acc_nexts: vec![],
        acc_facts: vec![],
        out_vals: vec![],
        src_internal_uses: 0,
        role: LoopRole::DictMerger {
            preserves_unique: false,
        },
    };
    let mut cons_map2 = zed_hash::FxHashMap::default();
    cons_map2.insert(g_n, AnalyzedNode::Loop(Box::new(empty_acc_loop)));
    let _ = replay_vertical(&m, &idx, &cert, &ctx, &prod_map, &cons_map2, 0);
    Ok(())
}

#[test]
fn cov_verify_final_five_closure() -> Result<(), ZirError> {
    use super::super::super::analyze::{AnalyzedNode, HighNode, HighOp};
    use super::super::super::analyze_loop::acc_used_only_at_sites;
    use super::super::super::prune::prune_orphaned_pure_defs;
    use super::super::super::replay_vert::replay_vertical;
    use crate::cert::{BuilderKind, FusionCert};

    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let mut intr = Interner::new();
    let none_sym = intr.intern("none");
    let (_, r, p) = b.begin_function(
        intr.intern("ver_cov5"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let xs = p[0];
    let a = p[1];
    let (_, c1) = b.emit_const(r, ConstVal::Int(zed_num::Int::from(1)), int_f.clone(), sp)?;
    let (_, bt) = b.emit_const(r, ConstVal::Bool(true), bool_f, sp)?;
    let (add_n, add_v) = b.emit_prim(r, PrimOp::Add, &[a, c1], int_f.clone(), sp)?;
    let (dead_user_n, _) = b.emit_prim(r, PrimOp::Mul, &[add_v, c1], int_f.clone(), sp)?;
    // Dead Gamma with a child branch containing a node -> hits prune.rs:L139-142
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gb0_v) = b.emit_prim(gb0, PrimOp::Add, &[a, c1], int_f.clone(), sp)?;
    b.set_region_results(gb0, &[gb0_v])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb1, &[c1])?;
    let (dead_g_n, _) = b.emit_gamma(r, bt, &[], &[gb0, gb1], std::slice::from_ref(&int_f), sp)?;
    let (lam_r, lam_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(lam_r, &[lam_p[0]])?;
    let (_, lam_v) = b.emit_lambda(r, lam_r, 1, 1, &[], int_f.clone(), sp)?;
    let (wm_n, wm_v) = b.emit_prim(r, PrimOp::Discard, &[xs, lam_v], arr_f.clone(), sp)?;
    b.set_region_results(r, &[a])?;
    let m = b.finish();
    let idx = VerifyIndex::build(&m);

    // 1. analyze_loop.rs: L269 (acc_param in region results -> return false)
    assert!(!acc_used_only_at_sites(&m, r, a, &[], None));

    // 2. prune.rs: L139-142 (dead Gamma child region node inputs), L200-230 (orphan cascade)
    let mut batch = EditBatch::new(&m);
    batch.mark_dead(dead_user_n);
    batch.mark_dead(dead_g_n);
    prune_orphaned_pure_defs(&m, &mut batch);
    assert!(batch.is_dead(add_n));

    // 3. replay_vert.rs: L128-132 (WhereMap cannot act as consumer) + L134-139 (Group BuilderMismatch)
    let hn = HighNode {
        region: r,
        node: wm_n,
        pos_in_region: 0,
        out_val: wm_v,
        out_fact: arr_f.clone(),
        op: HighOp::WhereMap {
            src: xs,
            map_fn: lam_v,
            map_arity: 1,
            skip_sym: none_sym,
        },
    };
    let prod_map = zed_hash::FxHashMap::default();
    let mut cons_map = zed_hash::FxHashMap::default();
    cons_map.insert(wm_n, AnalyzedNode::High(Box::new(hn)));
    let cert = FusionCert {
        builder: BuilderKind::Appender,
        producers: vec![],
        consumers: vec![wm_n.0],
        fused: 0,
    };
    let ctx = FuseCheckContext::default();
    assert!(replay_vertical(&m, &idx, &cert, &ctx, &prod_map, &cons_map, 0).is_err());

    let hn_grp = HighNode {
        region: r,
        node: wm_n,
        pos_in_region: 0,
        out_val: wm_v,
        out_fact: arr_f.clone(),
        op: HighOp::Group {
            src: xs,
            key_fn: lam_v,
            key_arity: 1,
        },
    };
    let mut cons_map2 = zed_hash::FxHashMap::default();
    cons_map2.insert(wm_n, AnalyzedNode::High(Box::new(hn_grp)));
    assert!(replay_vertical(&m, &idx, &cert, &ctx, &prod_map, &cons_map2, 0).is_err());

    // 4. replay_vert.rs: L369 (source_kind_of == None for Int root_src)
    use super::super::super::analyze::{CountedLoop, LoopRole};
    let mut b3 = ModuleBuilder::new();
    let mut intr3 = Interner::new();
    let none3 = intr3.intern("none");
    let (_, r3, p3) = b3.begin_function(
        intr3.intern("ver_bad_root"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let bad_root = p3[0];
    let len_v = p3[1];
    // Give len_v exactly 2 uses so check_loop_len_guard_exclusive passes for is_guarded=true
    let (_, len_sum) = b3.emit_prim(r3, PrimOp::Add, &[len_v, len_v], int_f.clone(), sp)?;
    let (lam3_r, lam3_p) =
        b3.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b3.set_region_results(lam3_r, &[lam3_p[0]])?;
    let (_, lam3_v) = b3.emit_lambda(r3, lam3_r, 1, 1, &[], int_f.clone(), sp)?;
    let (wm3_n, wm3_v) =
        b3.emit_prim(r3, PrimOp::Discard, &[bad_root, lam3_v], arr_f.clone(), sp)?;
    let (cons_n, _) = b3.emit_prim(r3, PrimOp::Add, &[len_sum, bad_root], int_f.clone(), sp)?;
    b3.set_region_results(r3, &[len_sum])?;
    let m3 = b3.finish();
    let idx3 = VerifyIndex::build(&m3);
    let mut prod_map3 = zed_hash::FxHashMap::default();
    prod_map3.insert(
        wm3_n,
        AnalyzedNode::High(Box::new(HighNode {
            region: r3,
            node: wm3_n,
            pos_in_region: 1,
            out_val: wm3_v,
            out_fact: arr_f,
            op: HighOp::WhereMap {
                src: bad_root,
                map_fn: lam3_v,
                map_arity: 1,
                skip_sym: none3,
            },
        })),
    );
    let mut cons_map3 = zed_hash::FxHashMap::default();
    cons_map3.insert(
        cons_n,
        AnalyzedNode::Loop(Box::new(CountedLoop {
            region: r3,
            outer_node: cons_n,
            theta_body: r3,
            pos_in_region: 2,
            is_guarded: true,
            guard_val: None,
            skip_nodes: vec![],
            len_val: len_v,
            src: wm3_v,
            elem_val: bad_root,
            uses_idx_in_body: false,
            acc_params: vec![],
            acc_inits: vec![],
            acc_nexts: vec![],
            acc_facts: vec![],
            out_vals: vec![],
            src_internal_uses: 0,
            role: LoopRole::DictMerger {
                preserves_unique: false,
            },
        })),
    );
    let cert3 = FusionCert {
        builder: BuilderKind::DictMerger,
        producers: vec![wm3_n.0],
        consumers: vec![cons_n.0],
        fused: 0,
    };
    let _ = replay_vertical(&m3, &idx3, &cert3, &ctx, &prod_map3, &cons_map3, 0);
    Ok(())
}
