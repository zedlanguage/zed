use super::*;

#[test]
fn compact_emitter_latches_first_zir_error_without_panicking() {
    let m = ModuleBuilder::new().finish();
    let mut em = CompactEmitter {
        src: &m,
        cand_to_final_fid: &[],
        topo_deps: ModuleTopoDeps::build(&m),
        builder: ModuleBuilder::new(),
        val_map: Vec::new(),
        node_map: Vec::new(),
        stack: Vec::new(),
        first_err: None,
    };
    assert_eq!(em.latch(Ok(42usize), 0usize), 42);
    assert_eq!(
        em.latch(
            Err(ZirError::FuncOutOfBounds {
                func: FuncId(0),
                count: 0,
            }),
            7usize,
        ),
        7
    );
    assert_eq!(
        em.latch(
            Err(ZirError::ValueOutOfBounds {
                value: ValueId(0),
                count: 0,
            }),
            9usize,
        ),
        9
    );
    assert!(matches!(
        em.first_err,
        Some(ZirError::FuncOutOfBounds { .. })
    ));
    assert_eq!(em.map_val(ValueId(99)), ValueId(0));
    em.copy_func_body(FuncId(99), RegionId(0));
    em.finish_copy_region(empty_copy_region());
    let mut cr = empty_copy_region();
    em.step_copy_node(&mut cr, NodeId(99));
    em.step_copy_leaf(
        &mut cr,
        NodeId(0),
        NodeKind::Const(zed_zir::ConstId(99)),
        &[],
        &[],
        &[],
        Span::synthetic(),
    );
    em.step_copy_leaf(
        &mut cr,
        NodeId(0),
        NodeKind::Theta { body: RegionId(0) },
        &[],
        &[],
        &[],
        Span::synthetic(),
    );
}

#[test]
fn compact_emitter_copies_ffi_metadata_and_rejects_oob_funcs_and_regions() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(zed_zir::ZirType::Int);

    // Module with one function carrying FFI import metadata + intrinsic + memoized tags.
    let mut b = ModuleBuilder::new();
    let (f0, r0, ps) = b
        .begin_function(
            interner.intern("ffi_fn"),
            &[zed_zir::ParamSpec::new(f_int)],
            true,
            sp,
        )
        .expect("begin fn");
    b.set_region_results(r0, &[ps[0]]).expect("set res");
    b.record_intrinsic(f0, zed_zir::IntrinsicId::BitPopcount);
    b.record_intrinsic(f0, zed_zir::IntrinsicId::BitPopcount);
    b.record_memoized(f0);
    b.record_memoized(FuncId(99));
    let mut src = b.finish();
    src.c_exports.push(zed_zir::ZirCExport {
        func: f0,
        c_symbol: "zed_ffi_fn".to_owned(),
        zed_name: "ffi_fn".to_owned(),
        arena_mode: false,
    });

    // `copy_metadata` copies FFI/intrinsic/memoized metadata through `cand_to_final_fid`.
    let cand_to_final = [FuncId(0)];
    let mut em = CompactEmitter {
        src: &src,
        cand_to_final_fid: &cand_to_final,
        topo_deps: ModuleTopoDeps::build(&src),
        builder: ModuleBuilder::new(),
        val_map: vec![None; src.values.len()],
        node_map: vec![None; src.nodes.len()],
        stack: Vec::new(),
        first_err: None,
    };
    let _ = em
        .register_one_func(interner.intern("ffi_fn"), true, sp, r0)
        .expect("register fn");
    em.copy_metadata();
    let out = em.builder.finish();
    assert_eq!(out.c_exports.len(), 1);
    assert_eq!(out.intrinsics.len(), 1);
    assert_eq!(out.memoized_funcs.len(), 1);

    // `register_one_func` fails closed on out-of-bounds RegionId (both base and shared rep paths).
    let mut broken_body = src.clone();
    broken_body.funcs.get_mut(f0).expect("f0").body = RegionId(99);
    let mut em2 = CompactEmitter {
        src: &broken_body,
        cand_to_final_fid: &cand_to_final,
        topo_deps: ModuleTopoDeps::build(&broken_body),
        builder: ModuleBuilder::new(),
        val_map: vec![None; broken_body.values.len()],
        node_map: vec![None; broken_body.nodes.len()],
        stack: Vec::new(),
        first_err: None,
    };
    assert!(matches!(
        em2.register_one_func(interner.intern("bad"), false, sp, RegionId(99)),
        Err(ZirError::RegionOutOfBounds { .. })
    ));

    let cand_bad_base_reg = CandidateOutput {
        module: broken_body.clone(),
        base_count: 1,
        base_cand_fids: Vec::new(),
        clone_cand_fids: Vec::new(),
        clone_surviving_params: Vec::new(),
        clone_base_arity: Vec::new(),
        unsimplified_clones: Vec::new(),
        decl_meta: Default::default(),
    };
    let empty_plan = DedupPlan {
        table: SpecDedupTable::default(),
        shared_reps: Vec::new(),
        cand_to_final_fid: vec![FuncId(0)],
        dead_params_eliminated: 0,
    };
    assert!(matches!(
        em2.preregister_kept_funcs(&cand_bad_base_reg, &empty_plan, &mut interner),
        Err(StageError::InvalidZir(ZirError::RegionOutOfBounds { .. }))
    ));

    let cand_bad_rep_reg = CandidateOutput {
        module: broken_body.clone(),
        base_count: 0,
        base_cand_fids: Vec::new(),
        clone_cand_fids: Vec::new(),
        clone_surviving_params: Vec::new(),
        clone_base_arity: Vec::new(),
        unsimplified_clones: Vec::new(),
        decl_meta: Default::default(),
    };
    let rep_plan = DedupPlan {
        table: SpecDedupTable::default(),
        shared_reps: vec![f0],
        cand_to_final_fid: vec![FuncId(0)],
        dead_params_eliminated: 0,
    };
    assert!(matches!(
        em2.preregister_kept_funcs(&cand_bad_rep_reg, &rep_plan, &mut interner),
        Err(StageError::InvalidZir(ZirError::RegionOutOfBounds { .. }))
    ));

    // `preregister_kept_funcs` fails closed on out-of-bounds base_count and shared_reps.
    let mut em_ok = CompactEmitter {
        src: &src,
        cand_to_final_fid: &cand_to_final,
        topo_deps: ModuleTopoDeps::build(&src),
        builder: ModuleBuilder::new(),
        val_map: vec![None; src.values.len()],
        node_map: vec![None; src.nodes.len()],
        stack: Vec::new(),
        first_err: None,
    };
    let cand_oob_base = CandidateOutput {
        module: src.clone(),
        base_count: 2,
        base_cand_fids: Vec::new(),
        clone_cand_fids: Vec::new(),
        clone_surviving_params: Vec::new(),
        clone_base_arity: Vec::new(),
        unsimplified_clones: Vec::new(),
        decl_meta: Default::default(),
    };
    assert!(matches!(
        em_ok.preregister_kept_funcs(&cand_oob_base, &empty_plan, &mut interner),
        Err(StageError::InvalidZir(ZirError::FuncOutOfBounds { .. }))
    ));

    let cand_ok_base = CandidateOutput {
        module: src.clone(),
        base_count: 1,
        base_cand_fids: Vec::new(),
        clone_cand_fids: Vec::new(),
        clone_surviving_params: Vec::new(),
        clone_base_arity: Vec::new(),
        unsimplified_clones: Vec::new(),
        decl_meta: Default::default(),
    };
    let bad_rep_plan = DedupPlan {
        table: SpecDedupTable::default(),
        shared_reps: vec![FuncId(99)],
        cand_to_final_fid: vec![FuncId(0)],
        dead_params_eliminated: 0,
    };
    let mut em3 = CompactEmitter {
        src: &src,
        cand_to_final_fid: &cand_to_final,
        topo_deps: ModuleTopoDeps::build(&src),
        builder: ModuleBuilder::new(),
        val_map: vec![None; src.values.len()],
        node_map: vec![None; src.nodes.len()],
        stack: Vec::new(),
        first_err: None,
    };
    assert!(matches!(
        em3.preregister_kept_funcs(&cand_ok_base, &bad_rep_plan, &mut interner),
        Err(StageError::InvalidZir(ZirError::FuncOutOfBounds { .. }))
    ));

    // Build a valid 2-function module (`f0` base + `f1` shared rep) for `preregister_kept_funcs`
    // and `emit_deduplicated_residual` happy/error paths.
    let mut b_two = ModuleBuilder::new();
    let (tf0, tr0, tps0) = b_two
        .begin_function(
            interner.intern("base_fn"),
            &[zed_zir::ParamSpec::new(EdgeFact::typed(
                zed_zir::ZirType::Int,
            ))],
            true,
            sp,
        )
        .expect("tf0");
    b_two.set_region_results(tr0, &[tps0[0]]).expect("tr0");
    let (tf1, tr1, tps1) = b_two
        .begin_function(
            interner.intern("rep_fn"),
            &[zed_zir::ParamSpec::new(EdgeFact::typed(
                zed_zir::ZirType::Int,
            ))],
            false,
            sp,
        )
        .expect("tf1");
    b_two.set_region_results(tr1, &[tps1[0]]).expect("tr1");
    b_two.set_entry(tf0);
    let src_two = b_two.finish();
    let cand_full = CandidateOutput {
        module: src_two.clone(),
        base_count: 1,
        base_cand_fids: Vec::new(),
        clone_cand_fids: Vec::new(),
        clone_surviving_params: Vec::new(),
        clone_base_arity: Vec::new(),
        unsimplified_clones: Vec::new(),
        decl_meta: Default::default(),
    };
    let make_full_plan = || DedupPlan {
        table: SpecDedupTable::default(),
        shared_reps: vec![tf1],
        cand_to_final_fid: vec![FuncId(0), FuncId(1)],
        dead_params_eliminated: 0,
    };
    let cand_to_final_two = [FuncId(0), FuncId(1)];
    let mut em_full = CompactEmitter {
        src: &src_two,
        cand_to_final_fid: &cand_to_final_two,
        topo_deps: ModuleTopoDeps::build(&src_two),
        builder: ModuleBuilder::new(),
        val_map: vec![None; src_two.values.len()],
        node_map: vec![None; src_two.nodes.len()],
        stack: Vec::new(),
        first_err: None,
    };
    let kept = em_full
        .preregister_kept_funcs(&cand_full, &make_full_plan(), &mut interner)
        .expect("preregister base + shared rep");
    assert_eq!(kept.len(), 2);

    // Exercise `emit_deduplicated_residual`: empty shared_reps, full valid emit,
    // `preregister_kept_funcs` error propagation (L63), latched `first_err` (L69),
    // and post-emit `validate_module` failure (L74).
    let parsed = zed_syntax::parse_module(
        zed_span::FileId(0),
        "id(x: int) -> int = x;\nmain() -> int = id(1);\n",
        &mut interner,
    );
    let prelude = zed_check::standard_prelude_with_collections(&mut interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = zed_check::check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
    );
    let elab = zed_check::elab::elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
    .expect("elab");
    let base_res = ResidualZir {
        pre_spec_hash: zed_hash::Digest::from_bytes([0u8; 32]),
        residual_module: src_two.clone(),
        residual_rc_plan: zed_zir::plan_module_rc(&src_two).expect("rc"),
        side_table: Default::default(),
        folded_values: 0,
        pruned_branches: 0,
        tree_shake_stats: identity_tree_shake_stats(&src_two),
    };
    let empty_spec = crate::spec::SpecializedUnit::default();
    let empty_consts = zed_hash::FastHashMap::default();
    let input = SpecDedupInput {
        pre_spec: &elab.module,
        func_ids: &elab.func_ids,
        base_residual: &base_res,
        spec: &empty_spec,
        ast: &parsed.arena,
        top_decls: &parsed.top_decls,
        resolved: &resolved,
        typed: &typed,
        settled_fn_consts: &empty_consts,
        extra_impure: &[],
    };
    // Empty `shared_reps` fast path.
    assert!(emit_deduplicated_residual(&input, &cand_full, empty_plan, &mut interner).is_ok());
    // Valid non-empty `shared_reps` full compaction path.
    emit_deduplicated_residual(&input, &cand_full, make_full_plan(), &mut interner)
        .expect("valid full emit");
    // Reusing `tf0` as a shared_rep corrupts region param ownership -> triggers `validate_module` error (L74).
    let dup_rep_plan = DedupPlan {
        table: SpecDedupTable::default(),
        shared_reps: vec![tf0],
        cand_to_final_fid: vec![FuncId(0), FuncId(1)],
        dead_params_eliminated: 0,
    };
    assert!(emit_deduplicated_residual(&input, &cand_full, dup_rep_plan, &mut interner).is_err());
    // Out-of-bounds `base_count` -> L63 `?`.
    assert!(
        emit_deduplicated_residual(&input, &cand_oob_base, make_full_plan(), &mut interner)
            .is_err()
    );
    // Corrupt constant reference inside kept body -> latches `first_err` -> L69.
    let mut b_bad = ModuleBuilder::new();
    let (bf0, br0, _) = b_bad
        .begin_function(interner.intern("bad_const_fn"), &[], true, sp)
        .expect("bf0");
    let (cn, cv) = b_bad
        .emit_const(
            br0,
            zed_zir::ConstVal::Int(zed_num::Int::from(1i64)),
            EdgeFact::typed(zed_zir::ZirType::Int),
            sp,
        )
        .expect("const");
    b_bad.set_region_results(br0, &[cv]).expect("res");
    let (bf1, br1, _) = b_bad
        .begin_function(interner.intern("bad_rep_fn"), &[], false, sp)
        .expect("bf1");
    let (_, cv1) = b_bad
        .emit_const(
            br1,
            zed_zir::ConstVal::Int(zed_num::Int::from(2i64)),
            EdgeFact::typed(zed_zir::ZirType::Int),
            sp,
        )
        .expect("const1");
    b_bad.set_region_results(br1, &[cv1]).expect("res1");
    b_bad.set_entry(bf0);
    let mut bad_const_mod = b_bad.finish();
    if let Some(node) = bad_const_mod.nodes.get_mut(cn) {
        node.kind = NodeKind::Const(zed_zir::ConstId(99));
    }
    let cand_bad_const = CandidateOutput {
        module: bad_const_mod,
        base_count: 1,
        base_cand_fids: Vec::new(),
        clone_cand_fids: Vec::new(),
        clone_surviving_params: Vec::new(),
        clone_base_arity: Vec::new(),
        unsimplified_clones: Vec::new(),
        decl_meta: Default::default(),
    };
    let bad_const_plan = DedupPlan {
        table: SpecDedupTable::default(),
        shared_reps: vec![bf1],
        cand_to_final_fid: vec![FuncId(0), FuncId(1)],
        dead_params_eliminated: 0,
    };
    assert!(matches!(
        emit_deduplicated_residual(&input, &cand_bad_const, bad_const_plan, &mut interner),
        Err(StageError::InvalidZir(_))
    ));
}
