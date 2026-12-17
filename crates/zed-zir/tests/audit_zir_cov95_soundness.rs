//! Targeted soundness, alpha-hash interner fidelity, and edge-branch coverage tests
//! for `zed-zir` (`attached_plans`, `tree_shake`, `codec_bin_dec_nodes`, `ddg_validate`,
//! `ad_jvp/ctrl_nodes`, and extended `PrimOp` roundtrips).

#![forbid(unsafe_code)]
#![expect(clippy::expect_used, reason = "integration test assertions")]

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ConstVal, DdgEdgeRank, DynamicPatchSpec, EdgeFact, ElseArm, IntrinsicId, JvpConfig, JvpError,
    ModuleBuilder, ParamSpec, PatchDomainPrune, PatchOpKind, PatchPlan, PatchTargetKind, PortOp,
    PrimOp, RegionKind, SplicePlan, TreeShakeRoots, ValueDdgRank, VersionRank, ZirModule, ZirType,
    alpha_hash_module, compute_patch_plan_digest, copy_attached_plans_into_builder_with_interner,
    copy_attached_plans_with_interner, decode_binary, decode_text, encode_binary, encode_text,
    jvp_module, tree_shake_module_with_interner, validate_module, validate_patch_plan,
};

fn build_module_with_interned_dynamic_plans(
    interner: &mut Interner,
) -> (ZirModule, zed_zir::FuncId) {
    let mut b = ModuleBuilder::new();
    let dead_name = interner.intern("dead_fn");
    let (_, dead_body, dead_p) = b
        .begin_function(
            dead_name,
            &[ParamSpec::typed(None, ZirType::Int)],
            false,
            Span::synthetic(),
        )
        .expect("dead_fn");
    b.set_region_results(dead_body, &[dead_p[0]])
        .expect("set_region_results");

    let live_name = interner.intern("live_fn");
    let (live_fid, live_body, live_p) = b
        .begin_function(
            live_name,
            &[ParamSpec::typed(None, ZirType::Int)],
            true,
            Span::synthetic(),
        )
        .expect("live_fn");
    b.set_region_results(live_body, &[live_p[0]])
        .expect("set_region_results");
    b.set_entry(live_fid);

    let key_atom = interner.intern("user_key");
    let field_sym = interner.intern("payload");
    let key_ty = ZirType::Atom(Some(key_atom));
    let val_ty = ZirType::Record(vec![(field_sym, ZirType::Int)]);

    let mut patch = PatchPlan {
        op_kind: PatchOpKind::Patch,
        target_kind: PatchTargetKind::Map,
        key_ty: key_ty.clone(),
        val_ty: val_ty.clone(),
        static_target_len: None,
        domain_prune: PatchDomainPrune {
            may_emit_exists: true,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        edits: Vec::new(),
        dynamic_delta: Some(DynamicPatchSpec::new(live_p[0])),
        digest: zed_hash::Digest::ZERO,
        debug_name: None,
        span: Span::synthetic(),
    };
    patch.digest = compute_patch_plan_digest(&patch, interner);
    assert!(validate_patch_plan(&patch).is_ok());

    let mut splice_inner = PatchPlan {
        op_kind: PatchOpKind::Splice,
        target_kind: PatchTargetKind::RankArray,
        key_ty: ZirType::Int,
        val_ty,
        static_target_len: Some(4),
        domain_prune: PatchDomainPrune {
            may_emit_exists: false,
            may_emit_missing: false,
            may_emit_oob: true,
        },
        edits: Vec::new(),
        dynamic_delta: Some(DynamicPatchSpec::new(live_p[0])),
        digest: zed_hash::Digest::ZERO,
        debug_name: None,
        span: Span::synthetic(),
    };
    splice_inner.digest = compute_patch_plan_digest(&splice_inner, interner);
    let splice = SplicePlan {
        inner: splice_inner,
    };

    b.attach_patch_plan(patch);
    b.attach_splice_plan(splice);
    (b.finish(), live_fid)
}

#[test]
fn attached_plans_and_tree_shake_preserve_interned_patch_digests() {
    let mut interner = Interner::new();
    let (src, _live_fid) = build_module_with_interned_dynamic_plans(&mut interner);
    validate_module(&src).expect("src module valid");

    let empty_interner = Interner::new();
    assert_ne!(
        compute_patch_plan_digest(&src.patch_plans[0], &interner),
        compute_patch_plan_digest(&src.patch_plans[0], &empty_interner),
        "interned Atom/Record types must produce distinct digests vs empty interner"
    );

    // 1. copy_attached_plans_with_interner
    let mut dst = ZirModule::new();
    copy_attached_plans_with_interner(&src, &mut dst, &interner, Some, Some);
    assert_eq!(dst.patch_plans.len(), 1);
    assert_eq!(dst.splice_plans.len(), 1);
    assert_eq!(
        dst.patch_plans[0].digest,
        compute_patch_plan_digest(&dst.patch_plans[0], &interner)
    );
    assert_eq!(
        dst.splice_plans[0].inner.digest,
        compute_patch_plan_digest(&dst.splice_plans[0].inner, &interner)
    );
    assert!(validate_patch_plan(&dst.patch_plans[0]).is_ok());

    // 2. copy_attached_plans_into_builder_with_interner
    let mut dst_builder = ModuleBuilder::new();
    copy_attached_plans_into_builder_with_interner(&src, &mut dst_builder, &interner, Some, Some);
    let built = dst_builder.finish();
    assert_eq!(
        built.patch_plans[0].digest,
        compute_patch_plan_digest(&built.patch_plans[0], &interner)
    );

    // 3. tree_shake_module_with_interner (prunes dead_fn, remaps live_fn ValueId 1 -> 0)
    let (shaken, stats) =
        tree_shake_module_with_interner(&src, &TreeShakeRoots::EntryAndExported, &interner)
            .expect("tree shake with interner succeeds");
    assert_eq!(stats.funcs_removed, 1);
    assert!(validate_module(&shaken).is_ok());
    assert_eq!(shaken.patch_plans.len(), 1);
    assert_eq!(shaken.splice_plans.len(), 1);
    assert_eq!(
        shaken.patch_plans[0].digest,
        compute_patch_plan_digest(&shaken.patch_plans[0], &interner)
    );
    assert_eq!(
        shaken.splice_plans[0].inner.digest,
        compute_patch_plan_digest(&shaken.splice_plans[0].inner, &interner)
    );
    assert!(validate_patch_plan(&shaken.patch_plans[0]).is_ok());
}

#[test]
fn codec_bin_dec_nodes_rejects_every_truncated_prefix_cleanly() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("f");
    let err_atom = interner.intern("boom");
    let (fid, body, params) = b
        .begin_function(
            f_sym,
            &[
                ParamSpec::typed(None, ZirType::Bool),
                ParamSpec::typed(None, ZirType::Int),
            ],
            true,
            Span::synthetic(),
        )
        .expect("begin_function");
    let _has_intr = b
        .emit_prim(
            body,
            PrimOp::TargetHasIntrinsic(IntrinsicId::BitPopcount),
            &[],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .expect("emit TargetHasIntrinsic");

    // Gamma node
    let (br0, p0) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("br0");
    b.set_region_results(br0, &[p0[0]])
        .expect("set_region_results");
    let (br1, p1) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("br1");
    b.set_region_results(br1, &[p1[0]])
        .expect("set_region_results");
    let (_, g_outs) = b
        .emit_gamma(
            body,
            params[0],
            &[params[1]],
            &[br0, br1],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )
        .expect("gamma");

    // ElseHandle node with named arm + default arm
    let (eb, ep) = b
        .create_region(
            RegionKind::ElseBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("eb");
    b.set_region_results(eb, &[ep[0]])
        .expect("set_region_results");
    let (eh, ehp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::typed(None, ZirType::Atom(Some(err_atom))),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("eh");
    b.set_region_results(eh, &[ehp[1]])
        .expect("set_region_results");
    let (ed, edp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::typed(None, ZirType::Atom(None)),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("ed");
    b.set_region_results(ed, &[edp[1]])
        .expect("set_region_results");
    let (_, eh_outs) = b
        .emit_else_handle(
            body,
            eb,
            &[ElseArm {
                atom: err_atom,
                handler: eh,
            }],
            Some(ed),
            &[g_outs[0]],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )
        .expect("else_handle");
    b.set_region_results(body, &[eh_outs[0]])
        .expect("set_region_results");
    b.set_entry(fid);
    let m = b.finish();
    validate_module(&m).expect("module valid");

    let encoded = encode_binary(&m, &interner).expect("encode_binary succeeds");
    // Feed every strict prefix to hit every truncated read_* error branch without panicking.
    for len in 0..encoded.len() {
        let mut dec_int = Interner::new();
        assert!(
            decode_binary(&encoded[..len], &mut dec_int).is_err(),
            "truncated buffer of len {len}/{} must fail cleanly",
            encoded.len()
        );
    }
    let mut dec_int = Interner::new();
    let decoded = decode_binary(&encoded, &mut dec_int).expect("full buffer decodes");
    assert_eq!(
        alpha_hash_module(&m, &interner),
        alpha_hash_module(&decoded, &dec_int)
    );
}

#[test]
fn ddg_validate_checks_else_handle_body_arms_and_default_arm() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("else_ddg");
    let err_atom = interner.intern("missing");
    let (fid, body, params) = b
        .begin_function(
            f_sym,
            &[ParamSpec::typed(None, ZirType::Int)],
            true,
            Span::synthetic(),
        )
        .expect("begin_function");
    let (eb, ep) = b
        .create_region(
            RegionKind::ElseBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("eb");
    b.set_region_results(eb, &[ep[0]])
        .expect("set_region_results");
    let (eh, ehp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::typed(None, ZirType::Atom(Some(err_atom))),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("eh");
    b.set_region_results(eh, &[ehp[1]])
        .expect("set_region_results");
    let (ed, edp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::typed(None, ZirType::Atom(None)),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("ed");
    b.set_region_results(ed, &[edp[1]])
        .expect("set_region_results");
    let (_, outs) = b
        .emit_else_handle(
            body,
            eb,
            &[ElseArm {
                atom: err_atom,
                handler: eh,
            }],
            Some(ed),
            &[params[0]],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )
        .expect("else_handle");
    b.set_region_results(body, &[outs[0]])
        .expect("set_region_results");
    b.set_entry(fid);
    let mut m = b.finish();
    m.ddg_ranks.push(ValueDdgRank::new(
        params[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    for v in [ep[0], ehp[1], edp[1]] {
        m.ddg_ranks.push(ValueDdgRank::new(
            v,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ));
    }
    m.ddg_ranks.push(ValueDdgRank::new(
        outs[0],
        None,
        DdgEdgeRank::Tier2BranchInduced,
        VersionRank::new(0, 2),
    ));
    validate_module(&m).expect("module valid");

    // Bump default-arm result version above ElseHandle output so child-result DDG check rejects it.
    m.ddg_ranks[3].version_rank = VersionRank::new(1, 0);
    assert!(validate_module(&m).is_err());
}

#[test]
fn ad_jvp_rejects_port_call_and_handles_explicit_return() {
    let mut interner = Interner::new();
    let nd = interner.intern("not_diff");
    let cfg = JvpConfig::strict_ieee(nd);

    // 1. Impure PortCall rejected by JVP
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("impure_port");
    let p_sym = interner.intern("io");
    let (fid, body, params) = b
        .begin_function(
            f_sym,
            &[ParamSpec::typed(None, ZirType::State(p_sym))],
            true,
            Span::synthetic(),
        )
        .expect("begin_function");
    let (_, outs) = b
        .emit_port_call(
            body,
            p_sym,
            PortOp::Read,
            &[params[0]],
            &[
                EdgeFact::typed(ZirType::F64),
                EdgeFact::typed(ZirType::State(p_sym)),
            ],
            Span::synthetic(),
        )
        .expect("emit_port_call");
    b.set_region_results(body, &[outs[0], outs[1]])
        .expect("set_region_results");
    b.set_entry(fid);
    let m_port = b.finish();
    let err = jvp_module(&m_port, &cfg).expect_err("JVP must reject PortCall");
    assert!(matches!(err, JvpError::ImpurePortCall { .. }));

    // 2. Explicit Return node inside differentiable function succeeds in JVP
    let mut b2 = ModuleBuilder::new();
    let f2 = interner.intern("explicit_ret");
    let (fid2, body2, p2) = b2
        .begin_function(
            f2,
            &[ParamSpec::typed(None, ZirType::F64)],
            true,
            Span::synthetic(),
        )
        .expect("begin_function");
    let (_, sq) = b2
        .emit_prim(
            body2,
            PrimOp::Mul,
            &[p2[0], p2[0]],
            EdgeFact::typed(ZirType::F64),
            Span::synthetic(),
        )
        .expect("mul");
    b2.set_region_results(body2, &[sq])
        .expect("set_region_results");
    let _ = b2.emit_return(body2, &[sq], Span::synthetic());
    b2.set_entry(fid2);
    let m_ret = b2.finish();
    assert!(validate_module(&m_ret).is_ok());
    let jvp = jvp_module(&m_ret, &cfg).expect("JVP handles explicit Return node");
    assert!(validate_module(&jvp.module).is_ok());
}

#[test]
fn extended_prims_str_join_coll_part_win_and_unicode_norm_roundtrip() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("ext_prims");
    let (fid, body, p) = b
        .begin_function(
            f_sym,
            &[
                ParamSpec::typed(None, ZirType::Str),
                ParamSpec::typed(None, ZirType::Array(Box::new(ZirType::Str))),
            ],
            true,
            Span::synthetic(),
        )
        .expect("begin_function");
    let str_f = EdgeFact::typed(ZirType::Str);
    let (_, s1) = b
        .emit_prim(
            body,
            PrimOp::StrNfc,
            &[p[0]],
            str_f.clone(),
            Span::synthetic(),
        )
        .expect("nfc");
    let (_, s2) = b
        .emit_prim(
            body,
            PrimOp::StrNfd,
            &[s1],
            str_f.clone(),
            Span::synthetic(),
        )
        .expect("nfd");
    let (_, s3) = b
        .emit_prim(
            body,
            PrimOp::StrNfkc,
            &[s2],
            str_f.clone(),
            Span::synthetic(),
        )
        .expect("nfkc");
    let (_, s4) = b
        .emit_prim(
            body,
            PrimOp::StrNfkd,
            &[s3],
            str_f.clone(),
            Span::synthetic(),
        )
        .expect("nfkd");
    let (_, _joined) = b
        .emit_prim(body, PrimOp::StrJoin, &[p[1], s4], str_f, Span::synthetic())
        .expect("str_join");
    let (_, mode) = b
        .emit_const(
            body,
            ConstVal::Int(zed_num::Int::from(0i64)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )
        .expect("const 0");
    let (_, part) = b
        .emit_prim(
            body,
            PrimOp::CollPartWin,
            &[p[1], mode],
            EdgeFact::unknown(),
            Span::synthetic(),
        )
        .expect("coll_part_win");
    b.set_region_results(body, &[part])
        .expect("set_region_results");
    b.set_entry(fid);
    let m = b.finish();
    validate_module(&m).expect("module valid");

    let bin = encode_binary(&m, &interner).expect("binary encode");
    let mut bi = Interner::new();
    let m_bin = decode_binary(&bin, &mut bi).expect("binary decode");
    assert_eq!(
        alpha_hash_module(&m, &interner),
        alpha_hash_module(&m_bin, &bi)
    );

    let txt = encode_text(&m, &interner).expect("text encode");
    let mut ti = Interner::new();
    let m_txt = decode_text(&txt, &mut ti).expect("text decode");
    assert_eq!(
        alpha_hash_module(&m, &interner),
        alpha_hash_module(&m_txt, &ti)
    );
}
