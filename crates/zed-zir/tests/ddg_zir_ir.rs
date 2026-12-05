//! Comprehensive positive, negative, codec, and α-hash tests for
//! `R5-03/ddg-zir-ir` item `F-13` (DDG ranks & unified `validate_module` plan validation).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::Id;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    AliasClass, BINARY_FLAGS_DDG_RANKS, BINARY_FLAGS_PLANS, CodecError, Congruence, ConstId,
    ConstVal, CostHint, DdgEdgeRank, DdgTier, DomainSummary, DynamicPatchSpec, EdgeFact,
    FactAddress, FrameAccessKind, FrameAccessSite, FrameBoundsProof, FrameVarWindowSpec,
    FrameWindowPlan, FuncId, IdSpan, IntInterval, ModuleBuilder, NodeId, ParamSpec,
    PatchDomainPrune, PatchOpKind, PatchPlan, PatchTargetKind, PrimOp, Purity, RegionId,
    SplicePlan, StreamEffect, StreamPlan, StreamStage, StreamStageId, StreamStageKind,
    ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec,
    ThetaStepCountSpec, ValueDdgRank, ValueId, VersionRank, WaveScopeDepth, ZirError, ZirModule,
    ZirType, alpha_hash_module, decode_binary, decode_text, encode_binary, encode_text,
    validate_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn build_sample_module(interner: &mut Interner) -> Result<(ZirModule, Vec<ValueId>), ZirError> {
    let sp = Span::synthetic();
    let f_name = interner.intern("ddg_sample");
    let mut b = ModuleBuilder::new();
    let (fid, reg, params) = b.begin_function(
        f_name,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        sp,
    )?;
    let mut vals = vec![params[0], params[1]];
    let mut cur = params[0];
    for step in 0..8 {
        let (_, c) = b.emit_const(
            reg,
            ConstVal::Int(zed_num::Int::from(step + 1)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, next) = b.emit_prim(
            reg,
            PrimOp::Add,
            &[cur, c],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        vals.push(next);
        cur = next;
    }
    b.set_region_results(reg, &[cur])?;
    b.set_entry(fid);
    Ok((b.finish(), vals))
}

fn sample_theta(interner: &Interner) -> ThetaLoopPlan {
    let sp = Span::synthetic();
    ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: true,
            max_lookback: 2,
            retention: ThetaRetentionSpec::FixedRing(3),
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        vec![],
        vec![],
        vec![],
        ThetaStepCountSpec::ExactConst(6),
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        sp,
        interner,
    )
}

fn sample_frame_plan(interner: &Interner) -> Result<FrameWindowPlan, Box<dyn Error>> {
    let sp = Span::synthetic();
    let plan = FrameWindowPlan::new(
        vec![FrameVarWindowSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            max_lookback: 3,
            retention: ThetaRetentionSpec::FixedRing(4),
            sentinel_depth: 2,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        ThetaStepCountSpec::ExactConst(6),
        None,
        false,
        vec![
            FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::SliceLastK { k: 3 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 6,
                span: sp,
            },
            FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::DynamicLookback { max_window: 4 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 6,
                span: sp,
            },
        ],
        sp,
        interner,
    )?;
    Ok(plan)
}

fn sample_stream_plan() -> StreamPlan {
    StreamPlan {
        stages: vec![StreamStage {
            id: StreamStageId(0),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: zed_zir::OrderTag::Lex,
            effect: StreamEffect::Pure,
            kind: StreamStageKind::Source {
                source_id: 1,
                initially_distinct: true,
            },
        }],
        outputs: vec![StreamStageId(0)],
    }
}

#[test]
fn f13_ddg_ranks_attached_plans_validate_hash_and_codecs() -> TestResult {
    let mut int = Interner::new();
    let (mut m, vals) = build_sample_module(&mut int)?;
    let empty_hash = alpha_hash_module(&m, &int)?;

    let mut const_step = 0u64;
    for (nid, node) in m.nodes.iter_enumerated() {
        if matches!(node.kind, zed_zir::NodeKind::Const(_))
            && let Some(&out) = m.node_outputs(nid).and_then(|o| o.first())
        {
            m.ddg_ranks.push(ValueDdgRank::new(
                out,
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, const_step),
            ));
            const_step += 1;
        }
    }

    // All 8 DdgEdgeRank variants with strict lexicographic (epoch, step) ordering.
    let all_ranks = [
        (DdgEdgeRank::Tier1Static, DdgTier::Tier1Static),
        (DdgEdgeRank::Tier2BranchInduced, DdgTier::Tier2Dynamic),
        (
            DdgEdgeRank::Tier2VersionedRead { ver_epoch: 1 },
            DdgTier::Tier2Dynamic,
        ),
        (
            DdgEdgeRank::Tier2DisjointWrite { witness_id: 7 },
            DdgTier::Tier2Dynamic,
        ),
        (
            DdgEdgeRank::Tier3GenLag {
                min_lag: 1,
                max_window: 4,
            },
            DdgTier::Tier3HigherOrder,
        ),
        (
            DdgEdgeRank::Tier3Hyperplane { schedule_id: 3 },
            DdgTier::Tier3HigherOrder,
        ),
        (
            DdgEdgeRank::Tier3RecCall { scc_id: 2 },
            DdgTier::Tier3HigherOrder,
        ),
        (
            DdgEdgeRank::Tier3WaveDelay {
                delta_scope: 1,
                min_delay: 2,
            },
            DdgTier::Tier3HigherOrder,
        ),
    ];
    for (idx, &(edge_rank, expected_tier)) in all_ranks.iter().enumerate() {
        assert_eq!(edge_rank.tier(), expected_tier);
        let src = if idx == 0 { None } else { Some(vals[idx - 1]) };
        let ver = if idx == 1 {
            VersionRank::new(1, 1)
        } else if idx == 2 {
            VersionRank::new(1, 2)
        } else {
            VersionRank::new((idx as u64) + 1, idx as u64)
        };
        m.ddg_ranks
            .push(ValueDdgRank::new(vals[idx], src, edge_rank, ver));
    }
    assert!(m.ddg_rank_of(vals[0]).is_some());
    assert!(m.ddg_rank_of(vals[9]).is_none());

    let sp = Span::synthetic();
    let dyn_spec = DynamicPatchSpec::new(vals[0])
        .with_version_edges(vals[1], vals[2])
        .with_update_lambda(FuncId(0));
    let dyn_patch = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: false,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(dyn_spec, &int);
    let dyn_splice = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: false,
            may_emit_missing: false,
            may_emit_oob: true,
        },
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(
        DynamicPatchSpec::new(vals[3]).with_version_edges(vals[4], vals[5]),
        &int,
    );

    m.theta_plans.push(sample_theta(&int));
    m.frame_plans.push(sample_frame_plan(&int)?);
    m.patch_plans.push(dyn_patch);
    m.splice_plans.push(dyn_splice);
    m.stream_plans.push(sample_stream_plan());
    assert!(m.has_attached_plans());

    validate_module(&m)?;
    let full_hash = alpha_hash_module(&m, &int)?;
    assert_ne!(empty_hash, full_hash);

    // Binary codec round-trip (flags include DDG_RANKS | PLANS).
    let bin = encode_binary(&m, &int)?;
    let flags = u16::from_le_bytes([bin[6], bin[7]]);
    assert_eq!(flags, BINARY_FLAGS_DDG_RANKS | BINARY_FLAGS_PLANS);
    let mut dec_int = Interner::new();
    let dec_bin = decode_binary(&bin, &mut dec_int)?;
    assert_eq!(dec_bin.ddg_ranks, m.ddg_ranks);
    assert_eq!(dec_bin.theta_plans.len(), 1);
    assert_eq!(dec_bin.frame_plans.len(), 1);
    assert_eq!(dec_bin.patch_plans.len(), 1);
    assert_eq!(dec_bin.splice_plans.len(), 1);
    assert_eq!(dec_bin.stream_plans.len(), 1);
    assert_eq!(alpha_hash_module(&dec_bin, &dec_int)?, full_hash);

    // Text S-expression codec round-trip.
    let txt = encode_text(&m, &int)?;
    assert!(txt.contains("(ddg-ranks"));
    assert!(txt.contains("(attached-plans"));
    let mut txt_int = Interner::new();
    let dec_txt = decode_text(&txt, &mut txt_int)?;
    assert_eq!(dec_txt.ddg_ranks, m.ddg_ranks);
    assert_eq!(dec_txt.stream_plans, m.stream_plans);
    assert_eq!(alpha_hash_module(&dec_txt, &txt_int)?, full_hash);

    // Mutating any DDG rank changes the α-invariant digest.
    let mut mutated = m.clone();
    mutated.ddg_ranks[0].version_rank = VersionRank::new(0, 1);
    assert_ne!(alpha_hash_module(&mutated, &int)?, full_hash);

    // Exercise ir.rs Display / IdSpan / ZirModule accessors and every has_attached_plans branch.
    assert_eq!(
        format!(
            "{} {} {} {} {}",
            RegionId(0),
            NodeId(0),
            ValueId(0),
            FuncId(0),
            ConstId(0)
        ),
        "r0 n0 v0 f0 c0"
    );
    assert!(IdSpan::EMPTY.is_empty());
    assert_eq!(IdSpan::new(0, 2).len(), 2);
    assert_eq!(RegionId::from_u32(1).to_u32(), 1);
    assert_eq!(NodeId::from_u32(2).to_u32(), 2);
    assert_eq!(ValueId::from_u32(3).to_u32(), 3);
    assert_eq!(FuncId::from_u32(4).to_u32(), 4);
    assert_eq!(ConstId::from_u32(5).to_u32(), 5);
    assert!(m.node_inputs(NodeId(999)).is_none());
    assert!(m.node_outputs(NodeId(999)).is_none());
    let mut bad_span_m = m.clone();
    if let Some(n0) = bad_span_m.nodes.get_mut(NodeId(0)) {
        n0.inputs = IdSpan::new(999, 1);
        n0.outputs = IdSpan::new(999, 1);
    }
    assert!(bad_span_m.node_inputs(NodeId(0)).is_none());
    assert!(bad_span_m.node_outputs(NodeId(0)).is_none());
    assert!(m.gamma_branches(IdSpan::new(u32::MAX, 2)).is_none());
    assert!(m.gamma_branches(IdSpan::new(999, 1)).is_none());
    assert!(m.else_arms(IdSpan::new(u32::MAX, 2)).is_none());
    assert!(m.else_arms(IdSpan::new(999, 1)).is_none());
    assert!(m.const_val(ConstId(0)).is_some());
    assert!(m.edge_fact_mut(vals[0]).is_some());
    assert!(m.keypath_of(vals[0]).is_none());
    assert!(m.remap_of(NodeId(0)).is_none());
    let empty_m = ZirModule::new();
    assert!(!empty_m.has_attached_plans());
    for i in 0..5 {
        let mut one = ZirModule::new();
        match i {
            0 => one.theta_plans.push(sample_theta(&int)),
            1 => one.frame_plans.push(sample_frame_plan(&int)?),
            2 => one.patch_plans.push(m.patch_plans[0].clone()),
            3 => one.splice_plans.push(m.splice_plans[0].clone()),
            _ => one.stream_plans.push(sample_stream_plan()),
        }
        assert!(one.has_attached_plans());
    }

    // Full byte-by-byte binary truncation sweep over ddg_ranks + all 5 attached plan sections.
    let mut trunc_int = Interner::new();
    for cut in 0..bin.len() {
        assert!(decode_binary(&bin[..cut], &mut trunc_int).is_err());
    }

    // Full text truncation sweep over (ddg-ranks ...) and (attached-plans ...).
    let ddg_start = txt.find("(ddg-ranks").ok_or("missing ddg-ranks")?;
    for cut in ddg_start..txt.trim_end().len() {
        if txt.is_char_boundary(cut) {
            assert!(decode_text(&txt[..cut], &mut trunc_int).is_err());
        }
    }
    Ok(())
}

#[test]
fn f13_ddg_ranks_and_attached_plans_fail_closed() -> TestResult {
    let mut int = Interner::new();
    let (base, vals) = build_sample_module(&mut int)?;

    // Out-of-bounds value & source, duplicate value, self-reference.
    let mut m = base.clone();
    m.ddg_ranks.push(ValueDdgRank::new(
        ValueId(999),
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    let mut m = base.clone();
    m.ddg_ranks.push(ValueDdgRank::new(
        vals[0],
        Some(ValueId(999)),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    ));
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    let mut m = base.clone();
    m.ddg_ranks.push(ValueDdgRank::new(
        vals[0],
        Some(vals[0]),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    ));
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidDdgRank { .. })
    ));

    let mut m = base.clone();
    m.ddg_ranks.push(ValueDdgRank::new(
        vals[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        vals[0],
        None,
        DdgEdgeRank::Tier2BranchInduced,
        VersionRank::new(0, 1),
    ));
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidDdgRank { .. })
    ));

    // Payload & monotonicity violations.
    for bad_rank in [
        DdgEdgeRank::Tier2VersionedRead { ver_epoch: 5 },
        DdgEdgeRank::Tier3GenLag {
            min_lag: 0,
            max_window: 2,
        },
        DdgEdgeRank::Tier3GenLag {
            min_lag: 3,
            max_window: 2,
        },
        DdgEdgeRank::Tier3WaveDelay {
            delta_scope: 0,
            min_delay: 0,
        },
    ] {
        let mut m = base.clone();
        m.ddg_ranks.push(ValueDdgRank::new(
            vals[0],
            None,
            bad_rank,
            VersionRank::new(1, 0),
        ));
        assert!(matches!(
            validate_module(&m),
            Err(ZirError::InvalidDdgRank { .. })
        ));
    }

    // Mismatched ver_epoch vs source epoch and non-increasing version_rank.
    let mut m = base.clone();
    m.ddg_ranks.push(ValueDdgRank::new(
        vals[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(2, 5),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        vals[1],
        Some(vals[0]),
        DdgEdgeRank::Tier2VersionedRead { ver_epoch: 1 },
        VersionRank::new(3, 0),
    ));
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidDdgRank { .. })
    ));

    let mut m = base.clone();
    m.ddg_ranks.push(ValueDdgRank::new(
        vals[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(2, 5),
    ));
    m.ddg_ranks.push(ValueDdgRank::new(
        vals[1],
        Some(vals[0]),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(2, 5),
    ));
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidDdgRank { .. })
    ));

    // Invalid attached theta / frame / patch / splice / stream plans fail validate_module.
    let mut bad_theta = sample_theta(&int);
    bad_theta.gen_vars[0].slot = 9;
    let mut m = base.clone();
    m.theta_plans.push(bad_theta);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidAttachedPlan {
            kind: "theta_plan",
            ..
        })
    ));

    let mut bad_frame = sample_frame_plan(&int)?;
    bad_frame.access_sites[0].kind = FrameAccessKind::SliceLastK { k: 0 };
    let mut m = base.clone();
    m.frame_plans.push(bad_frame);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidAttachedPlan {
            kind: "frame_plan",
            ..
        })
    ));

    let sp = Span::synthetic();
    let bad_patch = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(DynamicPatchSpec::new(vals[0]), &int);
    let mut m = base.clone();
    m.patch_plans.push(bad_patch);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidAttachedPlan {
            kind: "patch_plan",
            ..
        })
    ));

    let mut bad_splice = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    );
    bad_splice.inner.op_kind = PatchOpKind::Patch;
    let mut m = base.clone();
    m.splice_plans.push(bad_splice);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidAttachedPlan {
            kind: "splice_plan",
            ..
        })
    ));

    let mut bad_stream = sample_stream_plan();
    bad_stream.outputs.push(StreamStageId(99));
    let mut m = base.clone();
    m.stream_plans.push(bad_stream);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidAttachedPlan {
            kind: "stream_plan",
            ..
        })
    ));

    // Dynamic patch out-of-bounds ValueId / FuncId handles rejected by validate_module.
    for (spec, is_func) in [
        (DynamicPatchSpec::new(ValueId(999)), false),
        (
            DynamicPatchSpec::new(vals[0]).with_version_edges(ValueId(999), vals[1]),
            false,
        ),
        (
            DynamicPatchSpec::new(vals[0]).with_version_edges(vals[1], ValueId(999)),
            false,
        ),
        (
            DynamicPatchSpec::new(vals[0]).with_update_lambda(FuncId(999)),
            true,
        ),
    ] {
        let p = PatchPlan::new(
            PatchOpKind::Patch,
            PatchTargetKind::Map,
            ZirType::Int,
            ZirType::Int,
            None,
            PatchDomainPrune {
                may_emit_exists: false,
                may_emit_missing: true,
                may_emit_oob: false,
            },
            vec![],
            None,
            sp,
            &int,
        )
        .with_dynamic_delta(spec, &int);
        let mut m = base.clone();
        m.patch_plans.push(p);
        if is_func {
            assert!(matches!(
                validate_module(&m),
                Err(ZirError::FuncOutOfBounds { .. })
            ));
        } else {
            assert!(matches!(
                validate_module(&m),
                Err(ZirError::ValueOutOfBounds { .. })
            ));
        }
    }

    // Splice dynamic handle out-of-bounds check too.
    let bad_s = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: false,
            may_emit_missing: false,
            may_emit_oob: true,
        },
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(DynamicPatchSpec::new(ValueId(999)), &int);
    let mut m = base.clone();
    m.splice_plans.push(bad_s);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::ValueOutOfBounds { .. })
    ));
    Ok(())
}

#[test]
fn f13_codec_negative_controls() -> TestResult {
    let mut int = Interner::new();
    let (mut m, vals) = build_sample_module(&mut int)?;
    m.ddg_ranks.push(ValueDdgRank::new(
        vals[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    ));
    let bin = encode_binary(&m, &int)?;
    // Corrupt ddg_edge_rank tag at offset len - 17 (tag + 16 bytes of epoch/step).
    let mut bad_tag = bin.clone();
    let tag_pos = bad_tag.len() - 17;
    bad_tag[tag_pos] = 99;
    let mut dec_int = Interner::new();
    assert!(matches!(
        decode_binary(&bad_tag, &mut dec_int),
        Err(CodecError::UnknownTag {
            what: "ddg_edge_rank",
            ..
        })
    ));

    // Corrupt binary attached plan payloads for theta/frame/patch/splice.
    let mut m_plans = m.clone();
    m_plans.theta_plans.push(sample_theta(&int));
    m_plans.frame_plans.push(sample_frame_plan(&int)?);
    let sp = Span::synthetic();
    m_plans.patch_plans.push(PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    ));
    m_plans.splice_plans.push(SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    ));
    m_plans.stream_plans.push(sample_stream_plan());
    let mut txt_base = encode_text(&m_plans, &int)?;
    // Replace valid theta/frame/patch/splice/stream hex with corrupt "#x00" and test each.
    for kw in ["theta", "frame", "patch", "splice", "stream"] {
        let needle = format!("({kw} #x");
        let start = txt_base.find(&needle).ok_or("missing section")?;
        let end = txt_base[start..].find(')').ok_or("missing close")? + start;
        let mut corrupt = txt_base.clone();
        corrupt.replace_range(start..=end, &format!("({kw} #x00)"));
        assert!(decode_text(&corrupt, &mut dec_int).is_err());
    }
    // Unknown attached plan kind, unknown ddg edge rank, bad source token, u16 overflow.
    txt_base = encode_text(&m, &int)?;
    let bad_src = txt_base.replace("(source none)", "(source x9)");
    assert!(matches!(
        decode_text(&bad_src, &mut dec_int),
        Err(CodecError::Text { .. })
    ));
    let bad_rank = txt_base.replace("(tier1-static)", "(tier9-unknown)");
    assert!(matches!(
        decode_text(&bad_rank, &mut dec_int),
        Err(CodecError::Text { .. })
    ));
    let bad_scope = txt_base.replace("(tier1-static)", "(tier3-wave-delay 70000 1)");
    assert!(matches!(
        decode_text(&bad_scope, &mut dec_int),
        Err(CodecError::Text { .. })
    ));
    let bad_plan_kind = txt_base.replace(")\n", "  (attached-plans (bogus #x00))\n)\n");
    assert!(decode_text(&bad_plan_kind, &mut dec_int).is_err());

    // Binary corrupt plan payload inside BINARY_FLAGS_PLANS.
    let mut m_t = build_sample_module(&mut int)?.0;
    m_t.theta_plans.push(sample_theta(&int));
    let mut b_t = encode_binary(&m_t, &int)?;
    let last = b_t.len() - 20;
    b_t[last] ^= 0xff;
    assert!(decode_binary(&b_t, &mut dec_int).is_err());

    let mut m_f = build_sample_module(&mut int)?.0;
    m_f.frame_plans.push(sample_frame_plan(&int)?);
    let mut b_f = encode_binary(&m_f, &int)?;
    let last_f = b_f.len() - 20;
    b_f[last_f] ^= 0xff;
    assert!(decode_binary(&b_f, &mut dec_int).is_err());

    let mut m_p = build_sample_module(&mut int)?.0;
    m_p.patch_plans.push(PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    ));
    let mut b_p = encode_binary(&m_p, &int)?;
    let last_p = b_p.len() - 10;
    b_p[last_p] ^= 0xff;
    assert!(decode_binary(&b_p, &mut dec_int).is_err());

    let mut m_s = build_sample_module(&mut int)?.0;
    m_s.splice_plans.push(SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    ));
    let mut b_s = encode_binary(&m_s, &int)?;
    let last_s = b_s.len() - 10;
    b_s[last_s] ^= 0xff;
    assert!(decode_binary(&b_s, &mut dec_int).is_err());

    // Corrupt stream_plan inside BINARY_FLAGS_PLANS and rich EdgeFact/Const truncation sweep.
    let mut m_st = build_sample_module(&mut int)?.0;
    m_st.stream_plans.push(sample_stream_plan());
    let mut b_st = encode_binary(&m_st, &int)?;
    let last_st = b_st.len() - 5;
    b_st[last_st] ^= 0xff;
    assert!(decode_binary(&b_st, &mut dec_int).is_err());

    let mut rich_b = ModuleBuilder::new();
    let rich_f = int.intern("rich_trunc");
    let rich_fact = EdgeFact::typed(ZirType::Int)
        .with_domain(DomainSummary {
            interval: Some(IntInterval::closed(
                zed_num::Int::from(0),
                zed_num::Int::from(10),
            )),
            congruence: Congruence::new(zed_num::Int::from(1), zed_num::Int::from(2)),
            finite_set: Some(vec![zed_num::Int::from(1), zed_num::Int::from(3)]),
            is_bottom: false,
        })
        .with_alias(AliasClass::Region(RegionId(0)))
        .with_purity(Purity::ReadOnly)
        .with_cost(CostHint::Bounded {
            work: 5,
            alloc_bytes: 16,
        })
        .with_fact_addr(FactAddress(Digest::from_bytes([3u8; 32])));
    let (rfid, rreg, rparams) =
        rich_b.begin_function(rich_f, &[ParamSpec::new(rich_fact)], true, sp)?;
    let _ = rich_b.emit_const(
        rreg,
        ConstVal::Str("hello".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let _ = rich_b.emit_const(
        rreg,
        ConstVal::Bytes(vec![1, 2, 3]),
        EdgeFact::typed(ZirType::Bytes),
        sp,
    )?;
    rich_b.set_region_results(rreg, &[rparams[0]])?;
    rich_b.set_entry(rfid);
    let rich_mod = rich_b.finish();
    let rich_bin = encode_binary(&rich_mod, &int)?;
    for cut in 0..rich_bin.len() {
        assert!(decode_binary(&rich_bin[..cut], &mut dec_int).is_err());
    }
    Ok(())
}
