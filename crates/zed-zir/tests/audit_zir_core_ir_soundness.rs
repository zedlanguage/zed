//! Adversarial soundness, security, codec-fuzz, and tier-matrix audit tests for
//! `crates/zed-zir` Core IR, Builder, Contification, Intrinsics/Tiers, and DDG
//! (Slice C).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::intrinsics::{IntrinsicId, cpu_feat};
use zed_zir::intrinsics_tiers::{CpuTierSpec, TargetArch, TierVariantEntry, required_feature_mask};
use zed_zir::{
    ApplyTarget, ConstVal, ContifyDecision, ContifySkipReason, DdgEdgeRank, EdgeFact, FuncId,
    IntervalLoweringPlan, ModuleBuilder, NodeKind, OrderTag, ParamSpec, PrimOp, RegionKind,
    StreamEffect, StreamMapOp, StreamPlan, StreamStage, StreamStageId, StreamStageKind,
    TestIntervalSetSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaStepCountSpec,
    ValueDdgRank, ValueId, VersionRank, WaveScopeDepth, ZirEdgeInvertibility, ZirError,
    ZirInterval, ZirModule, ZirType, analyze_contification, compute_theta_plan_digest,
    contify_module, decode_binary, decode_dag_schedule_plan, decode_frame_window_plan,
    decode_par_fork_plan, decode_stream_plan, decode_text, decode_theta_plan, encode_binary,
    encode_stream_plan, encode_text, encode_theta_plan, plan_module_rc, validate_module,
    verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn fn_int_to_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn build_deep_tail_chain(n: usize) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = int_fact();
    let fn_f = fn_int_to_int();

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("deep_chain"),
        &[ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);
    b.record_cryptosafe(fid);
    b.record_intrinsic(fid, IntrinsicId::BitPopcount);

    let (base_r, bp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c1) = b.emit_const(base_r, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, sum) = b.emit_prim(base_r, PrimOp::Add, &[bp[0], c1], int_f.clone(), syn)?;
    b.set_region_results(base_r, &[sum])?;
    let (_, mut prev) = b.emit_lambda(r0, base_r, 1, 1, &[], fn_f.clone(), syn)?;

    for step in 1..n {
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(fn_f.clone())],
        )?;
        let (_, cs) = b.emit_const(
            lr,
            ConstVal::Int(Int::from(step as i64)),
            int_f.clone(),
            syn,
        )?;
        let (_, inc) = b.emit_prim(lr, PrimOp::Add, &[lp[0], cs], int_f.clone(), syn)?;
        let (_, out) = b.emit_apply(
            lr,
            ApplyTarget::Indirect,
            &[lp[1], inc],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(lr, &out)?;
        let (_, lv) = b.emit_lambda(r0, lr, 1, 1, &[prev], fn_f.clone(), syn)?;
        prev = lv;
    }

    let (_, call) = b.emit_apply(r0, ApplyTarget::Indirect, &[prev, ps[0]], &[int_f], syn)?;
    b.set_region_results(r0, &call)?;
    let mut m = b.finish();
    m.cpu_tiers = CpuTierSpec::parse_tier_list("multi", TargetArch::X86_64)
        .unwrap_or_else(|_| vec![CpuTierSpec::baseline(TargetArch::X86_64)]);
    m.tier_variants.push(TierVariantEntry {
        base_func: fid,
        tier_idx: 0,
        variant_func: fid,
    });
    Ok(m)
}

#[test]
fn contify_deep_chain_preserves_cryptosafe_intrinsics_tiers_and_rc() -> TestRes {
    let m = build_deep_tail_chain(512)?;
    validate_module(&m)?;

    let (rewritten, stats) = contify_module(&m)?;
    assert_eq!(stats.lambdas_inspected, 512);
    assert_eq!(stats.lambdas_contified, 512);
    assert!(
        rewritten
            .nodes
            .iter_enumerated()
            .all(|(_, n)| !matches!(n.kind, NodeKind::Lambda { .. })),
        "all 512 tail lambdas must be eliminated"
    );
    assert_eq!(rewritten.cryptosafe_funcs, vec![FuncId(0)]);
    assert_eq!(rewritten.intrinsics.len(), 1);
    assert_eq!(rewritten.intrinsics[0].id, IntrinsicId::BitPopcount);
    assert_eq!(rewritten.cpu_tiers.len(), 3);
    assert_eq!(rewritten.tier_variants.len(), 1);

    validate_module(&rewritten)?;
    let rc_plan = plan_module_rc(&rewritten)?;
    verify_rc_balance(&rewritten, &rc_plan)?;
    Ok(())
}

#[test]
fn contify_escaping_lambda_is_kept_soundly() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = int_fact();
    let fn_f = fn_int_to_int();

    let mut b = ModuleBuilder::new();
    let (fid, r0, _ps) = b.begin_function(interner.intern("esc"), &[], true, syn)?;
    b.set_entry(fid);

    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f)])?;
    b.set_region_results(lr, &[lp[0]])?;
    let (lam_node, lam_val) = b.emit_lambda(r0, lr, 1, 1, &[], fn_f, syn)?;
    b.set_region_results(r0, &[lam_val])?;
    let m = b.finish();
    validate_module(&m)?;

    let plan = analyze_contification(&m)?;
    assert_eq!(
        plan.decision(lam_node),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    let (rewritten, stats) = contify_module(&m)?;
    assert_eq!(stats.lambdas_contified, 0);
    assert!(
        rewritten
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Lambda { .. }))
    );
    validate_module(&rewritten)?;
    Ok(())
}

fn sample_theta_plan(interner: &Interner) -> ThetaLoopPlan {
    let mut plan = ThetaLoopPlan {
        kind: ThetaLoopKind::ForParallelFam,
        gen_vars: Vec::new(),
        step_locals: Vec::new(),
        stops: Vec::new(),
        checkpoints: Vec::new(),
        step_count: ThetaStepCountSpec::ExactConst(16),
        demanded_bound: Some(16),
        key_only_split: ThetaKeyOnlySplit::default(),
        has_step_index: false,
        wavefront: None,
        loop_debug_name: None,
        span: Span::synthetic(),
        digest: zed_hash::Digest::ZERO,
    };
    plan.digest = compute_theta_plan_digest(&plan, interner);
    plan
}

fn sample_stream_plan() -> StreamPlan {
    StreamPlan {
        stages: vec![
            StreamStage {
                id: StreamStageId(0),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                kind: StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
                effect: StreamEffect::Pure,
            },
            StreamStage {
                id: StreamStageId(1),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                kind: StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::Identity,
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
                effect: StreamEffect::Pure,
            },
        ],
        outputs: vec![StreamStageId(1)],
    }
}

#[test]
fn specialized_plan_binary_codecs_reject_truncation_tamper_and_oom_counts() -> TestRes {
    let mut interner = Interner::new();
    let theta = sample_theta_plan(&interner);
    let theta_bytes = encode_theta_plan(&theta, &interner);
    let decoded_theta = decode_theta_plan(&theta_bytes, &mut interner)?;
    assert_eq!(decoded_theta.digest, theta.digest);

    for cut in 0..theta_bytes.len() {
        assert!(decode_theta_plan(&theta_bytes[..cut], &mut interner).is_err());
    }
    let mut with_trail = theta_bytes.clone();
    with_trail.push(0xAA);
    assert!(decode_theta_plan(&with_trail, &mut interner).is_err());
    let mut tampered = theta_bytes;
    let last = tampered.len() - 1;
    tampered[last] ^= 0x01;
    assert!(decode_theta_plan(&tampered, &mut interner).is_err());

    let stream = sample_stream_plan();
    let stream_bytes = encode_stream_plan(&stream);
    let decoded_stream = decode_stream_plan(&stream_bytes)?;
    assert_eq!(decoded_stream.stages.len(), 2);
    for cut in 0..stream_bytes.len() {
        assert!(decode_stream_plan(&stream_bytes[..cut]).is_err());
    }
    let mut bad_stream = stream_bytes;
    if bad_stream.len() >= 10 {
        bad_stream[6..10].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(decode_stream_plan(&bad_stream).is_err());
    }

    let fuzz_inputs: &[&[u8]] = &[
        b"",
        b"Z",
        b"BAD!",
        b"ZTHP\x01\x00\xff\xff\xff\xff\xff\xff\xff\xff",
        b"ZFWP\x01\x00\xff\xff\xff\xff\xff\xff\xff\xff",
        b"ZPFK\x01\x00\xff\xff\xff\xff\xff\xff\xff\xff",
        b"ZDAG\x01\x00\xff\xff\xff\xff\xff\xff\xff\xff",
    ];
    for &inp in fuzz_inputs {
        assert!(decode_theta_plan(inp, &mut interner).is_err());
        assert!(decode_frame_window_plan(inp, &mut interner).is_err());
        assert!(decode_par_fork_plan(inp).is_err());
        assert!(decode_dag_schedule_plan(inp).is_err());
        assert!(decode_stream_plan(inp).is_err());
    }
    Ok(())
}

#[test]
fn ddg_ranks_and_attached_plans_roundtrip_bin_and_text_and_reject_corrupt() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, reg, params) = b.begin_function(
        interner.intern("ddg_rt"),
        &[ParamSpec::new(int_fact())],
        true,
        syn,
    )?;
    let (_, c1) = b.emit_const(reg, ConstVal::Int(Int::from(7)), int_fact(), syn)?;
    let (_, sum) = b.emit_prim(reg, PrimOp::Add, &[params[0], c1], int_fact(), syn)?;
    b.set_region_results(reg, &[sum])?;
    b.set_entry(fid);
    b.attach_theta_plan(sample_theta_plan(&interner));
    b.attach_stream_plan(sample_stream_plan());
    let mut m = b.finish();
    m.ddg_ranks.extend([
        ValueDdgRank::new(
            params[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        ),
        ValueDdgRank::new(c1, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(
            sum,
            Some(params[0]),
            DdgEdgeRank::Tier2VersionedRead { ver_epoch: 0 },
            VersionRank::new(0, 2),
        ),
    ]);
    validate_module(&m)?;

    let bin = encode_binary(&m, &interner)?;
    let mut interner_bin = Interner::new();
    let m_bin = decode_binary(&bin, &mut interner_bin)?;
    assert_eq!(m_bin.ddg_ranks.len(), 3);
    assert_eq!(m_bin.theta_plans.len(), 1);
    assert_eq!(m_bin.stream_plans.len(), 1);
    validate_module(&m_bin)?;

    let txt = encode_text(&m, &interner)?;
    let mut interner_txt = Interner::new();
    let m_txt = decode_text(&txt, &mut interner_txt)?;
    assert_eq!(m_txt.ddg_ranks.len(), 3);
    assert_eq!(m_txt.theta_plans.len(), 1);
    assert_eq!(m_txt.stream_plans.len(), 1);
    validate_module(&m_txt)?;

    let bad_rank_txt = txt.replace("(tier1-static)", "(tier99-bogus)");
    let mut i_err = Interner::new();
    assert!(decode_text(&bad_rank_txt, &mut i_err).is_err());

    let bad_plan_txt = txt.replace("(stream #x", "(bogus-plan #x");
    assert!(decode_text(&bad_plan_txt, &mut i_err).is_err());
    Ok(())
}

#[test]
fn ddg_rank_validator_enforces_fail_closed_invariants() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, reg, params) = b.begin_function(
        interner.intern("ddg_neg"),
        &[ParamSpec::new(int_fact())],
        true,
        syn,
    )?;
    b.set_region_results(reg, &[params[0]])?;
    b.set_entry(fid);
    let base = b.finish();

    let mut dup = base.clone();
    for step in 0..2 {
        dup.ddg_ranks.push(ValueDdgRank::new(
            params[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, step),
        ));
    }
    assert!(matches!(
        validate_module(&dup),
        Err(ZirError::InvalidDdgRank { .. })
    ));

    let bad_ranks = [
        ValueDdgRank::new(
            params[0],
            Some(params[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(
            params[0],
            None,
            DdgEdgeRank::Tier3GenLag {
                min_lag: 0,
                max_window: 4,
            },
            VersionRank::new(0, 0),
        ),
        ValueDdgRank::new(
            params[0],
            None,
            DdgEdgeRank::Tier3WaveDelay {
                delta_scope: 1,
                min_delay: 0,
            },
            VersionRank::new(0, 0),
        ),
    ];
    for rank in bad_ranks {
        let mut m = base.clone();
        m.ddg_ranks.push(rank);
        assert!(matches!(
            validate_module(&m),
            Err(ZirError::InvalidDdgRank { .. })
        ));
    }
    Ok(())
}

#[test]
fn cpu_tier_matrix_exhaustive_gating_and_negative_controls() -> TestRes {
    let all_arches = [
        TargetArch::X86_64,
        TargetArch::Aarch64,
        TargetArch::ArmSoftfp,
        TargetArch::Wasm32,
        TargetArch::Riscv64,
    ];

    for arch in all_arches {
        let multi = CpuTierSpec::parse_tier_list("multi", arch)?;
        assert!(multi.len() >= 2);
        assert_eq!(multi[0], CpuTierSpec::baseline(arch));
        let dedup = CpuTierSpec::parse_tier_list("baseline, baseline", arch)?;
        assert_eq!(dedup.len(), 1);
    }

    let v_base = CpuTierSpec::from_name("baseline", TargetArch::X86_64)?;
    let v2p = CpuTierSpec::from_name("v2+", TargetArch::X86_64)?;
    let v3 = CpuTierSpec::from_name("v3", TargetArch::X86_64)?;
    let v3p = CpuTierSpec::from_name("v3+", TargetArch::X86_64)?;
    let v4 = CpuTierSpec::from_name("v4", TargetArch::X86_64)?;
    let v4p = CpuTierSpec::from_name("v4+", TargetArch::X86_64)?;
    assert_eq!(v_base.req_mask & v2p.req_mask, v_base.req_mask);
    assert_eq!(v3.req_mask & v3p.req_mask, v3.req_mask);
    assert_eq!(v3.req_mask & v4.req_mask, v3.req_mask);
    assert_eq!(v3p.req_mask & v4p.req_mask, v3p.req_mask);
    assert_eq!(v4.vector_width_bits, 256);
    assert_eq!(v4p.vector_width_bits, 512);

    assert!(CpuTierSpec::from_name("v4+", TargetArch::Aarch64).is_err());
    assert!(CpuTierSpec::from_name("sve2", TargetArch::X86_64).is_err());
    assert!(CpuTierSpec::from_name("simd128", TargetArch::Riscv64).is_err());
    assert!(CpuTierSpec::from_name("rv64gc_zbb_zkt", TargetArch::Wasm32).is_err());
    assert!(CpuTierSpec::from_name("vfpv4-neon", TargetArch::Aarch64).is_err());

    for arch in all_arches {
        let max_host = CpuTierSpec::from_host_mask(arch, u64::MAX);
        assert!(max_host.ct_dit_active);
        let no_dit = CpuTierSpec::from_host_mask(arch, cpu_feat::SSE2);
        assert!(!no_dit.ct_dit_active);
        for &id in IntrinsicId::ALL {
            let req = required_feature_mask(arch, id);
            if req == u64::MAX {
                assert!(!max_host.supports_intrinsic(id));
            } else {
                assert!(max_host.supports_intrinsic(id));
            }
        }
    }
    Ok(())
}

#[test]
fn intrinsics_metadata_validation_and_interval_plan_edges() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, reg, _) = b.begin_function(interner.intern("meta_fn"), &[], true, syn)?;
    let (_, c0) = b.emit_const(reg, ConstVal::Int(Int::from(0)), int_fact(), syn)?;
    b.set_region_results(reg, &[c0])?;
    b.set_entry(fid);
    assert!(matches!(
        b.set_fact(ValueId(999), int_fact()),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    let base = b.finish();
    let mut bad_tier = base.clone();
    bad_tier.tier_variants.push(TierVariantEntry {
        base_func: fid,
        tier_idx: 2,
        variant_func: fid,
    });
    assert!(matches!(
        validate_module(&bad_tier),
        Err(ZirError::InvalidAttachedPlan {
            kind: "tier_variant",
            ..
        })
    ));

    let mut bad_cs = base;
    bad_cs.cryptosafe_funcs.push(FuncId(42));
    assert!(matches!(
        validate_module(&bad_cs),
        Err(ZirError::FuncOutOfBounds { .. })
    ));

    assert!(matches!(
        TestIntervalSetSpec::new(vec![], false).classify_strategy(),
        IntervalLoweringPlan::Trivial(false)
    ));
    assert!(matches!(
        TestIntervalSetSpec::new(
            vec![ZirInterval::new(i64::MIN, i64::MAX).ok_or("bad interval")?],
            false
        )
        .classify_strategy(),
        IntervalLoweringPlan::Trivial(true)
    ));
    assert!(matches!(
        TestIntervalSetSpec::new(vec![ZirInterval::new(0, 10).ok_or("bad interval")?], false)
            .classify_strategy(),
        IntervalLoweringPlan::Bitmask64 { .. }
    ));
    Ok(())
}
