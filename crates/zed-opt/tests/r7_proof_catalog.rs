//! Exhaustive unit, soundness, fail-closed boundary, safe niche unboxing, and
//! `DdgEdgeRank` / `TraceOrderCert` unlock tests for `R7-00/zed-trivial-proofs`
//! (`crates/zed-opt/src/proof_catalog`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::proof_catalog::{
    ALL_OPTIMIZATION_UNLOCKS, CANON_F64_NAN_BITS, DDG_UNLOCK_DIGEST_DOMAIN, DdgUnlockError,
    MAX_NICHED_PTR_ATOMS, NicheContext, NicheKind, OPTIMIZATION_UNLOCK_COUNT,
    PROOF_CATALOG_DIGEST_DOMAIN, StaticProofSource, all_passes_backed_by_proofs,
    all_strategy_eliminated_and_simplified_covered, analyze_ddg_proof_unlocks,
    analyze_ddg_proof_unlocks_bound, classify_niche_unboxing, has_proof_unlock_for_pass,
    proof_catalog_digest, unlock_entry, unlocks_for_classical_pass,
};
use zed_opt::strategy::{
    ClassicalPassId, passes_eliminated_by_zed, passes_rejected_for_soundness,
    passes_simplified_by_zed,
};
use zed_span::Span;
use zed_verify::{
    DisjointWriteWitness, GenLagWitness, GenPlanRef, HyperplaneWitness, TraceOrderCert,
};
use zed_zir::{
    Congruence, ConstVal, DdgEdgeRank, DomainSummary, EdgeFact, EmptyLevelPolicy, FrameAccessKind,
    FrameAccessSite, FrameBoundsProof, FrameVarWindowSpec, FrameWindowPlan, IntInterval,
    LineageTransform, ModuleBuilder, NodeId, NodeRemapInfo, ParamSpec, Purity, RegionId,
    RegionKind, RemapMoveKind, ThetaRetentionSpec, ThetaStepCountSpec, ValueDdgRank, ValueId,
    VersionRank, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_atom(raw: u32) -> ZirType {
    ZirType::Atom(Some(SymId(raw)))
}

#[test]
fn proof_catalog_completeness_and_strategy_backlinks() -> TestRes {
    const {
        assert!(OPTIMIZATION_UNLOCK_COUNT == 18);
        assert!(!PROOF_CATALOG_DIGEST_DOMAIN.is_empty());
        assert!(!DDG_UNLOCK_DIGEST_DOMAIN.is_empty());
        assert!(MAX_NICHED_PTR_ATOMS == 7);
        assert!(CANON_F64_NAN_BITS == 0x7ff8_0000_0000_0000);
        assert!(all_strategy_eliminated_and_simplified_covered());
    }
    assert_eq!(ALL_OPTIMIZATION_UNLOCKS.len(), OPTIMIZATION_UNLOCK_COUNT);
    assert_eq!(StaticProofSource::ALL.len(), 9);

    let mut source_hits = [0usize; 9];
    for (idx, &id) in ALL_OPTIMIZATION_UNLOCKS.iter().enumerate() {
        assert_eq!(id.index(), idx);
        let e = unlock_entry(id);
        assert_eq!(e.id, id);
        assert!(!e.name.is_empty());
        assert!(!e.summary.is_empty());
        assert!(!e.linked_classical_passes.is_empty());
        assert!(!e.zed_cost.exceeds_nlogn());
        source_hits[(e.primary_proof.tag() - 1) as usize] += 1;
        for &sup in e.supporting_proofs {
            source_hits[(sup.tag() - 1) as usize] += 1;
        }
    }
    assert!(source_hits.iter().all(|&c| c > 0));

    // Every eliminated & simplified pass in strategy is backed; FastMathReassoc is NOT.
    assert!(all_strategy_eliminated_and_simplified_covered());
    assert!(all_passes_backed_by_proofs(passes_eliminated_by_zed()));
    assert!(all_passes_backed_by_proofs(passes_simplified_by_zed()));
    assert!(!all_passes_backed_by_proofs(passes_rejected_for_soundness()));
    assert!(!has_proof_unlock_for_pass(ClassicalPassId::FastMathReassoc));
    assert!(unlocks_for_classical_pass(ClassicalPassId::FastMathReassoc).is_empty());
    assert!(
        !unlocks_for_classical_pass(ClassicalPassId::AliasAnalysisAndersenSteensgaard).is_empty()
    );
    assert!(!unlocks_for_classical_pass(ClassicalPassId::Mem2RegSroa).is_empty());

    let d1 = proof_catalog_digest();
    let d2 = proof_catalog_digest();
    assert_eq!(d1, d2);
    assert_ne!(d1, [0u8; 32]);
    Ok(())
}

#[test]
fn niche_unboxing_classifier_soundness_and_fail_closed_boundaries() -> TestRes {
    let default_ctx = NicheContext::default();

    // 1. NichedI64: int[0..=i64::MAX] | #a1 | #a2 | #a3 (with nested union + duplicate dedup).
    let nonneg_dom =
        DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(i64::MAX)));
    let u_int = ZirType::Union(vec![
        ZirType::Int,
        mk_atom(1),
        ZirType::Union(vec![mk_atom(2), mk_atom(1), mk_atom(3)]),
    ]);
    let p_i64 = classify_niche_unboxing(&u_int, Some(&nonneg_dom), default_ctx);
    assert_eq!(p_i64.kind, NicheKind::NichedI64 { bare_atom_count: 3 });
    assert_eq!(p_i64.kind.tag(), 1);
    assert_eq!(p_i64.register_bytes, 8);
    assert!(p_i64.tag_bits_eliminated && p_i64.skips_rc_on_sentinels);
    assert!(p_i64.abi_boundary_materializes_word);

    // NichedI64 via singleton congruence & finite_set.
    let cong_dom = DomainSummary {
        interval: None,
        congruence: Congruence::new(Int::from(42), Int::from(0)),
        finite_set: None,
        is_bottom: false,
    };
    let u_int_one = ZirType::Union(vec![ZirType::Int, mk_atom(10)]);
    assert_eq!(
        classify_niche_unboxing(&u_int_one, Some(&cong_dom), default_ctx).kind,
        NicheKind::NichedI64 { bare_atom_count: 1 }
    );
    let fset_dom = DomainSummary {
        interval: None,
        congruence: None,
        finite_set: Some(vec![Int::from(0), Int::from(7), Int::from(i64::MAX)]),
        is_bottom: false,
    };
    assert_eq!(
        classify_niche_unboxing(&u_int_one, Some(&fset_dom), default_ctx).kind,
        NicheKind::NichedI64 { bare_atom_count: 1 }
    );

    // NichedI64 fail-closed counterexamples: negative bound, BigInt > i64::MAX, unbounded,
    // missing domain, bottom, inverted interval, malformed congruence, negative finite_set.
    let neg_dom = DomainSummary::from_interval(IntInterval::closed(Int::from(-1), Int::from(100)));
    let big_dom =
        DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(u64::MAX)));
    let open_dom = DomainSummary::from_interval(IntInterval::at_least(Int::from(0)));
    let inv_dom = DomainSummary::from_interval(IntInterval::closed(Int::from(10), Int::from(5)));
    let bad_cong = DomainSummary {
        interval: Some(IntInterval::closed(Int::from(0), Int::from(10))),
        congruence: Some(Congruence {
            rem: Int::from(5),
            modulus: Int::from(3),
        }),
        finite_set: None,
        is_bottom: false,
    };
    let neg_fset = DomainSummary {
        interval: None,
        congruence: None,
        finite_set: Some(vec![Int::from(-1), Int::from(5)]),
        is_bottom: false,
    };
    // P1-1 regression: contradictory valid interval paired with empty finite_set fails closed.
    let empty_fset_contradiction = DomainSummary {
        interval: Some(IntInterval::closed(Int::from(0), Int::from(10))),
        congruence: None,
        finite_set: Some(vec![]),
        is_bottom: false,
    };
    for bad in [
        None,
        Some(&neg_dom),
        Some(&big_dom),
        Some(&open_dom),
        Some(&DomainSummary::bottom()),
        Some(&inv_dom),
        Some(&bad_cong),
        Some(&neg_fset),
        Some(&empty_fset_contradiction),
    ] {
        let p = classify_niche_unboxing(&u_int_one, bad, default_ctx);
        assert_eq!(p.kind, NicheKind::StandardWord);
        assert_eq!(p.register_bytes, 16);
        assert!(p.abi_boundary_materializes_word);
    }

    // 2. NichedPtr: HeapRc | #a_1..#a_k (1 <= k <= 7 passes; k == 8 fails closed).
    let mut ptr7_arms = vec![ZirType::Str];
    for a in 1..=7u32 {
        ptr7_arms.push(mk_atom(a));
    }
    let p_ptr7 = classify_niche_unboxing(&ZirType::Union(ptr7_arms.clone()), None, default_ctx);
    assert_eq!(p_ptr7.kind, NicheKind::NichedPtr { bare_atom_count: 7 });
    assert_eq!(p_ptr7.kind.tag(), 2);
    assert_eq!(p_ptr7.register_bytes, 8);
    assert!(p_ptr7.tag_bits_eliminated && p_ptr7.skips_rc_on_sentinels);
    assert!(p_ptr7.abi_boundary_materializes_word);

    ptr7_arms.push(mk_atom(8));
    let p_ptr8 = classify_niche_unboxing(&ZirType::Union(ptr7_arms), None, default_ctx);
    assert_eq!(p_ptr8.kind, NicheKind::StandardWord);

    // 3. NichedF64: requires non_nan_proved == true AND exactly 1 bare atom.
    let f64_one = ZirType::Union(vec![ZirType::F64, mk_atom(1)]);
    let f64_two = ZirType::Union(vec![ZirType::F64, mk_atom(1), mk_atom(2)]);
    let p_f64_unproved = classify_niche_unboxing(&f64_one, None, default_ctx);
    assert_eq!(p_f64_unproved.kind, NicheKind::StandardWord);
    let non_nan_ctx = NicheContext {
        non_nan_proved: true,
        sole_singleton_wrapper: false,
    };
    let p_f64_ok = classify_niche_unboxing(&f64_one, None, non_nan_ctx);
    assert_eq!(p_f64_ok.kind, NicheKind::NichedF64);
    assert_eq!(p_f64_ok.kind.tag(), 3);
    assert_eq!(p_f64_ok.register_bytes, 8);
    assert!(p_f64_ok.tag_bits_eliminated && p_f64_ok.abi_boundary_materializes_word);
    assert_eq!(
        classify_niche_unboxing(&f64_two, None, non_nan_ctx).kind,
        NicheKind::StandardWord
    );

    // 4. UnboxedSingleton: sole-constructor #tag(T) wrapper (A6).
    let sing_ctx = NicheContext {
        non_nan_proved: false,
        sole_singleton_wrapper: true,
    };
    let p_sing_i64 = classify_niche_unboxing(&ZirType::Int, Some(&nonneg_dom), sing_ctx);
    assert_eq!(p_sing_i64.kind, NicheKind::UnboxedSingleton);
    assert_eq!(p_sing_i64.kind.tag(), 4);
    assert_eq!(p_sing_i64.register_bytes, 8);
    assert!(p_sing_i64.tag_bits_eliminated && p_sing_i64.skips_rc_on_sentinels);

    let p_sing_big = classify_niche_unboxing(&ZirType::Int, None, sing_ctx);
    assert_eq!(p_sing_big.kind, NicheKind::UnboxedSingleton);
    assert_eq!(p_sing_big.register_bytes, 16);
    assert!(!p_sing_big.skips_rc_on_sentinels);

    let p_sing_str = classify_niche_unboxing(&ZirType::Str, None, sing_ctx);
    assert_eq!(p_sing_str.kind, NicheKind::UnboxedSingleton);
    assert_eq!(p_sing_str.register_bytes, 8);
    assert!(!p_sing_str.skips_rc_on_sentinels);
    assert_eq!(
        classify_niche_unboxing(&ZirType::Unknown, None, sing_ctx).kind,
        NicheKind::StandardWord
    );

    // 5. UnboxedScalar & fail-closed degenerate/overflow unions.
    let i64_full = DomainSummary::from_interval(IntInterval::closed(
        Int::from(i64::MIN),
        Int::from(i64::MAX),
    ));
    assert_eq!(
        classify_niche_unboxing(&ZirType::Bool, None, default_ctx).kind,
        NicheKind::UnboxedScalar
    );
    assert_eq!(NicheKind::UnboxedScalar.tag(), 5);
    assert_eq!(NicheKind::StandardWord.tag(), 6);
    assert_eq!(
        classify_niche_unboxing(&ZirType::Int, Some(&i64_full), default_ctx).kind,
        NicheKind::UnboxedScalar
    );
    assert_eq!(
        classify_niche_unboxing(&ZirType::Int, None, default_ctx).kind,
        NicheKind::StandardWord
    );
    assert_eq!(
        classify_niche_unboxing(&ZirType::Str, None, default_ctx).kind,
        NicheKind::StandardWord
    );
    assert_eq!(
        classify_niche_unboxing(
            &ZirType::Union(vec![mk_atom(1), mk_atom(2)]),
            None,
            default_ctx
        )
        .kind,
        NicheKind::UnboxedScalar
    );
    assert_eq!(
        classify_niche_unboxing(&ZirType::Union(vec![ZirType::Bool]), None, default_ctx).kind,
        NicheKind::UnboxedScalar
    );
    assert_eq!(
        classify_niche_unboxing(&ZirType::Union(vec![]), None, default_ctx).kind,
        NicheKind::StandardWord
    );
    assert_eq!(
        classify_niche_unboxing(
            &ZirType::Union(vec![ZirType::Str, ZirType::Atom(None)]),
            None,
            default_ctx
        )
        .kind,
        NicheKind::StandardWord
    );
    assert_eq!(
        classify_niche_unboxing(
            &ZirType::Union(vec![ZirType::Str, ZirType::Bytes, mk_atom(1)]),
            None,
            default_ctx
        )
        .kind,
        NicheKind::StandardWord
    );
    assert_eq!(
        classify_niche_unboxing(
            &ZirType::Union(vec![ZirType::Bool, mk_atom(1)]),
            None,
            default_ctx
        )
        .kind,
        NicheKind::StandardWord
    );
    let too_many: Vec<ZirType> = (0..35u32).map(mk_atom).collect();
    let too_many_plan = classify_niche_unboxing(&ZirType::Union(too_many), None, default_ctx);
    assert_eq!(too_many_plan.kind, NicheKind::UnboxedScalar);
    assert_eq!(too_many_plan.register_bytes, 8);
    let nested_overflow = ZirType::Union(vec![
        ZirType::Union((0..20u32).map(mk_atom).collect()),
        ZirType::Union((20..40u32).map(mk_atom).collect()),
    ]);
    let nested_plan = classify_niche_unboxing(&nested_overflow, None, default_ctx);
    assert_eq!(nested_plan.kind, NicheKind::UnboxedScalar);
    assert_eq!(nested_plan.register_bytes, 8);
    let exact_33_atoms = ZirType::Union(vec![
        ZirType::Union((0..31u32).map(mk_atom).collect()),
        ZirType::Union(vec![mk_atom(31), mk_atom(32)]),
    ]);
    let exact_33_plan = classify_niche_unboxing(&exact_33_atoms, None, default_ctx);
    assert_eq!(exact_33_plan.kind, NicheKind::UnboxedScalar);
    assert_eq!(exact_33_plan.register_bytes, 8);
    Ok(())
}

struct SampleDdgFixture {
    module: ZirModule,
    interner: Interner,
    region: RegionId,
    aff_region: RegionId,
    v_param: ValueId,
    v_aff: ValueId,
    v_swiz: ValueId,
    v_impure: ValueId,
    v_hp: ValueId,
    v_lag: ValueId,
    n_lag: NodeId,
}

fn emit_sample_theta(
    b: &mut ModuleBuilder,
    region: RegionId,
    init: ValueId,
    fact: EdgeFact,
) -> Result<(NodeId, ValueId, ValueId, ValueId), Box<dyn Error>> {
    let (body, body_params) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec {
            fact: fact.clone(),
            name: None,
        }],
    )?;
    let (_, cond) = b.emit_const(
        body,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    b.set_region_results(body, &[cond, body_params[0]])?;
    let (node, outs) = b.emit_theta(region, body, &[init], &[fact], Span::synthetic())?;
    Ok((node, outs[0], body_params[0], cond))
}

fn build_sample_ddg_module() -> Result<SampleDdgFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (region, params) = b.create_region(
        RegionKind::Function,
        &[ParamSpec {
            fact: EdgeFact::typed(ZirType::Int),
            name: None,
        }],
    )?;
    let v_param = params[0];
    let sp = Span::synthetic();
    let dr = |v, s, r, e, st| ValueDdgRank::new(v, s, r, VersionRank::new(e, st));
    let int_f = EdgeFact::typed(ZirType::Int);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let arr_init = b
        .emit_prim(region, zed_zir::PrimOp::ArrayMake, &[], arr_f.clone(), sp)?
        .1;
    let (aff_region, aff_params) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec {
            fact: arr_f.clone(),
            name: None,
        }],
    )?;
    let mut ranks = vec![
        dr(v_param, None, DdgEdgeRank::Tier1Static, 0, 1),
        dr(arr_init, None, DdgEdgeRank::Tier1Static, 0, 1),
        dr(
            aff_params[0],
            Some(arr_init),
            DdgEdgeRank::Tier1Static,
            0,
            2,
        ),
    ];
    let mut v_aff = aff_params[0];
    for k in 0..3u64 {
        let kv = b
            .emit_const(aff_region, ConstVal::Int(Int::from(k)), int_f.clone(), sp)?
            .1;
        ranks.push(dr(kv, None, DdgEdgeRank::Tier1Static, 0, 2));
        let prev = v_aff;
        v_aff = b
            .emit_prim(
                aff_region,
                zed_zir::PrimOp::ArraySet,
                &[prev, kv, kv],
                arr_f.clone(),
                sp,
            )?
            .1;
        let er = if k == 2 {
            DdgEdgeRank::Tier2DisjointWrite { witness_id: 1 }
        } else {
            DdgEdgeRank::Tier1Static
        };
        ranks.push(dr(v_aff, Some(prev), er, 0, k + 3));
    }
    let aff_cond = b
        .emit_const(
            aff_region,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?
        .1;
    b.set_region_results(aff_region, &[aff_cond, v_aff])?;
    b.emit_theta(region, aff_region, &[arr_init], &[arr_f], sp)?;
    let (n_aff_reindex, _) = b.emit_prim(
        region,
        zed_zir::PrimOp::Reindex,
        &[v_param, v_param],
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (n_swiz, v_swiz) = b.emit_prim(
        region,
        zed_zir::PrimOp::Reindex,
        &[v_param, v_param],
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, v_impure) = b.emit_const(
        region,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int).with_purity(Purity::Impure),
        Span::synthetic(),
    )?;
    let (_, v_hp, hp_bp, hp_cond) =
        emit_sample_theta(&mut b, region, v_param, EdgeFact::typed(ZirType::Int))?;
    let (n_lag, v_lag, lag_bp, lag_cond) =
        emit_sample_theta(&mut b, region, v_hp, EdgeFact::typed(ZirType::Int))?;
    b.set_region_results(region, &[v_lag])?;
    let fn_sym = interner.intern("kernel");
    let _ = b.add_function(fn_sym, region, true, Span::synthetic())?;
    let mut module = b.finish();

    // Attach one affine Entry-2 remap (is_affine == true) and one Entry-10 XOR swizzle (is_affine == false).
    module.remaps.push(NodeRemapInfo {
        node: n_aff_reindex,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::TuplePermute,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: Digest::ZERO,
            detail: ZirWitnessDetail::Permutation(vec![1, 0]),
            sub_witnesses: Vec::new(),
        }),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    module.remaps.push(NodeRemapInfo {
        node: n_swiz,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::BitSwizzleAffine,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: Digest::ZERO,
            detail: ZirWitnessDetail::BitSwizzle {
                width_bits: 2,
                basis_masks: vec![0b01, 0b11],
                inverse_masks: vec![0b01, 0b11],
                outer_affine: None,
            },
            sub_witnesses: Vec::new(),
        }),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    ranks.extend([
        dr(v_swiz, Some(v_param), DdgEdgeRank::Tier1Static, 0, 6),
        dr(v_impure, Some(v_param), DdgEdgeRank::Tier1Static, 0, 7),
        dr(hp_bp, Some(v_aff), DdgEdgeRank::Tier1Static, 0, 8),
        dr(hp_cond, None, DdgEdgeRank::Tier1Static, 0, 8),
        dr(
            v_hp,
            Some(hp_bp),
            DdgEdgeRank::Tier3Hyperplane { schedule_id: 7 },
            1,
            1,
        ),
        dr(lag_bp, Some(v_hp), DdgEdgeRank::Tier1Static, 1, 2),
        dr(lag_cond, None, DdgEdgeRank::Tier1Static, 1, 2),
        dr(
            v_lag,
            Some(lag_bp),
            DdgEdgeRank::Tier3GenLag {
                min_lag: 1,
                max_window: 4,
            },
            2,
            1,
        ),
    ]);
    module.ddg_ranks = ranks;

    // Attach a valid FrameWindowPlan with 3 zero-check proven lookbacks + 3 fail-closed guarded sites.
    module.frame_plans.push(FrameWindowPlan {
        vars: vec![
            FrameVarWindowSpec {
                slot: 0,
                ty: ZirType::Int,
                local: false,
                max_lookback: 4,
                retention: ThetaRetentionSpec::FixedRing(4),
                sentinel_depth: 4,
                may_carry_skipped_sentinel: false,
                debug_name: None,
            },
            FrameVarWindowSpec {
                slot: 1,
                ty: ZirType::Int,
                local: false,
                max_lookback: 4,
                retention: ThetaRetentionSpec::FullHistory,
                sentinel_depth: 0,
                may_carry_skipped_sentinel: false,
                debug_name: None,
            },
        ],
        step_count: ThetaStepCountSpec::ExactConst(16),
        demanded_bound: Some(4),
        has_break_checkpoints: false,
        access_sites: vec![
            FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::SliceLastK { k: 4 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 4,
                span: Span::synthetic(),
            },
            FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::DynamicLookback { max_window: 3 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 3,
                span: Span::synthetic(),
            },
            FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::RelativeLookback { dist: 2 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 2,
                span: Span::synthetic(),
            },
            // Structurally valid fail-closed guarded sites: RuntimeGuarded, FullHistory, AbsoluteIndex.
            FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::DynamicLookback { max_window: 2 },
                bounds: FrameBoundsProof::RuntimeGuarded,
                min_step_at_site: 0,
                span: Span::synthetic(),
            },
            FrameAccessSite {
                var_slot: 1,
                kind: FrameAccessKind::SliceLastK { k: 2 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 2,
                span: Span::synthetic(),
            },
            FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::AbsoluteIndex { gen_index: 1 },
                bounds: FrameBoundsProof::RuntimeGuarded,
                min_step_at_site: 2,
                span: Span::synthetic(),
            },
        ],
        digest: Digest::ZERO,
        span: Span::synthetic(),
    });

    Ok(SampleDdgFixture {
        module,
        interner,
        region,
        aff_region,
        v_param,
        v_aff,
        v_swiz,
        v_impure,
        v_hp,
        v_lag,
        n_lag,
    })
}

#[test]
fn ddg_proof_unlocks_vectorize_hyperplane_lookback_and_fail_closed() -> TestRes {
    let fix = build_sample_ddg_module()?;
    let (
        module,
        interner,
        region,
        aff_region,
        v_param,
        v_aff,
        v_swiz,
        v_impure,
        v_hp,
        v_lag,
        n_lag,
    ) = (
        &fix.module,
        &fix.interner,
        fix.region,
        fix.aff_region,
        fix.v_param,
        fix.v_aff,
        fix.v_swiz,
        fix.v_impure,
        fix.v_hp,
        fix.v_lag,
        fix.n_lag,
    );
    let mod_hash = alpha_hash_module(module, interner)?;
    let cert = TraceOrderCert::new_with_bindings(
        mod_hash,
        vec![DisjointWriteWitness {
            witness_id: 1,
            target_value: v_aff,
            region: aff_region,
            partition_keys: vec![0, 1, 2],
        }],
        vec![HyperplaneWitness {
            schedule_id: 7,
            target_value: v_hp,
            region,
            normal: vec![1, 1],
            deps: vec![vec![1, 0], vec![0, 1], vec![2, 1]],
        }],
        vec![GenLagWitness {
            target_value: v_lag,
            theta_node: n_lag,
            plan: GenPlanRef::FramePlan(0),
            var_slot: 0,
        }],
        Vec::new(),
        Vec::new(),
    );

    let rep = analyze_ddg_proof_unlocks_bound(module, &cert, interner)?;
    assert_eq!(rep.tier1_count, 14);
    assert_eq!(rep.tier2_count, 1);
    assert_eq!(rep.tier3_count, 2);
    assert!(rep.alias_free_vectorize_eligible);
    // v_param (Tier1) + v_aff (grounded Tier2DisjointWrite, affine) vectorize; v_swiz blocked; v_impure excluded.
    assert!(rep.vectorizable_values.contains(&v_param));
    assert!(rep.vectorizable_values.contains(&v_aff));
    assert!(!rep.vectorizable_values.contains(&v_swiz));
    assert!(!rep.vectorizable_values.contains(&v_impure));
    assert_eq!(rep.non_affine_swizzle_guards, 1);
    assert_eq!(rep.hyperplane_unlocks.len(), 1);
    assert_eq!(rep.hyperplane_unlocks[0].schedule_id, 7);
    assert_eq!(rep.hyperplane_unlocks[0].dimensions, 2);
    assert_eq!(rep.hyperplane_unlocks[0].min_wave_step, 1);
    assert_eq!(rep.bounded_lookback_unlocks.len(), 3);
    assert!(
        rep.bounded_lookback_unlocks
            .iter()
            .all(|u| u.zero_check_elided)
    );
    assert_eq!(rep.runtime_guarded_lookbacks, 3);
    assert_ne!(rep.report_digest, [0u8; 32]);

    // P0-2 regression: without cert, ungrounded Tier2DisjointWrite (v_aff) is NOT certified vectorizable!
    let rep_no_cert = analyze_ddg_proof_unlocks(module, None)?;
    assert!(rep_no_cert.vectorizable_values.contains(&v_param));
    assert!(!rep_no_cert.vectorizable_values.contains(&v_aff));
    assert!(rep_no_cert.hyperplane_unlocks.is_empty());
    assert_ne!(rep_no_cert.report_digest, rep.report_digest);

    // P1-1 regression: cross-module TraceOrderCert replay fails closed with ModuleAlphaHashMismatch.
    let wrong_mod_cert = TraceOrderCert::new(Digest::ZERO, Vec::new(), Vec::new(), Vec::new());
    assert_eq!(
        analyze_ddg_proof_unlocks_bound(module, &wrong_mod_cert, interner),
        Err(DdgUnlockError::ModuleAlphaHashMismatch {
            expected: mod_hash,
            actual: Digest::ZERO,
        })
    );

    // Fail-closed 1: tampered TraceOrderCert digest (both unbound and bound APIs).
    let mut bad_cert = cert.clone();
    bad_cert.cert_digest = Digest::from_bytes([0xAB; 32]);
    assert_eq!(
        analyze_ddg_proof_unlocks(module, Some(&bad_cert)),
        Err(DdgUnlockError::InvalidTraceCertDigest)
    );
    assert_eq!(
        analyze_ddg_proof_unlocks_bound(module, &bad_cert, interner),
        Err(DdgUnlockError::InvalidTraceCertDigest)
    );

    // P0-1 regression A: duplicate ValueId hiding a 2-cycle is rejected fail-closed!
    let mut dup_val = ZirModule::new();
    dup_val.ddg_ranks = vec![
        ValueDdgRank::new(
            ValueId(10),
            Some(ValueId(11)),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 3),
        ),
        ValueDdgRank::new(
            ValueId(11),
            Some(ValueId(10)),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
        ValueDdgRank::new(
            ValueId(10),
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
    ];
    assert_eq!(
        analyze_ddg_proof_unlocks(&dup_val, None),
        Err(DdgUnlockError::DuplicateDdgRankValue { value: ValueId(10) })
    );

    // P0-1 regression B: unranked Some(source) fails closed with UnrankedDdgSource.
    let mut unranked_src = ZirModule::new();
    unranked_src.ddg_ranks = vec![ValueDdgRank::new(
        ValueId(5),
        Some(ValueId(999)),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    )];
    assert_eq!(
        analyze_ddg_proof_unlocks(&unranked_src, None),
        Err(DdgUnlockError::UnrankedDdgSource {
            value: ValueId(5),
            source_val: ValueId(999),
        })
    );

    // P0-1 regression C: duplicate schedule_id in ddg_ranks AND in cert.hyperplane_witnesses.
    let mut dup_hp_mod = ZirModule::new();
    dup_hp_mod.ddg_ranks = vec![
        ValueDdgRank::new(
            ValueId(1),
            None,
            DdgEdgeRank::Tier3Hyperplane { schedule_id: 4 },
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(
            ValueId(2),
            None,
            DdgEdgeRank::Tier3Hyperplane { schedule_id: 4 },
            VersionRank::new(0, 2),
        ),
    ];
    assert_eq!(
        analyze_ddg_proof_unlocks(&dup_hp_mod, None),
        Err(DdgUnlockError::DuplicateHyperplaneSchedule { schedule_id: 4 })
    );
    let hp_w = HyperplaneWitness {
        schedule_id: 7,
        target_value: v_hp,
        region,
        normal: vec![1],
        deps: vec![vec![1]],
    };
    let dup_hp_cert =
        TraceOrderCert::new(mod_hash, Vec::new(), vec![hp_w.clone(), hp_w], Vec::new());
    assert_eq!(
        analyze_ddg_proof_unlocks(module, Some(&dup_hp_cert)),
        Err(DdgUnlockError::DuplicateHyperplaneSchedule { schedule_id: 7 })
    );

    // P0-1 & P0-2 regressions: duplicate/invalid DisjointWriteWitnesses fail closed.
    let dw_ok = DisjointWriteWitness {
        witness_id: 1,
        target_value: v_aff,
        region: aff_region,
        partition_keys: vec![0, 1],
    };
    let dup_dw_cert =
        TraceOrderCert::new(mod_hash, vec![dw_ok.clone(), dw_ok], Vec::new(), Vec::new());
    assert_eq!(
        analyze_ddg_proof_unlocks(module, Some(&dup_dw_cert)),
        Err(DdgUnlockError::DuplicateDisjointWitness { witness_id: 1 })
    );
    let bad_dw_cases = [
        DisjointWriteWitness {
            witness_id: 1,
            target_value: v_aff,
            region: RegionId(99),
            partition_keys: vec![0, 1],
        },
        DisjointWriteWitness {
            witness_id: 1,
            target_value: v_aff,
            region: aff_region,
            partition_keys: vec![0],
        },
        DisjointWriteWitness {
            witness_id: 1,
            target_value: v_aff,
            region: aff_region,
            partition_keys: vec![1, 1],
        },
        DisjointWriteWitness {
            witness_id: 1,
            target_value: v_aff,
            region: aff_region,
            partition_keys: vec![2, 1],
        },
    ];
    for dw in bad_dw_cases {
        let c = TraceOrderCert::new(mod_hash, vec![dw], Vec::new(), Vec::new());
        assert!(matches!(
            analyze_ddg_proof_unlocks(module, Some(&c)),
            Err(DdgUnlockError::InvalidDisjointWriteWitness { witness_id: 1, .. })
        ));
    }

    // Fail-closed 2: self-loop DDG cycle (scc_len == 1).
    let mut cyc1 = module.clone();
    cyc1.ddg_ranks.push(ValueDdgRank::new(
        ValueId(99),
        Some(ValueId(99)),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    ));
    assert_eq!(
        analyze_ddg_proof_unlocks(&cyc1, None),
        Err(DdgUnlockError::DdgRankCycleDetected {
            scc_len: 1,
            sample_value: ValueId(99),
        })
    );

    // Fail-closed 3: multi-node DDG cycle (scc_len == 2, detected via zed_ds::tarjan_scc).
    let mut cyc2 = ZirModule::new();
    cyc2.ddg_ranks = vec![
        ValueDdgRank::new(
            ValueId(10),
            Some(ValueId(11)),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(
            ValueId(11),
            Some(ValueId(10)),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
    ];
    assert_eq!(
        analyze_ddg_proof_unlocks(&cyc2, None),
        Err(DdgUnlockError::DdgRankCycleDetected {
            scc_len: 2,
            sample_value: ValueId(10),
        })
    );

    // Fail-closed 4: acyclic non-monotone VersionRank.
    let mut bad_rank = ZirModule::new();
    bad_rank.ddg_ranks = vec![
        ValueDdgRank::new(
            ValueId(1),
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 5),
        ),
        ValueDdgRank::new(
            ValueId(2),
            Some(ValueId(1)),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 5),
        ),
    ];
    assert_eq!(
        analyze_ddg_proof_unlocks(&bad_rank, None),
        Err(DdgUnlockError::NonMonotoneVersionRank {
            value: ValueId(2),
            source_val: ValueId(1),
        })
    );

    // Fail-closed 5: all 6 InvalidHyperplaneSchedule cases.
    let bad_hp_cases = [
        HyperplaneWitness {
            schedule_id: 7,
            target_value: v_hp,
            region: RegionId(99),
            normal: vec![1],
            deps: vec![vec![1]],
        },
        HyperplaneWitness {
            schedule_id: 7,
            target_value: v_hp,
            region,
            normal: vec![],
            deps: vec![vec![]],
        },
        HyperplaneWitness {
            schedule_id: 7,
            target_value: v_hp,
            region,
            normal: vec![1],
            deps: vec![],
        },
        HyperplaneWitness {
            schedule_id: 7,
            target_value: v_hp,
            region,
            normal: vec![1, 1],
            deps: vec![vec![1]],
        },
        HyperplaneWitness {
            schedule_id: 7,
            target_value: v_hp,
            region,
            normal: vec![1, -1],
            deps: vec![vec![1, 1]],
        },
        HyperplaneWitness {
            schedule_id: 7,
            target_value: v_hp,
            region,
            normal: vec![i64::MIN, i64::MIN],
            deps: vec![vec![i64::MIN, i64::MIN]],
        },
    ];
    for hp in bad_hp_cases {
        let c = TraceOrderCert::new(mod_hash, Vec::new(), vec![hp], Vec::new());
        assert!(matches!(
            analyze_ddg_proof_unlocks(module, Some(&c)),
            Err(DdgUnlockError::InvalidHyperplaneSchedule { schedule_id: 7, .. })
        ));
    }
    Ok(())
}
