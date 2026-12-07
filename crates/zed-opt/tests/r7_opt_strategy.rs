//! Exhaustive unit, complexity-floor, 4-mode pipeline, and cross-catalog
//! consistency tests for `R7-00/zed-opt-strategy` (`crates/zed-opt/src/strategy`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_opt::proof_catalog::{ALL_OPTIMIZATION_UNLOCKS, unlock_entry};
use zed_opt::strategy::{
    ALL_OPT_STAGES, AlgebraicRewriteKind, CANONICAL_OPT_COMPLEXITY_FLOOR, ComplexityFloorError,
    ComplexityFloorSpec, MAX_COLLECTION_LOG2, OPT_STAGE_COUNT, OPT_STRATEGY_CATALOG_DOMAIN,
    OPT_STRATEGY_PLAN_DOMAIN, OptStageId, OptStrategyError, OptStrategyMode, PassComplexity,
    opt_pipeline_for_mode, opt_stage_descriptor, opt_strategy_digest, pass_entry,
    r7_egraph_speed_pipeline, r9_pure_zed_pipeline, validate_complexity_floor,
    validate_complexity_floor_canonical, validate_opt_strategy_plan, zed_cryptosafe_opt_pipeline,
    zed_debug_opt_pipeline,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn opt_strategy_four_modes_and_cross_catalog_links() -> TestRes {
    const {
        assert!(OPT_STAGE_COUNT == 16);
        assert!(MAX_COLLECTION_LOG2 == 48);
        assert!(!OPT_STRATEGY_CATALOG_DOMAIN.is_empty());
        assert!(!OPT_STRATEGY_PLAN_DOMAIN.is_empty());
    }
    assert_eq!(ALL_OPT_STAGES.len(), OPT_STAGE_COUNT);
    assert_eq!(OptStrategyMode::ALL.len(), 4);

    let mut seen_bits = 0u32;
    let mut covered_unlocks = 0u32;
    for (idx, &stage) in ALL_OPT_STAGES.iter().enumerate() {
        assert_eq!(stage.index(), idx);
        let b = stage.bit();
        assert_eq!(seen_bits & b, 0);
        seen_bits |= b;

        let d = opt_stage_descriptor(stage);
        assert_eq!(d.id, stage);
        assert!(!d.name.is_empty());
        assert!(!d.complexity.exceeds_nlogn());
        assert!(!d.linked_classical_passes.is_empty());
        assert!(!d.linked_proof_unlocks.is_empty());
        for &cp in d.linked_classical_passes {
            assert_eq!(pass_entry(cp).id, cp);
        }
        for &pu in d.linked_proof_unlocks {
            assert_eq!(unlock_entry(pu).id, pu);
            covered_unlocks |= 1u32 << (pu.index() as u32);
        }
    }
    // Every static OptimizationUnlockId in ALL_OPTIMIZATION_UNLOCKS is linked by >= 1 OptStageId.
    let expected_unlocks = (1u32 << (ALL_OPTIMIZATION_UNLOCKS.len() as u32)) - 1;
    assert_eq!(covered_unlocks, expected_unlocks);

    // Validate all 4 canonical mode pipelines with realistic verified algebraic proposals.
    let valid_proposals = [
        AlgebraicRewriteKind::SemiringClosure {
            scc_dim: 8,
            max_scc_dim: 64,
            has_additive_inverse: false,
        },
        AlgebraicRewriteKind::StrictIeeeMatmul,
        AlgebraicRewriteKind::FastBilinearMatmul {
            exact_ring: true,
            has_bilinear_cert: true,
            has_equivalent_crossover: true,
            has_approx_and_fptaylor: false,
            log2_crossover: 10,
        },
        AlgebraicRewriteKind::ExactNttCrtConvolution {
            n_log2: 20,
            exact_int_or_rat: true,
            crt_modulus_bits_sufficient: true,
        },
        AlgebraicRewriteKind::HongKungCacheBlocking {
            tile_dim: 64,
            is_affine_or_exact_swizzle: true,
        },
        AlgebraicRewriteKind::GalacticAsymptoticCrossover { log2_crossover: 12 },
    ];

    let mut digests = Vec::new();
    for mode in OptStrategyMode::ALL {
        let pipe = opt_pipeline_for_mode(mode);
        let cert = validate_opt_strategy_plan(mode, pipe, &valid_proposals)?;
        assert_eq!(cert.mode, mode);
        assert_eq!(cert.stages.len(), pipe.len());
        assert_eq!(cert.verified_proposals, valid_proposals.len());
        assert!(!cert.max_complexity.exceeds_nlogn());
        assert_eq!(
            cert.stages.last().copied(),
            Some(OptStageId::ZedVerifyCertEmit)
        );
        digests.push(cert.plan_digest);
    }

    // All 4 modes produce pairwise distinct digests.
    for i in 0..digests.len() {
        for j in (i + 1)..digests.len() {
            assert_ne!(digests[i], digests[j]);
        }
    }

    // R9 pure-Zed pipeline is strictly more compact than R7 speed; Debug is smallest;
    // Cryptosafe omits ParFork and SpeculativeSelect completely.
    assert!(r9_pure_zed_pipeline().len() < r7_egraph_speed_pipeline().len());
    assert!(zed_debug_opt_pipeline().len() < r9_pure_zed_pipeline().len());
    assert!(!zed_cryptosafe_opt_pipeline().contains(&OptStageId::BoundaryUnswitchTiling));
    assert!(zed_cryptosafe_opt_pipeline().contains(&OptStageId::FastDivInvariantHoist));
    assert!(!zed_cryptosafe_opt_pipeline().contains(&OptStageId::ParForkAndDagSchedulePlan));
    assert!(!zed_cryptosafe_opt_pipeline().contains(&OptStageId::SpeculativeSelectPlan));

    // Deterministic catalog digest stability.
    let d1 = opt_strategy_digest();
    let d2 = opt_strategy_digest();
    assert_eq!(d1, d2);
    assert_ne!(d1, [0u8; 32]);
    Ok(())
}

#[test]
fn complexity_floor_policy_and_strategy_fail_closed_rejections() -> TestRes {
    // 1. Kerr Omega(n^3) semiring floor: ringless exceeds cap -> rejected; ring with inverse -> ok; cap 0 -> rejected.
    assert_eq!(
        validate_complexity_floor_canonical(AlgebraicRewriteKind::SemiringClosure {
            scc_dim: 65,
            max_scc_dim: 64,
            has_additive_inverse: false,
        }),
        Err(ComplexityFloorError::KerrSemiringSccExceeded {
            scc_dim: 65,
            max_scc_dim: 64,
        })
    );
    assert!(
        validate_complexity_floor_canonical(AlgebraicRewriteKind::SemiringClosure {
            scc_dim: 128,
            max_scc_dim: 64,
            has_additive_inverse: true,
        })
        .is_ok()
    );
    assert_eq!(
        validate_complexity_floor_canonical(AlgebraicRewriteKind::SemiringClosure {
            scc_dim: 1,
            max_scc_dim: 0,
            has_additive_inverse: false,
        }),
        Err(ComplexityFloorError::InvalidKerrCap)
    );

    // 2. Fast bilinear matmul: requires BilinearCert, bound <= 2^48, @equivalent (ring) or @approx+FPTaylor (float).
    assert_eq!(
        validate_complexity_floor_canonical(AlgebraicRewriteKind::FastBilinearMatmul {
            exact_ring: true,
            has_bilinear_cert: false,
            has_equivalent_crossover: true,
            has_approx_and_fptaylor: false,
            log2_crossover: 8,
        }),
        Err(ComplexityFloorError::MissingBilinearCert)
    );
    assert_eq!(
        validate_complexity_floor_canonical(AlgebraicRewriteKind::FastBilinearMatmul {
            exact_ring: true,
            has_bilinear_cert: true,
            has_equivalent_crossover: false,
            has_approx_and_fptaylor: false,
            log2_crossover: 8,
        }),
        Err(ComplexityFloorError::MissingExactRingEquivalentCrossover)
    );
    assert_eq!(
        validate_complexity_floor_canonical(AlgebraicRewriteKind::FastBilinearMatmul {
            exact_ring: false,
            has_bilinear_cert: true,
            has_equivalent_crossover: false,
            has_approx_and_fptaylor: false,
            log2_crossover: 8,
        }),
        Err(ComplexityFloorError::StrictIeeeMatmulForbiddenWithoutApproxAndFpTaylor)
    );
    assert!(
        validate_complexity_floor_canonical(AlgebraicRewriteKind::FastBilinearMatmul {
            exact_ring: false,
            has_bilinear_cert: true,
            has_equivalent_crossover: false,
            has_approx_and_fptaylor: true,
            log2_crossover: 8,
        })
        .is_ok()
    );
    assert_eq!(
        validate_complexity_floor_canonical(AlgebraicRewriteKind::FastBilinearMatmul {
            exact_ring: true,
            has_bilinear_cert: true,
            has_equivalent_crossover: true,
            has_approx_and_fptaylor: false,
            log2_crossover: 49,
        }),
        Err(
            ComplexityFloorError::GalacticCrossoverExceedsCollectionBound {
                log2_crossover: 49,
                max_collection_log2: 48,
            }
        )
    );

    // Tighter custom bound clamps below 48; looser custom bound (>48) NEVER bypasses 48.
    let tight = ComplexityFloorSpec {
        max_collection_log2: 32,
        ..CANONICAL_OPT_COMPLEXITY_FLOOR
    };
    let loose = ComplexityFloorSpec {
        max_collection_log2: 64,
        forbid_galactic_crossover_above_bound: false,
        ..CANONICAL_OPT_COMPLEXITY_FLOOR
    };
    assert_eq!(
        validate_complexity_floor(
            &tight,
            AlgebraicRewriteKind::GalacticAsymptoticCrossover { log2_crossover: 33 }
        ),
        Err(
            ComplexityFloorError::GalacticCrossoverExceedsCollectionBound {
                log2_crossover: 33,
                max_collection_log2: 32,
            }
        )
    );
    assert_eq!(
        validate_complexity_floor(
            &loose,
            AlgebraicRewriteKind::GalacticAsymptoticCrossover { log2_crossover: 49 }
        ),
        Err(
            ComplexityFloorError::GalacticCrossoverExceedsCollectionBound {
                log2_crossover: 49,
                max_collection_log2: 48,
            }
        )
    );
    // Even if forbid_galactic_crossover_above_bound is flipped false, FastBilinearMatmul still rejects > 2^48.
    assert_eq!(
        validate_complexity_floor(
            &loose,
            AlgebraicRewriteKind::FastBilinearMatmul {
                exact_ring: true,
                has_bilinear_cert: true,
                has_equivalent_crossover: true,
                has_approx_and_fptaylor: false,
                log2_crossover: 49,
            }
        ),
        Err(
            ComplexityFloorError::GalacticCrossoverExceedsCollectionBound {
                log2_crossover: 49,
                max_collection_log2: 48,
            }
        )
    );

    // 3. NTT + CRT convolution & Hong-Kung cache blocking fail-closed checks.
    for bad_ntt in [
        AlgebraicRewriteKind::ExactNttCrtConvolution {
            n_log2: 16,
            exact_int_or_rat: false,
            crt_modulus_bits_sufficient: true,
        },
        AlgebraicRewriteKind::ExactNttCrtConvolution {
            n_log2: 16,
            exact_int_or_rat: true,
            crt_modulus_bits_sufficient: false,
        },
        AlgebraicRewriteKind::ExactNttCrtConvolution {
            n_log2: 49,
            exact_int_or_rat: true,
            crt_modulus_bits_sufficient: true,
        },
    ] {
        assert!(matches!(
            validate_complexity_floor_canonical(bad_ntt),
            Err(ComplexityFloorError::InvalidNttCrtConvolution { .. })
        ));
    }
    for bad_tile in [
        AlgebraicRewriteKind::HongKungCacheBlocking {
            tile_dim: 0,
            is_affine_or_exact_swizzle: true,
        },
        AlgebraicRewriteKind::HongKungCacheBlocking {
            tile_dim: 32,
            is_affine_or_exact_swizzle: false,
        },
    ] {
        assert!(matches!(
            validate_complexity_floor_canonical(bad_tile),
            Err(ComplexityFloorError::InvalidCacheBlockingTile { .. })
        ));
    }

    // 4. Hard prohibitions: tensor-rank search & border-rank degeneration.
    assert_eq!(
        validate_complexity_floor_canonical(AlgebraicRewriteKind::CompileTimeTensorRankSearch),
        Err(ComplexityFloorError::ForbiddenTensorRankSearch)
    );
    assert_eq!(
        validate_complexity_floor_canonical(AlgebraicRewriteKind::BorderRankDegeneration),
        Err(ComplexityFloorError::ForbiddenBorderRankDegeneration)
    );

    // 5. Strategy plan fail-closed errors.
    assert_eq!(
        validate_opt_strategy_plan(OptStrategyMode::R7EGraphSpeed, &[], &[]),
        Err(OptStrategyError::EmptyPlan)
    );
    assert_eq!(
        validate_opt_strategy_plan(
            OptStrategyMode::Debug,
            &[
                OptStageId::Tier1LinearCanonicalizer,
                OptStageId::WeldBuilderFusion,
                OptStageId::ZedVerifyCertEmit,
            ],
            &[]
        ),
        Err(OptStrategyError::DebugUnsafeStage {
            index: 1,
            stage: OptStageId::WeldBuilderFusion,
        })
    );
    assert_eq!(
        validate_opt_strategy_plan(
            OptStrategyMode::Cryptosafe,
            &[
                OptStageId::Tier1LinearCanonicalizer,
                OptStageId::TrapAndBoundsElision,
                OptStageId::ParForkAndDagSchedulePlan,
                OptStageId::ZedVerifyCertEmit,
            ],
            &[]
        ),
        Err(OptStrategyError::CryptosafeUnsafeStage {
            index: 2,
            stage: OptStageId::ParForkAndDagSchedulePlan,
        })
    );
    assert_eq!(
        validate_opt_strategy_plan(
            OptStrategyMode::R7EGraphSpeed,
            &[
                OptStageId::Tier1LinearCanonicalizer,
                OptStageId::ZedVerifyCertEmit,
                OptStageId::WeldBuilderFusion,
            ],
            &[]
        ),
        Err(OptStrategyError::IllegalPhaseOrder {
            index: 2,
            prev: OptStageId::ZedVerifyCertEmit,
            next: OptStageId::WeldBuilderFusion,
        })
    );
    assert_eq!(
        validate_opt_strategy_plan(
            OptStrategyMode::R7EGraphSpeed,
            &[
                OptStageId::Tier1LinearCanonicalizer,
                OptStageId::CostGuidedDagExtract,
                OptStageId::ZedVerifyCertEmit,
            ],
            &[]
        ),
        Err(OptStrategyError::MissingRequiredStage {
            index: 1,
            stage: OptStageId::CostGuidedDagExtract,
            missing: OptStageId::Tier2AcEGraphSaturation,
        })
    );
    assert_eq!(
        validate_opt_strategy_plan(
            OptStrategyMode::R7EGraphSpeed,
            &[OptStageId::Tier1LinearCanonicalizer],
            &[]
        ),
        Err(OptStrategyError::MissingFinalVerifyCertEmit)
    );
    assert_eq!(
        validate_opt_strategy_plan(
            OptStrategyMode::R9PureZedBackend,
            zed_debug_opt_pipeline(),
            &[]
        ),
        Err(OptStrategyError::MissingPureZedPrep)
    );
    assert_eq!(
        validate_opt_strategy_plan(
            OptStrategyMode::R7EGraphSpeed,
            zed_debug_opt_pipeline(),
            &[AlgebraicRewriteKind::CompileTimeTensorRankSearch]
        ),
        Err(OptStrategyError::ComplexityFloorViolation(
            ComplexityFloorError::ForbiddenTensorRankSearch
        ))
    );
    assert_eq!(
        validate_opt_strategy_plan(
            OptStrategyMode::R7EGraphSpeed,
            zed_debug_opt_pipeline(),
            &[AlgebraicRewriteKind::BorderRankDegeneration]
        ),
        Err(OptStrategyError::ComplexityFloorViolation(
            ComplexityFloorError::ForbiddenBorderRankDegeneration
        ))
    );

    // Ensure max_complexity tracks ON vs ONLogN accurately.
    let dbg_plan =
        validate_opt_strategy_plan(OptStrategyMode::Debug, zed_debug_opt_pipeline(), &[])?;
    assert_eq!(dbg_plan.max_complexity, PassComplexity::ON);
    Ok(())
}
