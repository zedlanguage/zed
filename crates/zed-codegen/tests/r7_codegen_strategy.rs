//! Exhaustive unit and fail-closed validation tests for `R7-00/survey-mlir-clif`
//! (`zed_codegen::strategy`: `TargetProfile`/`TargetHooks`, Cranelift/MLIR
//! lowering catalog, `@cryptosafe` rules, `tau_fork_us >= 30`, swizzle guards,
//! and algebraic/I/O complexity floors).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;

use zed_codegen::strategy::targets::ALL_CARRIERS;
use zed_codegen::strategy::{
    ALL_TARGETS, ALL_ZIR_CONSTRUCTS, BackendKind, CANONICAL_COMPLEXITY_FLOOR, CoarsenPolicy,
    ComplexityClass, DitSupport, Fp8Support, LowerSupport, LoweringPassId, LoweringPhase,
    MAX_COLLECTION_LOG2, MIN_TAU_FORK_US, NumericCarrier, ProofImpact, SchedulerModel,
    StrategyValidationError, TargetKind, catalog_digest, construct_lowering,
    cranelift_default_pipeline, manifest_digest, mlir_default_pipeline, pass_descriptor,
    supports_fpu, supports_par_fork, target_profile, validate_carrier_on_target,
    validate_lowering_plan, validate_pass_on_target,
};

type TestResult = Result<(), Box<dyn Error>>;

#[test]
fn target_profiles_exhaustive_wildcard_free_and_policy_invariants() -> TestResult {
    assert_eq!(ALL_TARGETS.len(), 12);
    let mut names = BTreeSet::new();
    let mut tags = BTreeSet::new();

    for kind in ALL_TARGETS {
        let p = target_profile(kind);
        assert_eq!(p.kind, kind);
        assert!(names.insert(p.name), "duplicate target name {}", p.name);
        assert!(tags.insert(p.kind.tag()), "duplicate target tag");
        assert!(
            p.tau_fork_us >= MIN_TAU_FORK_US,
            "{} tau_fork_us={} < {MIN_TAU_FORK_US}",
            p.name,
            p.tau_fork_us
        );
        assert_eq!(p.complexity_floor, CANONICAL_COMPLEXITY_FLOOR);
        assert_eq!(p.complexity_floor.max_collection_log2, MAX_COLLECTION_LOG2);
        assert!(p.complexity_floor.semiring_kerr_cubic_floor);
        assert!(p.complexity_floor.strict_ieee_matmul_cubic_default);
        assert!(p.complexity_floor.hong_kung_cache_tiling_primary);
        assert!(p.complexity_floor.forbid_tensor_rank_search);
        assert!(p.complexity_floor.forbid_border_rank_degeneration);
        assert!(p.complexity_floor.forbid_galactic_crossover_above_bound);
        assert!(p.has_hw_swizzle_addr);
        assert_eq!(supports_fpu(kind), p.has_hw_fpu);

        // Parallel fork boundary check at tau_fork_us - 1 vs tau_fork_us.
        assert!(!supports_par_fork(kind, p.tau_fork_us - 1));
        assert_eq!(
            supports_par_fork(kind, p.tau_fork_us),
            p.scheduler.allows_parallel_fork()
        );

        // Every target must support I64 and FixedPoint natively.
        assert_eq!(
            validate_carrier_on_target(&p, NumericCarrier::I64)?,
            LowerSupport::Native
        );
        assert_eq!(
            validate_carrier_on_target(&p, NumericCarrier::FixedPoint)?,
            LowerSupport::Native
        );
        // Validate every carrier returns either Ok(Native|VerifiedEmulation) or TargetCarrierBlocked.
        for carrier in ALL_CARRIERS {
            let res = validate_carrier_on_target(&p, carrier);
            match p.hooks.support_for(carrier) {
                LowerSupport::TargetBlocker(reason) => {
                    assert_eq!(
                        res,
                        Err(StrategyValidationError::TargetCarrierBlocked {
                            target: kind,
                            carrier,
                            reason,
                        })
                    );
                }
                support => assert_eq!(res?, support),
            }
        }
    }

    // Key architecture-specific capability predicates.
    let avx512 = target_profile(TargetKind::X86_64Avx512);
    assert!(avx512.has_evl_predication && avx512.has_vnni_sdot && avx512.simd_lane_bits == 512);
    assert_eq!(avx512.dit_support, DitSupport::IntelDoit);
    assert_eq!(avx512.scheduler, SchedulerModel::HeartbeatWorkStealing);

    let sve = target_profile(TargetKind::Arm64Sve);
    assert!(sve.has_evl_predication && sve.has_vnni_sdot && sve.dit_support == DitSupport::ArmDit);

    let rocm = target_profile(TargetKind::GpuRocm);
    assert!(rocm.has_cdna3_fp8_fnuz && rocm.fp8_support == Fp8Support::Cdna3Fnuz);
    assert_eq!(
        rocm.coarsen,
        CoarsenPolicy::GpuOccupancySwitch {
            min_fork_us: 50,
            warp_width: 64,
        }
    );

    let metal = target_profile(TargetKind::GpuMetal);
    assert!(!metal.supports_f64 && metal.flushes_subnormals && !metal.has_generic_addrspace);
    assert_eq!(
        validate_carrier_on_target(&metal, NumericCarrier::F64)?,
        LowerSupport::VerifiedEmulation
    );

    let rv32 = target_profile(TargetKind::McuRv32im);
    assert!(!rv32.has_hw_fpu && rv32.dit_support == DitSupport::RiscvZkt);
    assert_eq!(rv32.coarsen, CoarsenPolicy::SerialInlineOnly);

    let hdl = target_profile(TargetKind::HdlVerilog);
    assert!(!hdl.has_hw_fpu && hdl.dit_support == DitSupport::HardwareClockedIso);
    assert_eq!(hdl.coarsen, CoarsenPolicy::StaticClockedSdf);

    // Deterministic canonical BLAKE3 manifest digest.
    let d1 = manifest_digest();
    let d2 = manifest_digest();
    assert_eq!(d1, d2);
    assert_ne!(d1, [0u8; 32]);
    Ok(())
}

#[test]
fn dual_path_cranelift_and_mlir_catalog_complete_and_valid() -> TestResult {
    assert_eq!(ALL_ZIR_CONSTRUCTS.len(), 12);
    let avx512 = target_profile(TargetKind::X86_64Avx512);
    let cuda = target_profile(TargetKind::GpuCuda);

    // Default Cranelift and MLIR pipelines validate cleanly on ALL 12 targets in both modes.
    for kind in ALL_TARGETS {
        let p = target_profile(kind);
        for is_ct in [false, true] {
            let clif = validate_lowering_plan(&p, cranelift_default_pipeline(), is_ct)?;
            assert_eq!(clif.target, kind);
            assert_eq!(clif.is_cryptosafe, is_ct);
            assert_eq!(clif.passes.len(), cranelift_default_pipeline().len());
            assert_ne!(clif.phases_mask, 0);

            let mlir = validate_lowering_plan(&p, mlir_default_pipeline(), is_ct)?;
            assert_eq!(mlir.target, kind);
            assert_eq!(mlir.passes.len(), mlir_default_pipeline().len());
            assert_ne!(clif.plan_digest, mlir.plan_digest);
        }
    }

    // Every surveyed ZIR construct maps to valid non-empty Cranelift and MLIR pass sequences.
    let mut construct_names = BTreeSet::new();
    for c in ALL_ZIR_CONSTRUCTS {
        let e = construct_lowering(c);
        assert_eq!(e.construct, c);
        assert!(construct_names.insert(e.name));
        assert!(!e.proof_unlock.is_empty());
        assert!(!e.cranelift_passes.is_empty());
        assert!(!e.mlir_passes.is_empty());
        validate_lowering_plan(&avx512, e.cranelift_passes, false)?;
        validate_lowering_plan(&cuda, e.mlir_passes, false)?;
    }

    // Verify key pass metadata across Cranelift and MLIR.
    let egraph = pass_descriptor(LoweringPassId::ClifEgraphMidEnd);
    assert_eq!(egraph.backend, BackendKind::Cranelift);
    assert_eq!(egraph.proof_impact, ProofImpact::Accelerated);
    assert_eq!(egraph.complexity, ComplexityClass::ONLogN);

    let isle = pass_descriptor(LoweringPassId::ClifIsleSelect);
    let ra_fast = pass_descriptor(LoweringPassId::ClifRegalloc2Fastalloc);
    assert!(isle.phase < ra_fast.phase);

    let mlir_vec = pass_descriptor(LoweringPassId::MlirLinalgTileToVector);
    assert_eq!(mlir_vec.backend, BackendKind::MlirLlvm);
    assert_eq!(mlir_vec.mlir_dialect, Some("vector"));

    // Verify descriptors and payloads across ALL 23 LoweringPassId variants.
    let all_passes = [
        LoweringPassId::ClifPreopt,
        LoweringPassId::ClifEgraphMidEnd,
        LoweringPassId::ClifIsleSelect,
        LoweringPassId::ClifRegalloc2Backtrack,
        LoweringPassId::ClifRegalloc2Fastalloc,
        LoweringPassId::ClifFrameSlotLower,
        LoweringPassId::ClifAbiTailCall,
        LoweringPassId::MlirZirToLinalgScfArith,
        LoweringPassId::MlirLinalgTileToVector,
        LoweringPassId::MlirLinalgToGpu,
        LoweringPassId::MlirScfVectorToLlvm,
        LoweringPassId::MlirGpuToDeviceBinary,
        LoweringPassId::MlirCryptosafeCtGuard,
        LoweringPassId::EmitHwFpuOps,
        LoweringPassId::EmitParFork { est_us: 30 },
        LoweringPassId::EmitAffineStrideStep { is_affine: true },
        LoweringPassId::EmitExactAffineXorSwizzle,
        LoweringPassId::SecretBranchIfConvert,
        LoweringPassId::SecretIndexedLookup,
        LoweringPassId::SecretAbsorbingZeroShortCircuit,
        LoweringPassId::CompileTimeTensorRankSearch,
        LoweringPassId::BorderRankDegeneration,
        LoweringPassId::GalacticMatmulCrossover { log2_crossover: 49 },
    ];
    for p in all_passes {
        let d = pass_descriptor(p);
        assert_eq!(d.id, p);
        assert!(!d.name.is_empty());
        assert_ne!(d.proof_impact.tag(), 0);
        assert_ne!(d.complexity.tag(), 0);
        let _ = p.payload_u32();
    }
    assert!(!pass_descriptor(LoweringPassId::CompileTimeTensorRankSearch).secret_safe);
    assert!(!pass_descriptor(LoweringPassId::BorderRankDegeneration).secret_safe);
    assert_eq!(
        LoweringPassId::GalacticMatmulCrossover { log2_crossover: 49 }.payload_u32(),
        49
    );

    // Payload sensitivity in plan_digest.
    let p30 = validate_lowering_plan(
        &avx512,
        &[LoweringPassId::EmitParFork { est_us: 30 }],
        false,
    )?;
    let p60 = validate_lowering_plan(
        &avx512,
        &[LoweringPassId::EmitParFork { est_us: 60 }],
        false,
    )?;
    assert_ne!(p30.plan_digest, p60.plan_digest);

    // Deterministic catalog digest.
    let c1 = catalog_digest();
    let c2 = catalog_digest();
    assert_eq!(c1, c2);
    assert_ne!(c1, [0u8; 32]);
    Ok(())
}

#[test]
fn fail_closed_validation_rejects_every_forbidden_combination() -> TestResult {
    let avx2 = target_profile(TargetKind::X86_64Avx2);
    let cuda = target_profile(TargetKind::GpuCuda);
    let wasm = target_profile(TargetKind::WasmSimd128);
    let mcu = target_profile(TargetKind::McuCortexM);
    let rv32 = target_profile(TargetKind::McuRv32im);
    let hdl = target_profile(TargetKind::HdlVerilog);

    // 1. Empty pipeline.
    assert_eq!(
        validate_lowering_plan(&avx2, &[], false),
        Err(StrategyValidationError::EmptyPipeline)
    );

    // 2. Secret-unsafe passes rejected under @cryptosafe.
    for bad in [
        LoweringPassId::SecretBranchIfConvert,
        LoweringPassId::SecretIndexedLookup,
        LoweringPassId::SecretAbsorbingZeroShortCircuit,
        LoweringPassId::EmitHwFpuOps,
        LoweringPassId::EmitParFork { est_us: 100 },
    ] {
        assert_eq!(
            validate_lowering_plan(&avx2, &[bad], true),
            Err(StrategyValidationError::SecretUnsafePassUnderCryptosafe {
                index: 0,
                pass: bad,
            })
        );
    }
    // Non-cryptosafe allows EmitHwFpuOps on CPU and rejects on FPU-less MCU/HDL.
    assert!(validate_lowering_plan(&avx2, &[LoweringPassId::EmitHwFpuOps], false).is_ok());
    for no_fpu in [mcu, rv32, hdl] {
        assert_eq!(
            validate_lowering_plan(&no_fpu, &[LoweringPassId::EmitHwFpuOps], false),
            Err(StrategyValidationError::FpuRequiredOnFpuLessTarget {
                index: 0,
                target: no_fpu.kind,
                pass: LoweringPassId::EmitHwFpuOps,
            })
        );
    }

    // 3. Parallel fork rejected on serial/static targets AND below tau_fork_us (even if forged).
    for serial in [wasm, target_profile(TargetKind::WasmScalar), mcu, rv32, hdl] {
        assert_eq!(
            validate_lowering_plan(
                &serial,
                &[LoweringPassId::EmitParFork { est_us: 500 }],
                false
            ),
            Err(StrategyValidationError::ParForkDisallowedOnTarget {
                index: 0,
                target: serial.kind,
                scheduler: serial.scheduler,
            })
        );
    }
    assert_eq!(
        validate_lowering_plan(&avx2, &[LoweringPassId::EmitParFork { est_us: 29 }], false),
        Err(StrategyValidationError::ParForkBelowQuantum {
            index: 0,
            target: TargetKind::X86_64Avx2,
            est_us: 29,
            tau_fork_us: 30,
        })
    );
    assert_eq!(
        validate_lowering_plan(&cuda, &[LoweringPassId::EmitParFork { est_us: 49 }], false),
        Err(StrategyValidationError::ParForkBelowQuantum {
            index: 0,
            target: TargetKind::GpuCuda,
            est_us: 49,
            tau_fork_us: 50,
        })
    );
    let mut forged_tau = avx2;
    forged_tau.tau_fork_us = 0;
    assert_eq!(
        validate_lowering_plan(
            &forged_tau,
            &[LoweringPassId::EmitParFork { est_us: 29 }],
            false
        ),
        Err(StrategyValidationError::ParForkBelowQuantum {
            index: 0,
            target: TargetKind::X86_64Avx2,
            est_us: 29,
            tau_fork_us: MIN_TAU_FORK_US,
        })
    );

    // 4. Illegal phase ordering (regalloc before ISLE; dialect convert after LLVM lowering).
    assert_eq!(
        validate_lowering_plan(
            &avx2,
            &[
                LoweringPassId::ClifRegalloc2Backtrack,
                LoweringPassId::ClifIsleSelect,
            ],
            false,
        ),
        Err(StrategyValidationError::IllegalPhaseOrder {
            index: 1,
            prev_pass: LoweringPassId::ClifRegalloc2Backtrack,
            prev_phase: LoweringPhase::RegisterAllocate,
            pass: LoweringPassId::ClifIsleSelect,
            phase: LoweringPhase::InstructionSelect,
        })
    );
    assert!(matches!(
        validate_lowering_plan(
            &cuda,
            &[
                LoweringPassId::MlirScfVectorToLlvm,
                LoweringPassId::MlirZirToLinalgScfArith,
            ],
            false,
        ),
        Err(StrategyValidationError::IllegalPhaseOrder { index: 1, .. })
    ));

    // 5. Non-affine swizzle stride-stepping rejected fail-closed on ALL targets.
    for kind in ALL_TARGETS {
        let p = target_profile(kind);
        assert_eq!(
            validate_lowering_plan(
                &p,
                &[LoweringPassId::EmitAffineStrideStep { is_affine: false }],
                false,
            ),
            Err(StrategyValidationError::NonAffineSwizzleStrideStep { index: 0 })
        );
        assert!(
            validate_lowering_plan(
                &p,
                &[
                    LoweringPassId::EmitAffineStrideStep { is_affine: true },
                    LoweringPassId::EmitExactAffineXorSwizzle,
                ],
                true,
            )
            .is_ok()
        );
    }

    // 6. Forbidden tensor-rank search, border-rank degeneration, and galactic crossovers.
    assert_eq!(
        validate_lowering_plan(&avx2, &[LoweringPassId::CompileTimeTensorRankSearch], false),
        Err(StrategyValidationError::ForbiddenTensorRankSearch { index: 0 })
    );
    assert_eq!(
        validate_lowering_plan(&avx2, &[LoweringPassId::BorderRankDegeneration], false),
        Err(StrategyValidationError::ForbiddenBorderRankDegeneration { index: 0 })
    );
    let mut forged_floor = avx2;
    forged_floor.complexity_floor.max_collection_log2 = 99;
    assert_eq!(
        validate_lowering_plan(
            &forged_floor,
            &[LoweringPassId::GalacticMatmulCrossover { log2_crossover: 49 }],
            false,
        ),
        Err(StrategyValidationError::ForbiddenGalacticCrossover {
            index: 0,
            log2_crossover: 49,
            max_collection_log2: MAX_COLLECTION_LOG2,
        })
    );
    let mut tight_floor = avx2;
    tight_floor.complexity_floor.max_collection_log2 = 32;
    assert_eq!(
        validate_lowering_plan(
            &tight_floor,
            &[LoweringPassId::GalacticMatmulCrossover { log2_crossover: 33 }],
            false,
        ),
        Err(StrategyValidationError::ForbiddenGalacticCrossover {
            index: 0,
            log2_crossover: 33,
            max_collection_log2: 32,
        })
    );
    assert_eq!(
        validate_pass_on_target(
            &tight_floor,
            None,
            0,
            LoweringPassId::GalacticMatmulCrossover { log2_crossover: 32 },
            false,
        )?,
        LoweringPhase::MidEndOpt
    );

    // Non-cryptosafe secret passes still validate when is_cryptosafe == false (explicit toggle).
    assert!(
        validate_lowering_plan(
            &avx2,
            &[
                LoweringPassId::SecretBranchIfConvert,
                LoweringPassId::SecretIndexedLookup,
                LoweringPassId::SecretAbsorbingZeroShortCircuit,
            ],
            false,
        )
        .is_ok()
    );
    Ok(())
}
