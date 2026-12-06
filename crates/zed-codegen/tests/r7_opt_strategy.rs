//! Exhaustive tests for `SpeculationPolicy`, 4-condition `SpeculativeSelect`
//! admission, `pure_zed_default_pipeline()`, and `validate_pure_zed_plan()`
//! (`R7-00/zed-opt-strategy`, `crates/zed-codegen/src/strategy`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::strategy::{
    ALL_PURE_ZED_PASSES, ALL_TARGETS, DEFAULT_MAX_SPEC_ARMS, DEFAULT_SPEC_MEM_HEADROOM_PCT,
    LoweringPhase, MAX_SPEC_MEM_HEADROOM_PCT, MIN_TAU_FORK_US, PURE_ZED_PLAN_DOMAIN, PureZedPassId,
    SPEC_DISABLED, SPEC_MULTICORE_CPU, SchedulerModel, SpeculationPolicy, SpeculativeRejectReason,
    SpeculativeSelectCandidate, StrategyValidationError, TargetKind, cranelift_default_pipeline,
    evaluate_speculative_select, manifest_digest, pure_zed_cryptosafe_pipeline,
    pure_zed_default_pipeline, pure_zed_pass_descriptor, supports_speculative_select,
    target_profile, validate_lowering_plan, validate_pure_zed_custom_plan, validate_pure_zed_plan,
    validate_speculation_policy,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn speculation_policy_exhaustive_across_all_12_targets_and_four_conditions() -> TestRes {
    const {
        assert!(DEFAULT_SPEC_MEM_HEADROOM_PCT == 25);
        assert!(MAX_SPEC_MEM_HEADROOM_PCT == 50);
        assert!(DEFAULT_MAX_SPEC_ARMS == 2);
        assert!(!PURE_ZED_PLAN_DOMAIN.is_empty());
    }

    for kind in ALL_TARGETS {
        let p = target_profile(kind);
        assert!(validate_speculation_policy(&p).is_ok());
        let is_multicore = p.scheduler == SchedulerModel::HeartbeatWorkStealing;
        assert_eq!(p.speculation.speculation_supported, is_multicore);
        if is_multicore {
            assert_eq!(p.speculation, SPEC_MULTICORE_CPU);
            assert!(p.speculation.tau_spec_cond_us >= p.tau_fork_us);
            assert!(p.speculation.tau_spec_arm_us >= p.tau_fork_us);
            assert!(
                p.speculation.spec_mem_headroom_pct >= 1
                    && p.speculation.spec_mem_headroom_pct <= MAX_SPEC_MEM_HEADROOM_PCT
            );
            assert!(p.speculation.max_spec_arms >= 2);
            assert!(supports_speculative_select(
                kind,
                MIN_TAU_FORK_US,
                MIN_TAU_FORK_US
            ));
            assert!(!supports_speculative_select(
                kind,
                MIN_TAU_FORK_US - 1,
                MIN_TAU_FORK_US
            ));
            assert!(!supports_speculative_select(
                kind,
                MIN_TAU_FORK_US,
                MIN_TAU_FORK_US - 1
            ));
        } else {
            assert_eq!(p.speculation, SPEC_DISABLED);
            assert!(!supports_speculative_select(kind, 1_000, 1_000));
        }
    }

    // Fail-closed SpeculationPolicy invariants on mutated TargetProfiles (caught by BOTH
    // validate_speculation_policy AND validate_lowering_plan!).
    let base_cpu = target_profile(TargetKind::X86_64Avx512);
    let mut bad_profiles = Vec::new();

    // 1. Speculation enabled on non-HeartbeatWorkStealing target (Wasm / GPU / MCU / HDL).
    let mut wasm_bad = target_profile(TargetKind::WasmSimd128);
    wasm_bad.speculation = SPEC_MULTICORE_CPU;
    bad_profiles.push(wasm_bad);

    // 2. tau_spec_cond_us < min_tau (both when tau_fork_us < 30 clamped to 30, and tau_fork_us >= 30).
    let mut low_cond_clamped = base_cpu;
    low_cond_clamped.tau_fork_us = 10;
    low_cond_clamped.speculation.tau_spec_cond_us = 29;
    bad_profiles.push(low_cond_clamped);

    let mut low_cond = base_cpu;
    low_cond.tau_fork_us = 50;
    low_cond.speculation.tau_spec_cond_us = 40;
    bad_profiles.push(low_cond);

    let mut low_arm = base_cpu;
    low_arm.tau_fork_us = 50;
    low_arm.speculation.tau_spec_cond_us = 50;
    low_arm.speculation.tau_spec_arm_us = 40;
    bad_profiles.push(low_arm);

    // 3. spec_mem_headroom_pct == 0 or > 50.
    let mut headroom_zero = base_cpu;
    headroom_zero.speculation.spec_mem_headroom_pct = 0;
    bad_profiles.push(headroom_zero);

    let mut headroom_high = base_cpu;
    headroom_high.speculation.spec_mem_headroom_pct = 51;
    bad_profiles.push(headroom_high);

    // 4. max_spec_arms < 2 when enabled.
    let mut arms_one = base_cpu;
    arms_one.speculation.max_spec_arms = 1;
    bad_profiles.push(arms_one);

    // 5. Disabled speculation with non-zero stale threshold.
    let mut disabled_dirty = base_cpu;
    disabled_dirty.speculation = SpeculationPolicy {
        tau_spec_cond_us: 30,
        tau_spec_arm_us: 0,
        spec_mem_headroom_pct: 0,
        max_spec_arms: 0,
        speculation_supported: false,
    };
    bad_profiles.push(disabled_dirty);

    for bad in &bad_profiles {
        assert!(validate_speculation_policy(bad).is_err());
        assert!(matches!(
            validate_lowering_plan(bad, cranelift_default_pipeline(), false),
            Err(StrategyValidationError::InvalidSpeculationPolicy { .. })
        ));
    }

    // Four-condition SpeculativeSelect admission checks.
    let good = SpeculativeSelectCandidate {
        is_cryptosafe_or_secret: false,
        has_external_side_effect: false,
        guard_independent_trap_free: true,
        disabled_by_flag: false,
        cond_est_us: 40,
        arm_est_us: 40,
        arm_count: 2,
        mem_headroom_pct_needed: 15,
    };
    assert_eq!(evaluate_speculative_select(&base_cpu, good), Ok(()));
    assert_eq!(
        evaluate_speculative_select(&wasm_bad, good),
        Err(SpeculativeRejectReason::DisabledOrUnsupportedTarget)
    );
    assert_eq!(
        evaluate_speculative_select(
            &base_cpu,
            SpeculativeSelectCandidate {
                is_cryptosafe_or_secret: true,
                ..good
            }
        ),
        Err(SpeculativeRejectReason::ForbiddenUnderCryptosafe)
    );
    assert_eq!(
        evaluate_speculative_select(
            &base_cpu,
            SpeculativeSelectCandidate {
                disabled_by_flag: true,
                ..good
            }
        ),
        Err(SpeculativeRejectReason::DisabledOrUnsupportedTarget)
    );
    assert_eq!(
        evaluate_speculative_select(
            &base_cpu,
            SpeculativeSelectCandidate {
                has_external_side_effect: true,
                ..good
            }
        ),
        Err(SpeculativeRejectReason::ImpureExternalEffect)
    );
    assert_eq!(
        evaluate_speculative_select(
            &base_cpu,
            SpeculativeSelectCandidate {
                guard_independent_trap_free: false,
                ..good
            }
        ),
        Err(SpeculativeRejectReason::GuardDependentTrapHazard)
    );
    assert_eq!(
        evaluate_speculative_select(
            &base_cpu,
            SpeculativeSelectCandidate {
                cond_est_us: 10,
                ..good
            }
        ),
        Err(SpeculativeRejectReason::ConditionBelowQuantum)
    );
    assert_eq!(
        evaluate_speculative_select(
            &base_cpu,
            SpeculativeSelectCandidate {
                arm_est_us: 10,
                ..good
            }
        ),
        Err(SpeculativeRejectReason::ArmBelowQuantum)
    );
    assert_eq!(
        evaluate_speculative_select(
            &base_cpu,
            SpeculativeSelectCandidate {
                arm_count: 3,
                ..good
            }
        ),
        Err(SpeculativeRejectReason::ArmCountOutOfRange)
    );
    assert_eq!(
        evaluate_speculative_select(
            &base_cpu,
            SpeculativeSelectCandidate {
                mem_headroom_pct_needed: 30,
                ..good
            }
        ),
        Err(SpeculativeRejectReason::MemoryHeadroomExceeded)
    );

    // Manifest digest remains deterministic and non-zero with SpeculationPolicy included.
    assert_eq!(manifest_digest(), manifest_digest());
    assert_ne!(manifest_digest(), [0u8; 32]);
    Ok(())
}

#[test]
fn pure_zed_default_pipeline_and_fail_closed_validation() -> TestRes {
    assert_eq!(ALL_PURE_ZED_PASSES.len(), 8);
    assert_eq!(pure_zed_default_pipeline().len(), 7);
    assert_eq!(pure_zed_cryptosafe_pipeline().len(), 8);

    for &p in &ALL_PURE_ZED_PASSES {
        let d = pure_zed_pass_descriptor(p);
        assert_eq!(d.id, p);
        assert!(!d.name.is_empty());
        assert!(!d.requires_fpu);
        assert!(d.secret_safe);
        assert!(p.tag() >= 1);
    }

    // Pure-Zed pipeline validates across ALL 12 targets in both normal and @cryptosafe modes.
    for kind in ALL_TARGETS {
        let normal = validate_pure_zed_plan(kind, false)?;
        let ct = validate_pure_zed_plan(kind, true)?;
        assert_eq!(normal.target, kind);
        assert_eq!(normal.phases_mask, 0b0111_1111);
        assert_eq!(ct.phases_mask, 0b0111_1111);
        assert_ne!(normal.plan_digest, ct.plan_digest);
        assert_eq!(normal.dit_support, target_profile(kind).dit_support);
    }

    // Fail-closed rejections: empty plan, invalid SpeculationPolicy, out-of-order phase, missing CT guard.
    let cpu = target_profile(TargetKind::X86_64Avx2);
    assert_eq!(
        validate_pure_zed_custom_plan(&cpu, &[], false),
        Err(StrategyValidationError::EmptyPipeline)
    );
    let mut bad_cpu = cpu;
    bad_cpu.speculation.max_spec_arms = 1;
    assert!(matches!(
        validate_pure_zed_custom_plan(&bad_cpu, pure_zed_default_pipeline(), false),
        Err(StrategyValidationError::InvalidSpeculationPolicy { .. })
    ));
    assert_eq!(
        validate_pure_zed_custom_plan(
            &cpu,
            &[
                PureZedPassId::DirectObjectEmit,
                PureZedPassId::RvsdgLegalize
            ],
            false
        ),
        Err(StrategyValidationError::IllegalPureZedPhaseOrder {
            index: 1,
            prev_phase: LoweringPhase::FrameAbiEmit,
            phase: LoweringPhase::MidZirLegalize,
        })
    );
    assert_eq!(
        validate_pure_zed_custom_plan(&cpu, pure_zed_default_pipeline(), true),
        Err(StrategyValidationError::MissingPureZedCryptosafeGuard {
            target: TargetKind::X86_64Avx2,
        })
    );
    assert_eq!(
        validate_pure_zed_custom_plan(&cpu, &[PureZedPassId::RvsdgLegalize], false),
        Err(StrategyValidationError::MissingPureZedDirectObjectEmit {
            target: TargetKind::X86_64Avx2,
        })
    );
    Ok(())
}
