//! Exhaustive unit, structural, phase-ordering, Tarjan-SCC acyclicity,
//! `--debug`/`@cryptosafe` policy, and digest determinism tests for
//! `R7-00/survey-llvm-gcc` (`crates/zed-opt/src/strategy`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_opt::strategy::{
    ALL_CLASSICAL_PASSES, CLASSICAL_PASS_COUNT, ClassicalPassId, CompilerOrigin, MiddleEndPhase,
    PIPELINE_DIGEST_DOMAIN, PassComplexity, PhaseValidationError, PipelinePolicy,
    SURVEY_DIGEST_DOMAIN, ZedDisposition, compare_pipelines, gcc_o3_reference_pipeline,
    is_eliminated_by_zed, llvm_o3_reference_pipeline, pass_entry, passes_eliminated_by_zed,
    passes_rejected_for_soundness, passes_simplified_by_zed, phase_order_ok, survey_digest,
    validate_catalog_acyclic, validate_dependency_graph, validate_phase_pipeline,
    validate_phase_pipeline_with_deps, zed_debug_pipeline, zed_reduced_pipeline,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn catalog_completeness_bijection_and_static_proof_invariants() -> TestRes {
    const {
        assert!(CLASSICAL_PASS_COUNT == 38);
        assert!(CLASSICAL_PASS_COUNT >= 30);
        assert!(!SURVEY_DIGEST_DOMAIN.is_empty());
        assert!(!PIPELINE_DIGEST_DOMAIN.is_empty());
    }
    assert_eq!(ALL_CLASSICAL_PASSES.len(), CLASSICAL_PASS_COUNT);

    let mut seen_bits = 0u64;
    let mut origin_counts = [0usize; 3];
    let mut phase_counts = [0usize; 7];
    let mut disp_counts = [0usize; 7];
    let mut classical_cost_counts = [0usize; 6];
    let mut zed_cost_counts = [0usize; 6];

    for (idx, &id) in ALL_CLASSICAL_PASSES.iter().enumerate() {
        assert_eq!(id.index(), idx);
        let bit = id.bit();
        assert_eq!(seen_bits & bit, 0, "duplicate bitmask for {id:?}");
        seen_bits |= bit;

        let e = pass_entry(id);
        assert_eq!(e.id, id);
        assert!(!e.zed_static_proof.is_empty());

        match e.origin {
            CompilerOrigin::Llvm => {
                assert!(!e.llvm_name.is_empty() && e.gcc_name.is_empty());
                assert_eq!(e.origin.tag(), 1);
                origin_counts[0] += 1;
            }
            CompilerOrigin::Gcc => {
                assert!(e.llvm_name.is_empty() && !e.gcc_name.is_empty());
                assert_eq!(e.origin.tag(), 2);
                origin_counts[1] += 1;
            }
            CompilerOrigin::Shared => {
                assert!(!e.llvm_name.is_empty() && !e.gcc_name.is_empty());
                assert_eq!(e.origin.tag(), 3);
                origin_counts[2] += 1;
            }
        }

        phase_counts[e.phase.tag() as usize] += 1;
        disp_counts[(e.disposition.tag() - 1) as usize] += 1;
        classical_cost_counts[e.classical_cost.tag() as usize] += 1;
        zed_cost_counts[e.zed_cost.tag() as usize] += 1;

        // Every Zed-admissible pass must respect Zed's O(n log n) ceiling.
        assert!(
            !e.zed_cost.exceeds_nlogn(),
            "pass {id:?} zed_cost {:?} exceeds O(n log n)",
            e.zed_cost
        );
        // Every catalog prerequisite must lie in an equal or earlier phase.
        for &req in e.requires_phases {
            assert!(
                pass_entry(req).phase <= e.phase,
                "prerequisite {req:?} phase exceeds dependent {id:?} phase"
            );
        }
        assert_eq!(
            is_eliminated_by_zed(id),
            e.disposition == ZedDisposition::EliminatedByConstruction
        );
    }

    assert!(origin_counts.iter().all(|&c| c > 0));
    assert!(phase_counts.iter().all(|&c| c > 0));
    assert!(disp_counts.iter().all(|&c| c > 0));
    assert_eq!(MiddleEndPhase::ALL.len(), 7);
    assert!(classical_cost_counts[PassComplexity::ON2.tag() as usize] > 0);
    assert!(classical_cost_counts[PassComplexity::ON3.tag() as usize] > 0);
    assert!(classical_cost_counts[PassComplexity::ExponentialWorstCase.tag() as usize] > 0);
    assert!(zed_cost_counts[PassComplexity::O1.tag() as usize] > 0);
    assert!(zed_cost_counts[PassComplexity::ON.tag() as usize] > 0);
    assert!(zed_cost_counts[PassComplexity::ONLogN.tag() as usize] > 0);
    assert!(!PassComplexity::O1.exceeds_nlogn());
    assert!(!PassComplexity::ON.exceeds_nlogn());
    assert!(!PassComplexity::ONLogN.exceeds_nlogn());
    assert!(PassComplexity::ON2.exceeds_nlogn());
    assert!(PassComplexity::ON3.exceeds_nlogn());
    assert!(PassComplexity::ExponentialWorstCase.exceeds_nlogn());

    // Precomputed zero-allocation category slices match exhaustive filter over catalog.
    let expected_elim: Vec<_> = ALL_CLASSICAL_PASSES
        .iter()
        .copied()
        .filter(|&p| pass_entry(p).disposition == ZedDisposition::EliminatedByConstruction)
        .collect();
    assert_eq!(passes_eliminated_by_zed(), expected_elim.as_slice());

    let expected_simp: Vec<_> = ALL_CLASSICAL_PASSES
        .iter()
        .copied()
        .filter(|&p| pass_entry(p).disposition == ZedDisposition::SimplifiedToLinearProof)
        .collect();
    assert_eq!(passes_simplified_by_zed(), expected_simp.as_slice());

    let expected_rej: Vec<_> = ALL_CLASSICAL_PASSES
        .iter()
        .copied()
        .filter(|&p| pass_entry(p).disposition == ZedDisposition::RejectedForSoundness)
        .collect();
    assert_eq!(passes_rejected_for_soundness(), expected_rej.as_slice());

    // Built-in catalog prerequisite graph is strictly acyclic via zed_ds::tarjan_scc.
    let topo = validate_catalog_acyclic()?;
    assert_eq!(topo.len(), CLASSICAL_PASS_COUNT);
    let mut pos = [0usize; CLASSICAL_PASS_COUNT];
    for (i, &p) in topo.iter().enumerate() {
        pos[p.index()] = i;
    }
    for id in ALL_CLASSICAL_PASSES {
        for &req in pass_entry(id).requires_phases {
            assert!(
                pos[req.index()] < pos[id.index()],
                "topological order violated: {req:?} must precede {id:?}"
            );
        }
    }

    // Zero-allocation pairwise phase_order_ok checks.
    assert!(phase_order_ok(
        ClassicalPassId::Mem2RegSroa,
        ClassicalPassId::SccpIpsccp
    ));
    assert!(!phase_order_ok(
        ClassicalPassId::RegisterAlloc,
        ClassicalPassId::Mem2RegSroa
    ));
    assert!(!phase_order_ok(
        ClassicalPassId::BoundsCheckElim,
        ClassicalPassId::CorrelatedValuePropVrp
    ));
    assert!(!phase_order_ok(
        ClassicalPassId::LoopUnroll,
        ClassicalPassId::LoopVectorize
    ));
    assert!(!phase_order_ok(
        ClassicalPassId::PolyhedralPollyGraphite,
        ClassicalPassId::LoopUnroll
    ));
    assert!(!phase_order_ok(
        ClassicalPassId::LoopUnroll,
        ClassicalPassId::PolyhedralPollyGraphite
    ));

    // Deterministic BLAKE3 survey digest stability.
    let d1 = survey_digest();
    let d2 = survey_digest();
    assert_eq!(d1, d2);
    assert_ne!(d1, [0u8; 32]);
    Ok(())
}

#[test]
fn canonical_reference_pipelines_and_zed_reduction_metrics() -> TestRes {
    let llvm_val =
        validate_phase_pipeline(llvm_o3_reference_pipeline(), PipelinePolicy::classical_o3())?;
    let gcc_val =
        validate_phase_pipeline(gcc_o3_reference_pipeline(), PipelinePolicy::classical_o3())?;
    let zed_val = validate_phase_pipeline(zed_reduced_pipeline(), PipelinePolicy::zed_speed())?;
    let zed_ct = validate_phase_pipeline(zed_reduced_pipeline(), PipelinePolicy::zed_cryptosafe())?;
    let zed_dbg = validate_phase_pipeline(zed_debug_pipeline(), PipelinePolicy::zed_debug())?;
    let zed_dbg_ct =
        validate_phase_pipeline(zed_debug_pipeline(), PipelinePolicy::zed_cryptosafe())?;

    // All 7 phases represented in classical -O3 pipelines; distinct LLVM vs GCC digests.
    assert_eq!(llvm_val.phases_mask, 0b0111_1111);
    assert_eq!(gcc_val.phases_mask, 0b0111_1111);
    assert_ne!(llvm_val.pipeline_digest, gcc_val.pipeline_digest);
    assert_eq!(llvm_val.max_classical_cost, PassComplexity::ON3);
    assert_eq!(gcc_val.max_classical_cost, PassComplexity::ON3);
    assert!(llvm_val.eliminated_count >= 8);
    assert!(gcc_val.eliminated_count >= 8);

    // Zed reduced pipeline eliminates > 50% of passes and 100% of superlinear/eliminated passes.
    assert_eq!(zed_val.eliminated_count, 0);
    assert_eq!(zed_val.max_zed_cost, PassComplexity::ONLogN);
    assert!(zed_val.passes.len() * 2 < llvm_val.passes.len());
    assert!(zed_val.passes.len() * 2 < gcc_val.passes.len());
    assert_ne!(zed_val.pipeline_digest, zed_ct.pipeline_digest);
    assert_eq!(zed_dbg.eliminated_count, 0);
    assert!(zed_dbg.passes.len() < zed_val.passes.len());
    assert_ne!(zed_dbg.pipeline_digest, zed_dbg_ct.pipeline_digest);

    // Quantitative comparison metrics.
    let cmp_llvm = compare_pipelines(llvm_o3_reference_pipeline(), zed_reduced_pipeline());
    assert_eq!(cmp_llvm.baseline_len, llvm_o3_reference_pipeline().len());
    assert_eq!(cmp_llvm.reduced_len, zed_reduced_pipeline().len());
    assert!(cmp_llvm.baseline_eliminated_passes >= 8);
    assert!(cmp_llvm.baseline_superlinear_count >= 18);
    assert_eq!(cmp_llvm.reduced_superlinear_count, 0);

    let cmp_gcc = compare_pipelines(gcc_o3_reference_pipeline(), zed_reduced_pipeline());
    assert!(cmp_gcc.baseline_superlinear_count >= 18);
    assert_eq!(cmp_gcc.reduced_superlinear_count, 0);

    // Explicit valid DAG constraints are folded into pipeline_digest.
    let with_deps = validate_phase_pipeline_with_deps(
        zed_reduced_pipeline(),
        &[(0, 1), (1, 3), (3, 4), (11, 13)],
        PipelinePolicy::zed_speed(),
    )?;
    assert_ne!(with_deps.pipeline_digest, zed_val.pipeline_digest);
    let with_deps_again = validate_phase_pipeline_with_deps(
        zed_reduced_pipeline(),
        &[(0, 1), (1, 3), (3, 4), (11, 13)],
        PipelinePolicy::zed_speed(),
    )?;
    assert_eq!(with_deps.pipeline_digest, with_deps_again.pipeline_digest);
    Ok(())
}

#[test]
fn fail_closed_policy_and_phase_order_rejections() -> TestRes {
    // 1. Empty pipeline.
    let err = validate_phase_pipeline(&[], PipelinePolicy::zed_speed()).err();
    assert_eq!(err, Some(PhaseValidationError::EmptyPipeline));
    assert!(!format!("{}", PhaseValidationError::EmptyPipeline).is_empty());

    // 2. Soundness-rejected FastMathReassoc fails in BOTH classical and Zed modes.
    for policy in [PipelinePolicy::classical_o3(), PipelinePolicy::zed_speed()] {
        let e = validate_phase_pipeline(&[ClassicalPassId::FastMathReassoc], policy);
        assert_eq!(
            e,
            Err(PhaseValidationError::RejectedForSoundness {
                index: 0,
                pass: ClassicalPassId::FastMathReassoc,
            })
        );
    }

    // 3. EliminatedByConstruction pass rejected as redundant in Zed RVSDG mode.
    let red = validate_phase_pipeline(&[ClassicalPassId::Mem2RegSroa], PipelinePolicy::zed_speed());
    assert_eq!(
        red,
        Err(PhaseValidationError::RedundantEliminatedPass {
            index: 0,
            pass: ClassicalPassId::Mem2RegSroa,
        })
    );

    // 4. --debug location preservation rejects merging/inlining/fusion passes.
    let dbg_err = validate_phase_pipeline(zed_reduced_pipeline(), PipelinePolicy::zed_debug());
    assert_eq!(
        dbg_err,
        Err(PhaseValidationError::DebugUnsafePass {
            index: 0,
            pass: ClassicalPassId::InstCombineMatchPd,
        })
    );

    // 5. @cryptosafe rejects passes disallowed in secret-bearing regions.
    let ct_err = validate_phase_pipeline(
        &[ClassicalPassId::LoopUnswitch],
        PipelinePolicy::zed_cryptosafe(),
    );
    assert_eq!(
        ct_err,
        Err(PhaseValidationError::CryptosafeUnsafePass {
            index: 0,
            pass: ClassicalPassId::LoopUnswitch,
        })
    );

    // 6. Complexity cap exceeded in BOTH classical and Zed modes.
    let strict_classical = PipelinePolicy {
        max_complexity: PassComplexity::ON2,
        ..PipelinePolicy::classical_o3()
    };
    let cap_classical = validate_phase_pipeline(
        &[
            ClassicalPassId::Mem2RegSroa,
            ClassicalPassId::AliasAnalysisAndersenSteensgaard,
        ],
        strict_classical,
    );
    assert_eq!(
        cap_classical,
        Err(PhaseValidationError::ComplexityCapExceeded {
            index: 1,
            pass: ClassicalPassId::AliasAnalysisAndersenSteensgaard,
            actual: PassComplexity::ON3,
            limit: PassComplexity::ON2,
        })
    );

    let strict_zed = PipelinePolicy {
        max_complexity: PassComplexity::ON,
        ..PipelinePolicy::zed_speed()
    };
    let cap_zed = validate_phase_pipeline(&[ClassicalPassId::Inliner], strict_zed);
    assert_eq!(
        cap_zed,
        Err(PhaseValidationError::ComplexityCapExceeded {
            index: 0,
            pass: ClassicalPassId::Inliner,
            actual: PassComplexity::ONLogN,
            limit: PassComplexity::ON,
        })
    );

    // 7. Illegal out-of-order phase transition.
    let phase_err = validate_phase_pipeline(
        &[
            ClassicalPassId::InstructionSelect,
            ClassicalPassId::SccpIpsccp,
        ],
        PipelinePolicy::zed_speed(),
    );
    assert_eq!(
        phase_err,
        Err(PhaseValidationError::IllegalPhaseOrder {
            index: 1,
            prev_pass: ClassicalPassId::InstructionSelect,
            prev_phase: MiddleEndPhase::CodegenPrep,
            pass: ClassicalPassId::SccpIpsccp,
            phase: MiddleEndPhase::Simplify,
        })
    );

    // 8. Missing prerequisite in classical mode (SccpIpsccp requires Mem2RegSroa),
    //    whereas RVSDG mode satisfies Mem2RegSroa by construction!
    let miss_classical = validate_phase_pipeline(
        &[ClassicalPassId::SccpIpsccp],
        PipelinePolicy::classical_o3(),
    );
    assert_eq!(
        miss_classical,
        Err(PhaseValidationError::MissingPrerequisite {
            index: 0,
            pass: ClassicalPassId::SccpIpsccp,
            missing: ClassicalPassId::Mem2RegSroa,
        })
    );
    assert!(
        validate_phase_pipeline(&[ClassicalPassId::SccpIpsccp], PipelinePolicy::zed_speed())
            .is_ok()
    );

    // Non-eliminated prerequisite (BoundsCheckElim requires CorrelatedValuePropVrp) fails in RVSDG too.
    let miss_zed = validate_phase_pipeline(
        &[ClassicalPassId::BoundsCheckElim],
        PipelinePolicy::zed_speed(),
    );
    assert_eq!(
        miss_zed,
        Err(PhaseValidationError::MissingPrerequisite {
            index: 0,
            pass: ClassicalPassId::BoundsCheckElim,
            missing: ClassicalPassId::CorrelatedValuePropVrp,
        })
    );

    // 9. Conflicting passes: direct conflict list AND reverse blocked_mask path.
    let conf_direct = validate_phase_pipeline(
        &[
            ClassicalPassId::IndVarSimplifyScev,
            ClassicalPassId::LoopUnroll,
            ClassicalPassId::PolyhedralPollyGraphite,
        ],
        PipelinePolicy::zed_speed(),
    );
    assert_eq!(
        conf_direct,
        Err(PhaseValidationError::ConflictingPasses {
            index: 2,
            earlier: ClassicalPassId::LoopUnroll,
            later: ClassicalPassId::PolyhedralPollyGraphite,
        })
    );

    let conf_blocked = validate_phase_pipeline(
        &[
            ClassicalPassId::IndVarSimplifyScev,
            ClassicalPassId::PolyhedralPollyGraphite,
            ClassicalPassId::LoopUnroll,
        ],
        PipelinePolicy::zed_speed(),
    );
    assert_eq!(
        conf_blocked,
        Err(PhaseValidationError::ConflictingPasses {
            index: 2,
            earlier: ClassicalPassId::PolyhedralPollyGraphite,
            later: ClassicalPassId::LoopUnroll,
        })
    );
    Ok(())
}

#[test]
fn tarjan_scc_cycle_detection_and_explicit_dependency_checks() -> TestRes {
    // 1. validate_dependency_graph rejects self-loop (scc_len == 1).
    let self_loop =
        validate_dependency_graph(&[(ClassicalPassId::SccpIpsccp, ClassicalPassId::SccpIpsccp)]);
    assert_eq!(
        self_loop,
        Err(PhaseValidationError::CyclicPassDependency {
            scc_len: 1,
            sample_stage: ClassicalPassId::SccpIpsccp.index(),
        })
    );

    // 2. validate_dependency_graph rejects multi-node 3-cycle via zed_ds::tarjan_scc.
    let multi_cycle = validate_dependency_graph(&[
        (ClassicalPassId::SccpIpsccp, ClassicalPassId::DceAdce),
        (ClassicalPassId::DceAdce, ClassicalPassId::Inliner),
        (ClassicalPassId::Inliner, ClassicalPassId::SccpIpsccp),
    ]);
    assert_eq!(
        multi_cycle,
        Err(PhaseValidationError::CyclicPassDependency {
            scc_len: 3,
            sample_stage: ClassicalPassId::SccpIpsccp.index(),
        })
    );

    // 3. validate_phase_pipeline_with_deps rejects out-of-bounds edges.
    let oob = validate_phase_pipeline_with_deps(
        &[ClassicalPassId::SccpIpsccp, ClassicalPassId::DceAdce],
        &[(0, 5)],
        PipelinePolicy::zed_speed(),
    );
    assert_eq!(
        oob,
        Err(PhaseValidationError::InvalidDependencyEdge {
            from: 0,
            to: 5,
            len: 2,
        })
    );

    // 4. validate_phase_pipeline_with_deps rejects explicit self-loop.
    let stage_self = validate_phase_pipeline_with_deps(
        &[ClassicalPassId::SccpIpsccp, ClassicalPassId::DceAdce],
        &[(1, 1)],
        PipelinePolicy::zed_speed(),
    );
    assert_eq!(
        stage_self,
        Err(PhaseValidationError::CyclicPassDependency {
            scc_len: 1,
            sample_stage: 1,
        })
    );

    // 5. validate_phase_pipeline_with_deps rejects cycle induced by catalog prereq + reverse edge.
    let induced_cycle = validate_phase_pipeline_with_deps(
        &[
            ClassicalPassId::SccpIpsccp,
            ClassicalPassId::CorrelatedValuePropVrp,
        ],
        &[(1, 0)],
        PipelinePolicy::zed_speed(),
    );
    assert_eq!(
        induced_cycle,
        Err(PhaseValidationError::CyclicPassDependency {
            scc_len: 2,
            sample_stage: 0,
        })
    );

    // 6. validate_phase_pipeline_with_deps rejects acyclic out-of-order dependency edge.
    let rev_edge = validate_phase_pipeline_with_deps(
        &[
            ClassicalPassId::SccpIpsccp,
            ClassicalPassId::DceAdce,
            ClassicalPassId::InstructionSelect,
        ],
        &[(2, 1)],
        PipelinePolicy::zed_speed(),
    );
    assert_eq!(
        rev_edge,
        Err(PhaseValidationError::DependencyOrderViolated { from: 2, to: 1 })
    );

    // Ensure every error variant formats cleanly via Display.
    let samples = [
        PhaseValidationError::InvalidDependencyEdge {
            from: 0,
            to: 2,
            len: 2,
        },
        PhaseValidationError::CyclicPassDependency {
            scc_len: 2,
            sample_stage: 0,
        },
        PhaseValidationError::DependencyOrderViolated { from: 2, to: 1 },
    ];
    for s in &samples {
        assert!(!format!("{s}").is_empty());
    }
    Ok(())
}
