//! Strictly iterative `O(V + E)` phase-ordering pipeline validator using
//! `zed_ds::tarjan_scc`, policy guards (`--debug`, `@cryptosafe`, RVSDG mode,
//! complexity ceiling), and pipeline reduction metrics (`R7-00/survey-llvm-gcc`).

#![forbid(unsafe_code)]

use zed_ds::{DiGraphBuilder, NodeId, tarjan_scc};
use zed_hash::Hasher;

use super::catalog::pass_entry;
pub use super::policy::{
    PIPELINE_DIGEST_DOMAIN, PhaseValidationError, PipelineComparison, PipelinePolicy,
    ValidatedPhasePipeline,
};
use super::types::{
    ALL_CLASSICAL_PASSES, CLASSICAL_PASS_COUNT, ClassicalPassId, MiddleEndPhase, PassComplexity,
    ZedDisposition,
};

/// Compares a classical baseline pipeline against a reduced Zed pipeline in `O(N)`.
#[must_use]
pub fn compare_pipelines(
    baseline: &[ClassicalPassId],
    reduced: &[ClassicalPassId],
) -> PipelineComparison {
    let mut baseline_eliminated_passes = 0usize;
    let mut baseline_superlinear_count = 0usize;
    for &p in baseline {
        let e = pass_entry(p);
        if e.disposition == ZedDisposition::EliminatedByConstruction {
            baseline_eliminated_passes += 1;
        }
        if e.classical_cost.exceeds_nlogn() {
            baseline_superlinear_count += 1;
        }
    }
    let mut reduced_superlinear_count = 0usize;
    for &p in reduced {
        if pass_entry(p).zed_cost.exceeds_nlogn() {
            reduced_superlinear_count += 1;
        }
    }
    PipelineComparison {
        baseline_len: baseline.len(),
        reduced_len: reduced.len(),
        baseline_eliminated_passes,
        baseline_superlinear_count,
        reduced_superlinear_count,
    }
}

/// Validates an arbitrary pass-dependency edge list `(prerequisite, dependent)`
/// over [`ALL_CLASSICAL_PASSES`] using `zed_ds::tarjan_scc` in `O(V + E)` time,
/// rejecting cycles and returning a topological pass order when acyclic.
pub fn validate_dependency_graph(
    edges: &[(ClassicalPassId, ClassicalPassId)],
) -> Result<Vec<ClassicalPassId>, PhaseValidationError> {
    let mut gb = DiGraphBuilder::with_nodes(CLASSICAL_PASS_COUNT);
    for &(prereq, dep) in edges {
        let src = prereq.index();
        let dst = dep.index();
        if src == dst {
            return Err(PhaseValidationError::CyclicPassDependency {
                scc_len: 1,
                sample_stage: dst,
            });
        }
        // Edge points dependent -> prerequisite so Tarjan postorder emits
        // prerequisites strictly before dependents.
        gb.add_edge(NodeId(dst as u32), NodeId(src as u32));
    }
    let scc = tarjan_scc(&gb.build());
    let mut order = Vec::with_capacity(CLASSICAL_PASS_COUNT);
    for comp in &scc.components {
        if comp.len() > 1 {
            let sample = comp.iter().map(|n| n.index()).min().unwrap_or(0);
            return Err(PhaseValidationError::CyclicPassDependency {
                scc_len: comp.len(),
                sample_stage: sample,
            });
        }
        for &node in comp {
            order.push(ALL_CLASSICAL_PASSES[node.index()]);
        }
    }
    Ok(order)
}

/// Checks acyclicity of the 38-pass built-in catalog prerequisite graph via
/// `zed_ds::tarjan_scc` and returns a valid topological pass ordering.
pub fn validate_catalog_acyclic() -> Result<Vec<ClassicalPassId>, PhaseValidationError> {
    let mut edges = Vec::new();
    for id in ALL_CLASSICAL_PASSES {
        for &req in pass_entry(id).requires_phases {
            edges.push((req, id));
        }
    }
    validate_dependency_graph(&edges)
}

struct ScanState {
    prev: Option<(ClassicalPassId, MiddleEndPhase)>,
    seen_mask: u64,
    blocked_mask: u64,
}

fn check_single_pass(
    passes: &[ClassicalPassId],
    index: usize,
    pass: ClassicalPassId,
    state: &ScanState,
    policy: PipelinePolicy,
) -> Result<(), PhaseValidationError> {
    let entry = pass_entry(pass);
    if entry.disposition == ZedDisposition::RejectedForSoundness {
        return Err(PhaseValidationError::RejectedForSoundness { index, pass });
    }
    if policy.zed_rvsdg_mode && entry.disposition == ZedDisposition::EliminatedByConstruction {
        return Err(PhaseValidationError::RedundantEliminatedPass { index, pass });
    }
    if policy.debug_mode && !entry.debug_safe {
        return Err(PhaseValidationError::DebugUnsafePass { index, pass });
    }
    if policy.cryptosafe_mode && !entry.cryptosafe_safe {
        return Err(PhaseValidationError::CryptosafeUnsafePass { index, pass });
    }
    let effective_cost = if policy.zed_rvsdg_mode {
        entry.zed_cost
    } else {
        entry.classical_cost
    };
    if effective_cost > policy.max_complexity {
        return Err(PhaseValidationError::ComplexityCapExceeded {
            index,
            pass,
            actual: effective_cost,
            limit: policy.max_complexity,
        });
    }
    if let Some((prev_pass, prev_phase)) = state.prev
        && entry.phase < prev_phase
    {
        return Err(PhaseValidationError::IllegalPhaseOrder {
            index,
            prev_pass,
            prev_phase,
            pass,
            phase: entry.phase,
        });
    }
    check_prereqs_and_conflicts(passes, index, pass, state, policy)
}

fn check_prereqs_and_conflicts(
    passes: &[ClassicalPassId],
    index: usize,
    pass: ClassicalPassId,
    state: &ScanState,
    policy: PipelinePolicy,
) -> Result<(), PhaseValidationError> {
    let entry = pass_entry(pass);
    for &req in entry.requires_phases {
        let static_ok = policy.zed_rvsdg_mode
            && pass_entry(req).disposition == ZedDisposition::EliminatedByConstruction;
        if !static_ok && (state.seen_mask & req.bit()) == 0 {
            return Err(PhaseValidationError::MissingPrerequisite {
                index,
                pass,
                missing: req,
            });
        }
    }
    for &conf in entry.invalidates_or_conflicts {
        if (state.seen_mask & conf.bit()) != 0 {
            return Err(PhaseValidationError::ConflictingPasses {
                index,
                earlier: conf,
                later: pass,
            });
        }
    }
    if (state.blocked_mask & pass.bit()) != 0 {
        for &earlier in &passes[..index] {
            if pass_entry(earlier).invalidates_or_conflicts.contains(&pass) {
                return Err(PhaseValidationError::ConflictingPasses {
                    index,
                    earlier,
                    later: pass,
                });
            }
        }
    }
    Ok(())
}

fn check_stage_dependency_dag(
    passes: &[ClassicalPassId],
    extra_deps: &[(usize, usize)],
) -> Result<(), PhaseValidationError> {
    let n = passes.len();
    let mut gb = DiGraphBuilder::with_nodes(n);
    let mut last_seen = [u32::MAX; CLASSICAL_PASS_COUNT];
    for (idx, &pass) in passes.iter().enumerate() {
        let idx_u32 = u32::try_from(idx).unwrap_or(u32::MAX);
        for &req in pass_entry(pass).requires_phases {
            let prev = last_seen[req.index()];
            if prev != u32::MAX {
                gb.add_edge(NodeId(prev), NodeId(idx_u32));
            }
        }
        last_seen[pass.index()] = idx_u32;
    }
    for &(from, to) in extra_deps {
        if from >= n || to >= n {
            return Err(PhaseValidationError::InvalidDependencyEdge { from, to, len: n });
        }
        if from == to {
            return Err(PhaseValidationError::CyclicPassDependency {
                scc_len: 1,
                sample_stage: from,
            });
        }
        let from_u32 = u32::try_from(from).unwrap_or(u32::MAX);
        let to_u32 = u32::try_from(to).unwrap_or(u32::MAX);
        gb.add_edge(NodeId(from_u32), NodeId(to_u32));
    }
    let scc = tarjan_scc(&gb.build());
    for comp in &scc.components {
        if comp.len() > 1 {
            let sample = comp.iter().map(|node| node.index()).min().unwrap_or(0);
            return Err(PhaseValidationError::CyclicPassDependency {
                scc_len: comp.len(),
                sample_stage: sample,
            });
        }
    }
    for &(from, to) in extra_deps {
        if from >= to {
            return Err(PhaseValidationError::DependencyOrderViolated { from, to });
        }
    }
    Ok(())
}

/// Validates an optimization pipeline under `policy` in strictly `O(V + E)`
/// time with zero recursion.
pub fn validate_phase_pipeline(
    passes: &[ClassicalPassId],
    policy: PipelinePolicy,
) -> Result<ValidatedPhasePipeline, PhaseValidationError> {
    validate_phase_pipeline_with_deps(passes, &[], policy)
}

/// Validates an optimization pipeline and explicit stage-to-stage dependency
/// constraints `extra_deps` (`(from, to)` requiring stage `from < to`) in
/// strictly `O(V + E)` time, using `zed_ds::tarjan_scc` to reject cycles.
pub fn validate_phase_pipeline_with_deps(
    passes: &[ClassicalPassId],
    extra_deps: &[(usize, usize)],
    policy: PipelinePolicy,
) -> Result<ValidatedPhasePipeline, PhaseValidationError> {
    if passes.is_empty() {
        return Err(PhaseValidationError::EmptyPipeline);
    }
    check_stage_dependency_dag(passes, extra_deps)?;

    let mut state = ScanState {
        prev: None,
        seen_mask: 0,
        blocked_mask: 0,
    };
    let mut phases_mask = 0u8;
    let mut eliminated_count = 0usize;
    let mut max_classical_cost = PassComplexity::O1;
    let mut max_zed_cost = PassComplexity::O1;
    let mut out = Vec::with_capacity(passes.len());
    let mut hasher = Hasher::with_domain(PIPELINE_DIGEST_DOMAIN);
    hasher.write_bytes(&[
        u8::from(policy.debug_mode),
        u8::from(policy.cryptosafe_mode),
        u8::from(policy.zed_rvsdg_mode),
        policy.max_complexity.tag(),
    ]);
    hasher.write_u64(passes.len() as u64);

    for (index, &pass) in passes.iter().enumerate() {
        check_single_pass(passes, index, pass, &state, policy)?;
        let entry = pass_entry(pass);
        state.seen_mask |= pass.bit();
        for &conf in entry.invalidates_or_conflicts {
            state.blocked_mask |= conf.bit();
        }
        phases_mask |= 1u8 << entry.phase.tag();
        if entry.disposition == ZedDisposition::EliminatedByConstruction {
            eliminated_count += 1;
        }
        if entry.classical_cost > max_classical_cost {
            max_classical_cost = entry.classical_cost;
        }
        if entry.zed_cost > max_zed_cost {
            max_zed_cost = entry.zed_cost;
        }
        hasher.write_bytes(&[pass.index() as u8, entry.phase.tag()]);
        out.push(pass);
        state.prev = Some((pass, entry.phase));
    }
    hasher.write_u64(extra_deps.len() as u64);
    for &(from, to) in extra_deps {
        hasher.write_u64(from as u64);
        hasher.write_u64(to as u64);
    }

    Ok(ValidatedPhasePipeline {
        policy,
        passes: out,
        phases_mask,
        eliminated_count,
        max_classical_cost,
        max_zed_cost,
        pipeline_digest: *hasher.finish().as_bytes(),
    })
}
