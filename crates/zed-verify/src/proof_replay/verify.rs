//! Cold-cache `--replay-only` dependency verifier and zero-allocation `O(1)`
//! interface-pinned [`ProofArtifactCache`] (`design/04-06 §4.3`).
//!
//! Dispatches every witness block in a [`ZedProofArtifact`] to its independent
//! `zed-verify` replayer with ZERO search, tactic synthesis, or silent fallback.

#![forbid(unsafe_code)]

use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_zir::ZirModule;

use crate::Grade;
use crate::cert_replay::CombinedReplayContext;
use crate::fptaylor::FpTaylorDag;
use crate::proof_kernel::{LawContext, ProofExpr};

use super::PROOF_KERNEL_VERSION;
use super::codec::{proof_artifact_digest, witness_block_digest};
use super::dispatch::replay_single_witness;
use super::text_codec::verify_proof_pin;
use super::types::{
    ProofCacheKey, ProofSubjectBinding, ReplayError, ReplayReport, VerifiedSubjectSummary,
    WitnessBlock, ZedProofArtifact,
};

/// External goal + sealed law registry required to replay a `ProofKernel` entry.
#[derive(Clone, Copy, Debug)]
pub struct ProofKernelReplayInput<'a> {
    /// Sealed law context (axioms and previously verified theorems).
    pub ctx: &'a LawContext,
    /// Target proposition checked by [`crate::ProofKernel::verify`].
    pub goal: &'a ProofExpr,
}

/// External ZIR module + interner required to replay a `TraceOrderCert` entry.
#[derive(Clone, Copy, Debug)]
pub struct TraceOrderReplayInput<'a> {
    /// Target ZIR module whose α-hash must equal `cert.module_alpha_hash`.
    pub module: &'a ZirModule,
    /// Interner matching `module`.
    pub interner: &'a Interner,
}

/// External before/after ZIR modules + replay policy required to replay a
/// `CombinedOptCert` entry.
#[derive(Clone, Copy, Debug)]
pub struct CombinedOptReplayInput<'a> {
    /// Pre-optimization ZIR module.
    pub before: &'a ZirModule,
    /// Post-optimization ZIR module.
    pub after: &'a ZirModule,
    /// Interner matching `before` and `after`.
    pub interner: &'a Interner,
    /// Combined replay policy context.
    pub ctx: &'a CombinedReplayContext,
}

/// External trusted binding required to replay a `TerminationCert` entry.
#[derive(Clone, Copy, Debug)]
pub enum TerminationReplayInput<'a> {
    /// Caller-supplied trusted `term_cert_digest(&cert)` pinned to this subject.
    TrustedDigest(Digest),
    /// Live ZIR module + interner verified directly via
    /// [`crate::verify_termination_cert_against_zir`].
    ZirModule {
        /// Target ZIR module whose SCC members, call edges, loops, and
        /// allocation flags must match `cert`.
        module: &'a ZirModule,
        /// Interner matching `module`.
        interner: &'a Interner,
    },
}

/// Cold-cache `--replay-only` verification environment supplying external subject
/// bindings, expected required subjects, and optional `zed.pins` proof pin.
#[derive(Clone, Debug)]
pub struct ReplayContext<'a> {
    /// Expected running proof kernel version (default [`PROOF_KERNEL_VERSION`]).
    pub expected_kernel_version: u32,
    /// Subject digests that MUST be present and verified in the artifact.
    pub expected_subjects: Vec<Digest>,
    /// Optional `zed.pins` `proof <blake3> <pkg>` line verified against `proof_artifact_digest`.
    pub required_pin: Option<&'a str>,
    /// Whether `Grade::Assumed` proofs are accepted (default `false`: fail closed).
    pub allow_assumed: bool,
    /// External inputs keyed by `subject_digest` for `ProofKernel` witnesses.
    pub proof_kernel_inputs: FastHashMap<Digest, ProofKernelReplayInput<'a>>,
    /// External DAGs keyed by `subject_digest` for `FpTaylorCert` witnesses.
    pub fptaylor_dags: FastHashMap<Digest, &'a FpTaylorDag>,
    /// Caller-supplied trusted `cost_cert_digest(&cert)` keyed by `subject_digest`.
    pub cost_cert_inputs: FastHashMap<Digest, Digest>,
    /// External ZIR modules keyed by `subject_digest` for `TraceOrderCert` witnesses.
    pub trace_order_inputs: FastHashMap<Digest, TraceOrderReplayInput<'a>>,
    /// External trusted digest or ZIR module keyed by `subject_digest` for `TerminationCert` witnesses.
    pub termination_cert_inputs: FastHashMap<Digest, TerminationReplayInput<'a>>,
    /// External before/after ZIR modules keyed by `subject_digest` for `CombinedOptCert` witnesses.
    pub combined_opt_inputs: FastHashMap<Digest, CombinedOptReplayInput<'a>>,
}

impl Default for ReplayContext<'_> {
    fn default() -> Self {
        Self::new()
    }
}

impl<'a> ReplayContext<'a> {
    /// Creates a strict fail-closed `--replay-only` verification context.
    #[must_use]
    pub fn new() -> Self {
        Self {
            expected_kernel_version: PROOF_KERNEL_VERSION,
            expected_subjects: Vec::new(),
            required_pin: None,
            allow_assumed: false,
            proof_kernel_inputs: FastHashMap::default(),
            fptaylor_dags: FastHashMap::default(),
            cost_cert_inputs: FastHashMap::default(),
            trace_order_inputs: FastHashMap::default(),
            termination_cert_inputs: FastHashMap::default(),
            combined_opt_inputs: FastHashMap::default(),
        }
    }

    /// Requires `subject_digest` to be present and verified in the artifact.
    #[must_use]
    pub fn with_expected_subject(mut self, subject_digest: Digest) -> Self {
        self.expected_subjects.push(subject_digest);
        self
    }

    /// Requires `artifact` to match a `zed.pins` `proof <blake3> <pkg>` pin line.
    #[must_use]
    pub const fn with_required_pin(mut self, pin_line: &'a str) -> Self {
        self.required_pin = Some(pin_line);
        self
    }

    /// Registers a [`ProofKernelReplayInput`] for `subject_digest`.
    #[must_use]
    pub fn with_proof_kernel_input(
        mut self,
        subject_digest: Digest,
        input: ProofKernelReplayInput<'a>,
    ) -> Self {
        self.proof_kernel_inputs.insert(subject_digest, input);
        self
    }

    /// Registers an [`FpTaylorDag`] for `subject_digest`.
    #[must_use]
    pub fn with_fptaylor_dag(mut self, subject_digest: Digest, dag: &'a FpTaylorDag) -> Self {
        self.fptaylor_dags.insert(subject_digest, dag);
        self
    }

    /// Registers a [`TraceOrderReplayInput`] for `subject_digest`.
    #[must_use]
    pub fn with_trace_order_input(
        mut self,
        subject_digest: Digest,
        input: TraceOrderReplayInput<'a>,
    ) -> Self {
        self.trace_order_inputs.insert(subject_digest, input);
        self
    }

    /// Registers a [`CombinedOptReplayInput`] for `subject_digest`.
    #[must_use]
    pub fn with_combined_opt_input(
        mut self,
        subject_digest: Digest,
        input: CombinedOptReplayInput<'a>,
    ) -> Self {
        self.combined_opt_inputs.insert(subject_digest, input);
        self
    }

    /// Registers a trusted `(subject_digest, expected_cost_cert_digest)` pair for `CostCert` replay.
    #[must_use]
    pub fn with_cost_cert_input(
        mut self,
        subject_digest: Digest,
        expected_cert_digest: Digest,
    ) -> Self {
        self.cost_cert_inputs
            .insert(subject_digest, expected_cert_digest);
        self
    }

    /// Registers a slice of trusted `(subject_digest, expected_cost_cert_digest)` pairs.
    #[must_use]
    pub fn with_cost_cert_inputs(mut self, inputs: &[(Digest, Digest)]) -> Self {
        self.cost_cert_inputs.reserve(inputs.len());
        for &(subject, expected_cert_digest) in inputs {
            self.cost_cert_inputs.insert(subject, expected_cert_digest);
        }
        self
    }

    /// Registers a trusted [`TerminationReplayInput`] for `subject_digest`.
    #[must_use]
    pub fn with_termination_cert_input(
        mut self,
        subject_digest: Digest,
        input: TerminationReplayInput<'a>,
    ) -> Self {
        self.termination_cert_inputs.insert(subject_digest, input);
        self
    }

    /// Registers a slice of trusted `(subject_digest, expected_term_cert_digest)` pairs.
    #[must_use]
    pub fn with_termination_cert_inputs(mut self, inputs: &[(Digest, Digest)]) -> Self {
        self.termination_cert_inputs.reserve(inputs.len());
        for &(subject, expected_cert_digest) in inputs {
            self.termination_cert_inputs.insert(
                subject,
                TerminationReplayInput::TrustedDigest(expected_cert_digest),
            );
        }
        self
    }

    /// Registers a live ZIR module + interner for ZIR-bound `TerminationCert` replay.
    #[must_use]
    pub fn with_termination_zir_input(
        mut self,
        subject_digest: Digest,
        module: &'a ZirModule,
        interner: &'a Interner,
    ) -> Self {
        self.termination_cert_inputs.insert(
            subject_digest,
            TerminationReplayInput::ZirModule { module, interner },
        );
        self
    }
}

/// Independently verifies `artifact` in strict cold-cache `--replay-only` mode:
/// validates canonical ordering, BLAKE3 witness/artifact digests, optional
/// `zed.pins` pin, completeness against `expected_subjects`, and dispatches
/// EVERY witness block to its independent `zed-verify` replayer with ZERO
/// search or tactic fallback.
///
/// # Errors
/// Returns the first [`ReplayError`] encountered on any structural, digest,
/// pin, missing-subject, missing-context, or witness-replay failure.
pub fn verify_proof_artifact_replay_only(
    artifact: &ZedProofArtifact,
    ctx: &ReplayContext<'_>,
) -> Result<ReplayReport, ReplayError> {
    if artifact.kernel_version != ctx.expected_kernel_version {
        return Err(ReplayError::UnsupportedKernelVersion {
            expected: ctx.expected_kernel_version,
            found: artifact.kernel_version,
        });
    }
    if let Some(pin) = ctx.required_pin {
        verify_proof_pin(artifact, pin)?;
    }

    let witness_index = validate_and_index_witnesses(&artifact.witnesses)?;
    validate_subjects(&artifact.subjects, ctx.expected_kernel_version)?;
    ensure_expected_subjects_present(&artifact.subjects, &ctx.expected_subjects)?;

    let mut ref_counts = vec![0usize; artifact.witnesses.len()];
    let mut verified_subjects = Vec::with_capacity(artifact.subjects.len());
    let mut overall_grade = Grade::Proved;

    for subj in &artifact.subjects {
        let &wit_idx =
            witness_index
                .get(&subj.witness_digest)
                .ok_or(ReplayError::MissingWitness {
                    subject: subj.subject_digest,
                    witness: subj.witness_digest,
                })?;
        ref_counts[wit_idx] += 1;
        let block = &artifact.witnesses[wit_idx];
        let grade = replay_single_witness(subj.subject_digest, block, ctx)?;
        if grade == Grade::Assumed && !ctx.allow_assumed {
            return Err(ReplayError::WitnessVerifyFailed {
                subject: subj.subject_digest,
                kind: block.kind,
                detail: "Assumed grade rejected in --replay-only mode".to_owned(),
            });
        }
        if grade < overall_grade {
            overall_grade = grade;
        }
        verified_subjects.push(VerifiedSubjectSummary {
            subject_digest: subj.subject_digest,
            cache_key_digest: subj.cache_key.key_digest(),
            witness_digest: block.witness_digest,
            kind: block.kind,
            grade,
        });
    }

    let mut reused_witness_blocks = 0usize;
    for (idx, &count) in ref_counts.iter().enumerate() {
        if count == 0 {
            return Err(ReplayError::UnreferencedWitness {
                witness: artifact.witnesses[idx].witness_digest,
            });
        }
        reused_witness_blocks += count - 1;
    }

    Ok(ReplayReport {
        grade: overall_grade,
        artifact_digest: proof_artifact_digest(artifact),
        verified_subjects,
        verified_witnesses: artifact.witnesses.len(),
        reused_witness_blocks,
    })
}

fn validate_and_index_witnesses(
    witnesses: &[WitnessBlock],
) -> Result<FastHashMap<Digest, usize>, ReplayError> {
    let mut index = FastHashMap::with_capacity_and_hasher(witnesses.len(), Default::default());
    for (i, block) in witnesses.iter().enumerate() {
        if i > 0 {
            let prev = witnesses[i - 1].witness_digest;
            if block.witness_digest == prev {
                return Err(ReplayError::DuplicateWitness { witness: prev });
            }
            if block.witness_digest < prev {
                return Err(ReplayError::UnsortedWitnesses { index: i });
            }
        }
        let actual = witness_block_digest(block.kind, &block.payload);
        if actual != block.witness_digest {
            return Err(ReplayError::WitnessDigestMismatch {
                expected: block.witness_digest,
                found: actual,
            });
        }
        index.insert(block.witness_digest, i);
    }
    Ok(index)
}

fn validate_subjects(
    subjects: &[ProofSubjectBinding],
    expected_kernel_version: u32,
) -> Result<(), ReplayError> {
    for (i, subj) in subjects.iter().enumerate() {
        if i > 0 {
            let prev = subjects[i - 1].subject_digest;
            if subj.subject_digest == prev {
                return Err(ReplayError::DuplicateSubject { subject: prev });
            }
            if subj.subject_digest < prev {
                return Err(ReplayError::UnsortedSubjects { index: i });
            }
        }
        if subj.cache_key.proof_kernel_version != expected_kernel_version {
            return Err(ReplayError::UnsupportedKernelVersion {
                expected: expected_kernel_version,
                found: subj.cache_key.proof_kernel_version,
            });
        }
        if !subj.cache_key.is_canonical() || subj.cache_key.obligation_hash != subj.subject_digest {
            return Err(ReplayError::NonCanonicalCacheKey {
                subject: subj.subject_digest,
            });
        }
    }
    Ok(())
}

fn ensure_expected_subjects_present(
    subjects: &[ProofSubjectBinding],
    expected: &[Digest],
) -> Result<(), ReplayError> {
    for &req in expected {
        if subjects
            .binary_search_by_key(&req, |s| s.subject_digest)
            .is_err()
        {
            return Err(ReplayError::MissingExpectedSubject { subject: req });
        }
    }
    Ok(())
}

/// Verified `O(1)` lookup cache indexed by interface-pinned [`ProofCacheKey`]
/// digest (`design/04-06 §4.3(3)`).
///
/// Can ONLY be constructed via [`ProofArtifactCache::from_verified`], ensuring
/// every cached witness passed full independent `--replay-only` verification.
#[derive(Clone, Debug)]
pub struct ProofArtifactCache {
    artifact: ZedProofArtifact,
    by_cache_key: FastHashMap<Digest, usize>,
    by_witness: FastHashMap<Digest, usize>,
}

impl ProofArtifactCache {
    /// Verifies `artifact` under `--replay-only` and builds an `O(1)` lookup
    /// cache keyed by [`ProofCacheKey::key_digest`].
    ///
    /// # Errors
    /// Returns [`ReplayError`] if verification fails.
    pub fn from_verified(
        artifact: ZedProofArtifact,
        ctx: &ReplayContext<'_>,
    ) -> Result<(Self, ReplayReport), ReplayError> {
        let report = verify_proof_artifact_replay_only(&artifact, ctx)?;
        let mut by_cache_key =
            FastHashMap::with_capacity_and_hasher(artifact.subjects.len(), Default::default());
        for (idx, s) in artifact.subjects.iter().enumerate() {
            if by_cache_key.insert(s.cache_key.key_digest(), idx).is_some() {
                return Err(ReplayError::DuplicateSubject {
                    subject: s.subject_digest,
                });
            }
        }
        let mut by_witness =
            FastHashMap::with_capacity_and_hasher(artifact.witnesses.len(), Default::default());
        for (idx, w) in artifact.witnesses.iter().enumerate() {
            by_witness.insert(w.witness_digest, idx);
        }
        Ok((
            Self {
                artifact,
                by_cache_key,
                by_witness,
            },
            report,
        ))
    }

    /// Looks up a previously verified `(binding, witness)` in `O(1)` time with
    /// zero heap allocation by precomputed [`ProofCacheKey::key_digest`].
    #[must_use]
    pub fn lookup_by_key_digest(
        &self,
        key_digest: Digest,
    ) -> Option<(&ProofSubjectBinding, &WitnessBlock)> {
        let &subj_idx = self.by_cache_key.get(&key_digest)?;
        let binding = self.artifact.subjects.get(subj_idx)?;
        let &wit_idx = self.by_witness.get(&binding.witness_digest)?;
        let witness = self.artifact.witnesses.get(wit_idx)?;
        Some((binding, witness))
    }

    /// Looks up a previously verified `(binding, witness)` in `O(1)` time with
    /// zero heap allocation directly from an interface-pinned [`ProofCacheKey`].
    #[must_use]
    pub fn lookup_key(&self, key: &ProofCacheKey) -> Option<(&ProofSubjectBinding, &WitnessBlock)> {
        self.lookup_by_key_digest(key.key_digest())
    }

    /// Returns the number of cached verified subject bindings.
    #[must_use]
    pub fn len(&self) -> usize {
        self.artifact.subjects.len()
    }

    /// Returns `true` when the cache contains zero verified subjects.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.artifact.subjects.is_empty()
    }
}
