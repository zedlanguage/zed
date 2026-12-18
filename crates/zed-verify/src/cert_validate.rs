//! Structural validation and linear-witness replay for [`VerifyCert`].

use crate::cert::{FusionCert, LinearWitness, StepJustification, VerifyCert};
use crate::cert_codec::linear_witness_digest;
use crate::cert_error::CertError;
use crate::farkas::{FarkasConclusion, FarkasError, check_farkas_structure, verify_farkas};

/// Structurally validates `cert` in `O(|cert|)`: contiguous hash chaining,
/// strictly ascending matched/fusion node sets, disjoint fusion sides, and
/// canonical rows plus backward references of every embedded linear witness.
///
/// # Errors
/// Returns the first structural [`CertError`] encountered.
pub fn validate_verify_cert(cert: &VerifyCert) -> Result<(), CertError> {
    let mut cursor = cert.initial;
    for (index, step) in cert.steps.iter().enumerate() {
        if step.before != cursor {
            return Err(if index == 0 {
                CertError::InitialHashMismatch
            } else {
                CertError::BrokenChain { index }
            });
        }
        cursor = step.after;
        if !strictly_ascending(&step.matched) {
            return Err(CertError::UnsortedMatchedNodes { step: index });
        }
        if let StepJustification::LawMulti { sides, .. } = &step.justification
            && !canonical_law_sides(sides)
        {
            return Err(CertError::NonCanonicalLawSides { step: index });
        }
        for linear in step.justification.linear_witnesses() {
            check_farkas_structure(&linear.problem, &linear.cert).map_err(|source| {
                CertError::Linear {
                    step: index,
                    source,
                }
            })?;
        }
        if let StepJustification::Fusion(fusion) = &step.justification {
            check_fusion(index, fusion)?;
        }
    }
    if cursor != cert.final_addr {
        return Err(CertError::FinalHashMismatch);
    }
    Ok(())
}

fn canonical_law_sides(sides: &[LinearWitness]) -> bool {
    if sides.len() < 2 {
        return false;
    }
    let mut prev = linear_witness_digest(&sides[0]);
    for w in &sides[1..] {
        let next = linear_witness_digest(w);
        if prev >= next {
            return false;
        }
        prev = next;
    }
    true
}

/// Structurally validates `cert`, then independently replays every embedded
/// linear witness, returning the number of replayed witnesses.
///
/// # Errors
/// Returns the first structural or replay [`CertError`].
pub fn replay_linear_witnesses(cert: &VerifyCert) -> Result<usize, CertError> {
    validate_verify_cert(cert)?;
    let mut replayed = 0usize;
    for (index, step) in cert.steps.iter().enumerate() {
        for linear in step.justification.linear_witnesses() {
            verify_linear_witness(linear).map_err(|source| CertError::Linear {
                step: index,
                source,
            })?;
            replayed += 1;
        }
    }
    Ok(replayed)
}

/// Replays a standalone linear witness against its embedded constraint store.
///
/// # Errors
/// Returns a [`FarkasError`] describing the first rejected step.
pub fn verify_linear_witness(witness: &LinearWitness) -> Result<FarkasConclusion, FarkasError> {
    verify_farkas(&witness.problem, &witness.cert)
}

fn strictly_ascending(ids: &[u32]) -> bool {
    ids.windows(2).all(|w| w[0] < w[1])
}

fn check_fusion(step: usize, fusion: &FusionCert) -> Result<(), CertError> {
    if fusion.producers.is_empty() || fusion.consumers.is_empty() {
        return Err(CertError::EmptyFusionSet { step });
    }
    if !strictly_ascending(&fusion.producers) || !strictly_ascending(&fusion.consumers) {
        return Err(CertError::UnsortedFusionSet { step });
    }
    // Linear merge over two strictly ascending sets detects any shared node.
    let (mut i, mut j) = (0usize, 0usize);
    while let (Some(&p), Some(&c)) = (fusion.producers.get(i), fusion.consumers.get(j)) {
        if p == c {
            return Err(CertError::OverlappingFusionSets { step, node: p });
        }
        if p < c {
            i += 1;
        } else {
            j += 1;
        }
    }
    Ok(())
}
