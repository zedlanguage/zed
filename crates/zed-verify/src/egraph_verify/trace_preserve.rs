#![forbid(unsafe_code)]

//! Fail-closed `TraceOrderCert` exact-version & DDG Tiers 1–3 trace-acyclicity
//! preservation verifier across e-graph rewrites (`R7-02a/egraph-cert`).

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_zir::{ValueId, VersionRank, ZirModule};

use crate::Grade;
use crate::trace_order::{TraceOrderCert, verify_trace_order_cert};

use super::MAX_CERT_PRESERVED_VERSIONS;
use super::error::{EGraphTraceVerifyReport, EGraphVerifyError};
use super::policy::VerifyPolicy;
use super::replay::verify_egraph_cert;
use super::trace_bind::verify_module_cert_binding;
use super::types::{EGraphCert, TraceOrderPreservationWitness};

/// Independently verifies `cert`, both `before_trace` (against `before_module`)
/// and `after_trace` (against `after_module`), cryptographic digest bindings,
/// and exact `VersionRank` preservation across every post-rewrite versioned value.
pub fn verify_egraph_cert_with_trace_order(
    cert: &EGraphCert,
    policy: &VerifyPolicy,
    before_module: &ZirModule,
    before_trace: &TraceOrderCert,
    after_module: &ZirModule,
    after_trace: &TraceOrderCert,
    interner: &Interner,
) -> Result<EGraphTraceVerifyReport, EGraphVerifyError> {
    let egraph = verify_egraph_cert(cert, policy)?;
    let Some(witness) = &cert.trace_preservation else {
        return Err(EGraphVerifyError::MissingTraceWitness);
    };
    if witness.preserved_versions.len() > MAX_CERT_PRESERVED_VERSIONS {
        return Err(EGraphVerifyError::LimitExceeded {
            field: "preserved_versions",
            count: witness.preserved_versions.len(),
            limit: MAX_CERT_PRESERVED_VERSIONS,
        });
    }

    let before_rep =
        verify_trace_order_cert(before_module, before_trace, interner).map_err(|source| {
            EGraphVerifyError::TraceOrderFailed {
                side: "before",
                source,
            }
        })?;
    let after_rep =
        verify_trace_order_cert(after_module, after_trace, interner).map_err(|source| {
            EGraphVerifyError::TraceOrderFailed {
                side: "after",
                source,
            }
        })?;

    check_trace_digests(witness, &before_rep, &after_rep)?;
    verify_preserved_versions(witness, before_module, after_module)?;
    let egraph = verify_module_cert_binding(cert, policy, &egraph, before_module, after_module)?;

    let grade = if matches!(before_rep.grade, Grade::Checked)
        || matches!(after_rep.grade, Grade::Checked)
        || matches!(egraph.grade, Grade::Checked)
    {
        Grade::Checked
    } else {
        Grade::Proved
    };

    Ok(EGraphTraceVerifyReport {
        grade,
        egraph,
        before_trace_digest: before_rep.cert_digest,
        after_trace_digest: after_rep.cert_digest,
        preserved_version_count: witness.preserved_versions.len(),
    })
}

fn check_trace_digests(
    witness: &TraceOrderPreservationWitness,
    before_rep: &crate::TraceOrderReport,
    after_rep: &crate::TraceOrderReport,
) -> Result<(), EGraphVerifyError> {
    if before_rep.module_alpha_hash != witness.before_module_alpha_hash {
        return Err(EGraphVerifyError::TraceDigestMismatch {
            field: "before_module_alpha_hash",
        });
    }
    if before_rep.cert_digest != witness.before_trace_cert_digest {
        return Err(EGraphVerifyError::TraceDigestMismatch {
            field: "before_trace_cert_digest",
        });
    }
    if after_rep.module_alpha_hash != witness.after_module_alpha_hash {
        return Err(EGraphVerifyError::TraceDigestMismatch {
            field: "after_module_alpha_hash",
        });
    }
    if after_rep.cert_digest != witness.after_trace_cert_digest {
        return Err(EGraphVerifyError::TraceDigestMismatch {
            field: "after_trace_cert_digest",
        });
    }
    Ok(())
}

fn verify_preserved_versions(
    witness: &TraceOrderPreservationWitness,
    before_module: &ZirModule,
    after_module: &ZirModule,
) -> Result<(), EGraphVerifyError> {
    let before_ranks: FastHashMap<ValueId, VersionRank> = before_module
        .ddg_ranks
        .iter()
        .map(|e| (e.value, e.version_rank))
        .collect();
    let after_ranks: FastHashMap<ValueId, VersionRank> = after_module
        .ddg_ranks
        .iter()
        .map(|e| (e.value, e.version_rank))
        .collect();

    let mut prev_after: Option<ValueId> = None;
    let mut covered_after: FastHashMap<ValueId, VersionRank> =
        FastHashMap::with_capacity_and_hasher(witness.preserved_versions.len(), Default::default());

    for entry in &witness.preserved_versions {
        if let Some(prev) = prev_after
            && entry.after_value <= prev
        {
            return Err(EGraphVerifyError::InvalidPreservedVersions {
                value: entry.after_value,
            });
        }
        prev_after = Some(entry.after_value);

        if (entry.before_value.0 as usize) >= before_module.values.len()
            || (entry.after_value.0 as usize) >= after_module.values.len()
        {
            return Err(EGraphVerifyError::InvalidPreservedVersions {
                value: entry.after_value,
            });
        }
        let Some(&b_rank) = before_ranks.get(&entry.before_value) else {
            return Err(EGraphVerifyError::VersionRankMismatch {
                after_value: entry.after_value,
                before_value: entry.before_value,
            });
        };
        let Some(&a_rank) = after_ranks.get(&entry.after_value) else {
            return Err(EGraphVerifyError::VersionRankMismatch {
                after_value: entry.after_value,
                before_value: entry.before_value,
            });
        };
        if b_rank != entry.expected_rank || a_rank != entry.expected_rank {
            return Err(EGraphVerifyError::VersionRankMismatch {
                after_value: entry.after_value,
                before_value: entry.before_value,
            });
        }
        covered_after.insert(entry.after_value, a_rank);
    }

    for entry in &after_module.ddg_ranks {
        if !covered_after.contains_key(&entry.value) {
            return Err(EGraphVerifyError::InvalidPreservedVersions { value: entry.value });
        }
    }
    Ok(())
}
