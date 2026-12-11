#![forbid(unsafe_code)]

//! Fail-closed `TraceOrderCert` exact-version & DDG Tiers 1–3 trace-acyclicity
//! preservation verifier across e-graph rewrites (`R7-02a/egraph-cert`).

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_zir::{ValueId, VersionRank, ZirModule, ZirType};

use crate::Grade;
use crate::trace_order::{TraceOrderCert, verify_trace_order_cert};

use super::codec::{hash_compound_node, hash_scalar_node};
use super::error::{EGraphTraceVerifyReport, EGraphVerifyError};
use super::policy::VerifyPolicy;
use super::replay::verify_egraph_cert;
use super::term::{CertAcOp, CertNode, CertSort};
use super::trace_bind::verify_module_cert_binding;
use super::types::{EGraphCert, TraceOrderPreservationWitness};
use super::{EGRAPH_TERM_HASH_TAG, MAX_CERT_PRESERVED_VERSIONS};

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

type AcAccum = ([u128; 4], u128);

fn ac_leaf_accum(op: CertAcOp, d: Digest) -> AcAccum {
    let hash_pair = |tag: &str| {
        let mut h = Hasher::new(Domain::Cert);
        h.write_str(tag);
        h.write_u8(op as u8);
        h.write_digest(d);
        let b = h.finish().into_bytes();
        let lo = u128::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], b[12], b[13],
            b[14], b[15],
        ]);
        let hi = u128::from_le_bytes([
            b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23], b[24], b[25], b[26], b[27],
            b[28], b[29], b[30], b[31],
        ]);
        (lo, hi)
    };
    let (l0, l1) = hash_pair("zed.egraph_ac_elem_lo.v1");
    let (l2, l3) = hash_pair("zed.egraph_ac_elem_hi.v1");
    ([l0, l1, l2, l3], 1)
}

fn add_ac_accum(a: &mut AcAccum, b: AcAccum) {
    for i in 0..4 {
        a.0[i] = a.0[i].wrapping_add(b.0[i]);
    }
    a.1 = a.1.wrapping_add(b.1);
}

/// Computes strictly `O(|terms|)` associative-commutative flattened digests for
/// every node in `terms` using a 512-bit modular multiset accumulator so nested
/// same-op `AcMulti` chains and shared SSA DAGs never materialize flattened lists.
#[must_use]
pub(crate) fn compute_all_flat_ac_digests(terms: &[CertNode]) -> Option<Vec<Digest>> {
    let mut digests: Vec<Digest> = Vec::with_capacity(terms.len());
    let mut accums: Vec<Option<(CertAcOp, AcAccum)>> = Vec::with_capacity(terms.len());
    for (idx, node) in terms.iter().enumerate() {
        let mut valid = true;
        node.for_each_child(|c| valid &= (c.0 as usize) < idx);
        if !valid {
            return None;
        }
        let (digest, acc) = if let CertNode::AcMulti(op, args) = node {
            let mut sum: AcAccum = ([0; 4], 0);
            for &c in args {
                let ci = c.0 as usize;
                if let Some((cop, cacc)) = accums[ci]
                    && cop == *op
                {
                    add_ac_accum(&mut sum, cacc);
                } else {
                    add_ac_accum(&mut sum, ac_leaf_accum(*op, digests[ci]));
                }
            }
            let mut h = Hasher::new(Domain::Cert);
            h.write_str("zed.egraph_flat_ac.v1");
            h.write_u8(*op as u8);
            for lane in sum.0 {
                h.write_bytes(&lane.to_le_bytes());
            }
            h.write_bytes(&sum.1.to_le_bytes());
            (h.finish(), Some((*op, sum)))
        } else {
            let mut h = Hasher::new(Domain::Cert);
            h.write_str(EGRAPH_TERM_HASH_TAG);
            if !hash_scalar_node(&mut h, node) {
                hash_compound_node(&mut h, node, &digests);
            }
            (h.finish(), None)
        };
        digests.push(digest);
        accums.push(acc);
    }
    Some(digests)
}

pub(super) fn zir_type_to_cert_sort(ty: &ZirType) -> Option<CertSort> {
    match ty {
        ZirType::Int => Some(CertSort::Int),
        ZirType::Rat => Some(CertSort::Rat),
        ZirType::F64 => Some(CertSort::F64),
        ZirType::F32 => Some(CertSort::F32),
        ZirType::Bool => Some(CertSort::Bool),
        _ => None,
    }
}

pub(super) fn modules_metadata_equal(before: &ZirModule, after: &ZirModule) -> bool {
    before.funcs.len() == after.funcs.len()
        && before.entry == after.entry
        && before.cryptosafe_funcs == after.cryptosafe_funcs
        && before.memoized_funcs == after.memoized_funcs
        && before.intrinsics == after.intrinsics
        && before.cpu_tiers == after.cpu_tiers
        && before.tier_variants == after.tier_variants
        && before.foreign_imports == after.foreign_imports
        && before.c_exports == after.c_exports
        && before.linalg_tags == after.linalg_tags
        && before.ad_sites == after.ad_sites
}
