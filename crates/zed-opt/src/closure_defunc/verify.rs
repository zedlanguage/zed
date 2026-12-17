//! Tiny-TCB independent certificate builder and verifier for
//! [`crate::closure_defunc`].
//!
//! Independently re-validates both `before` and `after` ZIR modules, checks
//! framed BLAKE3 `Domain::Zir` commitments, verifies every devirtualized
//! `ApplyTarget::Indirect` entry and specialized unboxed `FuncDef` arity, and
//! confirms `@cryptosafe` functions remain untouched.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_ds::Id;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_zir::{
    ApplyTarget, FuncId, NodeId, NodeKind, ZirError, ZirModule, alpha_hash_module, validate_module,
};

use crate::closure_defunc::analyze::compute_cryptosafe_regions;

/// Domain-separation version tag for [`ClosureDefuncCert`] BLAKE3 commitments.
pub const CLOSURE_DEFUNC_CERT_HASH_TAG: &str = "zed.opt.closure_defunc_cert.v1";

/// Maximum number of tagged variants allowed in a certified defunctionalization switch.
pub const MAX_CERT_SWITCH_TAGS: u8 = 4;

/// Devirtualization mode recorded in a [`ClosureDefuncCertEntry`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DevirtMode {
    /// Unique known closure rewritten to `ApplyTarget::Direct`.
    Direct,
    /// Small closed set (`2..=4`) rewritten to a tagged-switch `Gamma`.
    Switch(u8),
}

/// One certified `ApplyTarget::Indirect` devirtualization entry.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ClosureDefuncCertEntry {
    /// Original `ApplyTarget::Indirect` node ID in `before`.
    pub apply_nid: NodeId,
    /// Rewrite mode (`Direct` or `Switch(k)`).
    pub mode: DevirtMode,
    /// Source `NodeKind::Lambda` node IDs in `before`.
    pub source_lambdas: Vec<NodeId>,
    /// Specialized unboxed `FuncId`s created in `after`.
    pub specialized_funcs: Vec<FuncId>,
    /// Capture counts corresponding to each `(source_lambda, specialized_func)`.
    pub capture_counts: Vec<u32>,
}

/// Cryptographically framed certificate for [`crate::closure_defunc::defunctionalize_known_closures`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosureDefuncCert {
    /// α-invariant `Domain::Zir` hash of the input module.
    pub before_hash: Digest,
    /// α-invariant `Domain::Zir` hash of the output module.
    pub after_hash: Digest,
    /// Per-callsite devirtualization records.
    pub entries: Vec<ClosureDefuncCertEntry>,
    /// Framed BLAKE3 commitment binding tag, hashes, and entries.
    pub cert_digest: Digest,
}

/// Independent audit report returned by [`verify_closure_defunc_cert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClosureDefuncAuditReport {
    /// Number of certified devirtualization entries verified.
    pub entries_verified: usize,
    /// Count of `ApplyTarget::Indirect` nodes in `before`.
    pub indirect_before: usize,
    /// Count of `ApplyTarget::Indirect` nodes in `after`.
    pub indirect_after: usize,
    /// Number of `@cryptosafe` functions verified unmodified.
    pub cryptosafe_checked: usize,
}

/// Fail-closed verification errors for [`ClosureDefuncCert`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ClosureDefuncCertError {
    /// `before` or `after` ZIR failed structural validation.
    #[error("ZIR validation failed during closure defunc cert check: {0}")]
    InvalidZir(#[from] ZirError),
    /// `before_hash` does not match `alpha_hash_module(before)`.
    #[error("closure defunc cert before_hash mismatch")]
    BeforeHashMismatch,
    /// `after_hash` does not match `alpha_hash_module(after)`.
    #[error("closure defunc cert after_hash mismatch")]
    AfterHashMismatch,
    /// `cert_digest` commitment does not match recomputed digest.
    #[error("closure defunc cert digest mismatch")]
    DigestMismatch,
    /// A certificate entry references a missing or malformed node/function.
    #[error("invalid closure defunc cert entry for {apply_nid}: {reason}")]
    InvalidEntry {
        /// Call-site node ID.
        apply_nid: NodeId,
        /// Human-readable failure reason.
        reason: &'static str,
    },
    /// A `@cryptosafe` function was altered or targeted.
    #[error("closure defunc violated @cryptosafe isolation for {func}")]
    CryptosafeViolation {
        /// Violated `@cryptosafe` function ID.
        func: FuncId,
    },
    /// Output module did not reduce indirect calls when entries are non-empty.
    #[error("indirect call count did not decrease ({before} -> {after})")]
    IndirectCountNotReduced {
        /// Indirect apply count in `before`.
        before: usize,
        /// Indirect apply count in `after`.
        after: usize,
    },
}

/// Builds a framed [`ClosureDefuncCert`] committing `before`, `after`, and `entries`.
///
/// # Errors
/// Returns [`ClosureDefuncCertError::InvalidZir`] if hashing fails on malformed ZIR.
pub fn build_closure_defunc_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    entries: Vec<ClosureDefuncCertEntry>,
) -> Result<ClosureDefuncCert, ClosureDefuncCertError> {
    let before_hash = alpha_hash_module(before, interner)?;
    let after_hash = alpha_hash_module(after, interner)?;
    let cert_digest = compute_cert_digest(before_hash, after_hash, &entries);
    Ok(ClosureDefuncCert {
        before_hash,
        after_hash,
        entries,
        cert_digest,
    })
}

/// Independently verifies `cert` against `before` and `after` fail-closed.
///
/// # Errors
/// Returns [`ClosureDefuncCertError`] on any hash mismatch, arity mismatch,
/// `@cryptosafe` violation, or unreduced indirect call count.
pub fn verify_closure_defunc_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    cert: &ClosureDefuncCert,
) -> Result<ClosureDefuncAuditReport, ClosureDefuncCertError> {
    validate_module(before)?;
    validate_module(after)?;

    let before_hash = alpha_hash_module(before, interner)?;
    if before_hash != cert.before_hash {
        return Err(ClosureDefuncCertError::BeforeHashMismatch);
    }
    let after_hash = alpha_hash_module(after, interner)?;
    if after_hash != cert.after_hash {
        return Err(ClosureDefuncCertError::AfterHashMismatch);
    }
    let expected_digest = compute_cert_digest(before_hash, after_hash, &cert.entries);
    if expected_digest != cert.cert_digest {
        return Err(ClosureDefuncCertError::DigestMismatch);
    }

    let before_crypto = compute_cryptosafe_regions(before);
    verify_cryptosafe_preserved(before, after)?;

    for entry in &cert.entries {
        verify_entry(before, after, &before_crypto, entry)?;
    }

    let indirect_before = count_live_indirect_applies(before);
    let indirect_after = count_live_indirect_applies(after);
    if !cert.entries.is_empty() && indirect_after >= indirect_before {
        return Err(ClosureDefuncCertError::IndirectCountNotReduced {
            before: indirect_before,
            after: indirect_after,
        });
    }

    Ok(ClosureDefuncAuditReport {
        entries_verified: cert.entries.len(),
        indirect_before,
        indirect_after,
        cryptosafe_checked: before.cryptosafe_funcs.len(),
    })
}

fn compute_cert_digest(
    before_hash: Digest,
    after_hash: Digest,
    entries: &[ClosureDefuncCertEntry],
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(CLOSURE_DEFUNC_CERT_HASH_TAG);
    h.write_digest(before_hash);
    h.write_digest(after_hash);
    h.write_u64(entries.len() as u64);
    for e in entries {
        h.write_u32(e.apply_nid.0);
        match e.mode {
            DevirtMode::Direct => h.write_tag(1),
            DevirtMode::Switch(k) => {
                h.write_tag(2);
                h.write_tag(k);
            }
        }
        h.write_u64(e.source_lambdas.len() as u64);
        for &l in &e.source_lambdas {
            h.write_u32(l.0);
        }
        h.write_u64(e.specialized_funcs.len() as u64);
        for &f in &e.specialized_funcs {
            h.write_u32(f.0);
        }
        h.write_u64(e.capture_counts.len() as u64);
        for &c in &e.capture_counts {
            h.write_u32(c);
        }
    }
    h.finish()
}

fn verify_cryptosafe_preserved(
    before: &ZirModule,
    after: &ZirModule,
) -> Result<(), ClosureDefuncCertError> {
    if before.cryptosafe_funcs != after.cryptosafe_funcs {
        let fid = before
            .cryptosafe_funcs
            .first()
            .copied()
            .unwrap_or(FuncId(0));
        return Err(ClosureDefuncCertError::CryptosafeViolation { func: fid });
    }
    for &fid in &before.cryptosafe_funcs {
        let preserved = before
            .funcs
            .get(fid)
            .zip(after.funcs.get(fid))
            .is_some_and(|(bf, af)| regions_structurally_equal(before, bf.body, after, af.body));
        if !preserved {
            return Err(ClosureDefuncCertError::CryptosafeViolation { func: fid });
        }
    }
    Ok(())
}

fn verify_entry(
    before: &ZirModule,
    after: &ZirModule,
    before_crypto: &[bool],
    entry: &ClosureDefuncCertEntry,
) -> Result<(), ClosureDefuncCertError> {
    let err = |reason| ClosureDefuncCertError::InvalidEntry {
        apply_nid: entry.apply_nid,
        reason,
    };
    let Some(apply_node) = before.nodes.get(entry.apply_nid) else {
        return Err(err("apply_nid out of bounds in before"));
    };
    if !matches!(
        apply_node.kind,
        NodeKind::Apply {
            target: ApplyTarget::Indirect
        }
    ) {
        return Err(err("apply_nid is not ApplyTarget::Indirect in before"));
    }
    if *before_crypto
        .get(apply_node.region.index())
        .unwrap_or(&true)
    {
        return Err(err("apply_nid resides in @cryptosafe region"));
    }

    let expected_len = match entry.mode {
        DevirtMode::Direct => 1usize,
        DevirtMode::Switch(k) if (2..=MAX_CERT_SWITCH_TAGS).contains(&k) => k as usize,
        DevirtMode::Switch(_) => return Err(err("switch tag count outside 2..=4")),
    };
    if entry.source_lambdas.len() != expected_len
        || entry.specialized_funcs.len() != expected_len
        || entry.capture_counts.len() != expected_len
    {
        return Err(err("entry vector lengths do not match mode"));
    }

    for i in 0..expected_len {
        let lam_nid = entry.source_lambdas[i];
        let spec_fid = entry.specialized_funcs[i];
        let cap_cnt = entry.capture_counts[i] as usize;

        let Some(lam_node) = before.nodes.get(lam_nid) else {
            return Err(err("source_lambda out of bounds in before"));
        };
        if *before_crypto.get(lam_node.region.index()).unwrap_or(&true) {
            return Err(err("source_lambda resides in @cryptosafe region"));
        }
        let NodeKind::Lambda {
            param_count,
            result_count,
            ..
        } = lam_node.kind
        else {
            return Err(err("source_lambda is not NodeKind::Lambda"));
        };
        let actual_caps = before
            .node_inputs(lam_nid)
            .map_or(0, <[zed_zir::ValueId]>::len);
        if actual_caps != cap_cnt {
            return Err(err("capture_count mismatch with source_lambda"));
        }
        let Some(spec_def) = after.funcs.get(spec_fid) else {
            return Err(err("specialized_func missing in after"));
        };
        if spec_def.exported {
            return Err(err("specialized_func must not be exported"));
        }
        let Some(spec_reg) = after.regions.get(spec_def.body) else {
            return Err(err("specialized_func body missing in after"));
        };
        if spec_reg.params.len() != param_count as usize + cap_cnt
            || spec_reg.results.len() != result_count as usize
        {
            return Err(err("specialized_func arity mismatch with source_lambda"));
        }
    }
    Ok(())
}

fn count_live_indirect_applies(module: &ZirModule) -> usize {
    let mut visited = vec![false; module.regions.len()];
    let mut stack: Vec<_> = module
        .funcs
        .iter_enumerated()
        .map(|(_, f)| f.body)
        .collect();
    let mut children = Vec::new();
    let mut count = 0usize;
    while let Some(rid) = stack.pop() {
        let ridx = rid.index();
        if ridx >= visited.len() || visited[ridx] {
            continue;
        }
        visited[ridx] = true;
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                if matches!(
                    node.kind,
                    NodeKind::Apply {
                        target: ApplyTarget::Indirect
                    }
                ) {
                    count += 1;
                }
                children.clear();
                crate::closure_defunc::clone::push_child_regions(module, node.kind, &mut children);
                stack.extend_from_slice(&children);
            }
        }
    }
    count
}

fn regions_structurally_equal(
    before: &ZirModule,
    b_rid: zed_zir::RegionId,
    after: &ZirModule,
    a_rid: zed_zir::RegionId,
) -> bool {
    let (Some(br), Some(ar)) = (before.regions.get(b_rid), after.regions.get(a_rid)) else {
        return false;
    };
    let same_hdr = br.kind == ar.kind
        && br.params.len() == ar.params.len()
        && br.results.len() == ar.results.len()
        && br.nodes.len() == ar.nodes.len();
    if !same_hdr {
        return false;
    }
    let mut b_children = Vec::new();
    let mut a_children = Vec::new();
    for (&bnid, &anid) in br.nodes.iter().zip(&ar.nodes) {
        let (Some(bn), Some(an)) = (before.nodes.get(bnid), after.nodes.get(anid)) else {
            return false;
        };
        let target_eq = match (bn.kind, an.kind) {
            (NodeKind::Apply { target: bt }, NodeKind::Apply { target: at }) => bt == at,
            _ => true,
        };
        let same_node = bn.inputs.len == an.inputs.len
            && bn.outputs.len == an.outputs.len
            && std::mem::discriminant(&bn.kind) == std::mem::discriminant(&an.kind)
            && target_eq;
        b_children.clear();
        a_children.clear();
        super::clone::push_child_regions(before, bn.kind, &mut b_children);
        super::clone::push_child_regions(after, an.kind, &mut a_children);
        let children_eq = b_children.len() == a_children.len()
            && b_children
                .iter()
                .zip(&a_children)
                .all(|(&bc, &ac)| regions_structurally_equal(before, bc, after, ac));
        if !(same_node && children_eq) {
            return false;
        }
    }
    true
}
