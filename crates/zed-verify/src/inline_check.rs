//! Independent tiny-TCB certificate verifier for bounded ZIR inlining
//! (`inline_small` / `inline_leaf`, `docs/TODO.md §6.1`).
//!
//! Verifies every inlined call site in strictly iterative `O(V + E + |C|)` time
//! using only Layer 0/1 dependencies (`zed-ds`, `zed-hash`, `zed-intern`, `zed-zir`):
//! domain-separated BLAKE3 digest, bounded `<= 1.35x` growth, `noinline` and
//! Tarjan-SCC non-recursion, `@cryptosafe` & `@fuel` boundary isolation,
//! alpha-renaming structural body match, argument/return edge wiring, and
//! failure-atom edge preservation.

use thiserror::Error;
use zed_ds::Id;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_zir::{
    FuncId, NodeId, RegionId, ValueId, ZirError, ZirModule, alpha_hash_module, validate_module,
};

use crate::Grade;
use crate::inline_check_replay::{compute_recursive_func_mask, verify_inline_site};

/// Domain-separation tag for BLAKE3 [`InlineCert`] commitments.
pub const INLINE_CERT_HASH_TAG: &str = "zed.verify.inline_cert.v1";

/// Maximum permitted post-inlining node growth numerator (`1.35x = 135 / 100`).
pub const MAX_INLINE_GROWTH_NUM: u64 = 135;

/// Maximum permitted post-inlining node growth denominator (`1.35x = 135 / 100`).
pub const MAX_INLINE_GROWTH_DEN: u64 = 100;

/// Per-call-site witness proving a single inlined direct call preserves semantics.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InlineSiteCert {
    /// Caller function owning `call_node`.
    pub caller_func: FuncId,
    /// Callee function whose body was spliced in.
    pub callee_func: FuncId,
    /// Original `Apply(Direct(callee_func))` node in `before`.
    pub call_node: NodeId,
    /// Enclosing region of `call_node` in `before`.
    pub caller_region: RegionId,
    /// Whether `caller_func` is marked `@cryptosafe`.
    pub caller_cryptosafe: bool,
    /// Whether `callee_func` is marked `@cryptosafe`.
    pub callee_cryptosafe: bool,
    /// Optional `@fuel` budget on `caller_func`.
    pub caller_fuel: Option<u64>,
    /// Optional `@fuel` budget on `callee_func`.
    pub callee_fuel: Option<u64>,
    /// Whether `callee_func` is annotated `@noinline`.
    pub callee_noinline: bool,
    /// Call-site argument values in `before`.
    pub arg_values: Vec<ValueId>,
    /// Spliced return values in `after` replacing the call outputs.
    pub return_values: Vec<ValueId>,
    /// Spliced node IDs in `after` matching callee body nodes in order.
    pub spliced_nodes: Vec<NodeId>,
    /// Alpha-renaming bijection pairs `(callee_val_before, spliced_val_after)`.
    pub value_map: Vec<(ValueId, ValueId)>,
    /// Region alpha-renaming pairs `(callee_reg_before, spliced_reg_after)`.
    pub region_map: Vec<(RegionId, RegionId)>,
    /// Failure atoms admitted by the callee that must be preserved after splicing.
    pub preserved_failure_atoms: Vec<SymId>,
}

/// Complete domain-separated certificate covering one bounded inlining round.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InlineCert {
    /// Canonical alpha-invariant BLAKE3 hash of the pre-inlining `ZirModule`.
    pub before_hash: Digest,
    /// Canonical alpha-invariant BLAKE3 hash of the post-inlining `ZirModule`.
    pub after_hash: Digest,
    /// Growth cap numerator (must satisfy `num / den <= 135 / 100`).
    pub max_growth_num: u64,
    /// Growth cap denominator (must be non-zero).
    pub max_growth_den: u64,
    /// Ordered per-site inlining witnesses.
    pub sites: Vec<InlineSiteCert>,
    /// Domain-separated BLAKE3 commitment over all fields above.
    pub cert_digest: Digest,
}

/// Audit report returned upon successful independent verification of [`InlineCert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InlineAuditReport {
    /// Verification grade (`Grade::Proved`).
    pub grade: Grade,
    /// Number of inlined call sites verified.
    pub sites_verified: usize,
    /// Total node count before inlining.
    pub nodes_before: usize,
    /// Total node count after inlining.
    pub nodes_after: usize,
    /// Verified pre-inlining module digest.
    pub before_hash: Digest,
    /// Verified post-inlining module digest.
    pub after_hash: Digest,
    /// Verified certificate commitment digest.
    pub cert_digest: Digest,
}

/// Fail-closed error variants produced by [`verify_inline_cert`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum InlineCheckError {
    /// The pre-inlining module failed structural ZIR validation.
    #[error("invalid before ZIR module: {0}")]
    InvalidBeforeModule(ZirError),
    /// The post-inlining module failed structural ZIR validation.
    #[error("invalid after ZIR module: {0}")]
    InvalidAfterModule(ZirError),
    /// Certificate commitment digest does not match canonical recomputation.
    #[error("inline certificate digest mismatch")]
    CertDigestMismatch,
    /// Pre-inlining module alpha-hash does not match `cert.before_hash`.
    #[error("inline certificate before-module hash mismatch")]
    BeforeHashMismatch,
    /// Post-inlining module alpha-hash does not match `cert.after_hash`.
    #[error("inline certificate after-module hash mismatch")]
    AfterHashMismatch,
    /// Declared growth cap is zero-denominator or exceeds `1.35x`.
    #[error("invalid growth cap {cap_num}/{cap_den} (must be > 0 and <= 135/100)")]
    InvalidGrowthCap {
        /// Declared numerator.
        cap_num: u64,
        /// Declared denominator.
        cap_den: u64,
    },
    /// Post-inlining module node count exceeds the bounded growth cap.
    #[error("inlining growth cap exceeded: {after_nodes} > {before_nodes} * {cap_num}/{cap_den}")]
    GrowthCapExceeded {
        /// Pre-inlining node count.
        before_nodes: usize,
        /// Post-inlining node count.
        after_nodes: usize,
        /// Cap numerator.
        cap_num: u64,
        /// Cap denominator.
        cap_den: u64,
    },
    /// Same `call_node` appears more than once in `cert.sites`.
    #[error("duplicate inline call site {call_node}")]
    DuplicateCallSite {
        /// Duplicated call node handle.
        call_node: NodeId,
    },
    /// Out-of-bounds function, region, node, or value handle in a site witness.
    #[error("out-of-bounds handle in inline site {site_index}")]
    InvalidSiteId {
        /// Zero-based index into `cert.sites`.
        site_index: usize,
    },
    /// Attempted to inline a callee marked `@noinline`.
    #[error("refused to inline @noinline callee {callee}")]
    NoinlineCallee {
        /// Forbidden callee function.
        callee: FuncId,
    },
    /// Attempted to inline a self- or mutually-recursive callee.
    #[error("refused to inline recursive callee {callee}")]
    RecursiveCallee {
        /// Recursive callee function.
        callee: FuncId,
    },
    /// Attempted to inline across an incompatible `@cryptosafe` boundary.
    #[error("@cryptosafe boundary violation between caller {caller} and callee {callee}")]
    CryptosafeBoundaryViolation {
        /// Caller function.
        caller: FuncId,
        /// Callee function.
        callee: FuncId,
    },
    /// Attempted to drop or exceed `@fuel` constraints across inlining.
    #[error("@fuel boundary violation between caller {caller} and callee {callee}")]
    FuelBoundaryViolation {
        /// Caller function.
        caller: FuncId,
        /// Callee function.
        callee: FuncId,
    },
    /// `call_node` is not a direct `Apply(callee_func)` in `caller_region`.
    #[error("call site {call_node} does not target expected callee")]
    CallSiteTargetMismatch {
        /// Mismatched call node.
        call_node: NodeId,
    },
    /// Call-site argument edges do not match callee parameter wiring.
    #[error("argument edge wiring mismatch at call site {call_node}")]
    ArgWiringMismatch {
        /// Call node with mismatched arguments.
        call_node: NodeId,
    },
    /// Spliced return values do not match mapped callee region results.
    #[error("return edge wiring mismatch at call site {call_node}")]
    ReturnWiringMismatch {
        /// Call node with mismatched returns.
        call_node: NodeId,
    },
    /// A spliced node references a value not bound by the alpha-renaming map.
    #[error("unbound spliced value {value} at call site {call_node}")]
    UnboundSplicedValue {
        /// Call node being verified.
        call_node: NodeId,
        /// Unbound value handle.
        value: ValueId,
    },
    /// Spliced body node kind or output wiring diverges from callee body.
    #[error("structural body mismatch at call site {call_node} for callee node {callee_node}")]
    StructuralBodyMismatch {
        /// Call node being verified.
        call_node: NodeId,
        /// Divergent callee node.
        callee_node: NodeId,
    },
    /// A callee failure atom edge was dropped during inlining.
    #[error("failure atom {atom:?} dropped at call site {call_node}")]
    FailureAtomDropped {
        /// Call node being verified.
        call_node: NodeId,
        /// Dropped failure atom symbol.
        atom: SymId,
    },
}

/// Computes the canonical `#cert`-domain BLAKE3 digest of an [`InlineCert`].
#[must_use]
pub fn compute_inline_cert_digest(
    before_hash: Digest,
    after_hash: Digest,
    max_growth_num: u64,
    max_growth_den: u64,
    sites: &[InlineSiteCert],
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(INLINE_CERT_HASH_TAG);
    h.write_bytes(before_hash.as_bytes());
    h.write_bytes(after_hash.as_bytes());
    h.write_u64(max_growth_num);
    h.write_u64(max_growth_den);
    h.write_u64(sites.len() as u64);
    for s in sites {
        hash_inline_site(&mut h, s);
    }
    h.finish()
}

fn hash_inline_site(h: &mut Hasher, s: &InlineSiteCert) {
    h.write_u64(u64::from(s.caller_func.0));
    h.write_u64(u64::from(s.callee_func.0));
    h.write_u64(u64::from(s.call_node.0));
    h.write_u64(u64::from(s.caller_region.0));
    h.write_bool(s.caller_cryptosafe);
    h.write_bool(s.callee_cryptosafe);
    hash_opt_u64(h, s.caller_fuel);
    hash_opt_u64(h, s.callee_fuel);
    h.write_bool(s.callee_noinline);
    hash_id_slice(h, &s.arg_values);
    hash_id_slice(h, &s.return_values);
    hash_id_slice(h, &s.spliced_nodes);
    h.write_u64(s.value_map.len() as u64);
    for &(k, v) in &s.value_map {
        h.write_u64(u64::from(k.0));
        h.write_u64(u64::from(v.0));
    }
    h.write_u64(s.region_map.len() as u64);
    for &(k, v) in &s.region_map {
        h.write_u64(u64::from(k.0));
        h.write_u64(u64::from(v.0));
    }
    h.write_u64(s.preserved_failure_atoms.len() as u64);
    for &atom in &s.preserved_failure_atoms {
        h.write_u64(u64::from(atom.0));
    }
}

fn hash_opt_u64(h: &mut Hasher, val: Option<u64>) {
    match val {
        None => h.write_tag(0),
        Some(v) => {
            h.write_tag(1);
            h.write_u64(v);
        }
    }
}

fn hash_id_slice<I: Id>(h: &mut Hasher, items: &[I]) {
    h.write_u64(items.len() as u64);
    for &item in items {
        h.write_u64(u64::from(item.to_u32()));
    }
}

/// Builds a domain-separated [`InlineCert`] from `(before, after, sites)` using
/// the default `1.35x` growth cap.
pub fn build_inline_cert(
    before: &ZirModule,
    after: &ZirModule,
    sites: Vec<InlineSiteCert>,
    interner: &Interner,
) -> Result<InlineCert, InlineCheckError> {
    let before_hash =
        alpha_hash_module(before, interner).map_err(InlineCheckError::InvalidBeforeModule)?;
    let after_hash =
        alpha_hash_module(after, interner).map_err(InlineCheckError::InvalidAfterModule)?;
    let cert_digest = compute_inline_cert_digest(
        before_hash,
        after_hash,
        MAX_INLINE_GROWTH_NUM,
        MAX_INLINE_GROWTH_DEN,
        &sites,
    );
    Ok(InlineCert {
        before_hash,
        after_hash,
        max_growth_num: MAX_INLINE_GROWTH_NUM,
        max_growth_den: MAX_INLINE_GROWTH_DEN,
        sites,
        cert_digest,
    })
}

/// Independently verifies `cert` against `(before, after)` in strictly
/// iterative `O(V + E + |C|)` time and returns [`Grade::Proved`] on success.
pub fn verify_inline_cert(
    before: &ZirModule,
    after: &ZirModule,
    cert: &InlineCert,
    interner: &Interner,
) -> Result<InlineAuditReport, InlineCheckError> {
    validate_module(before).map_err(InlineCheckError::InvalidBeforeModule)?;
    validate_module(after).map_err(InlineCheckError::InvalidAfterModule)?;
    let expected = compute_inline_cert_digest(
        cert.before_hash,
        cert.after_hash,
        cert.max_growth_num,
        cert.max_growth_den,
        &cert.sites,
    );
    if expected != cert.cert_digest {
        return Err(InlineCheckError::CertDigestMismatch);
    }
    let before_hash =
        alpha_hash_module(before, interner).map_err(InlineCheckError::InvalidBeforeModule)?;
    if before_hash != cert.before_hash {
        return Err(InlineCheckError::BeforeHashMismatch);
    }
    let after_hash =
        alpha_hash_module(after, interner).map_err(InlineCheckError::InvalidAfterModule)?;
    if after_hash != cert.after_hash {
        return Err(InlineCheckError::AfterHashMismatch);
    }
    check_growth_cap(before.nodes.len(), after.nodes.len(), cert)?;

    let recursive = compute_recursive_func_mask(before);
    let mut seen_calls = vec![false; before.nodes.len()];
    for (idx, site) in cert.sites.iter().enumerate() {
        verify_inline_site(before, after, site, idx, &recursive, &mut seen_calls)?;
    }
    Ok(InlineAuditReport {
        grade: Grade::Proved,
        sites_verified: cert.sites.len(),
        nodes_before: before.nodes.len(),
        nodes_after: after.nodes.len(),
        before_hash,
        after_hash,
        cert_digest: cert.cert_digest,
    })
}

fn check_growth_cap(
    before_nodes: usize,
    after_nodes: usize,
    cert: &InlineCert,
) -> Result<(), InlineCheckError> {
    if cert.max_growth_den == 0
        || u128::from(cert.max_growth_num) * u128::from(MAX_INLINE_GROWTH_DEN)
            > u128::from(MAX_INLINE_GROWTH_NUM) * u128::from(cert.max_growth_den)
    {
        return Err(InlineCheckError::InvalidGrowthCap {
            cap_num: cert.max_growth_num,
            cap_den: cert.max_growth_den,
        });
    }
    if before_nodes > 0
        && (after_nodes as u128) * u128::from(cert.max_growth_den)
            > (before_nodes as u128) * u128::from(cert.max_growth_num)
    {
        return Err(InlineCheckError::GrowthCapExceeded {
            before_nodes,
            after_nodes,
            cap_num: cert.max_growth_num,
            cap_den: cert.max_growth_den,
        });
    }
    Ok(())
}
