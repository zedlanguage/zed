//! Independent tiny-TCB Layer 0/1 certificate verifier for UMP-3A
//! Inter-Procedural SROA (`design/05-compilation-and-runtime/10-unified-memory-plan.md` §3.3).
//!
//! Strictly TCB-isolated: depends ONLY on Layer 0/1 primitives (`zed-ds`,
//! `zed-hash`, `zed-intern`, `zed-zir`) and NEVER on `zed-opt`, `zed-stage`,
//! or `zed-codegen`.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_ds::{BitSet, Id};
use zed_hash::{Digest, Domain, FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_zir::{
    ConstVal, FuncId, NodeId, NodeKind, PrimOp, ValueId, ValueOrigin, ZirError, ZirModule,
    alpha_hash_module, validate_module,
};

use crate::Grade;
use crate::interproc_sroa_replay::{
    build_module_index, validate_and_index_entries, verify_arities, verify_param_entries,
    verify_return_entries,
};

/// Domain-separation version tag for [`InterprocSroaCert`] BLAKE3 commitments.
pub const INTERPROC_SROA_CERT_HASH_TAG: &str = "zed.verify.interproc_sroa_cert.v1";

/// Maximum number of record fields or tuple elements eligible for inter-procedural SROA.
pub const MAX_INTERPROC_SROA_FIELDS: usize = 16;

/// Maximum number of constant scalar keys in a small `MapMake` eligible for param SROA.
pub const MAX_INTERPROC_SROA_MAP_KEYS: usize = 8;

/// Constant scalar key for a fixed-key small `MapMake` / `MapGet`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SroaMapKey {
    /// Exact 64-bit signed integer key.
    Int(i64),
    /// Boolean key.
    Bool(bool),
    /// Interned atom key (`#atom`).
    Atom(SymId),
    /// UTF-8 string key.
    Str(String),
}

/// Static aggregate shape scalarized across a direct call boundary.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SroaAggShape {
    /// Structural record with sorted distinct field names (`1..=16`).
    Record(Vec<SymId>),
    /// Positional tuple with `1..=16` elements.
    Tuple(u32),
    /// Fixed-key small map with sorted distinct constant scalar keys (`1..=8`).
    Map(Vec<SroaMapKey>),
}

impl SroaAggShape {
    /// Returns the number of scalarized slots for this aggregate shape.
    #[must_use]
    pub fn field_count(&self) -> usize {
        match self {
            Self::Record(fields) => fields.len(),
            Self::Tuple(arity) => *arity as usize,
            Self::Map(keys) => keys.len(),
        }
    }

    /// Returns `true` iff this shape respects bounds and sorted uniqueness invariants.
    #[must_use]
    pub fn is_valid(&self, is_return: bool) -> bool {
        match self {
            Self::Record(fields) => {
                !fields.is_empty()
                    && fields.len() <= MAX_INTERPROC_SROA_FIELDS
                    && fields.windows(2).all(|w| w[0] < w[1])
            }
            Self::Tuple(arity) => {
                let n = *arity as usize;
                (1..=MAX_INTERPROC_SROA_FIELDS).contains(&n)
            }
            Self::Map(keys) => {
                !is_return
                    && !keys.is_empty()
                    && keys.len() <= MAX_INTERPROC_SROA_MAP_KEYS
                    && keys.windows(2).all(|w| w[0] < w[1])
            }
        }
    }
}

/// Direction and slot index of one inter-procedural SROA rewrite on a function.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum InterprocSroaEntryKind {
    /// Parameter `param_index` exploded into `shape.field_count()` direct parameters.
    Param {
        /// Zero-based parameter slot in the `before` function signature.
        param_index: u32,
        /// Exact aggregate shape passed by all callers and projected by the callee.
        shape: SroaAggShape,
    },
    /// Return slot `result_index` exploded into `shape.field_count()` direct results.
    Return {
        /// Zero-based result slot in the `before` function signature.
        result_index: u32,
        /// Exact aggregate shape returned by the callee and projected by all callers.
        shape: SroaAggShape,
    },
}

/// Single certified function-boundary SROA entry.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct InterprocSroaEntry {
    /// Private direct-called function rewritten by this entry.
    pub func: FuncId,
    /// Parameter or return scalarization details.
    pub kind: InterprocSroaEntryKind,
}

/// Cryptographically framed certificate binding `before` and `after` ZIR modules
/// to their certified inter-procedural SROA entries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InterprocSroaCert {
    /// α-invariant BLAKE3 digest of the `before` [`ZirModule`].
    pub before_digest: Digest,
    /// α-invariant BLAKE3 digest of the `after` [`ZirModule`].
    pub after_digest: Digest,
    /// Sorted, duplicate-free list of scalarized parameter and return entries.
    pub entries: Vec<InterprocSroaEntry>,
    /// Framed `Domain::Zir` BLAKE3 commitment over `(before_digest, after_digest, entries)`.
    pub cert_digest: Digest,
}

/// Verified audit report returned by [`verify_interproc_sroa_cert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct InterprocSroaAuditReport {
    /// Number of parameter SROA entries independently verified.
    pub param_entries_verified: usize,
    /// Number of return SROA entries independently verified.
    pub return_entries_verified: usize,
    /// Number of direct call sites verified against rewritten signatures.
    pub call_sites_verified: usize,
    /// Proof grade (`Grade::Proved` on successful verification).
    pub grade: Grade,
}

/// Fail-closed error taxonomy for independent [`InterprocSroaCert`] verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum InterprocSroaCertError {
    /// Underlying `before` or `after` ZIR module failed structural validation.
    #[error("invalid ZIR module during inter-procedural SROA certification: {0}")]
    InvalidZir(#[from] ZirError),
    /// Certificate digest commitment disagreed with `before`, `after`, or `entries`.
    #[error("inter-procedural SROA certificate commitment mismatch: {reason}")]
    CertMismatch {
        /// Specific commitment check that failed.
        reason: &'static str,
    },
    /// Targeted function violated export, entry, `@cryptosafe`, `@memoized`, tier, or intrinsic isolation.
    #[error("inter-procedural SROA isolation violation on {func}: {reason}")]
    IsolationViolation {
        /// Offending function identifier.
        func: FuncId,
        /// Specific isolation rule violated.
        reason: &'static str,
    },
    /// Entry ordering, uniqueness, bounds, or shape specification was invalid.
    #[error("invalid inter-procedural SROA entry on {func}: {reason}")]
    InvalidEntry {
        /// Offending function identifier.
        func: FuncId,
        /// Specific validity check that failed.
        reason: &'static str,
    },
    /// Rewritten function parameter or result arity disagreed with the certified entries.
    #[error(
        "inter-procedural SROA arity mismatch on {func} ({context}): expected {expected}, got {got}"
    )]
    ArityMismatch {
        /// Offending function identifier.
        func: FuncId,
        /// Expected arity in `after`.
        expected: usize,
        /// Observed arity in `after`.
        got: usize,
        /// Parameter or result context label.
        context: &'static str,
    },
    /// Aggregate handle escaped into a non-projection use (return, store, closure, or uncertified call).
    #[error("leaked aggregate handle on {func}: {reason}")]
    LeakedAggregateHandle {
        /// Offending function identifier.
        func: FuncId,
        /// Specific escape site reason.
        reason: &'static str,
    },
    /// Direct call site did not supply or consume the certified aggregate shape.
    #[error("call-site shape mismatch from {caller} to {callee}: {reason}")]
    CallSiteMismatch {
        /// Calling function identifier.
        caller: FuncId,
        /// Called function identifier.
        callee: FuncId,
        /// Specific mismatch reason.
        reason: &'static str,
    },
}

/// Computes the framed `Domain::Zir` BLAKE3 commitment over `(before_digest, after_digest, entries)`.
///
/// Strictly zero-allocation (`O(|entries|)` over entry metadata).
#[must_use]
pub fn compute_interproc_sroa_cert_digest(
    before_digest: Digest,
    after_digest: Digest,
    entries: &[InterprocSroaEntry],
    interner: &Interner,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(INTERPROC_SROA_CERT_HASH_TAG);
    h.write_bytes(before_digest.as_bytes());
    h.write_bytes(after_digest.as_bytes());
    h.write_u64(entries.len() as u64);
    for entry in entries {
        h.write_u32(entry.func.0);
        match &entry.kind {
            InterprocSroaEntryKind::Param { param_index, shape } => {
                h.write_u8(1);
                h.write_u32(*param_index);
                hash_shape(&mut h, shape, interner);
            }
            InterprocSroaEntryKind::Return {
                result_index,
                shape,
            } => {
                h.write_u8(2);
                h.write_u32(*result_index);
                hash_shape(&mut h, shape, interner);
            }
        }
    }
    h.finish()
}

fn hash_shape(h: &mut Hasher, shape: &SroaAggShape, interner: &Interner) {
    match shape {
        SroaAggShape::Record(fields) => {
            h.write_u8(1);
            h.write_u32(u32::try_from(fields.len()).unwrap_or(u32::MAX));
            for &sym in fields {
                h.write_str(interner.resolve(sym).unwrap_or(""));
            }
        }
        SroaAggShape::Tuple(arity) => {
            h.write_u8(2);
            h.write_u32(*arity);
        }
        SroaAggShape::Map(keys) => {
            h.write_u8(3);
            h.write_u32(u32::try_from(keys.len()).unwrap_or(u32::MAX));
            for key in keys {
                match key {
                    SroaMapKey::Int(v) => {
                        h.write_u8(1);
                        h.write_u64(v.cast_unsigned());
                    }
                    SroaMapKey::Bool(b) => {
                        h.write_u8(2);
                        h.write_u8(u8::from(*b));
                    }
                    SroaMapKey::Atom(sym) => {
                        h.write_u8(3);
                        h.write_str(interner.resolve(*sym).unwrap_or(""));
                    }
                    SroaMapKey::Str(s) => {
                        h.write_u8(4);
                        h.write_str(s);
                    }
                }
            }
        }
    }
}

/// Builds a cryptographically framed [`InterprocSroaCert`] for `(before, after, entries)`.
///
/// # Errors
/// Returns [`InterprocSroaCertError::InvalidZir`] if either module fails α-hashing.
pub fn build_interproc_sroa_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    entries: Vec<InterprocSroaEntry>,
) -> Result<InterprocSroaCert, InterprocSroaCertError> {
    let before_digest = alpha_hash_module(before, interner)?;
    let after_digest = alpha_hash_module(after, interner)?;
    let cert_digest =
        compute_interproc_sroa_cert_digest(before_digest, after_digest, &entries, interner);
    Ok(InterprocSroaCert {
        before_digest,
        after_digest,
        entries,
        cert_digest,
    })
}

/// Independently verifies `cert` against `(before, after)` in strictly `O(V + E)` time.
///
/// # Errors
/// Returns [`InterprocSroaCertError`] fail-closed on any digest, isolation,
/// arity, shape, or aggregate-escape violation.
pub fn verify_interproc_sroa_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    cert: &InterprocSroaCert,
) -> Result<InterprocSroaAuditReport, InterprocSroaCertError> {
    verify_interproc_sroa_cert_with_mode(before, after, interner, cert, false)
}

/// Independently verifies `cert` against `(before, after)` in strictly `O(V + E)` time,
/// optionally allowing closed-world non-`entry`, non-`@export("c")` module helpers when
/// `closed_world` is `true` and `before.entry.is_some()`.
///
/// # Errors
/// Returns [`InterprocSroaCertError`] fail-closed on any digest, isolation,
/// arity, shape, or aggregate-escape violation.
pub fn verify_interproc_sroa_cert_with_mode(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    cert: &InterprocSroaCert,
    closed_world: bool,
) -> Result<InterprocSroaAuditReport, InterprocSroaCertError> {
    validate_module(before)?;
    validate_module(after)?;
    verify_digests_and_header(before, after, interner, cert)?;

    let before_idx = build_module_index(before, closed_world);
    let after_idx = build_module_index(after, closed_world);
    let (param_map, return_map, param_cnt, return_cnt) =
        validate_and_index_entries(before, after, &before_idx, &after_idx, &cert.entries)?;

    verify_arities(before, after, &param_map, &return_map)?;
    verify_param_entries(before, &before_idx, &param_map, &return_map)?;
    verify_return_entries(before, &before_idx, &param_map, &return_map)?;

    let mut call_sites_verified = 0usize;
    let mut touched_funcs = FastHashSet::default();
    for entry in &cert.entries {
        if touched_funcs.insert(entry.func) {
            call_sites_verified += after_idx.calls_to[entry.func.index()].len();
        }
    }
    Ok(InterprocSroaAuditReport {
        param_entries_verified: param_cnt,
        return_entries_verified: return_cnt,
        call_sites_verified,
        grade: Grade::Proved,
    })
}

fn verify_digests_and_header(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    cert: &InterprocSroaCert,
) -> Result<(), InterprocSroaCertError> {
    let exp_before = alpha_hash_module(before, interner)?;
    if cert.before_digest != exp_before {
        return Err(InterprocSroaCertError::CertMismatch {
            reason: "before_digest disagrees with alpha_hash_module(before)",
        });
    }
    let exp_after = alpha_hash_module(after, interner)?;
    if cert.after_digest != exp_after {
        return Err(InterprocSroaCertError::CertMismatch {
            reason: "after_digest disagrees with alpha_hash_module(after)",
        });
    }
    let exp_cert =
        compute_interproc_sroa_cert_digest(exp_before, exp_after, &cert.entries, interner);
    if cert.cert_digest != exp_cert {
        return Err(InterprocSroaCertError::CertMismatch {
            reason: "cert_digest disagrees with framed commitment",
        });
    }
    if before.funcs.len() != after.funcs.len() || before.entry != after.entry {
        return Err(InterprocSroaCertError::CertMismatch {
            reason: "function table count or entry changed across inter-procedural SROA",
        });
    }
    Ok(())
}

/// Extracts a [`SroaMapKey`] if `vid` is a constant `Int`/`Bool`/`Atom`/`Str` node.
#[must_use]
pub fn extract_const_scalar_key(module: &ZirModule, vid: ValueId) -> Option<SroaMapKey> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    match module.consts.get(cid)? {
        ConstVal::Int(n) => n.to_i64().map(SroaMapKey::Int),
        ConstVal::Bool(b) => Some(SroaMapKey::Bool(*b)),
        ConstVal::Atom(sym) => Some(SroaMapKey::Atom(*sym)),
        ConstVal::Str(s) => Some(SroaMapKey::Str(s.clone())),
        _ => None,
    }
}

/// Extracts a canonical [`SroaAggShape`] if `make_nid` is a fresh `RecordMake`,
/// `TupleMake`, or fixed-key small `MapMake`.
#[must_use]
pub fn extract_shape_from_make(module: &ZirModule, make_nid: NodeId) -> Option<SroaAggShape> {
    let kind = module.nodes.get(make_nid)?.kind;
    let ins = module.node_inputs(make_nid)?;
    match kind {
        NodeKind::Prim(PrimOp::RecordMake) => {
            if ins.is_empty() || ins.len() % 2 != 0 || ins.len() / 2 > MAX_INTERPROC_SROA_FIELDS {
                return None;
            }
            let mut fields = Vec::with_capacity(ins.len() / 2);
            for pair in ins.as_chunks::<2>().0 {
                let SroaMapKey::Atom(sym) = extract_const_scalar_key(module, pair[0])? else {
                    return None;
                };
                fields.push(sym);
            }
            fields.sort_unstable();
            fields
                .windows(2)
                .all(|w| w[0] < w[1])
                .then_some(SroaAggShape::Record(fields))
        }
        NodeKind::Prim(PrimOp::TupleMake) => {
            if ins.is_empty() || ins.len() > MAX_INTERPROC_SROA_FIELDS {
                return None;
            }
            u32::try_from(ins.len()).ok().map(SroaAggShape::Tuple)
        }
        NodeKind::Prim(PrimOp::MapMake) => {
            if ins.is_empty() || ins.len() % 2 != 0 || ins.len() / 2 > MAX_INTERPROC_SROA_MAP_KEYS {
                return None;
            }
            let mut keys = Vec::with_capacity(ins.len() / 2);
            for pair in ins.as_chunks::<2>().0 {
                keys.push(extract_const_scalar_key(module, pair[0])?);
            }
            keys.sort();
            keys.windows(2)
                .all(|w| w[0] < w[1])
                .then_some(SroaAggShape::Map(keys))
        }
        _ => None,
    }
}

pub(crate) fn compute_isolated_mask(module: &ZirModule, closed_world: bool) -> BitSet {
    let mut mask = BitSet::with_capacity(module.funcs.len());
    let cw = closed_world && module.entry.is_some();
    for (fid, func) in module.funcs.iter_enumerated() {
        if (!cw && func.exported) || module.entry == Some(fid) {
            mask.insert(fid.index());
        }
    }
    let extra = module
        .cryptosafe_funcs
        .iter()
        .chain(&module.memoized_funcs)
        .copied()
        .chain(
            module
                .tier_variants
                .iter()
                .flat_map(|t| [t.base_func, t.variant_func]),
        )
        .chain(module.intrinsics.iter().map(|t| t.func))
        .chain(module.c_exports.iter().map(|c| c.func))
        .chain(module.foreign_imports.iter().map(|f| f.func))
        .chain(module.linalg_tags.iter().map(|l| l.func))
        .chain(module.ad_sites.iter().flat_map(|a| [a.func, a.primal_func]));
    for fid in extra {
        mask.insert(fid.index());
    }
    mask
}
