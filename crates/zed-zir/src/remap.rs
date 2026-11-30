//! Canonical RVSDG remap metadata, verified [`ZirInjectivityCert`] descriptors,
//! structural validation, and [`crate::builder::ModuleBuilder`] emitters for
//! `reindex`, `group`, `discard`, `inverse`, `image`, and `classes` (`R3-02a`).
//!
//! **Logical KeyPath != Physical Memory Layout**: ZIR `Reindex`, `Group`, and
//! `Discard` nodes represent layout-abstract, fusible logical morphism
//! operations. They never force materialization or bind a morphism to a fixed
//! physical storage order (e.g., row-major vs. column-major or tiled/SoA);
//! bijective dimension permutations (Entry 2/7/8) carry `Bijective`
//! certificates so downstream fusion and layout optimization may fuse
//! producer-consumer pipelines or transpose physical storage without altering
//! logical keypaths or collapsing keys.

use zed_hash::Digest;
use zed_intern::SymId;
use zed_num::{Int, Rat};

use crate::ir::{NodeId, PrimOp};
use crate::keypath::{LineageTransform, ValueKeyPath};

/// Spec-versioned catalog identifier matching `zed_domains::INJECTIVITY_CATALOG_VERSION`.
pub const ZIR_INJECTIVITY_CATALOG_VERSION: u32 = 1;

/// Structural move category under Zed's Remap Conservation Law.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RemapMoveKind {
    /// Coordinate permutation, nesting, unnesting, or injective key transform.
    Repack,
    /// Derived outer key retaining the source keypath as inner residue (`k -> (g(k, v), k)`).
    Widen,
    /// Dropping an inner key level (proved cardinality `<= 1` or explicitly reduced).
    Truncate {
        /// `true` when an explicit reduction (`><`) collapses the dropped level.
        reduced: bool,
    },
}

/// Policy governing outer keys whose nested inner level became empty after filtering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EmptyLevelPolicy {
    /// Default normative behavior: keep outer key with empty inner map `{}`.
    PreserveEmpty,
    /// Explicit drop policy flagged via `#emptyLevelDropped`.
    DropExplicit,
}

/// Canonical ZIR remap/collection-algebra operation tag carried on [`NodeRemapInfo`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ZirRemapOp {
    /// Core `reindex` generator (`inputs = [source, key_fn]` or `[source, key_fn, val_fn]`).
    Reindex {
        /// Remap conservation law move category.
        move_kind: RemapMoveKind,
        /// `true` when a third value-transform closure operand is supplied.
        has_val_fn: bool,
    },
    /// Keyed widening `.group(f)` (`inputs = [source, key_fn]`).
    Group,
    /// Collection filter `discard` (`inputs = [source, pred_fn]`).
    Discard {
        /// `true` for recursive top-down prefix-closed filtering; `false` for shallow filtering.
        top_down: bool,
    },
    /// Map inversion `.inverse` (`inputs = [source]`).
    Inverse,
    /// Value deduplication `.image` (`inputs = [source]`).
    Image,
    /// Connected-component partitioning `classes(links)` (`inputs = [links]`).
    Classes(ZirClassesMode),
}

/// Static graph input encoding mode for `PrimOp::Classes` (`classes(links)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ZirClassesMode {
    /// Positional array of `(a, b)` node pairs (`[(T, T)]`).
    PairSeq,
    /// Set of `(a, b)` node pairs (`Set((T, T))`).
    PairSet,
    /// Direct key-to-target link map (`Map(T, T)`).
    LinkMap,
    /// Adjacency map from node to set or array of neighbors (`Map(T, Set(T) | [T])`).
    AdjMap,
}

impl ZirRemapOp {
    /// Returns the expected [`PrimOp`] on the annotated RVSDG node.
    #[must_use]
    pub const fn expected_prim(self) -> PrimOp {
        match self {
            Self::Reindex { .. } => PrimOp::Reindex,
            Self::Group => PrimOp::Group,
            Self::Discard { .. } => PrimOp::Discard,
            Self::Inverse => PrimOp::MapInverse,
            Self::Image => PrimOp::MapImage,
            Self::Classes(_) => PrimOp::Classes,
        }
    }
}

/// Spec-versioned 9-entry injectivity catalog discriminant carried in ZIR certificates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ZirCatalogEntry {
    /// Entry 1: `k -> k` or constant-tagged injection `k -> #tag(k)`.
    Identity = 1,
    /// Entry 2: tuple permutation and re-association.
    TuplePermute = 2,
    /// Entry 3: componentwise product of injective maps.
    ComponentProduct = 3,
    /// Entry 4: widening with source-key residue.
    WideningResidue = 4,
    /// Entry 5: strictly monotone integer/rational arithmetic, power, or piecewise map.
    StrictMonotone = 5,
    /// Entry 6: contiguous Euclidean modulo on a bounded window.
    ContiguousMod = 6,
    /// Entry 7: Euclidean affine packing or unpacking.
    EuclideanPackUnpack = 7,
    /// Entry 8: full-column-rank integer affine map.
    FullColumnRankAffine = 8,
    /// Entry 9: verified `@injective` callable or `unique` field facet.
    VerifiedFacet = 9,
}

impl ZirCatalogEntry {
    /// Returns the 1-based spec catalog number (`1..=9`).
    #[must_use]
    pub const fn number(self) -> u8 {
        self as u8
    }

    /// Decodes a 1-based spec catalog number (`1..=9`).
    #[must_use]
    pub const fn from_number(num: u8) -> Option<Self> {
        match num {
            1 => Some(Self::Identity),
            2 => Some(Self::TuplePermute),
            3 => Some(Self::ComponentProduct),
            4 => Some(Self::WideningResidue),
            5 => Some(Self::StrictMonotone),
            6 => Some(Self::ContiguousMod),
            7 => Some(Self::EuclideanPackUnpack),
            8 => Some(Self::FullColumnRankAffine),
            9 => Some(Self::VerifiedFacet),
            _ => None,
        }
    }
}

/// Push–pull edge invertibility tier carried on [`ZirInjectivityCert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ZirEdgeInvertibility {
    /// Tier 1: closed-form `O(1)` bijection.
    Bijective,
    /// Tier 2: injective with analytic inverse or monotone bisection.
    Injective,
    /// Tier 3: statically bounded finite preimage.
    FinitelyInvertible,
    /// Tier 4: widening or data-dependent preimage (backlinked).
    Backlinked,
}

/// Evidence grade carried on facet-backed injectivity witnesses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ZirProofGrade {
    /// Specification axiom.
    Axiom,
    /// Exhaustively enumerated over its finite domain.
    CheckedExhaustive,
    /// Mechanically proved and replay-verified.
    Proved,
    /// Bounded finite check (sub-proof-grade).
    Bounded,
    /// Sampled property obligation (sub-proof-grade).
    Obligated,
    /// Explicit `@assume` waiver (sub-proof-grade).
    Assumed,
    /// Unchecked.
    Unknown,
}

impl ZirProofGrade {
    /// Returns `true` iff this grade satisfies proof grade for collision elimination.
    #[must_use]
    pub const fn is_proof_grade(self) -> bool {
        matches!(self, Self::Axiom | Self::CheckedExhaustive | Self::Proved)
    }
}

/// Entry-specific algebraic witness payload carried in [`ZirInjectivityCert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZirWitnessDetail {
    /// Entry 1: bare identity (or trivial empty/singleton domain).
    Identity,
    /// Entry 1: tagged injection `#tag(inner)` (interned tag hashed by UTF-8 text).
    Tagged(SymId),
    /// Entry 2: coordinate permutation/re-association.
    Permutation(Vec<u32>),
    /// Entry 3: componentwise product over `groups` disjoint coordinate partitions.
    ComponentProduct {
        /// Number of independent coordinate groups.
        groups: u32,
    },
    /// Entry 4: widening retaining an injective residue alongside extra fields.
    Residue {
        /// Flattened output arity.
        output_arity: u32,
    },
    /// Entry 5: strictly monotone integer affine `slope * k + offset`.
    MonotoneIntAffine {
        /// Nonzero integer slope.
        slope: Int,
        /// Integer offset.
        offset: Int,
    },
    /// Entry 5: strictly monotone rational affine `slope * k + offset`.
    MonotoneRatAffine {
        /// Nonzero rational slope.
        slope: Rat,
        /// Rational offset.
        offset: Rat,
    },
    /// Entry 5: strictly monotone integer power `k ^ exp`.
    MonotonePower {
        /// Exponent.
        exp: u32,
    },
    /// Entry 5: piecewise strictly monotone map across `branch_count` disjoint intervals.
    PiecewiseMonotone {
        /// Number of active disjoint branches.
        branch_count: u32,
    },
    /// Entry 6: contiguous Euclidean modulo on a window of length `<= modulus`.
    ContiguousMod {
        /// Positive modulus.
        modulus: Int,
    },
    /// Entry 7: Euclidean packing `(i, j) -> i * stride + j`.
    EuclideanStride {
        /// Positive stride.
        stride: Int,
    },
    /// Entry 7: Euclidean unpacking `(idx div divisor, idx mod divisor)`.
    EuclideanUnpack {
        /// Positive divisor.
        divisor: Int,
    },
    /// Entry 8: full-column-rank integer affine map `A * k + b`.
    AffineRank {
        /// Column rank `d`.
        rank: u32,
        /// Row count `m >= d`.
        rows: u32,
    },
    /// Entry 9: verified `@injective` callable.
    VerifiedCall {
        /// Target callable identifier.
        target_id: u32,
        /// Proof grade backing the claim.
        grade: ZirProofGrade,
    },
    /// Entry 9: proven or `#transactional` `unique` field projection.
    UniqueField {
        /// Interned field symbol (hashed/encoded by UTF-8 text).
        field: SymId,
        /// Proof grade backing the claim.
        grade: ZirProofGrade,
        /// `true` for `#transactional` store unique constraints surfacing `| #collision`.
        transactional: bool,
    },
    /// Exhaustively checked literal display bijection (e.g. literal map `.inverse`).
    ExhaustiveLiteral {
        /// Number of distinct literal entries verified.
        entry_count: u32,
    },
}

/// Self-contained content-addressed injectivity certificate attached to a ZIR remap node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZirInjectivityCert {
    /// Spec catalog version ([`ZIR_INJECTIVITY_CATALOG_VERSION`]).
    pub catalog_version: u32,
    /// Discharging catalog entry (`1..=9`).
    pub entry: ZirCatalogEntry,
    /// Push–pull invertibility tier of the edge.
    pub invertibility: ZirEdgeInvertibility,
    /// `true` iff a `#transactional` constraint requires surfacing `| #collision`.
    pub requires_collision_atom: bool,
    /// Framed BLAKE3-256 certificate digest (`Domain::Cert`).
    pub digest: Digest,
    /// Exact entry-specific parameters.
    pub detail: ZirWitnessDetail,
    /// Child certificates for composite entries (e.g. `Tagged`, `ComponentProduct`).
    pub sub_witnesses: Vec<ZirInjectivityCert>,
}

impl ZirInjectivityCert {
    /// Iteratively validates structural invariants of `self` and all nested `sub_witnesses`.
    #[must_use]
    pub fn verify_structure(&self) -> bool {
        let mut stack = vec![self];
        while let Some(cert) = stack.pop() {
            if cert.catalog_version != ZIR_INJECTIVITY_CATALOG_VERSION {
                return false;
            }
            if !entry_matches_detail(cert.entry, &cert.detail) || !detail_is_valid(cert) {
                return false;
            }
            for sub in &cert.sub_witnesses {
                stack.push(sub);
            }
        }
        true
    }

    /// Returns `true` when this certificate proves a collision-free layout-preserving
    /// bijection (such as Entry 1/2/7/8 dimension permutations `(r, c) <-> (c, r)` or
    /// affine packing/unpacking) that downstream passes may apply to physical storage
    /// without altering logical keypaths or collapsing keys.
    #[must_use]
    pub const fn is_layout_preserving_bijection(&self) -> bool {
        matches!(self.invertibility, ZirEdgeInvertibility::Bijective)
            && !self.requires_collision_atom
    }
}

fn entry_matches_detail(entry: ZirCatalogEntry, detail: &ZirWitnessDetail) -> bool {
    let expected = match detail {
        ZirWitnessDetail::Identity | ZirWitnessDetail::Tagged(_) => ZirCatalogEntry::Identity,
        ZirWitnessDetail::Permutation(_) => ZirCatalogEntry::TuplePermute,
        ZirWitnessDetail::ComponentProduct { .. } => ZirCatalogEntry::ComponentProduct,
        ZirWitnessDetail::Residue { .. } => ZirCatalogEntry::WideningResidue,
        ZirWitnessDetail::MonotoneIntAffine { .. }
        | ZirWitnessDetail::MonotoneRatAffine { .. }
        | ZirWitnessDetail::MonotonePower { .. }
        | ZirWitnessDetail::PiecewiseMonotone { .. } => ZirCatalogEntry::StrictMonotone,
        ZirWitnessDetail::ContiguousMod { .. } => ZirCatalogEntry::ContiguousMod,
        ZirWitnessDetail::EuclideanStride { .. } | ZirWitnessDetail::EuclideanUnpack { .. } => {
            ZirCatalogEntry::EuclideanPackUnpack
        }
        ZirWitnessDetail::AffineRank { .. } => ZirCatalogEntry::FullColumnRankAffine,
        ZirWitnessDetail::VerifiedCall { .. }
        | ZirWitnessDetail::UniqueField { .. }
        | ZirWitnessDetail::ExhaustiveLiteral { .. } => ZirCatalogEntry::VerifiedFacet,
    };
    entry == expected
}

fn detail_is_valid(cert: &ZirInjectivityCert) -> bool {
    match &cert.detail {
        ZirWitnessDetail::Permutation(perm) => {
            if matches!(cert.invertibility, ZirEdgeInvertibility::Bijective) {
                LineageTransform::is_valid_bijection(perm)
            } else {
                !perm.is_empty()
            }
        }
        ZirWitnessDetail::MonotoneIntAffine { slope, .. } => !slope.is_zero(),
        ZirWitnessDetail::MonotoneRatAffine { slope, .. } => !slope.is_zero(),
        ZirWitnessDetail::ContiguousMod { modulus } => modulus.is_positive(),
        ZirWitnessDetail::EuclideanStride { stride } => stride.is_positive(),
        ZirWitnessDetail::EuclideanUnpack { divisor } => divisor.is_positive(),
        ZirWitnessDetail::AffineRank { rank, rows } => *rank > 0 && *rows >= *rank,
        ZirWitnessDetail::VerifiedCall { grade, .. } => grade.is_proof_grade(),
        ZirWitnessDetail::UniqueField {
            grade,
            transactional,
            ..
        } => {
            grade.is_proof_grade()
                || (*transactional
                    && cert.requires_collision_atom
                    && !matches!(cert.invertibility, ZirEdgeInvertibility::Bijective))
        }
        ZirWitnessDetail::Identity
        | ZirWitnessDetail::Tagged(_)
        | ZirWitnessDetail::ComponentProduct { .. }
        | ZirWitnessDetail::Residue { .. }
        | ZirWitnessDetail::MonotonePower { .. }
        | ZirWitnessDetail::PiecewiseMonotone { .. }
        | ZirWitnessDetail::ExhaustiveLiteral { .. } => true,
    }
}

/// Canonical remap, certificate, and provenance metadata attached to one RVSDG node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NodeRemapInfo {
    /// Annotated RVSDG [`NodeId`].
    pub node: NodeId,
    /// Remap operation kind matching the node's [`PrimOp`].
    pub op: ZirRemapOp,
    /// Verified injectivity certificate (mandatory on [`ZirRemapOp::Reindex`]).
    pub cert: Option<ZirInjectivityCert>,
    /// Keypath lineage move linking source entries to output entries.
    pub lineage: LineageTransform,
    /// Policy for nested empty levels under filtering/remapping.
    pub empty_level_policy: EmptyLevelPolicy,
    /// `true` iff runtime `#collision` atoms may be surfaced by this node.
    pub may_collide: bool,
}

impl NodeRemapInfo {
    /// Returns `true` when this node represents a collision-free, layout-abstract
    /// logical morphism operation eligible for zero-materialization producer-consumer
    /// fusion in downstream optimization passes.
    #[must_use]
    pub const fn is_fusible_logical_op(&self) -> bool {
        !self.may_collide
            && matches!(
                self.op,
                ZirRemapOp::Reindex { .. } | ZirRemapOp::Group | ZirRemapOp::Discard { .. }
            )
    }

    /// Returns `true` when this node carries a layout-preserving bijection certificate
    /// (e.g., row-major `(r, c)` <-> column-major `(c, r)`).
    #[must_use]
    pub fn is_layout_bijection(&self) -> bool {
        !self.may_collide
            && self
                .cert
                .as_ref()
                .is_some_and(ZirInjectivityCert::is_layout_preserving_bijection)
    }
}

/// Parameters for emitting a canonical ZIR `reindex` node via
/// [`crate::builder::ModuleBuilder::emit_reindex`].
#[derive(Clone, Debug)]
pub struct ReindexEmitSpec {
    /// Conservation law move kind (`Repack`, `Widen`, `Truncate`).
    pub move_kind: RemapMoveKind,
    /// Verified injectivity certificate discharging the remap conservation law.
    pub cert: ZirInjectivityCert,
    /// Structural lineage move linking source to result.
    pub lineage: LineageTransform,
    /// Policy for emptied nested levels.
    pub empty_level_policy: EmptyLevelPolicy,
    /// `true` iff `#collision` atoms may surface at runtime.
    pub may_collide: bool,
    /// Optional keypath provenance descriptor attached to the emitted output value.
    pub keypath: Option<ValueKeyPath>,
}
