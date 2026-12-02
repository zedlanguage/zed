//! Iterative α-invariant BLAKE3 hashing for [`NodeRemapInfo`] and [`ZirInjectivityCert`].
//!
//! Independent of `NodeId`, `ValueId`, `SymId` numeric values, and `module.remaps`
//! entry ordering; all interned symbols (`Tagged`, `UniqueField`) are hashed by
//! canonical UTF-8 text.

use zed_ds::DenseMap;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_num::{Int, Rat};

use crate::hash_facts::hash_int;
use crate::ir::{NodeId, ZirModule};
use crate::keypath_hash::hash_transform;
use crate::remap::{
    EmptyLevelPolicy, NodeRemapInfo, RemapMoveKind, ZirClassesMode, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirProofGrade, ZirRemapOp, ZirWitnessDetail,
};

const TAG_NODE_REMAP: u8 = 0x68;
const CERT_HASH_DOMAIN_TAG: &str = "zed.zir.injectivity_cert.v1";

/// Computes a canonical, interning-order-independent `Domain::Cert` digest for `root`.
///
/// Resolves all interned symbols (`Tagged`, `UniqueField`) to canonical UTF-8 text and
/// hashes exact integer and rational parameters using canonical little-endian signed bytes.
pub(crate) fn hash_cert_canonical(root: &ZirInjectivityCert, interner: &Interner) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(CERT_HASH_DOMAIN_TAG);
    hash_cert_iter(&mut h, root, interner, false);
    h.finish()
}

/// Builds a `NodeId -> index` table over `module.remaps` (zero alloc when empty).
pub(crate) fn build_remap_index(module: &ZirModule) -> DenseMap<NodeId, usize> {
    if module.remaps.is_empty() {
        return DenseMap::new();
    }
    let mut index = DenseMap::with_capacity(module.nodes.len());
    for (idx, info) in module.remaps.iter().enumerate() {
        index.insert(info.node, idx);
    }
    index
}

/// Hashes `info` α-invariantly into `h` without hashing raw `NodeId` or `SymId` ints.
pub(crate) fn hash_node_remap(h: &mut Hasher, info: &NodeRemapInfo, interner: &Interner) {
    h.write_tag(TAG_NODE_REMAP);
    hash_remap_op(h, info.op);
    hash_transform(h, &info.lineage);
    h.write_tag(match info.empty_level_policy {
        EmptyLevelPolicy::PreserveEmpty => 0,
        EmptyLevelPolicy::DropExplicit => 1,
    });
    h.write_bool(info.may_collide);
    match &info.cert {
        None => h.write_tag(0),
        Some(cert) => {
            h.write_tag(1);
            hash_cert_iter(h, cert, interner, true);
        }
    }
}

fn hash_remap_op(h: &mut Hasher, op: ZirRemapOp) {
    match op {
        ZirRemapOp::Reindex {
            move_kind,
            has_val_fn,
        } => {
            h.write_tag(0);
            hash_move_kind(h, move_kind);
            h.write_bool(has_val_fn);
        }
        ZirRemapOp::Group => h.write_tag(1),
        ZirRemapOp::Discard { top_down } => {
            h.write_tag(2);
            h.write_bool(top_down);
        }
        ZirRemapOp::Inverse => h.write_tag(3),
        ZirRemapOp::Image => h.write_tag(4),
        ZirRemapOp::Classes(mode) => {
            h.write_tag(5);
            h.write_tag(match mode {
                ZirClassesMode::PairSeq => 0,
                ZirClassesMode::PairSet => 1,
                ZirClassesMode::LinkMap => 2,
                ZirClassesMode::AdjMap => 3,
            });
        }
    }
}

fn hash_move_kind(h: &mut Hasher, kind: RemapMoveKind) {
    match kind {
        RemapMoveKind::Repack => h.write_tag(0),
        RemapMoveKind::Widen => h.write_tag(1),
        RemapMoveKind::Truncate { reduced } => {
            h.write_tag(2);
            h.write_bool(reduced);
        }
    }
}

fn hash_cert_iter(
    h: &mut Hasher,
    root: &ZirInjectivityCert,
    interner: &Interner,
    include_embedded_digest: bool,
) {
    let mut stack = vec![root];
    while let Some(cert) = stack.pop() {
        h.write_u32(cert.catalog_version);
        h.write_tag(cert.entry.number());
        h.write_tag(invertibility_tag(cert.invertibility));
        h.write_bool(cert.requires_collision_atom);
        if include_embedded_digest {
            h.write_digest(cert.digest);
        }
        hash_detail(h, &cert.detail, interner);
        h.write_u64(cert.sub_witnesses.len() as u64);
        for sub in cert.sub_witnesses.iter().rev() {
            stack.push(sub);
        }
    }
}

fn invertibility_tag(inv: ZirEdgeInvertibility) -> u8 {
    match inv {
        ZirEdgeInvertibility::Bijective => 1,
        ZirEdgeInvertibility::Injective => 2,
        ZirEdgeInvertibility::FinitelyInvertible => 3,
        ZirEdgeInvertibility::Backlinked => 4,
    }
}

fn grade_tag(g: ZirProofGrade) -> u8 {
    match g {
        ZirProofGrade::Axiom => 1,
        ZirProofGrade::CheckedExhaustive => 2,
        ZirProofGrade::Proved => 3,
        ZirProofGrade::Bounded => 4,
        ZirProofGrade::Obligated => 5,
        ZirProofGrade::Assumed => 6,
        ZirProofGrade::Unknown => 7,
    }
}

fn hash_rat(h: &mut Hasher, r: &Rat) {
    hash_int(h, r.num_ref());
    hash_int(h, r.den_ref());
}

fn hash_detail(h: &mut Hasher, detail: &ZirWitnessDetail, interner: &Interner) {
    match detail {
        ZirWitnessDetail::Identity => h.write_tag(1),
        ZirWitnessDetail::Tagged(sym) => {
            h.write_tag(2);
            h.write_str(interner.resolve_or_empty(*sym));
        }
        ZirWitnessDetail::Permutation(order) => {
            h.write_tag(3);
            h.write_slice(order, |h, &c| h.write_u32(c));
        }
        ZirWitnessDetail::ComponentProduct { groups } => {
            h.write_tag(4);
            h.write_u32(*groups);
        }
        ZirWitnessDetail::Residue { output_arity } => {
            h.write_tag(5);
            h.write_u32(*output_arity);
        }
        ZirWitnessDetail::MonotoneIntAffine { slope, offset } => {
            h.write_tag(6);
            hash_int(h, slope);
            hash_int(h, offset);
        }
        ZirWitnessDetail::MonotoneRatAffine { slope, offset } => {
            hash_rat_affine_detail(h, slope, offset);
        }
        ZirWitnessDetail::MonotonePower { exp } => {
            h.write_tag(8);
            h.write_u32(*exp);
        }
        ZirWitnessDetail::PiecewiseMonotone { branch_count } => {
            h.write_tag(9);
            h.write_u32(*branch_count);
        }
        ZirWitnessDetail::ContiguousMod { modulus } => {
            h.write_tag(10);
            hash_int(h, modulus);
        }
        ZirWitnessDetail::EuclideanStride { stride } => {
            h.write_tag(11);
            hash_int(h, stride);
        }
        ZirWitnessDetail::EuclideanUnpack { divisor } => {
            h.write_tag(12);
            hash_int(h, divisor);
        }
        ZirWitnessDetail::AffineRank { rank, rows } => {
            h.write_tag(13);
            h.write_u32(*rank);
            h.write_u32(*rows);
        }
        ZirWitnessDetail::VerifiedCall { target_id, grade } => {
            h.write_tag(14);
            h.write_u32(*target_id);
            h.write_tag(grade_tag(*grade));
        }
        ZirWitnessDetail::UniqueField {
            field,
            grade,
            transactional,
        } => hash_unique_field_detail(h, interner.resolve_or_empty(*field), *grade, *transactional),
        ZirWitnessDetail::ExhaustiveLiteral { entry_count } => {
            h.write_tag(16);
            h.write_u32(*entry_count);
        }
        ZirWitnessDetail::BitSwizzle {
            width_bits,
            basis_masks,
            inverse_masks,
            outer_affine,
        } => hash_bit_swizzle_detail(
            h,
            *width_bits,
            basis_masks,
            inverse_masks,
            outer_affine.as_ref(),
        ),
    }
}

fn hash_rat_affine_detail(h: &mut Hasher, slope: &Rat, offset: &Rat) {
    h.write_tag(7);
    hash_rat(h, slope);
    hash_rat(h, offset);
}

fn hash_unique_field_detail(
    h: &mut Hasher,
    field: &str,
    grade: ZirProofGrade,
    transactional: bool,
) {
    h.write_tag(15);
    h.write_str(field);
    h.write_tag(grade_tag(grade));
    h.write_bool(transactional);
}

fn hash_bit_swizzle_detail(
    h: &mut Hasher,
    width_bits: u8,
    basis_masks: &[u64],
    inverse_masks: &[u64],
    outer_affine: Option<&(Int, Int)>,
) {
    h.write_tag(17);
    h.write_tag(width_bits);
    h.write_slice(basis_masks, |h, &m| h.write_u64(m));
    h.write_slice(inverse_masks, |h, &m| h.write_u64(m));
    match outer_affine {
        None => h.write_tag(0),
        Some((stride, offset)) => {
            h.write_tag(1);
            hash_int(h, stride);
            hash_int(h, offset);
        }
    }
}
