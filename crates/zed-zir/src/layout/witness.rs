//! `O(k log k)` static/symbolic layout injectivity verification and Witness
//! Catalog certification (Entries 1, 2, 7, 8, and 10) for [`super::ZirLayout`]
//! (`design/03-03 §3.2`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;

use crate::remap::{
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirWitnessDetail,
};
use crate::remap_hash::hash_cert_canonical;

use super::dim::{LayoutDim, topo_cmp_dim};
use super::eval::{FlatLeaf, flatten_leaves};
use super::{LayoutError, ZirLayout};

/// Kind of layout transformation being certified against the Witness Catalog.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LayoutTransformKind {
    /// Standalone layout storage mapping (Entry 1/7/8, or Entry 10 when swizzled).
    StorageLayout,
    /// Zero-copy axis permutation `remap_transpose` (Entry 2 `TuplePermute`).
    AxisPermutation(Vec<u32>),
    /// Hierarchical tiling / blocking / composition / distribution (Entry 7/8 or 10).
    HierarchicalCombinator,
}

/// Validates structural well-formedness: non-empty leaf set, valid non-negative/canonical
/// `offset`/`shape`/`stride` dims, and full GF(2) swizzle integrity.
pub(super) fn validate_layout_structure(layout: &ZirLayout) -> Result<Vec<FlatLeaf>, LayoutError> {
    layout.offset.validate()?;
    let leaves = flatten_leaves(&layout.mode);
    if leaves.is_empty() {
        return Err(LayoutError::InvalidSpec {
            reason: "layout must contain at least one leaf mode".to_owned(),
        });
    }
    for leaf in &leaves {
        leaf.shape.validate()?;
        leaf.stride.validate()?;
    }
    if let Some(sw) = &layout.swizzle {
        sw.validate()?;
    }
    Ok(leaves)
}

/// Validates layout invariants and certifies injectivity in `O(k log k)`, emitting
/// a content-addressed [`ZirInjectivityCert`] (Catalog Entries 1, 2, 7, 8, or 10).
///
/// Rejects negative/malformed dimensions, empty layouts, broadcast zero-strides
/// (`shape > 1, stride == 0`), overlapping static/symbolic strides, rank-mismatched
/// or non-bijective permutations, and forged/rank-deficient swizzles.
pub fn certify_layout(
    layout: &ZirLayout,
    kind: LayoutTransformKind,
) -> Result<ZirInjectivityCert, LayoutError> {
    let leaves = validate_layout_structure(layout)?;
    verify_leaves_injective(&leaves)?;
    if let LayoutTransformKind::AxisPermutation(ref perm) = kind {
        validate_permutation_for_rank(perm, layout.rank())?;
    }

    if let Some(sw) = &layout.swizzle {
        let outer_stride = Int::from(1u64).mul(&Int::from(2u64).pow(u32::from(sw.width_bits)));
        let outer_affine = if !layout.offset.is_zero() {
            layout
                .offset
                .as_static()
                .map(|off| (outer_stride, off.clone()))
        } else {
            None
        };
        let cert = sw.to_injectivity_cert(outer_affine);
        return Ok(cert);
    }

    match kind {
        LayoutTransformKind::AxisPermutation(perm) => Ok(build_cert(
            ZirCatalogEntry::TuplePermute,
            ZirWitnessDetail::Permutation(perm),
        )),
        LayoutTransformKind::StorageLayout | LayoutTransformKind::HierarchicalCombinator => {
            Ok(certify_affine_leaves(&leaves))
        }
    }
}

fn validate_permutation_for_rank(perm: &[u32], rank: usize) -> Result<(), LayoutError> {
    if perm.len() != rank {
        return Err(LayoutError::InvalidPermutation {
            reason: format!(
                "permutation length `{}` != layout rank `{rank}`",
                perm.len()
            ),
        });
    }
    let mut seen = vec![false; rank];
    for &p in perm {
        let idx = p as usize;
        if idx >= rank || seen[idx] {
            return Err(LayoutError::InvalidPermutation {
                reason: format!("invalid permutation entry `{p}` for rank `{rank}`"),
            });
        }
        seen[idx] = true;
    }
    Ok(())
}

fn certify_affine_leaves(leaves: &[FlatLeaf]) -> ZirInjectivityCert {
    let active: Vec<&FlatLeaf> = leaves.iter().filter(|l| !l.shape.is_one()).collect();
    if active.is_empty() {
        return build_cert(ZirCatalogEntry::Identity, ZirWitnessDetail::Identity);
    }
    if let [leaf] = active.as_slice()
        && let Some(stride) = leaf.stride.as_static()
    {
        if *stride == Int::one() {
            return build_cert(ZirCatalogEntry::Identity, ZirWitnessDetail::Identity);
        }
        return build_cert(
            ZirCatalogEntry::EuclideanPackUnpack,
            ZirWitnessDetail::EuclideanStride {
                stride: stride.clone(),
            },
        );
    }
    if active.len() == 2
        && let Some(hi_stride) = max_static_stride(&active)
    {
        return build_cert(
            ZirCatalogEntry::EuclideanPackUnpack,
            ZirWitnessDetail::EuclideanStride { stride: hi_stride },
        );
    }
    let rank = u32::try_from(active.len()).unwrap_or(u32::MAX);
    build_cert(
        ZirCatalogEntry::FullColumnRankAffine,
        ZirWitnessDetail::AffineRank { rank, rows: rank },
    )
}

/// Checks in `O(k log k)` that all active leaf modes (`shape > 1`) have strictly
/// non-overlapping strides (static radix-span check or symbolic radix divisibility).
pub(super) fn verify_leaves_injective(leaves: &[FlatLeaf]) -> Result<(), LayoutError> {
    let mut static_active: Vec<(usize, &Int, &Int)> = Vec::new();
    let mut symbolic_active: Vec<(usize, &LayoutDim, &LayoutDim)> = Vec::new();

    // On a nonempty grid every variable dividing an extent is at least one.
    // Other stride factors can be zero independently of the extents.
    let extent_vars: zed_hash::FastHashSet<_> = leaves
        .iter()
        .flat_map(|leaf| match &leaf.shape {
            LayoutDim::Static(_) => &[][..],
            LayoutDim::Symbolic { vars, .. } => vars.as_slice(),
        })
        .copied()
        .collect();

    for (idx, leaf) in leaves.iter().enumerate() {
        if leaf.shape.is_zero() || leaf.shape.is_one() {
            continue;
        }
        if let LayoutDim::Symbolic { vars, .. } = &leaf.stride
            && vars.iter().any(|v| !extent_vars.contains(v))
        {
            return Err(LayoutError::NonInjectiveStride {
                detail: format!("axis {idx} stride can vanish on a nonempty domain"),
            });
        }
        if leaf.stride.is_zero() {
            return Err(LayoutError::NonInjectiveStride {
                detail: format!(
                    "axis {idx} has extent `{}` > 1 with zero broadcast stride (collides at offset 0)",
                    leaf.shape
                ),
            });
        }
        match (leaf.shape.as_static(), leaf.stride.as_static()) {
            (Some(s), Some(d)) => static_active.push((idx, s, d)),
            _ => symbolic_active.push((idx, &leaf.shape, &leaf.stride)),
        }
    }

    if !static_active.is_empty() {
        static_active.sort_by(|a, b| a.2.cmp(b.2));
        let mut running_span = Int::one();
        for (idx, s, d) in &static_active {
            if **d < running_span {
                return Err(LayoutError::NonInjectiveStride {
                    detail: format!(
                        "overlapping stride `{d}` on axis {idx} lies strictly below lower-mode span `{running_span}`"
                    ),
                });
            }
            running_span = running_span.add(&s.sub(&Int::one()).mul(d));
        }
    }

    if !symbolic_active.is_empty() {
        // Verify symbolic active modes form a non-overlapping radix chain
        // (either sorted by descending or ascending stride divisibility):
        verify_symbolic_chain(
            &leaves
                .iter()
                .filter(|l| !l.shape.is_one() && !l.shape.is_zero())
                .collect::<Vec<_>>(),
        )?;
    }

    Ok(())
}

fn verify_symbolic_chain(active: &[&FlatLeaf]) -> Result<(), LayoutError> {
    if active.len() <= 1 {
        return Ok(());
    }
    let mut ordered: Vec<&FlatLeaf> = active.to_vec();
    ordered.sort_by(|a, b| topo_cmp_dim(&a.stride, &b.stride));
    let mut span = LayoutDim::one();
    for leaf in &ordered {
        if !leaf.stride.dominates(&span) {
            return Err(LayoutError::NonInjectiveStride {
                detail: format!(
                    "symbolic stride `{}` is not provably disjoint from prior span `{span}`",
                    leaf.stride
                ),
            });
        }
        span = match (
            leaf.shape.as_static(),
            leaf.stride.as_static(),
            span.as_static(),
        ) {
            (Some(s), Some(d), Some(prev)) => {
                LayoutDim::Static(prev.add(&s.sub(&Int::one()).mul(d)))
            }
            _ => leaf.stride.mul(&leaf.shape),
        };
    }
    Ok(())
}

fn max_static_stride(active: &[&FlatLeaf]) -> Option<Int> {
    let mut best: Option<Int> = None;
    for leaf in active {
        let d = leaf.stride.as_static()?;
        best = Some(match best {
            Some(cur) if cur >= *d => cur,
            _ => d.clone(),
        });
    }
    best
}

fn build_cert(entry: ZirCatalogEntry, detail: ZirWitnessDetail) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    cert.digest = hash_cert_canonical(&cert, &Interner::new());
    cert
}
