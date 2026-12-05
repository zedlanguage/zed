//! Hierarchical layout products, tiling, lane distribution, zero-copy remap transpose,
//! and exact static/symbolic cosize computation (`design/04-05 §8.4`).

#![forbid(unsafe_code)]

use zed_num::Int;

use super::combinators::{map_mode_leaves_iter, zipped_divide};
use super::dim::{LayoutDim, topo_cmp_dim};
use super::eval::FlatLeaf;
use super::witness::validate_layout_structure;
use super::{LayoutError, LayoutMode, ZirLayout};

/// Hierarchical `blocked_product(tile, rest)`: tiles `tile` across a grid of blocks `rest`,
/// scaling `rest` strides by `tile`'s non-overlapping cosize and pairing mode-by-mode.
pub fn blocked_product(tile: &ZirLayout, rest: &ZirLayout) -> Result<ZirLayout, LayoutError> {
    let _ = validate_layout_structure(tile)?;
    let _ = validate_layout_structure(rest)?;
    if !rest.is_affine() {
        return Err(LayoutError::NonAffineComposition {
            reason: "blocked_product requires affine outer rest layout".to_owned(),
        });
    }
    if !rest.offset.is_zero() {
        return Err(LayoutError::IncompatibleComposition {
            reason: "blocked_product requires zero-offset outer rest layout".to_owned(),
        });
    }
    let tile_modes = top_level_modes(&tile.mode);
    let rest_modes = top_level_modes(&rest.mode);
    if tile_modes.len() != rest_modes.len() {
        return Err(LayoutError::RankMismatch {
            expected: tile_modes.len(),
            actual: rest_modes.len(),
            context: "blocked_product",
        });
    }
    let block_span = tile.cosize()?;
    if let Some(sw) = &tile.swizzle
        && !sw.is_affine()
    {
        let sw_period = LayoutDim::Static(Int::from(2u64).pow(u32::from(sw.width_bits)));
        if block_span.div_exact(&sw_period).is_none() {
            return Err(LayoutError::NonAffineComposition {
                reason: format!(
                    "swizzled tile cosize `{block_span}` must be a multiple of 2^{} (`{sw_period}`) for bijective blocked_product",
                    sw.width_bits
                ),
            });
        }
    }
    let mut paired = Vec::with_capacity(tile_modes.len());
    for (tm, rm) in tile_modes.iter().zip(rest_modes) {
        let scaled_rm = scale_mode_strides_iter(rm, &block_span);
        paired.push(LayoutMode::Tuple {
            name: tm.name(),
            children: vec![(*tm).clone(), scaled_rm],
        });
    }
    Ok(ZirLayout {
        mode: wrap_mode_group(paired),
        offset: tile.offset.clone(),
        swizzle: tile.swizzle.clone(),
    })
}

/// Convenience `tile(layout, tile_shape)` partitioning each top-level mode by unit-stride `tile_shape[i]`.
pub fn tile(layout: &ZirLayout, tile_shape: &[LayoutDim]) -> Result<ZirLayout, LayoutError> {
    let tilers: Vec<ZirLayout> = tile_shape
        .iter()
        .map(|s| ZirLayout::new(LayoutMode::leaf(s.clone(), LayoutDim::one())))
        .collect();
    zipped_divide(layout, &tilers)
}

/// Maps tile coordinates across `lane_shape` parallel lanes/workgroups via `zipped_divide`,
/// returning `((LaneModes), (PerLaneWorkModes))` with verified exact divisibility.
pub fn distribute(layout: &ZirLayout, lane_shape: &[LayoutDim]) -> Result<ZirLayout, LayoutError> {
    tile(layout, lane_shape)
}

/// Zero-copy axis permutation (`a as (r -> c -> x) into (c -> r -> x)`):
/// reorders top-level modes by bijection `perm` (`new_mode[i] = old_mode[perm[i]]`),
/// updating layout metadata with zero data copy and preserving `offset` and `swizzle`.
pub fn remap_transpose(layout: &ZirLayout, perm: &[usize]) -> Result<ZirLayout, LayoutError> {
    let _ = validate_layout_structure(layout)?;
    let top_modes = top_level_modes(&layout.mode);
    let rank = top_modes.len();
    if perm.len() != rank {
        return Err(LayoutError::InvalidPermutation {
            reason: format!(
                "permutation length `{}` != layout rank `{rank}`",
                perm.len()
            ),
        });
    }
    let mut seen = vec![false; rank];
    let mut reordered = Vec::with_capacity(rank);
    for &src in perm {
        if src >= rank || seen[src] {
            return Err(LayoutError::InvalidPermutation {
                reason: format!("permutation index `{src}` is out of bounds or duplicated"),
            });
        }
        seen[src] = true;
        reordered.push((*top_modes[src]).clone());
    }
    Ok(ZirLayout {
        mode: wrap_mode_group(reordered),
        offset: layout.offset.clone(),
        swizzle: layout.swizzle.clone(),
    })
}

pub(super) fn top_level_modes(mode: &LayoutMode) -> Vec<&LayoutMode> {
    match mode {
        LayoutMode::Tuple { children, .. } => children.iter().collect(),
        leaf @ LayoutMode::Leaf { .. } => vec![leaf],
    }
}

pub(super) fn wrap_mode_group(mut modes: Vec<LayoutMode>) -> LayoutMode {
    if modes.len() == 1 {
        modes.swap_remove(0)
    } else {
        LayoutMode::Tuple {
            name: None,
            children: modes,
        }
    }
}

/// Strictly iterative stride scaling across every leaf in `root`.
fn scale_mode_strides_iter(root: &LayoutMode, factor: &LayoutDim) -> LayoutMode {
    let Ok(scaled) = map_mode_leaves_iter(root, |leaf| {
        Ok(LayoutMode::Leaf {
            name: leaf.name,
            shape: leaf.shape.clone(),
            stride: leaf.stride.mul(factor),
        })
    }) else {
        return LayoutMode::leaf(LayoutDim::one(), LayoutDim::zero());
    };
    scaled
}

/// Computes exact static cosize `1 + Σ (shape_i - 1) * stride_i` (or `0` on empty domains),
/// and for symbolic radix-ordered layouts returns the sound outer span `shape_max * stride_max`
/// (failing closed if symbolic strides are not provably non-overlapping).
pub(super) fn compute_cosize_from_leaves(leaves: &[FlatLeaf]) -> Result<LayoutDim, LayoutError> {
    if leaves.is_empty() || leaves.iter().any(|l| l.shape.is_zero()) {
        return Ok(LayoutDim::zero());
    }
    let mut all_static = true;
    let mut max_off = Int::zero();
    for leaf in leaves {
        match (leaf.shape.as_static(), leaf.stride.as_static()) {
            (Some(s), Some(d)) => {
                let span = s.sub(&Int::one()).mul(d);
                max_off = max_off.add(&span);
            }
            _ => {
                all_static = false;
                break;
            }
        }
    }
    if all_static {
        return Ok(LayoutDim::Static(max_off.add(&Int::one())));
    }
    let mut active: Vec<&FlatLeaf> = leaves.iter().filter(|l| !l.shape.is_one()).collect();
    if active.is_empty() {
        return Ok(LayoutDim::one());
    }
    active.sort_by(|a, b| topo_cmp_dim(&a.stride, &b.stride));
    let mut outer_span = LayoutDim::one();
    for leaf in &active {
        if !leaf.stride.dominates(&outer_span) {
            return Err(LayoutError::IncompatibleComposition {
                reason: format!(
                    "symbolic cosize requires non-overlapping radix strides; `{}` does not dominate `{outer_span}`",
                    leaf.stride
                ),
            });
        }
        outer_span = leaf.shape.mul(&leaf.stride);
    }
    Ok(outer_span)
}
