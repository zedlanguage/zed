//! Strictly iterative CuTe-style hierarchical layout combinators:
//! `coalesce`, `compose`, `complement`, `logical_divide`, `zipped_divide`,
//! `blocked_product`, `tile`, `distribute`, and zero-copy `remap_transpose`
//! (`design/04-05 §8.4`).

#![forbid(unsafe_code)]

use super::dim::{LayoutDim, topo_cmp_dim};
use super::eval::{FlatLeaf, flatten_leaves};
use super::product::{compute_cosize_from_leaves, top_level_modes, wrap_mode_group};
use super::witness::{validate_layout_structure, verify_leaves_injective};
use super::{LayoutError, LayoutMode, ZirLayout};

/// Flattens adjacent contiguous modes in colexicographical order (`d_{i+1} == s_i * d_i`),
/// dropping redundant size-1 modes while preserving `eval_layout_linear_index(idx)` identically.
pub fn coalesce(layout: &ZirLayout) -> Result<ZirLayout, LayoutError> {
    let leaves = validate_layout_structure(layout)?;
    let mut merged: Vec<FlatLeaf> = Vec::with_capacity(leaves.len());
    for leaf in leaves {
        if leaf.shape.is_one() {
            continue;
        }
        if let Some(prev) = merged.last_mut()
            && prev.stride.mul(&prev.shape) == leaf.stride
        {
            prev.shape = prev.shape.mul(&leaf.shape);
            prev.name = None;
            continue;
        }
        merged.push(leaf);
    }
    let mode = if merged.is_empty() {
        LayoutMode::leaf(LayoutDim::one(), LayoutDim::zero())
    } else if merged.len() == 1 {
        let only = merged.swap_remove(0);
        LayoutMode::Leaf {
            name: only.name,
            shape: only.shape,
            stride: only.stride,
        }
    } else {
        LayoutMode::Tuple {
            name: None,
            children: merged
                .into_iter()
                .map(|l| LayoutMode::Leaf {
                    name: l.name,
                    shape: l.shape,
                    stride: l.stride,
                })
                .collect(),
        }
    };
    Ok(ZirLayout {
        mode,
        offset: layout.offset.clone(),
        swizzle: layout.swizzle.clone(),
    })
}

/// Hierarchical layout composition `A ∘ B` (`(A ∘ B)(idx) == A(B(idx))`),
/// preserving `B`'s hierarchical tuple tree strictly iteratively (`O(|A| + |B|)`).
///
/// Rejects composing a non-affine swizzled `B` (`!B.is_affine()`) unless `A` is
/// a trivial unit-stride 1D identity, enforcing the normative `is_affine` guard.
pub fn compose(outer: &ZirLayout, inner: &ZirLayout) -> Result<ZirLayout, LayoutError> {
    let _ = validate_layout_structure(outer)?;
    let inner_leaves = validate_layout_structure(inner)?;
    if !inner.is_affine() {
        return Err(LayoutError::NonAffineComposition {
            reason: "cannot affinely compose outer layout over non-affine swizzled inner layout"
                .to_owned(),
        });
    }
    if !inner.offset.is_zero() {
        return Err(LayoutError::IncompatibleComposition {
            reason: "inner layout offset must be zero for exact hierarchical composition"
                .to_owned(),
        });
    }
    // Reject overlapping nonzero-stride inner leaves so mixed-radix carries never break A(B(x)):
    let nonzero_inner: Vec<FlatLeaf> = inner_leaves
        .iter()
        .filter(|l| !l.stride.is_zero())
        .cloned()
        .collect();
    verify_leaves_injective(&nonzero_inner)?;
    let inner_cosize = if inner_leaves.iter().any(|l| l.shape.is_zero()) {
        LayoutDim::zero()
    } else if nonzero_inner.is_empty() {
        LayoutDim::one()
    } else {
        compute_cosize_from_leaves(&nonzero_inner)?
    };
    let outer_size = outer.total_size();
    if !inner_cosize.is_zero() && !outer_size.dominates(&inner_cosize) {
        return Err(LayoutError::IncompatibleComposition {
            reason: format!(
                "inner layout image cosize `{inner_cosize}` exceeds outer layout domain `{outer_size}`"
            ),
        });
    }
    let flat_outer = flatten_leaves(&coalesce(outer)?.mode);
    let mode = map_mode_leaves_iter(&inner.mode, |leaf| compose_1d(&flat_outer, leaf))?;
    Ok(ZirLayout {
        mode,
        offset: outer.offset.clone(),
        swizzle: outer.swizzle.clone(),
    })
}

fn compose_1d(outer: &[FlatLeaf], inner: &FlatLeaf) -> Result<LayoutMode, LayoutError> {
    if inner.shape.is_one() || inner.stride.is_zero() {
        return Ok(LayoutMode::Leaf {
            name: inner.name,
            shape: inner.shape.clone(),
            stride: LayoutDim::zero(),
        });
    }
    let (idx, cur_shape, cur_stride) = consume_outer_stride(outer, &inner.stride)?;
    let mut pieces = split_outer_shape(outer, idx, cur_shape, cur_stride, &inner.shape)?;
    if pieces.len() == 1 {
        let mut only = pieces.swap_remove(0);
        if let LayoutMode::Leaf { name, .. } = &mut only {
            *name = inner.name;
        }
        Ok(only)
    } else {
        Ok(LayoutMode::Tuple {
            name: inner.name,
            children: pieces,
        })
    }
}

fn consume_outer_stride(
    outer: &[FlatLeaf],
    inner_stride: &LayoutDim,
) -> Result<(usize, LayoutDim, LayoutDim), LayoutError> {
    let mut rem_stride = inner_stride.clone();
    let mut idx = 0usize;
    while idx < outer.len() {
        let s = &outer[idx].shape;
        let d = &outer[idx].stride;
        if rem_stride.is_one() {
            return Ok((idx, s.clone(), d.clone()));
        }
        if let Some(q) = rem_stride.div_exact(s) {
            rem_stride = q;
            idx += 1;
            continue;
        }
        if let Some(sub_s) = s.div_exact(&rem_stride) {
            return Ok((idx, sub_s, d.mul(&rem_stride)));
        }
        return Err(LayoutError::IncompatibleComposition {
            reason: format!(
                "inner stride `{rem_stride}` is indivisible with outer mode extent `{s}`"
            ),
        });
    }
    Err(LayoutError::IncompatibleComposition {
        reason: format!("inner stride `{inner_stride}` exceeds outer layout domain"),
    })
}

fn split_outer_shape(
    outer: &[FlatLeaf],
    mut idx: usize,
    mut cur_shape: LayoutDim,
    mut cur_stride: LayoutDim,
    inner_shape: &LayoutDim,
) -> Result<Vec<LayoutMode>, LayoutError> {
    let mut rem_shape = inner_shape.clone();
    let mut pieces: Vec<LayoutMode> = Vec::new();
    loop {
        let fits_cur = match (rem_shape.as_static(), cur_shape.as_static()) {
            (Some(rb), Some(cs)) => rb <= cs,
            _ => rem_shape == cur_shape || cur_shape.div_exact(&rem_shape).is_some(),
        };
        if fits_cur {
            pieces.push(LayoutMode::leaf(rem_shape, cur_stride));
            return Ok(pieces);
        }
        if let Some(q) = rem_shape.div_exact(&cur_shape) {
            pieces.push(LayoutMode::leaf(cur_shape, cur_stride));
            rem_shape = q;
            idx += 1;
            if idx >= outer.len() {
                return Err(LayoutError::IncompatibleComposition {
                    reason: format!("inner extent `{inner_shape}` exceeds outer layout domain"),
                });
            }
            cur_shape = outer[idx].shape.clone();
            cur_stride = outer[idx].stride.clone();
            continue;
        }
        return Err(LayoutError::IncompatibleComposition {
            reason: format!(
                "inner extent `{rem_shape}` straddles outer mode boundary `{cur_shape}`"
            ),
        });
    }
}

/// Computes the CuTe complement `complement(tiler, total_size)` filling the gap
/// coordinates in `0..total_size` not covered by `tiler`, in `O(|tiler| log |tiler|)`.
pub fn complement(tiler: &ZirLayout, total_size: &LayoutDim) -> Result<ZirLayout, LayoutError> {
    let raw_leaves = validate_layout_structure(tiler)?;
    total_size.validate()?;
    if !tiler.is_affine() {
        return Err(LayoutError::NonAffineComposition {
            reason: "complement requires an affine tiler layout".to_owned(),
        });
    }
    if !tiler.offset.is_zero() {
        return Err(LayoutError::IncompatibleComposition {
            reason: "complement requires zero-offset tiler layout".to_owned(),
        });
    }
    let mut leaves: Vec<FlatLeaf> = raw_leaves
        .into_iter()
        .filter(|l| !l.shape.is_one())
        .collect();
    for leaf in &leaves {
        if leaf.stride.is_zero() {
            return Err(LayoutError::NonInjectiveStride {
                detail: "tiler contains zero broadcast stride on non-trivial mode".to_owned(),
            });
        }
    }
    leaves.sort_by(|a, b| topo_cmp_dim(&a.stride, &b.stride));

    let mut comp_modes: Vec<LayoutMode> = Vec::with_capacity(leaves.len() + 1);
    let mut cur_stride = LayoutDim::one();
    for leaf in &leaves {
        let gap = leaf.stride.div_exact(&cur_stride).ok_or_else(|| {
            LayoutError::IncompatibleComposition {
                reason: format!(
                    "tiler stride `{}` is not divisible by prior span `{cur_stride}`",
                    leaf.stride
                ),
            }
        })?;
        if !gap.is_one() {
            comp_modes.push(LayoutMode::leaf(gap, cur_stride.clone()));
        }
        cur_stride = leaf.stride.mul(&leaf.shape);
    }
    let tail_extent =
        total_size
            .div_exact(&cur_stride)
            .ok_or_else(|| LayoutError::IncompatibleComposition {
                reason: format!(
                    "total size `{total_size}` is not divisible by tiler span `{cur_stride}`"
                ),
            })?;
    if !tail_extent.is_one() || comp_modes.is_empty() {
        comp_modes.push(LayoutMode::leaf(tail_extent, cur_stride));
    }
    let mode = if comp_modes.len() == 1 {
        comp_modes.swap_remove(0)
    } else {
        LayoutMode::Tuple {
            name: None,
            children: comp_modes,
        }
    };
    coalesce(&ZirLayout::new(mode))
}

/// 1-level CuTe `logical_divide(layout, tiler) = compose(layout, (tiler, complement(tiler, size)))`.
pub fn logical_divide(layout: &ZirLayout, tiler: &ZirLayout) -> Result<ZirLayout, LayoutError> {
    let _ = validate_layout_structure(layout)?;
    let comp = complement(tiler, &layout.total_size())?;
    let paired = ZirLayout::new(LayoutMode::Tuple {
        name: None,
        children: vec![tiler.mode.clone(), comp.mode],
    });
    compose(layout, &paired)
}

/// By-mode CuTe `zipped_divide(layout, tilers)` partitioning `layout` into `((Tile), (Rest))`
/// with exact coordinate bijection across all `m` top-level modes.
pub fn zipped_divide(layout: &ZirLayout, tilers: &[ZirLayout]) -> Result<ZirLayout, LayoutError> {
    let _ = validate_layout_structure(layout)?;
    let top_modes = top_level_modes(&layout.mode);
    if top_modes.len() != tilers.len() {
        return Err(LayoutError::RankMismatch {
            expected: top_modes.len(),
            actual: tilers.len(),
            context: "zipped_divide",
        });
    }
    let mut tile_children = Vec::with_capacity(top_modes.len());
    let mut rest_children = Vec::with_capacity(top_modes.len());
    for (mode, tiler) in top_modes.iter().zip(tilers) {
        let sub = ZirLayout::new((*mode).clone());
        let mut divided = logical_divide(&sub, tiler)?;
        match &mut divided.mode {
            LayoutMode::Tuple { children, .. } if children.len() == 2 => {
                if let (Some(rest), Some(tile)) = (children.pop(), children.pop()) {
                    tile_children.push(tile);
                    rest_children.push(rest);
                }
            }
            _ => {
                tile_children.push(divided.mode);
                rest_children.push(LayoutMode::leaf(LayoutDim::one(), LayoutDim::zero()));
            }
        }
    }
    let tile_mode = wrap_mode_group(tile_children);
    let rest_mode = wrap_mode_group(rest_children);
    Ok(ZirLayout {
        mode: LayoutMode::Tuple {
            name: None,
            children: vec![tile_mode, rest_mode],
        },
        offset: layout.offset.clone(),
        swizzle: layout.swizzle.clone(),
    })
}

/// Strictly iterative tree map replacing each leaf with `f(leaf)` (zero native recursion).
pub(super) fn map_mode_leaves_iter<F>(
    root: &LayoutMode,
    mut f: F,
) -> Result<LayoutMode, LayoutError>
where
    F: FnMut(&FlatLeaf) -> Result<LayoutMode, LayoutError>,
{
    enum Step<'a> {
        Enter(&'a LayoutMode),
        BuildTuple {
            name: Option<zed_intern::SymId>,
            count: usize,
        },
    }
    let mut work = vec![Step::Enter(root)];
    let mut results: Vec<LayoutMode> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Enter(LayoutMode::Leaf {
                name,
                shape,
                stride,
            }) => {
                let leaf = FlatLeaf {
                    name: *name,
                    shape: shape.clone(),
                    stride: stride.clone(),
                };
                results.push(f(&leaf)?);
            }
            Step::Enter(LayoutMode::Tuple { name, children }) => {
                work.push(Step::BuildTuple {
                    name: *name,
                    count: children.len(),
                });
                for child in children.iter().rev() {
                    work.push(Step::Enter(child));
                }
            }
            Step::BuildTuple { name, count } => {
                let start = results.len().saturating_sub(count);
                let children = results.split_off(start);
                results.push(LayoutMode::Tuple { name, children });
            }
        }
    }
    Ok(match results.pop() {
        Some(mode) => mode,
        None => LayoutMode::leaf(LayoutDim::one(), LayoutDim::zero()),
    })
}
