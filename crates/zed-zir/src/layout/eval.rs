//! Strictly iterative leaf flattening, coordinate/linear-index evaluation, and
//! finite-grid bijection verification for [`super::ZirLayout`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;

use super::dim::{LayoutDim, LayoutDimVar};
use super::{LayoutError, LayoutMode, ZirLayout};

/// Flattened leaf `(shape, stride)` entry extracted iteratively from a [`LayoutMode`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlatLeaf {
    /// Optional axis name attached to this leaf.
    pub name: Option<SymId>,
    /// Extent of this leaf mode.
    pub shape: LayoutDim,
    /// Linear stride of this leaf mode.
    pub stride: LayoutDim,
}

/// Flattens all leaf `(shape, stride)` modes of `mode` in left-to-right order
/// using an explicit stack (zero native recursion, `O(|nodes|)`).
#[must_use]
pub fn flatten_leaves(mode: &LayoutMode) -> Vec<FlatLeaf> {
    let mut out = Vec::new();
    let mut stack = vec![mode];
    while let Some(cur) = stack.pop() {
        match cur {
            LayoutMode::Leaf {
                name,
                shape,
                stride,
            } => out.push(FlatLeaf {
                name: *name,
                shape: shape.clone(),
                stride: stride.clone(),
            }),
            LayoutMode::Tuple { children, .. } => {
                for child in children.iter().rev() {
                    stack.push(child);
                }
            }
        }
    }
    out
}

/// Evaluates `layout` at explicit leaf coordinates `coords` under dynamic variable
/// assignment `env`, applying `layout.offset` and any attached GF(2) [`super::LayoutSwizzle`].
pub fn eval_layout_offset(
    layout: &ZirLayout,
    coords: &[Int],
    env: &FastHashMap<LayoutDimVar, Int>,
) -> Result<Int, LayoutError> {
    let leaves = flatten_leaves(&layout.mode);
    if coords.len() != leaves.len() {
        return Err(LayoutError::CoordinateArityMismatch {
            expected: leaves.len(),
            actual: coords.len(),
        });
    }
    let mut acc = layout.offset.eval(env)?;
    for (axis, (coord, leaf)) in coords.iter().zip(&leaves).enumerate() {
        let ext = leaf.shape.eval(env)?;
        if coord.is_negative() || *coord >= ext {
            return Err(LayoutError::CoordinateOutOfBounds {
                axis,
                coord: coord.clone(),
                extent: ext,
            });
        }
        let stride = leaf.stride.eval(env)?;
        acc = acc.add(&coord.mul(&stride));
    }
    match &layout.swizzle {
        Some(sw) => sw.apply_int(&acc),
        None => Ok(acc),
    }
}

/// Evaluates `layout` at a 1D colexicographical linear index `0 <= linear_idx < total_size`
/// (mode 0 is the least-significant mixed-radix digit, matching CuTe `L(idx)`).
pub fn eval_layout_linear_index(
    layout: &ZirLayout,
    linear_idx: &Int,
    env: &FastHashMap<LayoutDimVar, Int>,
) -> Result<Int, LayoutError> {
    let leaves = flatten_leaves(&layout.mode);
    if linear_idx.is_negative() {
        return Err(LayoutError::CoordinateOutOfBounds {
            axis: 0,
            coord: linear_idx.clone(),
            extent: layout.total_size().eval(env)?,
        });
    }
    let mut rem = linear_idx.clone();
    let mut coords = Vec::with_capacity(leaves.len());
    for leaf in &leaves {
        let ext = leaf.shape.eval(env)?;
        if ext.is_zero() {
            return Err(LayoutError::CoordinateOutOfBounds {
                axis: coords.len(),
                coord: linear_idx.clone(),
                extent: Int::zero(),
            });
        }
        let q = rem.div_floor(&ext).unwrap_or(Int::zero());
        let r = rem.rem_euclid(&ext).unwrap_or(Int::zero());
        coords.push(r);
        rem = q;
    }
    if !rem.is_zero() {
        return Err(LayoutError::CoordinateOutOfBounds {
            axis: leaves.len(),
            coord: linear_idx.clone(),
            extent: layout.total_size().eval(env)?,
        });
    }
    eval_layout_offset(layout, &coords, env)
}

/// Exhaustively verifies over a concrete finite grid (`env`) that every linear index
/// `0 <= idx < total_size` maps to a unique offset (injectivity), returning the exact
/// image in ascending logical-index order. Fails closed on duplicate offsets or size > `max_elems`.
pub fn verify_grid_injective(
    layout: &ZirLayout,
    env: &FastHashMap<LayoutDimVar, Int>,
    max_elems: usize,
) -> Result<Vec<Int>, LayoutError> {
    let total = layout.total_size().eval(env)?;
    let n = total
        .to_i64()
        .and_then(|v| usize::try_from(v).ok())
        .filter(|&v| v <= max_elems)
        .ok_or_else(|| LayoutError::InvalidSpec {
            reason: format!("grid size `{total}` exceeds exhaustive check bound `{max_elems}`"),
        })?;
    let mut seen: FastHashSet<Int> = FastHashSet::default();
    let mut offsets = Vec::with_capacity(n);
    for idx in 0..n {
        let off = eval_layout_linear_index(layout, &Int::from(idx as u64), env)?;
        if !seen.insert(off.clone()) {
            return Err(LayoutError::NonInjectiveStride {
                detail: format!("duplicate physical offset `{off}` at linear index `{idx}`"),
            });
        }
        offsets.push(off);
    }
    Ok(offsets)
}

/// Exhaustively verifies that `lhs` and `rhs` define a bijection onto the exact same
/// physical offset set across `0..total_size` (and when `pointwise_equal` is `true`,
/// that `lhs(idx) == rhs(idx)` for every `idx`).
pub fn verify_grid_bijection_equiv(
    lhs: &ZirLayout,
    rhs: &ZirLayout,
    env: &FastHashMap<LayoutDimVar, Int>,
    max_elems: usize,
    pointwise_equal: bool,
) -> Result<(), LayoutError> {
    let lo = verify_grid_injective(lhs, env, max_elems)?;
    let ro = verify_grid_injective(rhs, env, max_elems)?;
    if lo.len() != ro.len() {
        return Err(LayoutError::IncompatibleComposition {
            reason: format!("domain sizes differ (`{}` vs `{}`)", lo.len(), ro.len()),
        });
    }
    if pointwise_equal {
        for (idx, (a, b)) in lo.iter().zip(&ro).enumerate() {
            if a != b {
                return Err(LayoutError::IncompatibleComposition {
                    reason: format!("offset mismatch at index {idx}: `{a}` vs `{b}`"),
                });
            }
        }
        return Ok(());
    }
    let mut ls = lo;
    let mut rs = ro;
    ls.sort();
    rs.sort();
    if ls != rs {
        return Err(LayoutError::IncompatibleComposition {
            reason: "transformed layout address image differs from original layout".to_owned(),
        });
    }
    Ok(())
}
