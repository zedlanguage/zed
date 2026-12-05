//! `#hint layout(...)` semantic checking, `TensorShape` integration, `zed-domains`
//! Entry 10 GF(2) cross-certification, zero-copy remap transpose validation, and
//! semantic-invariance / `is_affine` guards (`R6-02a/layout-facet`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::injective::{InjectivityOutcome, KeyDomain, KeyExpr, check_injective};
use zed_domains::shapes::{SizeExpr, TensorShape};
use zed_domains::{Bound, Congruence, IntDomain, Interval, verify_gf2_inverse};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_types::{FacetArg, FacetId, FacetKind, FacetRegistry, FacetSet};
use zed_zir::layout::{
    LayoutDim, LayoutDimVar, LayoutError, LayoutSwizzle, LayoutTransformKind, ZirLayout,
    certify_layout, remap_transpose,
};
use zed_zir::remap::ZirInjectivityCert;

use crate::facet::apply_without_checked;

use super::{
    E_LAYOUT_HINT_VIOLATION, E_LAYOUT_INVALID_AXIS, E_LAYOUT_INVALID_SPEC,
    E_LAYOUT_INVALID_SWIZZLE, E_LAYOUT_NON_AFFINE_PASS, E_LAYOUT_NON_INJECTIVE,
};

/// Certified `#hint layout(...)` attachment metadata produced by the layout checker.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayoutHintInfo {
    /// Canonical ZIR hierarchical `(Shape, Stride)` + optional GF(2) swizzle layout.
    pub layout: ZirLayout,
    /// Witness Catalog injectivity certificate (Entries 1, 2, 7, 8, or 10).
    pub cert: ZirInjectivityCert,
    /// Strictly `false` whenever a non-diagonal XOR swizzle is present.
    pub is_affine: bool,
    /// Facet classification — normatively always [`FacetKind::Hint`].
    pub facet_kind: FacetKind,
    /// Whether `layout` participates in logical value equality (`==`) — normatively `false`.
    pub enters_value_equality: bool,
}

/// Converts a [`LayoutError`] into a structured [`DiagDoc`] with permanent `E_LAYOUT_*` code.
#[must_use]
pub fn layout_error_to_diag(err: LayoutError, span: Span) -> DiagDoc {
    match err {
        LayoutError::InvalidPermutation { .. } => {
            DiagDoc::error(E_LAYOUT_INVALID_AXIS, span, err.to_string())
        }
        LayoutError::NonInjectiveStride { .. } | LayoutError::RankDeficientSwizzle { .. } => {
            DiagDoc::error(E_LAYOUT_NON_INJECTIVE, span, err.to_string())
        }
        LayoutError::InvalidSwizzle { .. } => {
            DiagDoc::error(E_LAYOUT_INVALID_SWIZZLE, span, err.to_string())
        }
        LayoutError::NonAffineComposition { .. } => {
            DiagDoc::error(E_LAYOUT_NON_AFFINE_PASS, span, err.to_string())
        }
        LayoutError::NegativeDimension { .. }
        | LayoutError::InvalidSpec { .. }
        | LayoutError::RankMismatch { .. }
        | LayoutError::IncompatibleComposition { .. }
        | LayoutError::CoordinateArityMismatch { .. }
        | LayoutError::CoordinateOutOfBounds { .. }
        | LayoutError::UnboundDynamicVar { .. } => {
            DiagDoc::error(E_LAYOUT_INVALID_SPEC, span, err.to_string())
        }
    }
}

/// Maps a [`LayoutError`] result into a boxed [`DiagDoc`] using [`layout_error_to_diag`].
pub(super) fn map_layout_err<T>(
    res: Result<T, LayoutError>,
    span: Span,
) -> Result<T, Box<DiagDoc>> {
    res.map_err(|e| Box::new(layout_error_to_diag(e, span)))
}

/// Verifies that `"layout"` is registered in `reg` strictly as a non-removable `#hint`
/// facet (`FacetKind::Hint`, `enters_value_equality == false`) per `design/04-04` & `§8.4`.
pub fn check_layout_hint_registered(
    reg: &FacetRegistry,
    span: Span,
) -> Result<FacetId, Box<DiagDoc>> {
    let Some(def) = reg.get_by_name("layout") else {
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_HINT_VIOLATION,
            span,
            "prelude `#hint layout` facet is not registered in `FacetRegistry`",
        )));
    };
    if def.kind != FacetKind::Hint || def.kind.enters_value_equality(false) || def.removable {
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_HINT_VIOLATION,
            span,
            format!(
                "`layout` facet must be non-removable `#hint`, found `{}`",
                def.kind.as_str()
            ),
        )));
    }
    Ok(def.id)
}

/// Lowered per-axis layout extents paired with optional axis names.
pub type LayoutAxisDims = (Vec<LayoutDim>, Vec<Option<SymId>>);

/// Converts a validated [`TensorShape`] (`R6-02a/tensor-shape`) into `(LayoutDim, Option<SymId>)`
/// pairs suitable for `ZirLayout` constructors.
pub fn tensor_shape_to_layout_dims(
    shape: &TensorShape,
    span: Span,
) -> Result<LayoutAxisDims, Box<DiagDoc>> {
    if shape.rank() == 0 {
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_INVALID_SPEC,
            span,
            "scalar rank-0 tensor cannot attach an axis layout",
        )));
    }
    let mut dims = Vec::with_capacity(shape.rank());
    let mut names = Vec::with_capacity(shape.rank());
    for (idx, ax) in shape.axes.iter().enumerate() {
        let dim = size_expr_to_layout_dim(idx, &ax.extent, span)?;
        dims.push(dim);
        names.push(ax.name);
    }
    Ok((dims, names))
}

fn size_expr_to_layout_dim(
    axis: usize,
    expr: &SizeExpr,
    span: Span,
) -> Result<LayoutDim, Box<DiagDoc>> {
    match expr {
        SizeExpr::Wildcard(v) => Ok(LayoutDim::var(LayoutDimVar(v.0))),
        SizeExpr::Affine(a) => {
            if a.terms.is_empty() {
                return map_layout_err(LayoutDim::static_nonneg(a.constant.clone()), span);
            }
            if a.constant.is_zero() && a.terms.len() == 1 && !a.terms[0].1.is_negative() {
                return map_layout_err(
                    LayoutDim::monomial(a.terms[0].1.clone(), vec![LayoutDimVar(a.terms[0].0.0)]),
                    span,
                );
            }
            // General affine extent (e.g. `n + 1`) represented by a disjoint synthetic axis variable.
            let synth = 0x8000_0000_u32 | (u32::try_from(axis).unwrap_or(0) & 0x7FFF_FFFF);
            Ok(LayoutDim::var(LayoutDimVar(synth)))
        }
        SizeExpr::NonLinear(_) => Err(Box::new(DiagDoc::error(
            E_LAYOUT_INVALID_SPEC,
            span,
            format!(
                "axis {axis} has nonlinear extent `{expr}` outside static/dynamic layout algebra"
            ),
        ))),
    }
}

/// Validates a flat axis permutation `layout(a1, ..., ak)` (e.g. `layout(n, h, w, c)` NHWC,
/// `layout(n, c, h, w)` NCHW, `layout(c, r)` column-major) against `shape`, optionally
/// composing a verified GF(2) `swizzle`.
pub fn check_flat_axis_layout(
    shape: &TensorShape,
    axis_order_names: &[SymId],
    swizzle: Option<LayoutSwizzle>,
    interner: &Interner,
    span: Span,
) -> Result<LayoutHintInfo, Box<DiagDoc>> {
    let (dims, names) = tensor_shape_to_layout_dims(shape, span)?;
    let order_indices = resolve_axis_order(&names, axis_order_names, interner, span)?;
    let mut layout = map_layout_err(
        ZirLayout::from_axis_order(&dims, &names, &order_indices),
        span,
    )?;
    if let Some(sw) = swizzle {
        layout = layout.with_swizzle(sw);
    }
    certify_checked_layout(layout, LayoutTransformKind::StorageLayout, span)
}

fn resolve_axis_order(
    names: &[Option<SymId>],
    axis_order_names: &[SymId],
    interner: &Interner,
    span: Span,
) -> Result<Vec<usize>, Box<DiagDoc>> {
    let rank = names.len();
    let mut name_to_axis: FastHashMap<SymId, usize> = FastHashMap::default();
    for (idx, opt_name) in names.iter().enumerate() {
        let Some(sym) = *opt_name else {
            return Err(Box::new(DiagDoc::error(
                E_LAYOUT_INVALID_AXIS,
                span,
                format!(
                    "axis {idx} of tensor shape is unnamed; named axes are required for `layout(...)` axis permutation"
                ),
            )));
        };
        if name_to_axis.insert(sym, idx).is_some() {
            return Err(Box::new(DiagDoc::error(
                E_LAYOUT_INVALID_AXIS,
                span,
                format!(
                    "duplicate axis name `{}` in tensor shape",
                    interner.resolve(sym).unwrap_or("?")
                ),
            )));
        }
    }
    let mut order_indices = Vec::with_capacity(axis_order_names.len());
    let mut seen = vec![false; rank];
    for &sym in axis_order_names {
        let Some(&idx) = name_to_axis.get(&sym) else {
            return Err(Box::new(DiagDoc::error(
                E_LAYOUT_INVALID_AXIS,
                span,
                format!(
                    "unknown axis `{}` in `layout(...)`",
                    interner.resolve(sym).unwrap_or("?")
                ),
            )));
        };
        if seen[idx] {
            return Err(Box::new(DiagDoc::error(
                E_LAYOUT_INVALID_AXIS,
                span,
                format!(
                    "duplicate axis `{}` in `layout(...)`",
                    interner.resolve(sym).unwrap_or("?")
                ),
            )));
        }
        seen[idx] = true;
        order_indices.push(idx);
    }
    if order_indices.len() != rank {
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_INVALID_AXIS,
            span,
            format!(
                "`layout(...)` specifies `{}` axes, expected all `{rank}` shape axes",
                order_indices.len()
            ),
        )));
    }
    Ok(order_indices)
}

/// Validates an arbitrary hierarchical mixed static/dynamic `(Shape, Stride)` layout
/// (optionally swizzled) against `shape`, cross-verifying Entry 10 swizzles with `zed-domains`.
pub fn check_hierarchical_layout(
    shape: &TensorShape,
    layout: &ZirLayout,
    span: Span,
) -> Result<LayoutHintInfo, Box<DiagDoc>> {
    let (dims, _) = tensor_shape_to_layout_dims(shape, span)?;
    let mut shape_prod = LayoutDim::one();
    for d in &dims {
        shape_prod = shape_prod.mul(d);
    }
    let layout_prod = layout.total_size();
    if shape_prod != layout_prod {
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_INVALID_SPEC,
            span,
            format!(
                "hierarchical layout total size `{layout_prod}` does not match tensor shape size `{shape_prod}`"
            ),
        )));
    }
    certify_checked_layout(
        layout.clone(),
        LayoutTransformKind::HierarchicalCombinator,
        span,
    )
}

/// Validates a standalone hierarchical or swizzled layout without a shape-size check,
/// certifying under [`LayoutTransformKind::StorageLayout`] (Witness Catalog Entries 1, 7, 8, or 10).
pub fn check_standalone_layout(
    layout: &ZirLayout,
    span: Span,
) -> Result<LayoutHintInfo, Box<DiagDoc>> {
    certify_checked_layout(layout.clone(), LayoutTransformKind::StorageLayout, span)
}

/// Validates and executes a zero-copy remap transpose (`a as (r -> c -> x) into (c -> r -> x)`),
/// updating layout metadata with zero data copy and emitting a Catalog Entry 2 (or 10) certificate.
pub fn check_remap_transpose_zero_copy(
    layout: &ZirLayout,
    perm: &[usize],
    span: Span,
) -> Result<LayoutHintInfo, Box<DiagDoc>> {
    let transposed = map_layout_err(remap_transpose(layout, perm), span)?;
    let perm_u32: Vec<u32> = perm
        .iter()
        .map(|&p| u32::try_from(p).unwrap_or(u32::MAX))
        .collect();
    certify_checked_layout(
        transposed,
        LayoutTransformKind::AxisPermutation(perm_u32),
        span,
    )
}

fn certify_checked_layout(
    layout: ZirLayout,
    kind: LayoutTransformKind,
    span: Span,
) -> Result<LayoutHintInfo, Box<DiagDoc>> {
    if let Some(sw) = &layout.swizzle {
        cross_check_swizzle_in_domains(sw, span)?;
    }
    let cert = map_layout_err(certify_layout(&layout, kind), span)?;
    let is_affine = layout.is_affine() && cert.is_affine();
    Ok(LayoutHintInfo {
        layout,
        cert,
        is_affine,
        facet_kind: FacetKind::Hint,
        enters_value_equality: false,
    })
}

/// Cross-validates a [`LayoutSwizzle`] directly against `zed-domains` Witness Catalog
/// Entry 10 (`check_injective` on `KeyExpr::BitSwizzle` + `verify_gf2_inverse`).
fn cross_check_swizzle_in_domains(sw: &LayoutSwizzle, span: Span) -> Result<(), Box<DiagDoc>> {
    if !verify_gf2_inverse(sw.width_bits, &sw.basis_masks, &sw.inverse_masks) {
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_NON_INJECTIVE,
            span,
            "GF(2) swizzle failed `zed-domains::verify_gf2_inverse` replay check",
        )));
    }
    let hi = if sw.width_bits == 64 {
        Int::from(u64::MAX)
    } else {
        Int::from((1u64 << sw.width_bits) - 1)
    };
    let iv = Interval::closed(Bound::Finite(Int::zero()), Bound::Finite(hi));
    let idom = IntDomain::reduce(iv, Congruence::top(), None).unwrap_or_else(IntDomain::top);
    let dom = KeyDomain::Int(idom);
    let expr = KeyExpr::BitSwizzle {
        coord: 0,
        width_bits: sw.width_bits,
        basis_masks: sw.basis_masks.clone(),
        outer_affine: None,
    };
    match check_injective(&expr, &[dom]) {
        InjectivityOutcome::Proven(w) if w.is_affine() == sw.is_affine() => Ok(()),
        InjectivityOutcome::Proven(_) => Err(Box::new(DiagDoc::error(
            E_LAYOUT_INVALID_SWIZZLE,
            span,
            "GF(2) swizzle `is_affine` classification diverged from `zed-domains` Entry 10 witness",
        ))),
        InjectivityOutcome::Collision(_) | InjectivityOutcome::Refused(_) => {
            Err(Box::new(DiagDoc::error(
                E_LAYOUT_NON_INJECTIVE,
                span,
                "GF(2) swizzle rejected by `zed-domains` Entry 10 witness checker",
            )))
        }
    }
}

/// Enforces `design/04-04` `#hint` staging discipline: runtime semantics MUST NEVER
/// branch on `layout(...)` (e.g. `x::layout` in runtime code).
pub fn check_no_runtime_layout_branch(
    reads_layout_at_runtime: bool,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    if reads_layout_at_runtime {
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_HINT_VIOLATION,
            span,
            "cannot branch runtime semantics on `#hint layout(...)` (`layout` never alters logical behavior or equality)",
        )));
    }
    Ok(())
}

/// Enforces `design/04-05 §8.4`: FFI/port wire serialization MUST declare an explicit
/// wire layout regardless of any attached `#hint layout(...)`.
pub fn check_ffi_wire_layout_independent(
    has_explicit_wire_spec: bool,
    has_layout_hint: bool,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    if !has_explicit_wire_spec {
        let note = if has_layout_hint {
            "`#hint layout(...)` is ignored for FFI/port wire serialization; declare an explicit wire codec/layout"
        } else {
            "FFI/port boundary requires an explicit wire layout specification"
        };
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_HINT_VIOLATION,
            span,
            note,
        )));
    }
    Ok(())
}

/// Enforces that `without layout(...)` is normatively rejected against `reg` (`design/04-04 §2.3.5`).
pub fn check_layout_without_rejected(
    reg: &FacetRegistry,
    set: &mut FacetSet,
    arg: &FacetArg,
    on_type: bool,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let fid = check_layout_hint_registered(reg, span)?;
    if apply_without_checked(reg, set, fid, arg, on_type, span).is_ok() {
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_HINT_VIOLATION,
            span,
            "`#hint layout(...)` must never be removable via `without`",
        )));
    }
    Ok(())
}

/// Enforces the normative Entry 10 `is_affine == false` downstream guard (`design/03-03 §3.2`):
/// fusion, vectorization, and linear stride-stepping passes MUST reject swizzled non-affine layouts.
pub fn check_linear_stride_pass_allowed(
    layout: &ZirLayout,
    pass_name: &str,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    if !layout.is_affine() {
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_NON_AFFINE_PASS,
            span,
            format!(
                "linear stride-stepping pass `{pass_name}` cannot assume affine strides on non-affine XOR-swizzled layout (`is_affine == false`)"
            ),
        )));
    }
    Ok(())
}
