//! Physical-unit propagation, affine point-vs-delta validation, and static
//! tensor/array shape preservation for forward-mode `jvp` (`R6-02b/fwd-jvp`,
//! `design/04-04 §4.10`, `design/04-05 §9.3`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::units::{Unit, UnitForm, UnitRegistry};
use zed_intern::Interner;
use zed_span::Span;

use crate::unit_check::{QuantityType, UnitCheckEnv, UnitOrigin};

use super::{AdShape, E_AD_SHAPE_MISMATCH, E_AD_UNIT_MISMATCH};

/// Unit-checking policy governing tangent inputs `dx` vs primal inputs `x`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum JvpUnitMode {
    /// Normative `jvp(f): (x: X, v: X) -> (Y, Y)` mode: each tangent `dx_i` must
    /// be a linear delta unit compatible with `delta_unit(x_i)` (rejecting affine
    /// point units on `dx_i`), yielding output tangent unit `delta_unit(y)`.
    #[default]
    StrictSameUnit,
    /// Directional-derivative mode: allows unitless or differently-scaled linear
    /// tangent seeds `dx_i` and computes `U_{dy} = (U_{\Delta y} / U_{\Delta x_i}) * U_{dx_i}`,
    /// requiring all input slots to agree on the same output tangent dimension & kind.
    DirectionalScale,
}

/// Validates physical units on `jvp(f, x, dx)` and derives the tangent output
/// [`QuantityType`] (`U_{dy}`).
///
/// Enforces:
/// 1. Tangent inputs `dx` may NEVER carry an affine `UnitForm::Point` (e.g. `°C`);
///    they must use the underlying linear delta unit (e.g. `K`).
/// 2. Logarithmic units (`UnitForm::Log`) are rejected on direct linear tangents.
/// 3. Under [`JvpUnitMode::StrictSameUnit`], each `dx_i` must match `delta_unit(x_i)`.
/// 4. Under [`JvpUnitMode::DirectionalScale`], every slot `i` produces
///    `(U_{\Delta y} / U_{\Delta x_i}) * U_{dx_i}`, and all slots must agree.
pub fn check_jvp_units(
    env: &UnitCheckEnv,
    interner: &Interner,
    mode: JvpUnitMode,
    primal_units: &[Option<QuantityType>],
    tangent_units: &[Option<QuantityType>],
    return_unit: Option<&QuantityType>,
    span: Span,
) -> Result<Option<QuantityType>, Box<DiagDoc>> {
    if primal_units.is_empty() && tangent_units.is_empty() && return_unit.is_none() {
        return Ok(None);
    }
    let reg = env.registry();
    let y_delta = match return_unit {
        Some(q) => Some((
            q.numeric,
            extract_delta_unit(reg, &q.effective_unit(), span, "output")?,
        )),
        None => None,
    };

    let dimless_one = Unit::one();
    let mut derived_dy: Option<Unit> = None;
    let slot_count = primal_units.len().max(tangent_units.len());

    for idx in 0..slot_count {
        let x_opt = primal_units.get(idx).and_then(Option::as_ref);
        let dx_opt = tangent_units.get(idx).and_then(Option::as_ref);
        let x_unit_raw = x_opt.map(QuantityType::effective_unit);
        let dx_unit_raw = dx_opt.map(QuantityType::effective_unit);

        if let Some(ref dx_u) = dx_unit_raw {
            reject_non_linear_tangent(env, interner, dx_u, idx, span)?;
        }

        let x_delta = match x_unit_raw {
            Some(ref u) => Some(extract_delta_unit(reg, u, span, "primal input")?),
            None => None,
        };

        match mode {
            JvpUnitMode::StrictSameUnit => {
                check_strict_slot(
                    env,
                    interner,
                    idx,
                    x_delta.as_ref(),
                    dx_unit_raw.as_ref(),
                    span,
                )?;
            }
            JvpUnitMode::DirectionalScale => {
                let y_u = y_delta.as_ref().map_or(&dimless_one, |(_, u)| u);
                check_directional_slot(
                    env,
                    interner,
                    idx,
                    y_u,
                    x_delta.as_ref(),
                    dx_unit_raw.as_ref(),
                    &mut derived_dy,
                    span,
                )?;
            }
        }
    }

    Ok(finish_jvp_return_unit(
        mode,
        y_delta,
        derived_dy,
        primal_units,
        tangent_units,
    ))
}

fn finish_jvp_return_unit(
    mode: JvpUnitMode,
    y_delta: Option<(zed_domains::units_affine::NumericKind, Unit)>,
    derived_dy: Option<Unit>,
    primal_units: &[Option<QuantityType>],
    tangent_units: &[Option<QuantityType>],
) -> Option<QuantityType> {
    match (mode, y_delta, derived_dy) {
        (JvpUnitMode::DirectionalScale, Some((num, _)), Some(u)) => {
            Some(QuantityType::strict(num, u, UnitOrigin::Derived))
        }
        (JvpUnitMode::DirectionalScale, None, Some(u)) if !u.is_dimensionless_unkinded() => {
            let num = primal_units
                .iter()
                .chain(tangent_units.iter())
                .flatten()
                .next()
                .map_or(zed_domains::units_affine::NumericKind::F64, |q| q.numeric);
            Some(QuantityType::strict(num, u, UnitOrigin::Derived))
        }
        (_, Some((num, y_u)), _) => Some(QuantityType::strict(num, y_u, UnitOrigin::Derived)),
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "directional unit slot helper checks consistency against prior slot tangent unit"
)]
fn check_directional_slot(
    env: &UnitCheckEnv,
    interner: &Interner,
    idx: usize,
    y_u: &Unit,
    x_delta: Option<&Unit>,
    dx_unit_raw: Option<&Unit>,
    derived_dy: &mut Option<Unit>,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let reg = env.registry();
    let x_u = x_delta.cloned().unwrap_or_else(Unit::one);
    let dx_u = dx_unit_raw.cloned().unwrap_or_else(Unit::one);
    let slot_dy = compute_directional_unit(y_u, &x_u, &dx_u);
    if let Some(prev) = derived_dy.as_ref() {
        if !units_dimensionally_equal(reg, prev, &slot_dy) {
            return Err(Box::new(
                DiagDoc::error(
                    E_AD_UNIT_MISMATCH,
                    span,
                    format!(
                        "jvp directional tangent unit mismatch across inputs: slot 0 yields `{}` but \
                            slot {idx} yields `{}`",
                        env.format_unit_diag(prev, interner),
                        env.format_unit_diag(&slot_dy, interner),
                    ),
                )
                .with_note(
                    "All input tangent slots in jvp must produce the same physical output tangent dimension.",
                ),
            ));
        }
    } else {
        *derived_dy = Some(slot_dy);
    }
    Ok(())
}

fn reject_non_linear_tangent(
    env: &UnitCheckEnv,
    interner: &Interner,
    dx_u: &Unit,
    slot: usize,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    match dx_u.form {
        UnitForm::Linear => Ok(()),
        UnitForm::Point { axis, .. } => {
            let delta_hint = env
                .registry()
                .resolved_by_axis(axis)
                .map(|r| env.format_unit_diag(&r.underlying_linear, interner))
                .unwrap_or_else(|| "a linear delta unit".to_owned());
            Err(Box::new(
                DiagDoc::error(
                    E_AD_UNIT_MISMATCH,
                    span,
                    format!(
                        "jvp tangent argument #{slot} cannot have affine point unit `{}`",
                        env.format_unit_diag(dx_u, interner),
                    ),
                )
                .with_note(format!(
                    "Tangents represent differential displacements (deltas); use linear unit \
                        `{delta_hint}` instead."
                )),
            ))
        }
        UnitForm::Log { .. } => Err(Box::new(
            DiagDoc::error(
                E_AD_UNIT_MISMATCH,
                span,
                format!(
                    "jvp tangent argument #{slot} cannot carry logarithmic unit `{}`",
                    env.format_unit_diag(dx_u, interner),
                ),
            )
            .with_note("Convert logarithmic quantities to linear units before differentiating."),
        )),
    }
}

fn extract_delta_unit(
    reg: &UnitRegistry,
    unit: &Unit,
    span: Span,
    role: &'static str,
) -> Result<Unit, Box<DiagDoc>> {
    match unit.form {
        UnitForm::Linear => Ok(unit.clone()),
        UnitForm::Point { axis, .. } => {
            let resolved = reg.resolved_by_axis(axis).ok_or_else(|| {
                Box::new(DiagDoc::error(
                    E_AD_UNIT_MISMATCH,
                    span,
                    format!("jvp {role} point unit axis is not registered"),
                ))
            })?;
            Ok(resolved.underlying_linear.clone())
        }
        UnitForm::Log { .. } => Err(Box::new(DiagDoc::error(
            E_AD_UNIT_MISMATCH,
            span,
            format!("jvp {role} uses logarithmic unit; linear or affine point unit required"),
        ))),
    }
}

fn check_strict_slot(
    env: &UnitCheckEnv,
    interner: &Interner,
    slot: usize,
    x_delta: Option<&Unit>,
    dx_u: Option<&Unit>,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let reg = env.registry();
    let x_eff = x_delta.cloned().unwrap_or_else(Unit::one);
    let dx_eff = dx_u.cloned().unwrap_or_else(Unit::one);
    if !units_dimensionally_equal(reg, &x_eff, &dx_eff) {
        return Err(Box::new(
            DiagDoc::error(
                E_AD_UNIT_MISMATCH,
                span,
                format!(
                    "jvp tangent argument #{slot} unit `{}` does not match primal delta unit `{}`",
                    env.format_unit_diag(&dx_eff, interner),
                    env.format_unit_diag(&x_eff, interner),
                ),
            )
            .with_note(
                "In jvp(f, x, dx), each tangent dx must match the linear delta dimension and kind of x.",
            ),
        ));
    }
    Ok(())
}

fn units_dimensionally_equal(reg: &UnitRegistry, a: &Unit, b: &Unit) -> bool {
    if a.kind != b.kind {
        return false;
    }
    let ea = reg.expand_vec_to_base(&a.vec);
    let eb = reg.expand_vec_to_base(&b.vec);
    ea.base_vec == eb.base_vec
        && ea.rational_factor == eb.rational_factor
        && ea.pi_power == eb.pi_power
        && ea.fractional_factors == eb.fractional_factors
}

fn compute_directional_unit(y_u: &Unit, x_u: &Unit, dx_u: &Unit) -> Unit {
    let out_vec = y_u.vec.div(&x_u.vec).mul(&dx_u.vec);
    let out_kind = if x_u.kind == dx_u.kind {
        y_u.kind
    } else {
        None
    };
    Unit::linear(out_vec, out_kind)
}

/// Verifies static tensor/array shapes across primal inputs, tangent inputs,
/// and return value, enforcing `shape(dx_i) == shape(x_i)` and preserving `shape(y)`.
pub fn check_jvp_shapes(
    primal_shapes: &[Option<AdShape>],
    tangent_shapes: &[Option<AdShape>],
    return_shape: Option<&AdShape>,
    span: Span,
) -> Result<Option<AdShape>, Box<DiagDoc>> {
    let slots = primal_shapes.len().max(tangent_shapes.len());
    for idx in 0..slots {
        let xs = primal_shapes.get(idx).and_then(Option::as_ref);
        let dxs = tangent_shapes.get(idx).and_then(Option::as_ref);
        if let (Some(x_sh), Some(dx_sh)) = (xs, dxs)
            && x_sh != dx_sh
        {
            return Err(Box::new(
                DiagDoc::error(
                    E_AD_SHAPE_MISMATCH,
                    span,
                    format!(
                        "jvp tangent argument #{idx} has shape {:?}, expected primal shape {:?}",
                        dx_sh.dims, x_sh.dims,
                    ),
                )
                .with_note(
                    "Forward-mode tangent vectors must have identical rank and axis extents to \
                    their primal values.",
                ),
            ));
        }
    }
    Ok(return_shape.cloned())
}
