//! Unit attachment (`with units(u)` / `with assumedUnits(u)`), removal
//! (`without units(u)`), and declaration conflict & 3-position validation
//! (`§2.3`, `§4.1`, `§4.6`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_domains::units::GradedUnit;
use zed_intern::Interner;
use zed_span::Span;
use zed_types::{FacetArg, FacetAttachment, FacetOrigin, FacetSet};

use crate::facet::apply_without_checked;

use super::model::{AssumedUnitPosition, QuantityType, UnitOrigin};
use super::{
    E_UNIT_ASSUMED_POSITION, E_UNIT_DUPLICATE_CONFLICT, E_UNIT_INVALID_WITHOUT, UnitCheckEnv,
};

/// Declaration-level unit annotation pair (`units` and/or `assumedUnits`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitDeclAnnotation<'a> {
    /// Optional explicit `units(...)` text.
    pub units_text: Option<&'a str>,
    /// Optional explicit `assumedUnits(...)` text.
    pub assumed_units_text: Option<&'a str>,
    /// Syntactic position of the declaration or type.
    pub position: AssumedUnitPosition,
    /// Source span for diagnostics.
    pub span: Span,
}

/// Validates a declaration's `units(u)` / `assumedUnits(u)` clauses (`§4.6`):
/// - Rejects writing BOTH `units(u)` and `assumedUnits(v)` on one declaration.
/// - Enforces the exact **3 legal positions** for `assumedUnits(u)`.
/// - Parses & resolves `UnitText` in the active [`zed_domains::units::UnitRegistry`].
pub fn check_decl_unit_spec(
    env: &mut UnitCheckEnv,
    decl: &UnitDeclAnnotation<'_>,
    interner: &mut Interner,
) -> Result<Option<GradedUnit>, Box<DiagDoc>> {
    if let (Some(u_txt), Some(a_txt)) = (decl.units_text, decl.assumed_units_text) {
        return Err(Box::new(
            DiagDoc::error(
                E_UNIT_DUPLICATE_CONFLICT,
                decl.span,
                format!(
                    "cannot write both `units(\"{u_txt}\")` and `assumedUnits(\"{a_txt}\")` on one \
                        declaration"
                ),
            )
            .with_note("`assumedUnits(u)` is already a spelling of `units(u)` with the 1-bit assumption flag")
            .with_repair(
                RepairOption::single(
                    decl.span,
                    format!("with units(\"{u_txt}\")"),
                    format!("keep strict `units(\"{u_txt}\")`"),
                )
                .with_safety(RepairSafety::ApiChanging),
            )
            .with_repair(
                RepairOption::single(
                    decl.span,
                    format!("with assumedUnits(\"{a_txt}\")"),
                    format!("keep `assumedUnits(\"{a_txt}\")`"),
                )
                .with_safety(RepairSafety::ApiChanging),
            ),
        ));
    }
    if let Some(a_txt) = decl.assumed_units_text {
        let unit = env.resolve_unit_text(a_txt, interner, decl.span)?;
        if !decl.position.is_legal() {
            let base_s = env.format_unit_base(&unit, interner);
            return Err(Box::new(
                DiagDoc::error(
                    E_UNIT_ASSUMED_POSITION,
                    decl.span,
                    format!(
                        "`assumedUnits(\"{a_txt}\")` is not permitted in {} position",
                        decl.position.label()
                    ),
                )
                .with_note(
                    "`assumedUnits(u)` is legal only on (1) a parameter or struct field, (2) a \
                        parenthesized morphism key type, or (3) a result type",
                )
                .with_repair(
                    RepairOption::single(
                        decl.span,
                        format!("with units(\"{base_s}\")"),
                        format!("use strict `with units(\"{base_s}\")`"),
                    )
                    .with_safety(RepairSafety::BehaviorPreserving),
                ),
            ));
        }
        return Ok(Some(GradedUnit::assumed(unit)));
    }
    if let Some(u_txt) = decl.units_text {
        let unit = env.resolve_unit_text(u_txt, interner, decl.span)?;
        return Ok(Some(GradedUnit::strict(unit)));
    }
    Ok(None)
}

/// Checks `base with units(unit_text)` on a value expression (`§2.3.3`, `§4.1`):
/// - On an unannotated unitless value (`base.unit.is_none()`): attaches `units(u)`.
/// - On a value that ALREADY carries a unit fact (including derived `1` from `d / d`):
///   checks exact equality with the existing unit (idempotent when equal, rejected
///   offering `.to(...)` when unequal — never silently overwrites!).
pub fn check_with_units(
    env: &mut UnitCheckEnv,
    base: &QuantityType,
    unit_text: &str,
    interner: &mut Interner,
    span: Span,
) -> Result<QuantityType, Box<DiagDoc>> {
    let target = env.resolve_unit_text(unit_text, interner, span)?;
    if let Some(existing) = &base.unit {
        if existing.unit == target {
            let mut out = base.clone().drop_assumed();
            if out.written.is_none() {
                out.written = Some(unit_text.to_owned());
            }
            return Ok(out);
        }
        let ex_diag = env.format_unit_diag(&existing.unit, interner);
        let tgt_diag = env.format_unit_diag(&target, interner);
        let tgt_base = env.format_unit_base(&target, interner);
        let mut doc = DiagDoc::error(
            E_UNIT_DUPLICATE_CONFLICT,
            span,
            format!(
                "conflicting `units` fact: value already carries `{ex_diag}`, cannot overwrite with \
                    `{tgt_diag}`"
            ),
        );
        if base.origin == UnitOrigin::Derived {
            doc = doc.with_note(
                "a derived unit fact (including `1` from cancellation) is checked for equality by \
                    `with units(...)` and never overwritten",
            );
        }
        doc = doc.with_repair(
            RepairOption::single(
                span,
                format!(".to(\"{tgt_base}\")"),
                format!("convert explicitly via `.to(\"{tgt_base}\")`"),
            )
            .with_safety(RepairSafety::BehaviorPreserving),
        );
        return Err(Box::new(doc));
    }
    Ok(QuantityType {
        numeric: base.numeric,
        unit: Some(GradedUnit::strict(target)),
        origin: UnitOrigin::Written,
        written: Some(unit_text.to_owned()),
        const_val: base.const_val.clone(),
        int_bounds: base.int_bounds.clone(),
    })
}

/// Checks `base without units(unit_text)` (`§2.3.5`):
/// - Rejects `without` on a type (`on_type == true`).
/// - Validates removability through `FacetRegistry` / `apply_without_checked`.
/// - Requires `base` to statically carry the exact resolved unit `target` (written
///   or derived); dropping an absent or mismatched unit is rejected!
pub fn check_without_units(
    env: &mut UnitCheckEnv,
    base: &QuantityType,
    unit_text: &str,
    on_type: bool,
    interner: &mut Interner,
    span: Span,
) -> Result<QuantityType, Box<DiagDoc>> {
    let target = env.resolve_unit_text(unit_text, interner, span)?;
    let target_base = env.format_unit_base(&target, interner);
    let Some(units_fid) = env.facets().id_by_name("units") else {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_INVALID_WITHOUT,
            span,
            "prelude `units` facet is missing from registry",
        )));
    };
    let mut fset = FacetSet::new();
    if let Some(existing) = &base.unit {
        let cur_base = env.format_unit_base(&existing.unit, interner);
        let _ = fset.attach(
            env.facets(),
            FacetAttachment {
                facet_id: units_fid,
                arg: FacetArg::Str(cur_base),
                origin: if base.origin == UnitOrigin::Derived {
                    FacetOrigin::Derived
                } else {
                    FacetOrigin::Written
                },
                site: None,
            },
            None,
        );
    }
    if let Err(err_doc) = apply_without_checked(
        env.facets(),
        &mut fset,
        units_fid,
        &FacetArg::Str(target_base),
        on_type,
        span,
    ) {
        let mut doc = DiagDoc::error(E_UNIT_INVALID_WITHOUT, span, err_doc.headline.clone());
        if !on_type && let Some(existing) = &base.unit {
            let cur_base = env.format_unit_base(&existing.unit, interner);
            let cur_diag = env.format_unit_diag(&existing.unit, interner);
            doc = doc
                .with_note(format!("value statically carries `{cur_diag}`"))
                .with_repair(
                    RepairOption::single(
                        span,
                        format!("without units(\"{cur_base}\")"),
                        format!("remove the actual unit `without units(\"{cur_base}\")`"),
                    )
                    .with_safety(RepairSafety::BehaviorPreserving),
                );
        }
        return Err(Box::new(doc));
    }
    Ok(QuantityType {
        numeric: base.numeric,
        unit: None,
        origin: UnitOrigin::Unitless,
        written: None,
        const_val: base.const_val.clone(),
        int_bounds: base.int_bounds.clone(),
    })
}
