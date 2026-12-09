//! Bidirectional physical-unit checker, exact lossless argument rescaling,
//! explicit `.to(t)` conversions, affine point & logarithmic unit checking,
//! sparse Gaussian polymorphic unit unification, and user-facet law integration
//! (`R6-01a/unit-check`, `design/04-04 §2.1–§2.5, §4.1, §4.6–§4.13`).

#![forbid(unsafe_code)]

mod ast_bridge;
mod ast_bridge_walk;
mod attach;
mod bidir;
mod bidir_eval;
mod bidir_finish;
mod convert;
mod model;
mod ops;
mod ops_bin;
mod poly;
mod poly_call;
mod user_facet;

pub use zed_domains::units::{
    BaseExpansion, GradedUnit, LogBase, PreludeIds, Unit, UnitAxisId, UnitDeclId, UnitDef,
    UnitError, UnitForm, UnitInferSolver, UnitRegistry, UnitSolution, UnitSpelling, UnitTerm,
    UnitVarId, UnitVec, build_prelude_registry,
};
pub use zed_domains::units_affine::{
    AffineTransform, CmpKind, CmpStrategy, ConstNumericVal, ConversionPlan, ConversionTransform,
    CrossUnitCmpPlan, LogTransform, NumericKind, PointOpOutcome, RescalePlan, ShortestForm,
    ShortestUnitIndex, UnitsAffineError, apply_conversion, eval_cross_unit_cmp,
    format_diagnostic_bytes, format_diagnostic_unit, format_interpolated_unit,
    print_canonical_base_form,
};

pub(crate) use self::ast_bridge::extract_single_str_arg;
pub use self::ast_bridge::{AstUnitCheckReport, check_ast_unit_annotations};
pub use self::attach::{
    UnitDeclAnnotation, check_decl_unit_spec, check_with_units, check_without_units,
};
pub use self::bidir::{
    CheckedUnitExpr, CheckedUnitFn, UnitArena, UnitCheckContext, UnitCheckMode, UnitExpr,
    UnitExprId, UnitFnDecl, UnitFnParamDecl, UnitStructField, UnitStructSig,
};
pub use self::bidir_eval::{check_unit_expr, check_unit_fn_decl};
pub use self::convert::{
    CheckedComparison, CheckedConversion, CheckedRescale, check_arg_rescale, check_explicit_to,
    check_unit_comparison,
};
pub use self::model::{
    AssumedFlagOp, AssumedUnitPosition, QuantityType, RescaleSite, UnitFnParam, UnitFnSig,
    UnitOrigin, check_fn_sig_subtype, fn_param_subtype_ok, fn_return_subtype_ok,
    propagate_assumed_flag,
};
pub use self::ops::{
    BinaryUnitOp, TernaryUnitOp, UnaryUnitOp, check_len_refinement, check_range_bounds,
    check_ternary_op, check_unary_op,
};
pub use self::ops_bin::{CheckedBinaryOp, check_binary_op, check_binary_op_plan};
pub use self::poly::{
    InstantiatedCall, PolyParamSpec, PolyUnitScheme, PolyUnitType, PolyUnitUnifier,
};
pub use self::poly_call::instantiate_poly_call;
pub use self::user_facet::{FacetReadStage, UserFacetChecker, VerifiedFacetRecord};

use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_types::FacetRegistry;

/// Permanent diagnostic code for malformed or undeclared `UnitText` strings (`§4.2`, `§4.4`).
pub const E_UNIT_INVALID_TEXT: &str = "E_UNIT_INVALID_TEXT";
/// Permanent diagnostic code for duplicate/conflicting `units` or `assumedUnits` facts (`§2.3.3`, `§4.6`).
pub const E_UNIT_DUPLICATE_CONFLICT: &str = "E_UNIT_DUPLICATE_CONFLICT";
/// Permanent diagnostic code for `assumedUnits(u)` outside its exact 3 legal positions (`§4.6`).
pub const E_UNIT_ASSUMED_POSITION: &str = "E_UNIT_ASSUMED_POSITION";
/// Permanent diagnostic code for invalid `without units(u)` removal (`§2.3.5`).
pub const E_UNIT_INVALID_WITHOUT: &str = "E_UNIT_INVALID_WITHOUT";
/// Permanent diagnostic code for incompatible unit, kind, angle, point, or log operations (`§4.1`, `§4.8`, `§4.10`, `§4.12`).
pub const E_UNIT_MISMATCH: &str = "E_UNIT_MISMATCH";
/// Permanent diagnostic code for affine point arithmetic whose exact scale factor is non-integral on `int` (`§4.10.2`).
pub const E_UNIT_LOSSY_INT_SCALE: &str = "E_UNIT_LOSSY_INT_SCALE";
/// Permanent diagnostic code for rejected implicit argument rescaling (`§4.7`).
pub const E_UNIT_RESCALE_REJECTED: &str = "E_UNIT_RESCALE_REJECTED";
/// Permanent diagnostic code for rejected explicit `.to(t)` conversion (`§4.9`, `§4.10`, `§4.12.6`).
pub const E_UNIT_CONVERSION_REJECTED: &str = "E_UNIT_CONVERSION_REJECTED";
/// Permanent diagnostic code for rejected exact cross-unit comparison (`§4.10.4`, `§4.11`, `§4.12.3`).
pub const E_UNIT_COMPARISON_REJECTED: &str = "E_UNIT_COMPARISON_REJECTED";
/// Permanent diagnostic code for polymorphic unit unification or instantiation failure (`§4.1`, `§4.7`, `§4.10.3`, `§4.12.5`).
pub const E_UNIT_POLYMORPHIC_ERROR: &str = "E_UNIT_POLYMORPHIC_ERROR";
/// Permanent diagnostic code for user-facet law, kind-ceiling, or read-stage violations (`§2.1`–`§2.5`).
pub const E_UNIT_USER_FACET_LAW: &str = "E_UNIT_USER_FACET_LAW";

/// Ambient physical-unit and facet checking environment (`R6-01a/unit-check`).
///
/// Owns the resolved [`UnitRegistry`] (prelude + program declarations), its
/// prebuilt `$O(d \log d)$` [`ShortestUnitIndex`], and the [`FacetRegistry`].
#[derive(Clone, Debug)]
pub struct UnitCheckEnv {
    registry: UnitRegistry,
    prelude: PreludeIds,
    shortest: ShortestUnitIndex,
    facets: FacetRegistry,
}

impl UnitCheckEnv {
    /// Builds a standard checking environment loaded with all 948 prelude units,
    /// the `$O(\sum s \log s)$` shortest-form index, and all 24 prelude facets.
    pub fn with_prelude(interner: &mut Interner) -> Result<Self, UnitError> {
        let (registry, prelude) = build_prelude_registry(interner)?;
        let shortest = ShortestUnitIndex::build(&registry);
        let facets = FacetRegistry::with_prelude();
        Ok(Self {
            registry,
            prelude,
            shortest,
            facets,
        })
    }

    /// Borrows the active [`UnitRegistry`].
    #[must_use]
    pub const fn registry(&self) -> &UnitRegistry {
        &self.registry
    }

    /// Borrows the prelude base-axis and kind handles.
    #[must_use]
    pub const fn prelude_ids(&self) -> PreludeIds {
        self.prelude
    }

    /// Borrows the prebuilt `$O(d \log d)$` [`ShortestUnitIndex`].
    #[must_use]
    pub const fn shortest_index(&self) -> &ShortestUnitIndex {
        &self.shortest
    }

    /// Borrows the active [`FacetRegistry`].
    #[must_use]
    pub const fn facets(&self) -> &FacetRegistry {
        &self.facets
    }

    /// Mutably borrows the active [`FacetRegistry`].
    pub fn facets_mut(&mut self) -> &mut FacetRegistry {
        &mut self.facets
    }

    /// Registers a program-level `UnitDef` (`§4.3`), re-expanding aliases and
    /// refreshing the `$O(\sum s \log s)$` shortest-form index.
    pub fn register_unit_def(
        &mut self,
        def: UnitDef,
        interner: &mut Interner,
    ) -> Result<UnitDeclId, UnitError> {
        let id = self.registry.register_def(def)?;
        self.registry.ensure_expanded(interner)?;
        self.shortest = ShortestUnitIndex::build(&self.registry);
        Ok(id)
    }

    /// Registers a program-level `UnitSpelling` (`§4.3`) and refreshes expansion.
    pub fn register_unit_spelling(
        &mut self,
        spelling: UnitSpelling,
        interner: &mut Interner,
    ) -> Result<usize, UnitError> {
        let idx = self.registry.register_spelling(spelling)?;
        self.registry.ensure_expanded(interner)?;
        Ok(idx)
    }

    /// Zero-allocation whole-name unit lookup (`O(name.len())`, `§4.4`).
    #[must_use]
    pub fn lookup_unit_name(&self, name: &str) -> bool {
        self.registry.lookup_name(name).is_some()
    }

    /// Parses and resolves a `UnitText` string into its canonical [`Unit`],
    /// surfacing structured [`E_UNIT_INVALID_TEXT`] diagnostics with closed repairs.
    pub fn resolve_unit_text(
        &mut self,
        text: &str,
        interner: &mut Interner,
        span: Span,
    ) -> Result<Unit, Box<DiagDoc>> {
        self.registry
            .resolve_text(text, interner)
            .map_err(|err| Box::new(model::unit_error_to_diag(err, span)))
    }

    /// Formats `unit` for diagnostics: canonical base form plus `$O(d \log d)$`
    /// shortest form in parentheses when distinct (`kg m^2/s^2 (J)`, `§4.13`).
    #[must_use]
    pub fn format_unit_diag(&self, unit: &Unit, interner: &Interner) -> String {
        format_diagnostic_unit(unit, &self.shortest, &self.registry, interner)
    }

    /// Formats `unit` in its canonical base form (`§4.13`).
    #[must_use]
    pub fn format_unit_base(&self, unit: &Unit, interner: &Interner) -> String {
        print_canonical_base_form(unit, &self.registry, interner)
    }

    /// Formats a byte count for diagnostics (`8388608 B (8 MiB)`, `§4.13`).
    #[must_use]
    pub fn format_bytes_diag(&self, bytes: &Int) -> String {
        format_diagnostic_bytes(bytes)
    }

    /// Formats a value for `"${x}"` string interpolation (`§4.13`, SI Brochure §5.4.3).
    #[must_use]
    pub fn format_interp_value(
        &self,
        num_text: &str,
        qty: &QuantityType,
        interner: &Interner,
    ) -> String {
        match &qty.unit {
            None => num_text.to_owned(),
            Some(g) => format_interpolated_unit(num_text, &g.unit, &self.registry, interner),
        }
    }
}
