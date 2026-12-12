//! Static type-checking, tangent-space projection, physical-unit & affine
//! delta verification, shape preservation, effect purity checking, and AST
//! surface integration for forward-mode automatic differentiation (`jvp`,
//! `R6-02b/fwd-jvp`, `design/04-05 §9.3`).
//!
//! Strictly iterative across arbitrarily deep shared type DAGs, recursive
//! `mu`-types, and syntax trees — zero native recursion, zero global state,
//! zero `unsafe`.

#![forbid(unsafe_code)]

mod check;
mod surface;
mod tangent;
mod units;
pub mod wire;
pub(crate) mod wire_post;
mod wire_rules;
mod wire_sym;

use thiserror::Error;
use zed_diag::DiagDoc;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::TypeId;

use crate::effects::ExternalEffects;
use crate::unit_check::{QuantityType, UnitCheckEnv};

pub use self::check::check_jvp_call;
pub use self::surface::check_unit_jvp_calls;
pub use self::tangent::{
    DiffClass, classify_differentiability, jvp_curried_type, tangent_space_type,
};
pub use self::units::{JvpUnitMode, check_jvp_shapes, check_jvp_units};

/// Permanent diagnostic code for non-differentiable argument or result types in `jvp`.
pub const E_AD_NON_DIFFERENTIABLE_TYPE: &str = "E_AD_NON_DIFFERENTIABLE_TYPE";
/// Permanent diagnostic code for incompatible tangent vector types in `jvp`.
pub const E_AD_TANGENT_MISMATCH: &str = "E_AD_TANGENT_MISMATCH";
/// Permanent diagnostic code for differentiating an effectful (`readsExternal`/`writesExternal`) callee.
pub const E_AD_IMPURE_CALLEE: &str = "E_AD_IMPURE_CALLEE";
/// Permanent diagnostic code for passing a non-callable or non-differentiable callee to `jvp`.
pub const E_AD_NON_DIFFERENTIABLE_CALLEE: &str = "E_AD_NON_DIFFERENTIABLE_CALLEE";
/// Permanent diagnostic code for incompatible physical units or affine point tangents in `jvp`.
pub const E_AD_UNIT_MISMATCH: &str = "E_AD_UNIT_MISMATCH";
/// Permanent diagnostic code for tensor/array rank or dimension mismatch between primal and tangent.
pub const E_AD_SHAPE_MISMATCH: &str = "E_AD_SHAPE_MISMATCH";
/// Permanent diagnostic code for wrong argument count in a `jvp` call.
pub const E_AD_ARITY_MISMATCH: &str = "E_AD_ARITY_MISMATCH";
/// Permanent diagnostic code when symbolic calculus lowering fails on an unsupported or non-closed-form integrand/body.
pub const E_AD_UNSUPPORTED: &str = "E_AD_UNSUPPORTED";

/// Static shape descriptor for multidimensional array/tensor operands in `jvp`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AdShape {
    /// Ordered axis lengths (e.g. `[3, 4]` for a `3 x 4` matrix).
    pub dims: Vec<usize>,
}

impl AdShape {
    /// Creates a shape descriptor from axis lengths.
    #[must_use]
    pub fn new(dims: impl Into<Vec<usize>>) -> Self {
        Self { dims: dims.into() }
    }

    /// Number of tensor axes (rank).
    #[must_use]
    pub fn rank(&self) -> usize {
        self.dims.len()
    }
}

/// Low-level error returned by [`tangent_space_type`] and [`jvp_curried_type`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum AdCheckError {
    /// Type handle does not exist in the `TypeArena`.
    #[error("unknown type handle {ty} in AD tangent projection")]
    UnknownType {
        /// Out-of-bounds type handle.
        ty: TypeId,
    },
    /// Type cannot participate in forward-mode differentiation (e.g. `any`, `Set`, `Morphism`, cyclic `mu`).
    #[error("type {ty} is not differentiable: {reason}")]
    NonDifferentiableType {
        /// Offending type handle.
        ty: TypeId,
        /// Human-readable reason.
        reason: &'static str,
    },
    /// Expected a function type `(P...) -> R` for `jvp` callee.
    #[error("expected callable function type for jvp, found {ty}")]
    NotAFunction {
        /// Non-function type handle.
        ty: TypeId,
    },
}

/// Complete typing request for one `jvp(f)` (curried) or `jvp(f, x..., dx...)` (applied) call.
#[derive(Clone, Debug)]
pub struct JvpCheckRequest<'a> {
    /// Semantic type of the differentiated callable `f`.
    pub callee_ty: TypeId,
    /// Compiler-inferred external effects (`readsExternal`, `writesExternal`) of `f`.
    pub callee_effects: ExternalEffects,
    /// Optional applied primal argument types (`None` for curried `jvp(f)`).
    pub primal_arg_tys: Option<&'a [TypeId]>,
    /// Optional applied tangent argument types (`None` for curried `jvp(f)`).
    pub tangent_arg_tys: Option<&'a [TypeId]>,
    /// Optional `#notDifferentiable` atom symbol included in output tangent union when `may_kink` is `true`.
    pub not_diff_atom: Option<SymId>,
    /// Whether the callee contains non-smooth kinks (`abs`, `min`, `max`).
    pub may_kink: bool,
    /// Optional physical-unit checking environment (`R6-01a/unit-check`).
    pub unit_env: Option<&'a UnitCheckEnv>,
    /// Physical-unit typing mode (`StrictSameUnit` default vs `DirectionalScale`).
    pub unit_mode: JvpUnitMode,
    /// Optional per-primal-input physical quantity types.
    pub primal_units: &'a [Option<QuantityType>],
    /// Optional per-tangent-input physical quantity types.
    pub tangent_units: &'a [Option<QuantityType>],
    /// Optional primal return physical quantity type.
    pub return_unit: Option<&'a QuantityType>,
    /// Optional per-primal-input static tensor shapes.
    pub primal_shapes: &'a [Option<AdShape>],
    /// Optional per-tangent-input static tensor shapes.
    pub tangent_shapes: &'a [Option<AdShape>],
    /// Optional primal return static tensor shape.
    pub return_shape: Option<&'a AdShape>,
    /// Source span of the `jvp(...)` call expression.
    pub span: Span,
}

impl<'a> JvpCheckRequest<'a> {
    /// Creates a minimal curried `jvp(f)` typing request with pure default metadata.
    #[must_use]
    pub const fn curried(callee_ty: TypeId, callee_effects: ExternalEffects, span: Span) -> Self {
        Self {
            callee_ty,
            callee_effects,
            primal_arg_tys: None,
            tangent_arg_tys: None,
            not_diff_atom: None,
            may_kink: false,
            unit_env: None,
            unit_mode: JvpUnitMode::StrictSameUnit,
            primal_units: &[],
            tangent_units: &[],
            return_unit: None,
            primal_shapes: &[],
            tangent_shapes: &[],
            return_shape: None,
            span,
        }
    }

    /// Creates an applied `jvp(f, x..., dx...)` typing request.
    #[must_use]
    pub const fn applied(
        callee_ty: TypeId,
        callee_effects: ExternalEffects,
        primal_arg_tys: &'a [TypeId],
        tangent_arg_tys: &'a [TypeId],
        span: Span,
    ) -> Self {
        Self {
            callee_ty,
            callee_effects,
            primal_arg_tys: Some(primal_arg_tys),
            tangent_arg_tys: Some(tangent_arg_tys),
            not_diff_atom: None,
            may_kink: false,
            unit_env: None,
            unit_mode: JvpUnitMode::StrictSameUnit,
            primal_units: &[],
            tangent_units: &[],
            return_unit: None,
            primal_shapes: &[],
            tangent_shapes: &[],
            return_shape: None,
            span,
        }
    }
}

/// Checked static typing summary produced by [`check_jvp_call`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JvpTypedCall {
    /// Expected tangent types for each parameter of `f`.
    pub param_tangent_tys: Vec<TypeId>,
    /// Primal return type `Y` of `f`.
    pub primal_ret_ty: TypeId,
    /// Tangent return type `dY` (including `| #notDifferentiable` when `may_kink`).
    pub tangent_ret_ty: TypeId,
    /// Resulting type of the `jvp(...)` expression: `(Y, dY)` when applied, or
    /// `(X..., dX...) -> (Y, dY)` when curried.
    pub result_ty: TypeId,
    /// Full curried dual function signature `(X..., dX...) -> (Y, dY)`.
    pub curried_fn_ty: TypeId,
    /// Derived physical quantity type of the tangent output `dy`, if units were supplied.
    pub tangent_unit: Option<QuantityType>,
    /// Preserved tensor shape of the tangent output `dy`, if shapes were supplied.
    pub tangent_shape: Option<AdShape>,
    /// `true` iff `tangent_ret_ty` may contain `#notDifferentiable`.
    pub may_produce_not_diff: bool,
}

/// One checked surface `jvp(...)` call site collected by [`check_unit_jvp_calls`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedJvpSite {
    /// Call expression handle in the AST arena.
    pub expr: ExprId,
    /// Source span of the call expression.
    pub span: Span,
    /// Typing verdict when valid.
    pub typed: JvpTypedCall,
}

/// Unit-wide surface `jvp(...)` checking report returned by [`check_unit_jvp_calls`].
#[derive(Clone, Debug, Default)]
pub struct JvpUnitReport {
    /// Every valid `jvp(...)` call site discovered in the unit.
    pub checked_calls: Vec<CheckedJvpSite>,
    /// Structured diagnostics emitted for invalid `jvp(...)` sites.
    pub diagnostics: Vec<DiagDoc>,
}

impl JvpUnitReport {
    /// Returns `true` iff at least one diagnostic was emitted.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        !self.diagnostics.is_empty()
    }
}
