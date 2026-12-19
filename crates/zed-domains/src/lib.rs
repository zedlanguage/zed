//! Exact unbounded refinement domains, Bourdoncle WTO fixpoints, and tractable
//! `O(n log n)` relational constraint solvers with deterministic structural refusal.
//!
//! - Scalar domains (`R1-02a`): [`Bound`], [`Interval`] / [`IntInterval`],
//!   [`FloatInterval`] (`f64`/`f32`/`f16`/`bf16`), [`Congruence`], [`FiniteSet`],
//!   [`DomainProduct`], [`IntDomain`], [`ScalarDomain`], and [`solve_wto`].
//! - Relational core (`R1-02b`): [`DiffGraph`], [`UtvpiSolver`],
//!   [`AcyclicLinearSolver`], backward [`preimage`] narrowing, and structured
//!   [`DomainRefusal`] diagnostics.

#![forbid(unsafe_code)]

/// Acyclic / triangular linear equality and inequality propagation over `Rat`.
pub mod acyclic_lin;
mod acyclic_lin_tree;
/// Exact unbounded integer interval endpoints (`-∞`, `Finite(Int)`, `+∞`).
pub mod bound;
/// Exact modular congruence lattice `x ≡ rem (mod modulus)`.
pub mod congruence;
/// Canonical relational constraint IR (`VarId`, `CmpOp`, `DiffConstraint`,
/// `UtvpiConstraint`, `LinearConstraint`).
pub mod constraint;
/// Tractable `O((V + E) log V)` sparse difference-constraint solver.
pub mod diff_graph;
mod diff_scc;
mod diff_scc_bfct;
/// Exact canonical sorted finite-set domain (`FiniteSet<T>`).
pub mod finite_set;
/// Exact IEEE 754 `totalOrder` floating-point interval domain (`f64`/`f32`/`f16`/`bf16`).
pub mod float_interval;
/// Full 15-format GPU/CPU float interval domain, `FPTaylor` error models, and `IntWidth` bridges.
pub mod float_spec;
mod float_spec_f128;
/// Fixed spec-versioned 10-entry algebraic injectivity witness catalog (`R3-02a`).
pub mod injective;
/// Exact unbounded integer interval lattice and transfer operations.
pub mod interval;
mod interval_bits;
mod interval_ops;
/// PLDI 2025 weighted/labeled path-compressing union-find for `x = y + c` equalities and BCE.
pub mod labeled_uf;
/// Exact backward preimage narrowing for arithmetic and comparison guards.
pub mod preimage;
mod preimage_float;
mod preimage_rel;
/// Granger reduced product (`DomainProduct`, `IntDomain`, `ScalarDomain`).
pub mod product;
mod product_ops;
/// Structured deterministic refusal diagnostics (`DomainRefusal`, `RefusalKind`).
pub mod refusal;
/// Dependent tensor shape algebra, affine size unification, and shape ops (`R6-02a/tensor-shape`).
pub mod shapes;
/// Physical, information, and text units algebra (`R6-01a/unit-algebra`).
pub mod units;
/// Lossless unit rescaling, `.to(t)` conversions, affine point & log units,
/// exact cross-unit comparisons, and `$O(d \log d)$` shortest-form printing (`R6-01a/affine-log`).
pub mod units_affine;
/// Doubled-variable `O((V + E) log V)` UTVPI (`±x ± y <= c`) solver.
pub mod utvpi;
mod utvpi_model;
mod utvpi_tight;
mod utvpi_tight_search;
/// Generic iterative Bourdoncle WTO fixpoint solver built on `zed-ds`.
mod wto_lattice;
pub mod wto_solver;

pub use acyclic_lin::{AcyclicLinearSolver, LinearSolution};
pub use bound::Bound;
pub use congruence::Congruence;
pub use constraint::{CmpOp, DiffConstraint, LinearConstraint, LinearTerm, UtvpiConstraint, VarId};
pub use diff_graph::{DiffGraph, DiffSolution, DiffUnsatWitness};
pub use finite_set::FiniteSet;
pub use float_interval::{
    CanonFloat, FloatInterval, FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16,
};
pub use float_spec::{
    FloatErrorModel, FloatInterval128, FloatIntervalF8E4M3, FloatIntervalF8E5M2, FloatIntervalTf32,
    FormatFloatInterval, float_error_model, infer_int_width, int_width_domain,
};
pub use injective::{
    CatalogEntry, CollisionCounterexample, EdgeInvertibility, FacetProofGrade, Gf2SolveResult,
    INJECTIVITY_CATALOG_VERSION, InjectivityOutcome, InjectivityRefusal, InjectivityWitness,
    KeyDomain, KeyExpr, MAX_SWIZZLE_WIDTH, PieceBranch, WitnessDetail, WitnessVal, apply_gf2_masks,
    check_injective, eval_bit_swizzle_int, invert_bit_swizzle_int, is_diagonal_identity_basis,
    solve_gf2_stack, swizzle_basis_masks, verify_gf2_inverse, width_mask,
};
pub use interval::{IntInterval, Interval};
pub use labeled_uf::{LabeledUf, UfContradiction, UnionOutcome};
pub use preimage::{
    Guard, PreimageOutcome, guard_to_linear, guard_to_utvpi, narrow_float_cmp_const, narrow_guard,
    narrow_guards,
};
pub use product::{DomainProduct, IntDomain, ScalarDomain};
pub use refusal::{DomainRefusal, RefusalKind};
pub use shapes::{
    AffineSize, NonLinearSize, ShapeAxis, ShapeError, ShapeProofObligation, ShapeSolution,
    ShapeUnifier, ShapeWitness, SizeExpr, SizeVarId, TensorShape, check_cross_shapes,
    check_dot_shapes, check_entrywise_shapes, check_inv_shape, check_matmul_shapes,
    check_norm_shape, check_solve_shapes, unify_exact_shapes,
};
pub use units::{
    BaseExpansion, GradedUnit, LogBase, PRELUDE_INFO_SPELLING_COUNT,
    PRELUDE_PHYSICAL_SPELLING_COUNT, PRELUDE_TOTAL_SPELLING_COUNT, ParsedUnitFactor,
    ParsedUnitLinear, ParsedUnitText, PrefixDef, PreludeIds, ResolvedUnitDef, SI_IEC_PREFIXES,
    Unit, UnitAxisId, UnitConstraint, UnitDeclId, UnitDeclKind, UnitDef, UnitDefTarget, UnitError,
    UnitForm, UnitInferSolver, UnitOp, UnitOpContext, UnitRegistry, UnitResolveResult,
    UnitSolution, UnitSpelling, UnitSpellingTarget, UnitTerm, UnitVarId, UnitVec,
    build_prelude_registry, check_unit_cmp, check_unit_op, fold_unit_lookalikes,
    is_valid_unit_name, lookup_prefix, parse_unit_text,
};
pub use units_affine::{
    AffinePointOp, AffineTransform, CmpKind, CmpStrategy, ConstNumericVal, ConversionPlan,
    ConversionTransform, CrossUnitCmpPlan, LogTransform, LogUnitOp, NumericKind, RescalePlan,
    ShortestForm, ShortestUnitIndex, UnitsAffineError, apply_conversion, check_log_op,
    check_point_op, check_point_shift, cmp_float_affine_f32, cmp_float_affine_f64,
    cmp_float_scaled_f32, cmp_float_scaled_f64, eval_cross_unit_cmp, eval_expansion_factor_f32,
    eval_expansion_factor_f64, format_diagnostic_bytes, format_diagnostic_unit,
    format_interpolated_unit, plan_cross_unit_cmp, plan_explicit_conversion, plan_implicit_rescale,
    print_canonical_base_form, rat_to_f32_exact, rat_to_f64_exact,
};
pub use utvpi::{UtvpiSolution, UtvpiSolver};
pub use wto_solver::{
    WtoConfig, WtoCtxLattice, WtoLattice, WtoSolveReport, solve_precomputed_wto_with_ctx,
    solve_wto, solve_wto_all, solve_wto_all_with_ctx, solve_wto_with_ctx,
};
