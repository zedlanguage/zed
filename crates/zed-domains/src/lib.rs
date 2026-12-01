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
/// Canonical relational constraint IR (`VarId`, `CmpOp`, `DiffConstraint`, `UtvpiConstraint`, `LinearConstraint`).
pub mod constraint;
/// Tractable `O((V + E) log V)` sparse difference-constraint solver.
pub mod diff_graph;
mod diff_scc;
mod diff_scc_bfct;
/// Exact canonical sorted finite-set domain (`FiniteSet<T>`).
pub mod finite_set;
/// Exact IEEE 754 `totalOrder` floating-point interval domain (`f64`/`f32`/`f16`/`bf16`).
pub mod float_interval;
/// Fixed spec-versioned 9-entry algebraic injectivity witness catalog (`R3-02a`).
pub mod injective;
/// Exact unbounded integer interval lattice and transfer operations.
pub mod interval;
mod interval_ops;
/// Exact backward preimage narrowing for arithmetic and comparison guards.
pub mod preimage;
mod preimage_float;
/// Granger reduced product (`DomainProduct`, `IntDomain`, `ScalarDomain`).
pub mod product;
mod product_ops;
/// Structured deterministic refusal diagnostics (`DomainRefusal`, `RefusalKind`).
pub mod refusal;
/// Doubled-variable `O((V + E) log V)` UTVPI (`±x ± y <= c`) solver.
pub mod utvpi;
mod utvpi_model;
mod utvpi_tight;
mod utvpi_tight_search;
/// Generic iterative Bourdoncle WTO fixpoint solver built on `zed-ds`.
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
pub use injective::{
    CatalogEntry, CollisionCounterexample, EdgeInvertibility, FacetProofGrade,
    INJECTIVITY_CATALOG_VERSION, InjectivityOutcome, InjectivityRefusal, InjectivityWitness,
    KeyDomain, KeyExpr, PieceBranch, WitnessDetail, WitnessVal, check_injective,
};
pub use interval::{IntInterval, Interval};
pub use preimage::{
    Guard, PreimageOutcome, guard_to_utvpi, narrow_float_cmp_const, narrow_guard, narrow_guards,
};
pub use product::{DomainProduct, IntDomain, ScalarDomain};
pub use refusal::{DomainRefusal, RefusalKind};
pub use utvpi::{UtvpiSolution, UtvpiSolver};
pub use wto_solver::{WtoConfig, WtoLattice, WtoSolveReport, solve_wto, solve_wto_all};
