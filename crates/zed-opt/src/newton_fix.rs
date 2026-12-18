//! Newtonian semiring fixpoint acceleration and superior-function best-first
//! polynomial equation solvers (`R7-02a/cost-extract`,
//! `design/05-compilation-and-runtime/03-optimization-and-certs.md §5`,
//! `[Newton]` / `[KnuthDijkstra]` / `[Khamis]` / `[Kerr]`).
//!
//! Modules:
//! - [`semiring`]: [`IdempotentSemiring`] and [`SelectiveSuperiorSemiring`]
//!   traits plus concrete built-ins ([`BoolSemiring`], [`TropicalU64`],
//!   [`TropicalI64`], [`MinMaxBottleneck`], [`TropicalWeighted`],
//!   [`BitsetSemiring`]).
//! - [`poly`]: flat-arena multivariate polynomial equation systems
//!   ([`PolyVar`], [`PolyTerm`], [`PolyExpr`], [`PolySystem`]), config/report/error
//!   types, strictly iterative evaluation, and `O(d)` symbolic Jacobian
//!   differentiation `DF(v)`.
//! - [`solver`]: Tarjan-SCC block-triangular decomposition (reusing
//!   [`zed_ds::tarjan_scc`]), exact `O(c^3)` Lehmann Kleene matrix closure
//!   respecting Kerr's `Ω(n^3)` floor, Esparza–Kiefer–Luttenberger Newton
//!   iteration ([`solve_newton`]), `O((V + E) log V)` Knuth–Dijkstra best-first
//!   solving ([`solve_selective_superior`]), and reference Kleene iteration
//!   ([`solve_kleene_naive`]).
//! - [`workspace`]: reusable [`NewtonWorkspace`] scratch buffers for
//!   zero-allocation repeated fixed-point solves ([`solve_newton_scc_into`],
//!   [`kleene_star_matrix_into`]).

#![forbid(unsafe_code)]

/// Flat-arena polynomial equation systems and symbolic Jacobian differentiation.
pub mod poly;
/// Commutative idempotent and selective-superior semiring traits and built-ins.
pub mod semiring;
/// Tarjan-SCC Newtonian, Knuth–Dijkstra, and reference Kleene fixpoint solvers.
pub mod solver;
mod tropical_exact;
/// Reusable scratch workspace for zero-allocation Newton fixed-point solves.
pub mod workspace;

pub use poly::{NewtonConfig, NewtonError, NewtonReport, PolyExpr, PolySystem, PolyTerm, PolyVar};
pub use semiring::{
    BitsetSemiring, BoolSemiring, IdempotentSemiring, MinMaxBottleneck, SelectiveSuperiorSemiring,
    TropicalI64, TropicalU64, TropicalWeighted,
};
pub use solver::{kleene_star_matrix, solve_kleene_naive, solve_newton, solve_selective_superior};
pub use workspace::{NewtonWorkspace, kleene_star_matrix_into, solve_newton_scc_into};
