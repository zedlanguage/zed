//! Abstract lattice traits, configuration, and report types for
//! [`crate::wto_solver`] Bourdoncle WTO fixpoint solving.

use zed_ds::NodeId;
use zed_num::Int;

use crate::float_interval::{CanonFloat, FloatInterval};
use crate::interval::Interval;
use crate::product::ScalarDomain;

/// Abstract lattice interface required by [`crate::solve_wto`] and [`crate::solve_wto_all`].
pub trait WtoLattice: Clone + Eq {
    /// Bottom element (`⊥`).
    fn bottom() -> Self;
    /// Partial order check `self ⊑ other`.
    fn is_leq(&self, other: &Self) -> bool;
    /// Least upper bound `self ⊔ other`.
    fn join(&self, other: &Self) -> Self;
    /// Widening operator `self ∇ next` ensuring finite ascending chains.
    fn widen(&self, next: &Self) -> Self;
    /// Landmark-guided widening `self ∇_L next` using sorted ascending `landmarks`.
    /// Defaults to [`Self::widen`] for lattices without integer landmarks.
    fn widen_with(&self, next: &Self, _landmarks: &[Int]) -> Self {
        self.widen(next)
    }
    /// Descending finite-landmark narrowing operator `self Δ next` satisfying
    /// `(self ⊓ next) ⊑ (self Δ next) ⊑ self` with finite descending chains.
    fn narrow(&self, _next: &Self) -> Self {
        self.clone()
    }
}

/// Arena- or context-backed lattice interface required by
/// [`crate::solve_wto_with_ctx`], [`crate::solve_wto_all_with_ctx`], and
/// [`crate::solve_precomputed_wto_with_ctx`].
///
/// Allows upstream passes such as `zed-check` to run the canonical Bourdoncle
/// WTO solver over handle-indexed lattices (`TypeId` in `TypeArena`) without
/// duplicating WTO traversal logic or cloning arenas.
pub trait WtoCtxLattice<Ctx>: Clone + Eq {
    /// Bottom element (`⊥`).
    fn bottom(ctx: &mut Ctx) -> Self;
    /// Partial order check `self ⊑ other`.
    fn is_leq(&self, other: &Self, ctx: &mut Ctx) -> bool;
    /// Least upper bound `self ⊔ other`.
    fn join(&self, other: &Self, ctx: &mut Ctx) -> Self;
    /// Landmark-guided widening `self ∇_L next` at component head widening round `widen_round`.
    fn widen_with(&self, next: &Self, landmarks: &[Int], widen_round: usize, ctx: &mut Ctx)
    -> Self;
    /// Descending narrowing `self Δ next` (defaults to identity).
    fn narrow(&self, _next: &Self, _ctx: &mut Ctx) -> Self {
        self.clone()
    }
    /// Incremental `O(1)` notification hook invoked whenever `node`'s state changes.
    fn on_update(_node: NodeId, _val: &Self, _ctx: &mut Ctx) {}
}

impl WtoLattice for Interval {
    fn bottom() -> Self {
        Self::Empty
    }

    fn is_leq(&self, other: &Self) -> bool {
        self.is_subset_of(other)
    }

    fn join(&self, other: &Self) -> Self {
        Self::join(self, other)
    }

    fn widen(&self, next: &Self) -> Self {
        Self::widen(self, next)
    }

    fn widen_with(&self, next: &Self, landmarks: &[Int]) -> Self {
        Self::widen_with(self, next, landmarks)
    }

    fn narrow(&self, next: &Self) -> Self {
        Self::narrow(self, next)
    }
}

impl<F: CanonFloat> WtoLattice for FloatInterval<F> {
    fn bottom() -> Self {
        Self::empty()
    }

    fn is_leq(&self, other: &Self) -> bool {
        self.is_subset_of(*other)
    }

    fn join(&self, other: &Self) -> Self {
        Self::join(*self, *other)
    }

    fn widen(&self, next: &Self) -> Self {
        Self::widen(*self, *next)
    }

    fn narrow(&self, next: &Self) -> Self {
        Self::narrow(*self, *next)
    }
}

impl WtoLattice for ScalarDomain {
    fn bottom() -> Self {
        Self::Bottom
    }

    fn is_leq(&self, other: &Self) -> bool {
        self.is_subset_of(other)
    }

    fn join(&self, other: &Self) -> Self {
        Self::join(self, other)
    }

    fn widen(&self, next: &Self) -> Self {
        Self::widen(self, next)
    }

    fn narrow(&self, next: &Self) -> Self {
        Self::narrow(self, next)
    }
}

/// Configuration for Bourdoncle WTO fixpoint solving (`solve_wto*`).
///
/// Per `design/04-02` (§3.1, §4.1), WTO iteration uses no empirical iteration
/// caps: Phase 1 joins for `widen_delay` revisits before widening via
/// [`WtoLattice::widen_with`] against sorted syntactic `landmarks`, and Phase 2
/// optionally runs synchronous double-buffered narrowing rounds to stability.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WtoConfig {
    pub(crate) landmarks: Vec<Int>,
    pub(crate) widen_delay: usize,
    pub(crate) narrowing: bool,
}

impl Default for WtoConfig {
    fn default() -> Self {
        Self {
            landmarks: Vec::new(),
            widen_delay: 0,
            narrowing: true,
        }
    }
}

impl WtoConfig {
    /// Creates the canonical default configuration (no landmarks, `widen_delay = 0`, narrowing on).
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Attaches syntactic integer widening landmarks, sorting and deduplicating
    /// them canonically in `O(L log L)` time.
    #[must_use]
    pub fn with_landmarks(mut self, mut landmarks: Vec<Int>) -> Self {
        landmarks.sort();
        landmarks.dedup();
        self.landmarks = landmarks;
        self
    }

    /// Sets the number of exact-join revisits at a component head before
    /// widening engages (`0` widens on the first revisit).
    #[must_use]
    pub const fn with_widen_delay(mut self, widen_delay: usize) -> Self {
        self.widen_delay = widen_delay;
        self
    }

    /// Enables or disables Phase-2 synchronous narrowing after ascending convergence.
    #[must_use]
    pub const fn with_narrowing(mut self, narrowing: bool) -> Self {
        self.narrowing = narrowing;
        self
    }

    /// Returns the sorted ascending widening landmarks.
    #[must_use]
    pub fn landmarks(&self) -> &[Int] {
        &self.landmarks
    }

    /// Returns the configured exact-join revisit delay before widening.
    #[must_use]
    pub const fn widen_delay(&self) -> usize {
        self.widen_delay
    }

    /// Returns whether Phase-2 synchronous narrowing is enabled.
    #[must_use]
    pub const fn narrowing(&self) -> bool {
        self.narrowing
    }
}

/// Result returned by [`crate::solve_wto`], [`crate::solve_wto_all`], and `*_with_ctx`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WtoSolveReport<L> {
    /// Converged abstract state at every vertex `0..graph.node_count()`.
    pub states: Vec<L>,
    /// Total node evaluations performed.
    pub evaluations: u64,
    /// Number of widening applications performed at component heads.
    pub widenings: u64,
    /// Number of narrowing updates performed after ascending convergence.
    pub narrowings: u64,
}
