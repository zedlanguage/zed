//! Flat-arena multivariate polynomial equation system IR, resource/error types,
//! strictly iterative evaluation, and `O(d)` symbolic Jacobian differentiation
//! (`R7-02a/cost-extract`, `[Newton]`).

#![forbid(unsafe_code)]

use std::fmt;

use thiserror::Error;
use zed_ds::Id;

use super::semiring::IdempotentSemiring;

/// Compact `Copy` handle identifying a variable `x_i` in a [`PolySystem`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PolyVar(pub u32);

impl Id for PolyVar {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

impl fmt::Display for PolyVar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "x{}", self.0)
    }
}

/// Configuration caps for Newtonian and Kleene semiring fixpoint solvers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NewtonConfig {
    /// Maximum Newton/Kleene rounds permitted per SCC before stopping with `converged = false`.
    pub max_rounds: usize,
    /// Maximum SCC dimension `c` permitted for `O(c^3)` Kleene matrix closure (Kerr `Ω(n^3)` cap).
    pub max_scc_dim: usize,
}

impl Default for NewtonConfig {
    fn default() -> Self {
        Self {
            max_rounds: 128,
            max_scc_dim: 64,
        }
    }
}

impl NewtonConfig {
    /// Validates that every numeric cap is strictly positive.
    pub fn validate(&self) -> Result<(), NewtonError> {
        if self.max_rounds == 0 {
            return Err(NewtonError::InvalidConfig {
                field: "max_rounds",
            });
        }
        if self.max_scc_dim == 0 {
            return Err(NewtonError::InvalidConfig {
                field: "max_scc_dim",
            });
        }
        Ok(())
    }
}

/// Summary metrics emitted by [`super::solver::solve_newton`] and
/// [`super::solver::solve_kleene_naive`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct NewtonReport {
    /// Maximum iteration rounds executed on any SCC (`<= max_scc_dim + 1` on Newton convergence).
    pub rounds: usize,
    /// Number of Tarjan SCCs in the system's dependency graph.
    pub scc_count: usize,
    /// Largest SCC dimension encountered across the system.
    pub max_scc_dim: usize,
    /// `true` iff every SCC reached an exact fixpoint within `max_rounds`.
    pub converged: bool,
}

/// Fail-closed validation and resource errors for semiring fixpoint solvers.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum NewtonError {
    /// A finite signed weight exceeded the exact working range.
    #[error("signed tropical weight overflow")]
    Overflow,
    /// Solver configuration contained a zero cap.
    #[error("newton solver config `{field}` must be at least 1")]
    InvalidConfig {
        /// Name of the invalid configuration field.
        field: &'static str,
    },
    /// Equation referenced an out-of-bounds [`PolyVar`].
    #[error("invalid polynomial variable {var} (num_vars: {num_vars})")]
    InvalidVar {
        /// Out-of-bounds variable handle.
        var: PolyVar,
        /// Number of variables in the system.
        num_vars: usize,
    },
    /// Dependency SCC dimension exceeded `NewtonConfig::max_scc_dim` (Kerr `Ω(n^3)` cap).
    #[error("SCC dimension {dim} exceeds configured max_scc_dim {limit}")]
    SccDimExceeded {
        /// Actual SCC vertex count.
        dim: usize,
        /// Configured upper bound.
        limit: usize,
    },
    /// Flat matrix slice length did not equal `dim * dim` (or `dim * dim` overflowed).
    #[error("matrix slice length {len} does not match {dim}x{dim}")]
    MatrixDimMismatch {
        /// Declared square matrix dimension.
        dim: usize,
        /// Actual slice length supplied.
        len: usize,
    },
}

/// Single monomial term `coeff ⊗ x_{v_0} ⊗ ... ⊗ x_{v_{d-1}}` with canonically
/// sorted variable multiset.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolyTerm<S> {
    /// Leading semiring coefficient.
    pub coeff: S,
    /// Canonically sorted variable factors (empty for a constant term).
    pub vars: Vec<PolyVar>,
}

impl<S> PolyTerm<S> {
    /// Constructs a constant monomial term (`coeff`).
    #[must_use]
    pub const fn constant(coeff: S) -> Self {
        Self {
            coeff,
            vars: Vec::new(),
        }
    }

    /// Constructs a monomial term `coeff ⊗ ∏ vars`, sorting `vars` canonically.
    #[must_use]
    pub fn new(coeff: S, mut vars: Vec<PolyVar>) -> Self {
        vars.sort_unstable();
        Self { coeff, vars }
    }
}

impl<S: IdempotentSemiring> PolyTerm<S> {
    /// Evaluates this monomial with omitted variables set to semiring zero.
    #[must_use]
    pub fn eval_at(&self, values: &[S]) -> S {
        if self.coeff.is_zero() {
            return S::zero();
        }
        let mut acc = self.coeff.clone();
        for &v in &self.vars {
            let Some(value) = values.get(v.0 as usize) else {
                return S::zero();
            };
            acc = acc.mul(value);
            if acc.is_zero() {
                return acc;
            }
        }
        acc
    }
}

/// Multivariate polynomial expression `⊕_{t in terms} t`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PolyExpr<S> {
    /// Monomial terms summed by semiring `⊕`.
    pub terms: Vec<PolyTerm<S>>,
}

impl<S> PolyExpr<S> {
    /// Creates an empty (`0`) polynomial expression.
    #[must_use]
    pub const fn new() -> Self {
        Self { terms: Vec::new() }
    }

    /// Appends a monomial term and returns `self` for chaining.
    #[must_use]
    pub fn with_term(mut self, term: PolyTerm<S>) -> Self {
        self.terms.push(term);
        self
    }
}

impl<S: IdempotentSemiring> PolyExpr<S> {
    /// Evaluates `⊕_{t in terms} t(values)` strictly iteratively.
    #[must_use]
    pub fn eval_at(&self, values: &[S]) -> S {
        let mut acc = S::zero();
        for term in &self.terms {
            let v = term.eval_at(values);
            if !v.is_zero() {
                acc = acc.add(&v);
            }
        }
        acc
    }
}

/// Flat-arena polynomial equation system `x_i = F_i(x_0, ..., x_{n-1})`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PolySystem<S> {
    equations: Vec<PolyExpr<S>>,
}

impl<S> PolySystem<S> {
    /// Creates an empty equation system.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            equations: Vec::new(),
        }
    }

    /// Creates a system with `n` initially zero equations (`x_i = 0`).
    #[must_use]
    pub fn with_vars(n: usize) -> Self {
        Self {
            equations: (0..n).map(|_| PolyExpr::new()).collect(),
        }
    }

    /// Appends an equation for a fresh variable and returns its [`PolyVar`] handle.
    pub fn add_equation(&mut self, expr: PolyExpr<S>) -> PolyVar {
        let id = PolyVar(u32::try_from(self.equations.len()).unwrap_or(u32::MAX));
        self.equations.push(expr);
        id
    }

    /// Appends a monomial term to variable `var`'s equation.
    pub fn push_term(&mut self, var: PolyVar, term: PolyTerm<S>) -> Result<(), NewtonError> {
        let n = self.equations.len();
        let eq = self
            .equations
            .get_mut(var.0 as usize)
            .ok_or(NewtonError::InvalidVar { var, num_vars: n })?;
        eq.terms.push(term);
        Ok(())
    }

    /// Returns the number of variables/equations in this system.
    #[must_use]
    pub fn num_vars(&self) -> usize {
        self.equations.len()
    }

    /// Returns all equations indexed by `PolyVar::0`.
    #[must_use]
    pub fn equations(&self) -> &[PolyExpr<S>] {
        &self.equations
    }

    /// Validates that every [`PolyVar`] referenced in every term lies in `0..num_vars`.
    pub fn validate(&self) -> Result<(), NewtonError> {
        let num_vars = self.equations.len();
        for eq in &self.equations {
            for term in &eq.terms {
                for &var in &term.vars {
                    if (var.0 as usize) >= num_vars {
                        return Err(NewtonError::InvalidVar { var, num_vars });
                    }
                }
            }
        }
        Ok(())
    }
}

impl<S: IdempotentSemiring> PolySystem<S> {
    /// Evaluates equation `var` with missing equations and variables interpreted as zero.
    #[must_use]
    pub fn eval_var_at(&self, var: usize, values: &[S]) -> S {
        self.equations
            .get(var)
            .map_or_else(S::zero, |eq| eq.eval_at(values))
    }

    /// Evaluates every equation `F(values)` strictly iteratively.
    #[must_use]
    pub fn eval_at(&self, values: &[S]) -> Vec<S> {
        (0..self.equations.len())
            .map(|i| self.eval_var_at(i, values))
            .collect()
    }

    /// Evaluates the exact `c × c` symbolic Jacobian block `DF(values)` for
    /// SCC variables `scc_vars` in `O(Σ degree(term))` time using caller-owned
    /// `pref`/`suff` scratch buffers (`0 B` heap allocation when pre-sized or
    /// when every term has degree `<= 2`).
    pub(crate) fn eval_jacobian_block_with_scratch(
        &self,
        scc_vars: &[usize],
        global_to_local: &[u32],
        values: &[S],
        out: &mut [S],
        pref: &mut Vec<S>,
        suff: &mut Vec<S>,
    ) {
        let c = scc_vars.len();
        out.fill(S::zero());
        for (row, &u) in scc_vars.iter().enumerate() {
            let row_off = row * c;
            for term in &self.equations[u].terms {
                let d = term.vars.len();
                if d == 0 || term.coeff.is_zero() {
                    continue;
                }
                if d == 1 {
                    let loc = global_to_local[term.vars[0].0 as usize];
                    if loc != u32::MAX {
                        let idx = row_off + loc as usize;
                        out[idx] = out[idx].add(&term.coeff);
                    }
                    continue;
                }
                if d == 2 {
                    eval_quadratic_partial(term, global_to_local, values, out, row_off);
                    continue;
                }
                eval_high_degree_partial(term, global_to_local, values, out, row_off, pref, suff);
            }
        }
    }
}

fn eval_quadratic_partial<S: IdempotentSemiring>(
    term: &PolyTerm<S>,
    global_to_local: &[u32],
    values: &[S],
    out: &mut [S],
    row_off: usize,
) {
    let v0 = term.vars[0];
    let v1 = term.vars[1];
    let loc0 = global_to_local[v0.0 as usize];
    if loc0 != u32::MAX {
        let partial = term.coeff.mul(&values[v1.0 as usize]);
        if !partial.is_zero() {
            let idx = row_off + loc0 as usize;
            out[idx] = out[idx].add(&partial);
        }
    }
    if v1 != v0 {
        let loc1 = global_to_local[v1.0 as usize];
        if loc1 != u32::MAX {
            let partial = term.coeff.mul(&values[v0.0 as usize]);
            if !partial.is_zero() {
                let idx = row_off + loc1 as usize;
                out[idx] = out[idx].add(&partial);
            }
        }
    }
}

fn eval_high_degree_partial<S: IdempotentSemiring>(
    term: &PolyTerm<S>,
    global_to_local: &[u32],
    values: &[S],
    out: &mut [S],
    row_off: usize,
    pref: &mut Vec<S>,
    suff: &mut Vec<S>,
) {
    let d = term.vars.len();
    pref.clear();
    pref.resize(d, S::one());
    for m in 1..d {
        pref[m] = pref[m - 1].mul(&values[term.vars[m - 1].0 as usize]);
    }
    suff.clear();
    suff.resize(d, S::one());
    for m in (0..d - 1).rev() {
        suff[m] = suff[m + 1].mul(&values[term.vars[m + 1].0 as usize]);
    }
    for m in 0..d {
        if m > 0 && term.vars[m] == term.vars[m - 1] {
            continue;
        }
        let loc = global_to_local[term.vars[m].0 as usize];
        if loc != u32::MAX {
            let partial = term.coeff.mul(&pref[m]).mul(&suff[m]);
            if !partial.is_zero() {
                let idx = row_off + loc as usize;
                out[idx] = out[idx].add(&partial);
            }
        }
    }
}
