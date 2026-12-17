//! Polymorphic physical-unit scheme representation and sparse exact-`Rat`
//! Gaussian constraint collector (`zed_domains::units::UnitInferSolver`, `§4.1`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::units::{Unit, UnitError, UnitInferSolver, UnitSolution, UnitTerm, UnitVarId};
use zed_domains::units_affine::NumericKind;
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_num::Rat;
use zed_span::Span;

use super::convert::CheckedRescale;
use super::model::QuantityType;
use super::{E_UNIT_POLYMORPHIC_ERROR, UnitCheckEnv};

/// Unit type inside a polymorphic function signature (`§4.1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolyUnitType {
    /// Concrete resolved unit (linear, affine point, or logarithmic).
    Concrete(Unit),
    /// Linear combination of unit variables and concrete axes (`u`, `u^2`, `u^(1/2)`, `u/s`).
    Term {
        /// Exact rational linear combination in `Q^V (+) Q^n`.
        term: UnitTerm,
        /// Optional fixed semantic kind atom.
        kind: Option<SymId>,
    },
}

impl PolyUnitType {
    /// Single polymorphic unit variable `v^1` with no fixed kind.
    #[must_use]
    pub fn var(v: UnitVarId) -> Self {
        Self::Term {
            term: UnitTerm::var(v),
            kind: None,
        }
    }

    /// Concrete unit wrapper.
    #[must_use]
    pub const fn concrete(unit: Unit) -> Self {
        Self::Concrete(unit)
    }

    /// Polymorphic linear unit term with optional fixed kind.
    #[must_use]
    pub const fn term(term: UnitTerm, kind: Option<SymId>) -> Self {
        Self::Term { term, kind }
    }

    /// Returns `true` iff this type references at least one polymorphic unit variable.
    #[must_use]
    pub fn has_vars(&self) -> bool {
        match self {
            Self::Concrete(_) => false,
            Self::Term { term, .. } => !term.is_concrete(),
        }
    }
}

/// Parameter specification inside a generalized [`PolyUnitScheme`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolyParamSpec {
    /// Parameter name.
    pub name: SymId,
    /// Scalar numeric type.
    pub numeric: NumericKind,
    /// Concrete or polymorphic unit.
    pub unit: PolyUnitType,
    /// Whether declared with `assumedUnits(...)`.
    pub assumed: bool,
}

/// Generalized polymorphic function unit scheme (`§4.1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolyUnitScheme {
    /// Function name.
    pub name: SymId,
    /// Sorted free kernel unit variables (`UnitSolution::free_vars`).
    pub quantified_vars: Vec<UnitVarId>,
    /// Quantified variables used inside `*`, `/`, `^`, or `sqrt` (cannot instantiate to point units,
    /// `§4.10.3`).
    pub product_vars: FastHashSet<UnitVarId>,
    /// Generalized parameter specifications.
    pub params: Vec<PolyParamSpec>,
    /// Return scalar numeric type.
    pub ret_numeric: NumericKind,
    /// Generalized return unit.
    pub ret_unit: PolyUnitType,
    /// Whether return type carries `assumedUnits(...)`.
    pub ret_assumed: bool,
}

/// Result of instantiating a [`PolyUnitScheme`] at a concrete call site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstantiatedCall {
    /// Concrete unit solved for each quantified unit variable (in `quantified_vars` order).
    pub var_bindings: Vec<(UnitVarId, Unit)>,
    /// Optional lossless rescaling plans for concrete parameters (`None` for polymorphic params).
    pub arg_rescales: Vec<Option<CheckedRescale>>,
    /// Synthesized concrete return quantity type.
    pub result: QuantityType,
}

/// Constraint collector and sparse Gaussian unifier for unit-polymorphic functions (`§4.1`).
#[derive(Clone, Debug, Default)]
pub struct PolyUnitUnifier {
    solver: UnitInferSolver,
    product_vars: FastHashSet<UnitVarId>,
}

impl PolyUnitUnifier {
    /// Creates an empty polymorphic unit unifier.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Allocates a fresh unit variable.
    pub fn fresh_var(&mut self) -> UnitVarId {
        self.solver.fresh_var()
    }

    /// Marks every unit variable referenced by `term` as appearing in a product/power (`§4.10.3`).
    pub fn mark_in_product(&mut self, term: &UnitTerm) {
        for &(v, _) in &term.vars {
            self.product_vars.insert(v);
        }
    }

    /// Adds linear equality constraint `lhs == rhs`.
    pub fn constrain_eq(&mut self, lhs: UnitTerm, rhs: UnitTerm) {
        self.solver.add_eq(lhs, rhs);
    }

    /// Adds product constraint `out == a * b` and marks operand variables as product-used.
    pub fn constrain_mul(&mut self, out: UnitTerm, a: &UnitTerm, b: &UnitTerm) {
        self.mark_in_product(a);
        self.mark_in_product(b);
        self.solver.add_mul(out, a.clone(), b.clone());
    }

    /// Adds quotient constraint `out == a / b` and marks operand variables as product-used.
    pub fn constrain_div(&mut self, out: UnitTerm, a: &UnitTerm, b: &UnitTerm) {
        self.mark_in_product(a);
        self.mark_in_product(b);
        self.solver.add_div(out, a.clone(), b.clone());
    }

    /// Adds power constraint `out == base ^ exp` and marks base variables as product-used.
    pub fn constrain_pow(&mut self, out: UnitTerm, base: &UnitTerm, exp: &Rat) {
        self.mark_in_product(base);
        self.solver.add_pow(out, base.clone(), exp);
    }

    /// Adds square-root constraint `out == sqrt(arg)` (`arg^(1/2)`) and marks variables as product-used.
    pub fn constrain_sqrt(&mut self, out: UnitTerm, arg: &UnitTerm) {
        self.mark_in_product(arg);
        self.solver.add_sqrt(out, arg.clone());
    }

    /// Solves the constraint system via sparse Gaussian elimination over `Q` and
    /// produces the canonical most-general [`PolyUnitScheme`].
    #[expect(
        clippy::too_many_arguments,
        reason = "generalizing a function scheme takes env, name, params, return spec, interner, and span"
    )]
    pub fn generalize_scheme(
        &self,
        env: &UnitCheckEnv,
        name: SymId,
        params: Vec<PolyParamSpec>,
        ret_numeric: NumericKind,
        ret_unit: PolyUnitType,
        ret_assumed: bool,
        interner: &Interner,
        span: Span,
    ) -> Result<PolyUnitScheme, Box<DiagDoc>> {
        let sol = self
            .solver
            .solve()
            .map_err(|err| Box::new(poly_solver_err_to_diag(env, err, interner, span)))?;
        let mut free_product_vars: FastHashSet<UnitVarId> = FastHashSet::default();
        for &pv in &self.product_vars {
            if let Some(sub) = sol.get(pv) {
                for &(fv, _) in &sub.vars {
                    free_product_vars.insert(fv);
                }
            }
        }
        let gen_params: Vec<PolyParamSpec> = params
            .into_iter()
            .map(|mut p| {
                p.unit = apply_poly_subst(&sol, p.unit, &mut free_product_vars);
                p
            })
            .collect();
        let gen_ret = apply_poly_subst(&sol, ret_unit, &mut free_product_vars);
        Ok(PolyUnitScheme {
            name,
            quantified_vars: sol.free_vars,
            product_vars: free_product_vars,
            params: gen_params,
            ret_numeric,
            ret_unit: gen_ret,
            ret_assumed,
        })
    }
}

fn apply_poly_subst(
    sol: &UnitSolution,
    ty: PolyUnitType,
    product_vars: &mut FastHashSet<UnitVarId>,
) -> PolyUnitType {
    match ty {
        PolyUnitType::Concrete(u) => PolyUnitType::Concrete(u),
        PolyUnitType::Term { term, kind } => {
            let applied = sol.apply(&term);
            if applied.vars.len() > 1 || !applied.known.is_one() {
                for &(v, _) in &applied.vars {
                    product_vars.insert(v);
                }
            } else if let Some(&(v, ref c)) = applied.vars.first()
                && *c != Rat::one()
            {
                product_vars.insert(v);
            }
            PolyUnitType::Term {
                term: applied,
                kind,
            }
        }
    }
}

pub(crate) fn poly_solver_err_to_diag(
    env: &UnitCheckEnv,
    err: UnitError,
    interner: &Interner,
    span: Span,
) -> DiagDoc {
    match err {
        UnitError::DimensionMismatch {
            mismatch,
            constraint_index,
            ..
        } => {
            let m_str = env.format_unit_diag(&Unit::linear(mismatch, None), interner);
            DiagDoc::error(
                E_UNIT_POLYMORPHIC_ERROR,
                span,
                format!(
                    "unsatisfiable polymorphic unit constraints at constraint #{constraint_index} \
                        (residual factor `{m_str}`)"
                ),
            )
        }
        other => DiagDoc::error(E_UNIT_POLYMORPHIC_ERROR, span, other.to_string()),
    }
}
