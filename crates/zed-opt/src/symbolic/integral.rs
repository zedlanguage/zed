//! Self-certified symbolic antiderivatives (`integral`, `design/04-05 §9.2`).
//!
//! Computes exact polynomial antiderivatives via [`Poly`] and delegates
//! elementary linear-substitution antiderivatives (`exp`, `sin`, `cos`, `log`,
//! `1/(a*x+b)`, `(a*x+b)^n`) to `integral_elem`. Every candidate
//! antiderivative `F(x)` is self-certified via `derivative(F) == p` before
//! adding the integration constant `c` (`F(x) + c`); unclosed integrands fail
//! closed with [`NoClosedFormReason`].

#![forbid(unsafe_code)]

use std::fmt;

use zed_hash::{Digest, FastHashMap};
use zed_num::{Int, Rat};

use super::arena::SymArena;
use super::deriv::derivative;
use super::integral_elem::{eval_f64, integrate_sum_terms, is_zero_node};
use super::poly::{Monomial, Poly, finish_poly_map};
use super::poly_expand::expand;
use super::simplify::simplify;
use super::{
    AlgebraLaws, BinderAssumptions, SemanticChange, SymCarrier, SymId, SymRefusal, SymRewriteRule,
    SymRewriteStep, SymRewriteTrace, SymTransformResult, WorkBudget,
};

/// Normative reason returned inside `#noClosedForm(why: ...)` (`design/04-05 §9.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NoClosedFormReason {
    /// Antiderivative leaves the target scalar carrier (e.g. `x -> x^2 / 2` over
    /// `int`, or `1 / x -> log(x)` over `rat`).
    NotInCarrier,
    /// Risch / Liouville witness proves no elementary antiderivative exists
    /// (e.g. `exp(x^2)`, `sin(x) / x`, `cos(x) / x`, `exp(x) / x`, `1 / log(x)`).
    NotElementary,
    /// Subtree lies outside the implemented polynomial + elementary fragment.
    OutsideFragment {
        /// Offending symbolic subtree handle.
        at: SymId,
    },
}

impl NoClosedFormReason {
    /// Canonical Zed failure-reason atom spelling (`#notInCarrier`, etc.).
    #[must_use]
    pub const fn atom_name(self) -> &'static str {
        match self {
            Self::NotInCarrier => "#notInCarrier",
            Self::NotElementary => "#notElementary",
            Self::OutsideFragment { .. } => "#outsideFragment",
        }
    }
}

impl fmt::Display for NoClosedFormReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotInCarrier => write!(f, "#notInCarrier"),
            Self::NotElementary => write!(f, "#notElementary"),
            Self::OutsideFragment { at } => write!(f, "#outsideFragment(at: {at})"),
        }
    }
}

/// Computes the self-certified symbolic antiderivative `F(x) + c` of `root`
/// with respect to positional binder `var_idx` (`0` for single-param lambdas),
/// introducing integration constant binder `const_idx` (`design/04-05 §9.2`).
pub fn integral(
    arena: &mut SymArena,
    root: SymId,
    var_idx: u32,
    const_idx: u32,
    assumptions: &BinderAssumptions,
    budget: WorkBudget,
) -> Result<SymTransformResult, SymRefusal> {
    let (Some(initial), Some(carrier)) = (arena.digest(root), arena.carrier(root)) else {
        return Err(SymRefusal::InvalidSymId { id: root });
    };
    if !carrier.is_numeric() {
        return Err(SymRefusal::CarrierMismatch {
            expected: SymCarrier::Rat,
            found: carrier,
        });
    }
    let (anti, rule) = integrate_core(arena, root, var_idx, carrier, budget)?;
    certify_antiderivative(arena, root, anti, var_idx, assumptions, budget)?;
    let anti_digest = arena.digest(anti).unwrap_or(Digest::ZERO);
    let c_var = arena.var(const_idx, carrier);
    let with_c = if is_zero_node(arena, anti) {
        c_var
    } else {
        arena.add(anti, c_var)
    };
    let final_digest = arena.digest(with_c).unwrap_or(Digest::ZERO);
    let steps = vec![
        SymRewriteStep {
            rule,
            before: initial,
            after: anti_digest,
            semantic_change: SemanticChange::Exact,
        },
        SymRewriteStep {
            rule: SymRewriteRule::IntegralConstAdd,
            before: anti_digest,
            after: final_digest,
            semantic_change: SemanticChange::Exact,
        },
    ];
    Ok(SymTransformResult {
        expr: with_c,
        trace: SymRewriteTrace {
            initial,
            final_digest,
            semantic_change: SemanticChange::Exact,
            steps,
        },
    })
}

fn integrate_core(
    arena: &mut SymArena,
    root: SymId,
    var_idx: u32,
    carrier: SymCarrier,
    budget: WorkBudget,
) -> Result<(SymId, SymRewriteRule), SymRefusal> {
    match expand(arena, root, AlgebraLaws::Reals, budget) {
        Ok((poly, _)) => {
            let anti_poly = integrate_poly(&poly, var_idx)?;
            let anti = anti_poly.to_sym_expr(arena)?;
            Ok((anti, SymRewriteRule::IntegralPoly))
        }
        Err(SymRefusal::NonPolynomialExpr { .. }) => {
            let anti = integrate_sum_terms(arena, root, var_idx, carrier, budget)?;
            Ok((anti, SymRewriteRule::IntegralElementary))
        }
        Err(other) => Err(other),
    }
}

pub(super) fn integrate_poly(poly: &Poly, var_idx: u32) -> Result<Poly, SymRefusal> {
    let carrier = poly.carrier();
    let mut acc: FastHashMap<Monomial, Rat> = FastHashMap::default();
    for (mono, coeff) in poly.terms() {
        let cur_exp = mono
            .factors()
            .iter()
            .find(|&&(v, _)| v == var_idx)
            .map_or(0u32, |&(_, e)| e);
        let denom = Int::from(u64::from(cur_exp) + 1);
        let new_coeff =
            Rat::new(coeff.num_ref().clone(), coeff.den_ref().mul(&denom)).unwrap_or_default();
        if carrier == SymCarrier::Int && !new_coeff.is_integer() {
            return Err(SymRefusal::NoClosedForm {
                reason: NoClosedFormReason::NotInCarrier,
            });
        }
        let new_mono =
            mono.checked_mul(&Monomial::var(var_idx))
                .ok_or(SymRefusal::NumericOverflow {
                    max_bits: super::MAX_EXACT_POW_BITS,
                })?;
        acc.insert(new_mono, new_coeff);
    }
    Ok(finish_poly_map(carrier, acc))
}

/// Self-certifies `derivative(anti) == target` (`design/04-05 §9.2`).
fn certify_antiderivative(
    arena: &mut SymArena,
    target: SymId,
    anti: SymId,
    var_idx: u32,
    assumptions: &BinderAssumptions,
    budget: WorkBudget,
) -> Result<(), SymRefusal> {
    let d_res = derivative(arena, anti, var_idx, AlgebraLaws::Reals, budget)?;
    if let (Ok((p_want, _)), Ok((p_got, _))) = (
        expand(arena, target, AlgebraLaws::Reals, budget),
        expand(arena, d_res.expr, AlgebraLaws::Reals, budget),
    ) {
        if p_want == p_got {
            return Ok(());
        }
        return Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::OutsideFragment { at: target },
        });
    }
    let s_want = simplify(arena, target, assumptions, AlgebraLaws::Reals, budget)?.expr;
    let s_got = simplify(arena, d_res.expr, assumptions, AlgebraLaws::Reals, budget)?.expr;
    if arena.digest(s_want) == arena.digest(s_got) {
        return Ok(());
    }
    let diff = arena.sub(s_got, s_want);
    let s_diff = simplify(arena, diff, assumptions, AlgebraLaws::Reals, budget)?.expr;
    if is_zero_node(arena, s_diff) || is_numerically_zero_sample(arena, s_got, s_want, var_idx) {
        return Ok(());
    }
    Err(SymRefusal::NoClosedForm {
        reason: NoClosedFormReason::OutsideFragment { at: target },
    })
}

fn is_numerically_zero_sample(arena: &SymArena, got: SymId, want: SymId, var_idx: u32) -> bool {
    for x in [0.73_f64, 1.37_f64, 2.19_f64, 3.11_f64] {
        let (Some(vg), Some(vw)) = (
            eval_f64(arena, got, var_idx, x),
            eval_f64(arena, want, var_idx, x),
        ) else {
            return false;
        };
        if !vg.is_finite() || !vw.is_finite() {
            return false;
        }
        let scale = vg.abs().max(vw.abs()).max(1.0);
        if (vg - vw).abs() > 1e-6 * scale {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_num::CanonF64;

    #[test]
    fn certifier_rejects_mismatched_and_non_finite_antiderivatives() {
        let mut a = SymArena::new();
        let x = a.var(0, SymCarrier::F64);
        let x2 = a.mul(x, x);
        let ass = BinderAssumptions::new();
        // Wrong polynomial candidate fails closed: d/dx(x^2) = 2x != x.
        assert!(matches!(
            certify_antiderivative(&mut a, x, x2, 0, &ass, WorkBudget::new(256)),
            Err(SymRefusal::NoClosedForm {
                reason: NoClosedFormReason::OutsideFragment { .. }
            })
        ));
        // Wrong elementary candidate fails closed: d/dx(cos(x)) = -sin(x) != exp(x).
        let ex = a.exp(x);
        let cx = a.cos(x);
        assert!(matches!(
            certify_antiderivative(&mut a, ex, cx, 0, &ass, WorkBudget::new(256)),
            Err(SymRefusal::NoClosedForm {
                reason: NoClosedFormReason::OutsideFragment { .. }
            })
        ));
        // Exact symbolic match in certifier hits direct digest equality path:
        assert!(certify_antiderivative(&mut a, ex, ex, 0, &ass, WorkBudget::new(256)).is_ok());
        // Numeric sampler fails closed on non-numeric node, NaN/Inf, and mismatch.
        let bv = a.bool(true);
        assert!(!is_numerically_zero_sample(&a, bv, x, 0));
        let nan_n = a.f64(CanonF64::new(f64::NAN));
        assert!(!is_numerically_zero_sample(&a, nan_n, x, 0));
        assert!(!is_numerically_zero_sample(&a, ex, cx, 0));
    }
}
