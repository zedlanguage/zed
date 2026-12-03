//! Explicit `@measure(e)` / `@decreases(e)` non-negativity and strict-decrease
//! verification helpers backed by [`super::numeric::SolvedNumericSite`].

use zed_domains::UtvpiConstraint;
use zed_intern::SymId;
use zed_num::Int;

use crate::descent::numeric::SolvedNumericSite;
use crate::descent::numeric_expr::AffineExpr;
use crate::descent::{DescentOrigin, SizeRel};

impl SolvedNumericSite {
    /// Verifies explicit `@measure(e)`: proves `measure_before >= 0` and
    /// `measure_after < measure_before` via `UtvpiSolver` refutation.
    pub(crate) fn verify_measure(
        &self,
        before: &AffineExpr,
        after: &AffineExpr,
    ) -> Option<DescentOrigin> {
        match (before, after) {
            (
                AffineExpr::VarOffset {
                    var: bv,
                    offset: bo,
                },
                AffineExpr::IntDiv { var: av, divisor },
            ) if bo.is_zero() => {
                if self
                    .finite_lower_bound(*bv)
                    .is_some_and(|lo| lo >= Int::zero())
                    && let Some(pv) = self.var_id(*bv)
                    && let Some((SizeRel::Strict, orig)) =
                        self.prove_div_relation(pv, *av, *divisor, None)
                {
                    return Some(orig);
                }
                None
            }
            (
                AffineExpr::DiffVars {
                    lhs: bl,
                    rhs: br,
                    offset: bo,
                },
                AffineExpr::DiffVars {
                    lhs: al,
                    rhs: ar,
                    offset: ao,
                },
            ) => self.verify_diff_measure((*bl, *br, bo), (*al, *ar, ao)),
            (
                AffineExpr::SumVars {
                    lhs: bl,
                    rhs: br,
                    offset: bo,
                },
                AffineExpr::SumVars {
                    lhs: al,
                    rhs: ar,
                    offset: ao,
                },
            ) => self.verify_sum_measure((*bl, *br, bo), (*al, *ar, ao)),
            (
                AffineExpr::NegVarOffset {
                    var: bv,
                    offset: bo,
                },
                AffineExpr::NegVarOffset {
                    var: av,
                    offset: ao,
                },
            ) => self.verify_neg_measure((*bv, bo), (*av, ao)),
            _ => self.verify_scalar_measure(before, after),
        }
    }

    fn lookup_pair(&self, a: SymId, b: SymId) -> Option<(zed_domains::VarId, zed_domains::VarId)> {
        self.var_id(a).zip(self.var_id(b))
    }

    fn verify_diff_measure(
        &self,
        before: (SymId, SymId, &Int),
        after: (SymId, SymId, &Int),
    ) -> Option<DescentOrigin> {
        self.verify_pair_measure(before, after, true)
    }

    fn verify_sum_measure(
        &self,
        before: (SymId, SymId, &Int),
        after: (SymId, SymId, &Int),
    ) -> Option<DescentOrigin> {
        self.verify_pair_measure(before, after, false)
    }

    fn verify_pair_measure(
        &self,
        (bl, br, bo): (SymId, SymId, &Int),
        (al, ar, ao): (SymId, SymId, &Int),
        is_diff: bool,
    ) -> Option<DescentOrigin> {
        let (bl_v, br_v) = self.lookup_pair(bl, br)?;
        let (al_v, ar_v) = self.lookup_pair(al, ar)?;
        let bound = bo.neg().sub(&Int::one());
        let neg_non_neg = if is_diff {
            UtvpiConstraint::diff(bl_v, br_v, bound)
        } else {
            UtvpiConstraint::sum(bl_v, br_v, bound)
        };
        if !self.is_refuted(&[], neg_non_neg) {
            return None;
        }
        let d2 = if is_diff {
            self.diff_upper(br_v, ar_v)
        } else {
            self.diff_upper(ar_v, br_v)
        };
        let (d1, d2) = self.diff_upper(al_v, bl_v).zip(d2)?;
        let net = d1.add(&d2).add(&ao.sub(bo));
        (net <= Int::from(-1)).then_some(DescentOrigin::ExplicitMeasure)
    }

    fn verify_neg_measure(
        &self,
        (bv, bo): (SymId, &Int),
        (av, ao): (SymId, &Int),
    ) -> Option<DescentOrigin> {
        let (bv_id, av_id) = self.lookup_pair(bv, av)?;
        if !self.is_refuted(&[], UtvpiConstraint::lower(bv_id, bo.add(&Int::one()))) {
            return None;
        }
        let net = self.diff_upper(bv_id, av_id)?.add(&ao.sub(bo));
        (net <= Int::from(-1)).then_some(DescentOrigin::ExplicitMeasure)
    }

    fn verify_scalar_measure(
        &self,
        before: &AffineExpr,
        after: &AffineExpr,
    ) -> Option<DescentOrigin> {
        let base_n = u32::try_from(self.var_count()).ok()?;
        let m_before = zed_domains::VarId(base_n);
        let m_after = zed_domains::VarId(base_n + 1);
        let mut extra = Vec::new();
        if !self.encode_single_var_eq(m_before, before, &mut extra)
            || !self.encode_single_var_eq(m_after, after, &mut extra)
        {
            return None;
        }
        if !self.is_refuted(&extra, UtvpiConstraint::upper(m_before, Int::from(-1))) {
            return None;
        }
        if !self.is_refuted(
            &extra,
            UtvpiConstraint::diff(m_before, m_after, Int::zero()),
        ) {
            return None;
        }
        Some(DescentOrigin::ExplicitMeasure)
    }
}
