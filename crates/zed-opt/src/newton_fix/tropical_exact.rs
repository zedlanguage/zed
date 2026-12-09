//! Exact `i128` signed-tropical Newtonian SCC solver and matrix closure
//! eliminating `i64` clamping hazards for [`super::TropicalI64`].

#![forbid(unsafe_code)]

use super::solver::{kleene_star_matrix_valid, solve_kleene_naive, solve_newton};

use super::poly::{NewtonConfig, NewtonError, NewtonReport, PolyExpr, PolySystem, PolyTerm};
use super::semiring::IdempotentSemiring;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Trop128 {
    NegInf,
    Finite(i128),
    Overflow,
    #[default]
    Inf,
}

impl Trop128 {
    #[inline]
    fn from_semi<S: IdempotentSemiring>(v: &S) -> Self {
        match v.tropical_signed_i128() {
            Some(None) => Self::NegInf,
            Some(Some(w)) => Self::Finite(w),
            None if v.is_zero() => Self::Inf,
            None => Self::Overflow,
        }
    }

    #[inline]
    fn to_semi<S: IdempotentSemiring>(self) -> Result<S, NewtonError> {
        match self {
            Self::Inf => Ok(S::zero()),
            Self::NegInf => S::from_tropical_signed_i128(None).ok_or(NewtonError::Overflow),
            Self::Finite(w) => S::from_tropical_signed_i128(Some(w)).ok_or(NewtonError::Overflow),
            Self::Overflow => Err(NewtonError::Overflow),
        }
    }
}

impl IdempotentSemiring for Trop128 {
    #[inline]
    fn zero() -> Self {
        Self::Inf
    }

    #[inline]
    fn one() -> Self {
        Self::Finite(0)
    }

    #[inline]
    fn add(&self, other: &Self) -> Self {
        match (*self, *other) {
            (Self::Overflow, _) | (_, Self::Overflow) => Self::Overflow,
            (Self::NegInf, _) | (_, Self::NegInf) => Self::NegInf,
            (Self::Inf, b) => b,
            (a, Self::Inf) => a,
            (Self::Finite(a), Self::Finite(b)) => Self::Finite(a.min(b)),
        }
    }

    #[inline]
    fn mul(&self, other: &Self) -> Self {
        match (*self, *other) {
            (Self::Inf, _) | (_, Self::Inf) => Self::Inf,
            (Self::Overflow, _) | (_, Self::Overflow) => Self::Overflow,
            (Self::NegInf, _) | (_, Self::NegInf) => Self::NegInf,
            (Self::Finite(a), Self::Finite(b)) => match a.checked_add(b) {
                Some(sum) => Self::Finite(sum),
                None => Self::Overflow,
            },
        }
    }

    #[inline]
    fn star(&self) -> Self {
        match *self {
            Self::Overflow => Self::Overflow,
            Self::NegInf => Self::NegInf,
            Self::Finite(w) if w < 0 => Self::NegInf,
            Self::Finite(_) | Self::Inf => Self::Finite(0),
        }
    }
}

fn lift_system<S: IdempotentSemiring>(sys: &PolySystem<S>) -> PolySystem<Trop128> {
    let mut lifted = PolySystem::new();
    for eq in sys.equations() {
        let mut expr = PolyExpr::new();
        for term in &eq.terms {
            expr.terms.push(PolyTerm::new(
                Trop128::from_semi(&term.coeff),
                term.vars.clone(),
            ));
        }
        let _ = lifted.add_equation(expr);
    }
    lifted
}

pub(super) fn kleene_star_matrix_tropical_i128<S: IdempotentSemiring>(
    mat: &mut [S],
    dim: usize,
) -> Result<(), NewtonError> {
    let mut lifted: Vec<_> = mat.iter().map(Trop128::from_semi).collect();
    kleene_star_matrix_valid(&mut lifted, dim);
    let result = project(lifted)?;
    mat.clone_from_slice(&result);
    Ok(())
}

fn project<S: IdempotentSemiring>(values: Vec<Trop128>) -> Result<Vec<S>, NewtonError> {
    values.into_iter().map(Trop128::to_semi).collect()
}

pub(super) fn solve_newton_tropical_i128<S: IdempotentSemiring>(
    sys: &PolySystem<S>,
    config: NewtonConfig,
) -> Result<(Vec<S>, NewtonReport), NewtonError> {
    let (values, report) = solve_newton(&lift_system(sys), config)?;
    Ok((project(values)?, report))
}

pub(super) fn solve_kleene_naive_tropical_i128<S: IdempotentSemiring>(
    sys: &PolySystem<S>,
    max_rounds: usize,
) -> Result<(Vec<S>, NewtonReport), NewtonError> {
    let (values, report) = solve_kleene_naive(&lift_system(sys), max_rounds)?;
    Ok((project(values)?, report))
}

#[cfg(test)]
mod tests {
    use super::{IdempotentSemiring, Trop128};
    use Trop128::{Finite, Inf, NegInf, Overflow};

    #[test]
    fn signed_carrier_projection() {
        use crate::newton_fix::{NewtonError, TropicalI64};

        for input in [
            TropicalI64::Inf,
            TropicalI64::NegInf,
            TropicalI64::Finite(i64::MIN),
            TropicalI64::Finite(i64::MAX),
        ] {
            assert_eq!(Trop128::from_semi(&input).to_semi(), Ok(input));
        }
        let poison = Trop128::from_semi(&TropicalI64::Overflow);
        assert_eq!(poison.to_semi::<TropicalI64>(), Err(NewtonError::Overflow));
        for wide in [i128::from(i64::MIN) - 1, i128::from(i64::MAX) + 1] {
            assert_eq!(Finite(wide).to_semi(), Ok(TropicalI64::Overflow));
        }
    }

    #[test]
    fn lifted_path_boundaries() {
        for edge in [Finite(i128::MIN), Finite(0), Finite(i128::MAX), NegInf] {
            assert_eq!(edge.add(&Inf), edge);
            assert_eq!(Inf.add(&edge), edge);
            assert_eq!(edge.mul(&Inf), Inf);
            assert_eq!(Inf.mul(&edge), Inf);
            assert_eq!(edge.mul(&Overflow), Overflow);
            assert_eq!(Overflow.mul(&edge), Overflow);
            assert_eq!(edge.add(&Overflow), Overflow);
            assert_eq!(Overflow.add(&edge), Overflow);
        }
        assert_eq!(Finite(i128::MAX).mul(&Finite(1)), Overflow);
        assert_eq!(Finite(i128::MIN).mul(&Finite(-1)), Overflow);
        assert_eq!(Overflow.star(), Overflow);
        assert_eq!(NegInf.star(), NegInf);
    }
}
