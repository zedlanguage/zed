//! Canonical affine & nonlinear size expressions (`design/04-05 §8.4`).

#![forbid(unsafe_code)]

use std::fmt;

use zed_hash::FastHashMap;
use zed_num::Int;

use super::{ShapeError, SizeVarId};

/// Canonical affine integer size expression `constant + Σ (coeff_i * var_i)`.
///
/// Invariant: `terms` are strictly sorted by [`SizeVarId`] with no duplicate
/// variables and no zero coefficients.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AffineSize {
    /// Constant integer offset.
    pub constant: Int,
    /// Strictly sorted nonzero `(var, coeff)` terms.
    pub terms: Vec<(SizeVarId, Int)>,
}

impl AffineSize {
    /// Zero constant `0`.
    #[must_use]
    pub fn zero() -> Self {
        Self {
            constant: Int::zero(),
            terms: Vec::new(),
        }
    }

    /// Constant integer `c`.
    #[must_use]
    pub const fn constant(constant: Int) -> Self {
        Self {
            constant,
            terms: Vec::new(),
        }
    }

    /// Single symbolic size variable `1 * var + 0`.
    #[must_use]
    pub fn var(var: SizeVarId) -> Self {
        Self {
            constant: Int::zero(),
            terms: vec![(var, Int::one())],
        }
    }

    /// Canonicalizes `constant + Σ terms` by sorting, merging duplicate vars, and
    /// dropping zero coefficients in `O(k log k)`.
    #[must_use]
    pub fn new(constant: Int, mut raw_terms: Vec<(SizeVarId, Int)>) -> Self {
        raw_terms.sort_by_key(|(v, _)| *v);
        let mut terms: Vec<(SizeVarId, Int)> = Vec::with_capacity(raw_terms.len());
        for (v, c) in raw_terms {
            if let Some(last) = terms.last_mut()
                && last.0 == v
            {
                last.1 = last.1.add(&c);
            } else {
                terms.push((v, c));
            }
        }
        terms.retain(|(_, c)| !c.is_zero());
        Self { constant, terms }
    }

    /// Returns `Some(&constant)` when this expression has zero variable terms.
    #[must_use]
    pub fn as_const(&self) -> Option<&Int> {
        self.terms.is_empty().then_some(&self.constant)
    }

    /// Returns `Some(var)` when this expression is identically `1 * var + 0`.
    #[must_use]
    pub fn as_single_var(&self) -> Option<SizeVarId> {
        if self.constant.is_zero() && self.terms.len() == 1 && self.terms[0].1 == Int::one() {
            Some(self.terms[0].0)
        } else {
            None
        }
    }

    /// Exact sum `self + rhs` in `O(|self| + |rhs|)` via sorted merge.
    #[must_use]
    pub fn add(&self, rhs: &Self) -> Self {
        merge_linear(
            &self.constant.add(&rhs.constant),
            &self.terms,
            &rhs.terms,
            false,
        )
    }

    /// Exact difference `self - rhs` in `O(|self| + |rhs|)` via sorted merge.
    #[must_use]
    pub fn sub(&self, rhs: &Self) -> Self {
        merge_linear(
            &self.constant.sub(&rhs.constant),
            &self.terms,
            &rhs.terms,
            true,
        )
    }

    /// Exact negation `-self`.
    #[must_use]
    pub fn neg(&self) -> Self {
        Self {
            constant: self.constant.neg(),
            terms: self.terms.iter().map(|(v, c)| (*v, c.neg())).collect(),
        }
    }

    /// Exact scalar multiplication `k * self`.
    #[must_use]
    pub fn scale(&self, factor: &Int) -> Self {
        if factor.is_zero() {
            return Self::zero();
        }
        Self {
            constant: self.constant.mul(factor),
            terms: self
                .terms
                .iter()
                .map(|(v, c)| (*v, c.mul(factor)))
                .collect(),
        }
    }

    /// Evaluates this affine expression given concrete integer assignments indexed by `var.0`.
    #[must_use]
    pub fn eval(&self, env: &[Int]) -> Option<Int> {
        let mut acc = self.constant.clone();
        for (v, c) in &self.terms {
            let val = env.get(v.0 as usize)?;
            acc = acc.add(&c.mul(val));
        }
        Some(acc)
    }

    /// Substitutes mapped variables with affine replacements in `O(m log m)`.
    #[must_use]
    pub fn substitute(&self, map: &FastHashMap<SizeVarId, AffineSize>) -> Self {
        let mut constant = self.constant.clone();
        let mut raw = Vec::with_capacity(self.terms.len());
        for (v, c) in &self.terms {
            if let Some(rep) = map.get(v) {
                constant = constant.add(&c.mul(&rep.constant));
                for (rv, rc) in &rep.terms {
                    raw.push((*rv, c.mul(rc)));
                }
            } else {
                raw.push((*v, c.clone()));
            }
        }
        Self::new(constant, raw)
    }
}

fn merge_linear(
    constant: &Int,
    lhs: &[(SizeVarId, Int)],
    rhs: &[(SizeVarId, Int)],
    neg_rhs: bool,
) -> AffineSize {
    let mut terms = Vec::with_capacity(lhs.len() + rhs.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < lhs.len() && j < rhs.len() {
        let (lv, lc) = &lhs[i];
        let (rv, rc) = &rhs[j];
        match lv.cmp(rv) {
            std::cmp::Ordering::Less => {
                terms.push((*lv, lc.clone()));
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                let c = if neg_rhs { rc.neg() } else { rc.clone() };
                terms.push((*rv, c));
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                let sum = if neg_rhs { lc.sub(rc) } else { lc.add(rc) };
                if !sum.is_zero() {
                    terms.push((*lv, sum));
                }
                i += 1;
                j += 1;
            }
        }
    }
    while i < lhs.len() {
        terms.push((lhs[i].0, lhs[i].1.clone()));
        i += 1;
    }
    while j < rhs.len() {
        let c = if neg_rhs {
            rhs[j].1.neg()
        } else {
            rhs[j].1.clone()
        };
        terms.push((rhs[j].0, c));
        j += 1;
    }
    AffineSize {
        constant: constant.clone(),
        terms,
    }
}

impl fmt::Display for AffineSize {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.terms.is_empty() {
            return write!(f, "{}", self.constant);
        }
        let mut first = true;
        for (v, c) in &self.terms {
            if !first {
                if c.is_negative() {
                    write!(f, " - ")?;
                } else {
                    write!(f, " + ")?;
                }
            } else if c.is_negative() {
                write!(f, "-")?;
            }
            let mag = c.abs();
            if mag == Int::one() {
                write!(f, "{v}")?;
            } else {
                write!(f, "{mag}*{v}")?;
            }
            first = false;
        }
        if !self.constant.is_zero() {
            if self.constant.is_negative() {
                write!(f, " - {}", self.constant.abs())?;
            } else {
                write!(f, " + {}", self.constant)?;
            }
        }
        Ok(())
    }
}

/// Structured nonlinear integer size expression (such as `n * m`, `n^2`, or
/// `n div m`) preserved so unification emits deterministic proof obligations.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum NonLinearSize {
    /// Product of two or more non-constant size expressions (`n * m`).
    Product(Vec<SizeExpr>),
    /// Sum or difference containing a nonlinear term (`n * m + k`).
    Sum {
        /// Left operand.
        lhs: Box<SizeExpr>,
        /// True for subtraction (`lhs - rhs`), false for addition.
        subtract: bool,
        /// Right operand.
        rhs: Box<SizeExpr>,
    },
    /// Integer floor division `num div den` with non-constant divisor or numerator.
    IntDiv {
        /// Numerator expression.
        num: Box<SizeExpr>,
        /// Divisor expression.
        den: Box<SizeExpr>,
    },
    /// Symbolic exponentiation `base ^ exp`.
    Pow {
        /// Base expression.
        base: Box<SizeExpr>,
        /// Exponent expression.
        exp: Box<SizeExpr>,
    },
}

impl fmt::Display for NonLinearSize {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Product(factors) => {
                for (i, fac) in factors.iter().enumerate() {
                    if i > 0 {
                        write!(f, " * ")?;
                    }
                    write!(f, "({fac})")?;
                }
                Ok(())
            }
            Self::Sum { lhs, subtract, rhs } => {
                let op = if *subtract { "-" } else { "+" };
                write!(f, "({lhs} {op} {rhs})")
            }
            Self::IntDiv { num, den } => write!(f, "({num} div {den})"),
            Self::Pow { base, exp } => write!(f, "({base} ^ {exp})"),
        }
    }
}

/// Extent expression for a single tensor axis (`§8.4`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SizeExpr {
    /// Existential / inferred wildcard extent `_`, represented by a fresh [`SizeVarId`].
    Wildcard(SizeVarId),
    /// Exact affine linear expression `c0 + Σ (c_i * v_i)` (includes constants & single vars).
    Affine(AffineSize),
    /// Explicit nonlinear expression (`n * m`, etc.) emitting proof obligations on unification.
    NonLinear(NonLinearSize),
}

impl SizeExpr {
    /// Constructs a validated non-negative constant extent `c >= 0`.
    pub fn const_nonneg(axis: usize, value: Int) -> Result<Self, ShapeError> {
        if value.is_negative() {
            return Err(ShapeError::NegativeExtent { axis, value });
        }
        Ok(Self::Affine(AffineSize::constant(value)))
    }

    /// Constructs a constant extent from a `usize`.
    #[must_use]
    pub fn from_usize(n: usize) -> Self {
        Self::Affine(AffineSize::constant(Int::from(
            i128::try_from(n).unwrap_or(i128::MAX),
        )))
    }

    /// Constructs a symbolic size variable extent.
    #[must_use]
    pub fn var(v: SizeVarId) -> Self {
        Self::Affine(AffineSize::var(v))
    }

    /// Constructs a wildcard `_` extent backed by `v`.
    #[must_use]
    pub const fn wildcard(v: SizeVarId) -> Self {
        Self::Wildcard(v)
    }

    /// Returns `Some(&Int)` when this extent is a static constant.
    #[must_use]
    pub fn as_const(&self) -> Option<&Int> {
        match self {
            Self::Affine(a) => a.as_const(),
            Self::Wildcard(_) | Self::NonLinear(_) => None,
        }
    }

    /// Returns `Some(AffineSize)` for both `Affine` and `Wildcard` extents.
    #[must_use]
    pub fn to_affine(&self) -> Option<AffineSize> {
        match self {
            Self::Wildcard(v) => Some(AffineSize::var(*v)),
            Self::Affine(a) => Some(a.clone()),
            Self::NonLinear(_) => None,
        }
    }

    /// Returns `true` iff this extent is nonlinear.
    #[must_use]
    pub const fn is_nonlinear(&self) -> bool {
        matches!(self, Self::NonLinear(_))
    }

    /// Exact sum `self + rhs`, keeping affine expressions affine and preserving
    /// nonlinear terms faithfully.
    #[must_use]
    pub fn add_expr(&self, rhs: &Self) -> Self {
        match (self.to_affine(), rhs.to_affine()) {
            (Some(a), Some(b)) => Self::Affine(a.add(&b)),
            _ => Self::NonLinear(NonLinearSize::Sum {
                lhs: Box::new(self.clone()),
                subtract: false,
                rhs: Box::new(rhs.clone()),
            }),
        }
    }

    /// Exact difference `self - rhs`.
    #[must_use]
    pub fn sub_expr(&self, rhs: &Self) -> Self {
        match (self.to_affine(), rhs.to_affine()) {
            (Some(a), Some(b)) => Self::Affine(a.sub(&b)),
            _ => Self::NonLinear(NonLinearSize::Sum {
                lhs: Box::new(self.clone()),
                subtract: true,
                rhs: Box::new(rhs.clone()),
            }),
        }
    }

    /// Exact product `self * rhs`: stays affine when either side is constant
    /// (including `0 * nonlinear -> 0` and `k * affine -> k*affine`), and yields
    /// [`SizeExpr::NonLinear`] when both operands depend on size variables (`n * m`).
    #[must_use]
    pub fn mul_expr(&self, rhs: &Self) -> Self {
        if let Some(c) = self.as_const() {
            if c.is_zero() {
                return Self::Affine(AffineSize::zero());
            }
            if let Some(b) = rhs.to_affine() {
                return Self::Affine(b.scale(c));
            }
        }
        if let Some(c) = rhs.as_const() {
            if c.is_zero() {
                return Self::Affine(AffineSize::zero());
            }
            if let Some(a) = self.to_affine() {
                return Self::Affine(a.scale(c));
            }
        }
        Self::NonLinear(NonLinearSize::Product(vec![self.clone(), rhs.clone()]))
    }
}

impl fmt::Display for SizeExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Wildcard(v) => write!(f, "_{v}"),
            Self::Affine(a) => write!(f, "{a}"),
            Self::NonLinear(nl) => write!(f, "{nl}"),
        }
    }
}
