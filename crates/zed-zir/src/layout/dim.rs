//! Mixed static/dynamic hierarchical layout dimensions (`LayoutDimVar`, `LayoutDim`)
//! supporting exact monomial multiplication and exact symbolic divisibility (`R6-02a/layout-facet`).

#![forbid(unsafe_code)]

use std::fmt;

use zed_hash::FastHashMap;
use zed_num::Int;

use super::LayoutError;

/// Canonical dynamic size/stride variable identifier (`0`-based, matching `SizeVarId`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LayoutDimVar(pub u32);

impl fmt::Display for LayoutDimVar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "d{}", self.0)
    }
}

/// Exact non-negative static integer or canonical positive monomial `coeff * Π vars`.
///
/// Invariants:
/// - `Static(v)`: `v >= 0`.
/// - `Symbolic { coeff, vars }`: `coeff >= 1`, `vars` non-empty and sorted ascending.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LayoutDim {
    /// Non-negative compile-time constant (`>= 0`).
    Static(Int),
    /// Positive symbolic monomial `coeff * Π vars` (`coeff >= 1`, sorted non-empty `vars`).
    Symbolic {
        /// Strictly positive integer multiplier (`>= 1`).
        coeff: Int,
        /// Sorted non-empty variable factors (multiplicities repeated).
        vars: Vec<LayoutDimVar>,
    },
}

impl LayoutDim {
    /// Constructs a static non-negative dimension from `usize`.
    #[must_use]
    pub fn from_usize(n: usize) -> Self {
        Self::Static(Int::from(n as u64))
    }

    /// Constructs a static dimension, rejecting negative integers.
    pub fn static_nonneg(value: Int) -> Result<Self, LayoutError> {
        if value.is_negative() {
            return Err(LayoutError::NegativeDimension { value });
        }
        Ok(Self::Static(value))
    }

    /// Constructs a unit-coefficient dynamic variable `1 * v`.
    #[must_use]
    pub fn var(v: LayoutDimVar) -> Self {
        Self::Symbolic {
            coeff: Int::one(),
            vars: vec![v],
        }
    }

    /// Constructs canonical `coeff * Π vars`, rejecting negative `coeff`.
    pub fn monomial(coeff: Int, mut vars: Vec<LayoutDimVar>) -> Result<Self, LayoutError> {
        if coeff.is_negative() {
            return Err(LayoutError::NegativeDimension { value: coeff });
        }
        if coeff.is_zero() || vars.is_empty() {
            return Ok(Self::Static(coeff));
        }
        vars.sort_unstable();
        Ok(Self::Symbolic { coeff, vars })
    }

    /// Static zero dimension (`0`).
    #[must_use]
    pub fn zero() -> Self {
        Self::Static(Int::zero())
    }

    /// Static unit dimension (`1`).
    #[must_use]
    pub fn one() -> Self {
        Self::Static(Int::one())
    }

    /// Returns `Some(&Int)` iff this dimension is statically known.
    #[must_use]
    pub const fn as_static(&self) -> Option<&Int> {
        match self {
            Self::Static(v) => Some(v),
            Self::Symbolic { .. } => None,
        }
    }

    /// Returns `true` iff this dimension is statically `0`.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        matches!(self, Self::Static(v) if v.is_zero())
    }

    /// Returns `true` iff this dimension is statically `1`.
    #[must_use]
    pub fn is_one(&self) -> bool {
        matches!(self, Self::Static(v) if *v == Int::one())
    }

    /// Exact monomial product `self * rhs`.
    #[must_use]
    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        match (self, rhs) {
            (Self::Static(a), Self::Static(b)) => Self::Static(a.mul(b)),
            (Self::Static(a), Self::Symbolic { coeff, vars })
            | (Self::Symbolic { coeff, vars }, Self::Static(a)) => Self::Symbolic {
                coeff: a.mul(coeff),
                vars: vars.clone(),
            },
            (
                Self::Symbolic {
                    coeff: c1,
                    vars: v1,
                },
                Self::Symbolic {
                    coeff: c2,
                    vars: v2,
                },
            ) => {
                let mut vars = Vec::with_capacity(v1.len() + v2.len());
                let (mut i, mut j) = (0usize, 0usize);
                while i < v1.len() && j < v2.len() {
                    if v1[i] <= v2[j] {
                        vars.push(v1[i]);
                        i += 1;
                    } else {
                        vars.push(v2[j]);
                        j += 1;
                    }
                }
                vars.extend_from_slice(&v1[i..]);
                vars.extend_from_slice(&v2[j..]);
                Self::Symbolic {
                    coeff: c1.mul(c2),
                    vars,
                }
            }
        }
    }

    /// Exact integer/monomial quotient `self / rhs`, returning `None` if `rhs == 0`
    /// or `rhs` does not divide `self` cleanly.
    #[must_use]
    pub fn div_exact(&self, rhs: &Self) -> Option<Self> {
        if rhs.is_zero() {
            return None;
        }
        if self.is_zero() {
            return Some(Self::zero());
        }
        match (self, rhs) {
            (Self::Static(a), Self::Static(b)) => div_exact_int(a, b).map(Self::Static),
            (Self::Static(_), Self::Symbolic { .. }) => None,
            (Self::Symbolic { coeff, vars }, Self::Static(b)) => {
                let q = div_exact_int(coeff, b)?;
                Some(Self::Symbolic {
                    coeff: q,
                    vars: vars.clone(),
                })
            }
            (
                Self::Symbolic {
                    coeff: c1,
                    vars: v1,
                },
                Self::Symbolic {
                    coeff: c2,
                    vars: v2,
                },
            ) => {
                let q = div_exact_int(c1, c2)?;
                let rem_vars = multiset_diff(v1, v2)?;
                if rem_vars.is_empty() {
                    Some(Self::Static(q))
                } else {
                    Some(Self::Symbolic {
                        coeff: q,
                        vars: rem_vars,
                    })
                }
            }
        }
    }

    /// Returns `true` iff `self >= other` for every assignment of all symbolic variables `>= 1`
    /// (`other.vars` is a sub-multiset of `self.vars` and `self.coeff >= other.coeff`).
    #[must_use]
    pub fn dominates(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Static(a), Self::Static(b)) => a >= b,
            (Self::Static(_), Self::Symbolic { .. }) => false,
            (Self::Symbolic { coeff, .. }, Self::Static(b)) => coeff >= b,
            (
                Self::Symbolic {
                    coeff: c1,
                    vars: v1,
                },
                Self::Symbolic {
                    coeff: c2,
                    vars: v2,
                },
            ) => c1 >= c2 && multiset_contains(v1, v2),
        }
    }

    /// Validates canonical `LayoutDim` invariants: non-negative static values,
    /// strictly positive symbolic coefficients, and non-empty sorted variable lists.
    pub fn validate(&self) -> Result<(), LayoutError> {
        match self {
            Self::Static(v) => {
                if v.is_negative() {
                    return Err(LayoutError::NegativeDimension { value: v.clone() });
                }
                Ok(())
            }
            Self::Symbolic { coeff, vars } => {
                if coeff.is_negative() || coeff.is_zero() {
                    return Err(LayoutError::InvalidSpec {
                        reason: format!("symbolic layout coefficient `{coeff}` must be positive"),
                    });
                }
                if vars.is_empty() {
                    return Err(LayoutError::InvalidSpec {
                        reason: "symbolic layout dimension must have at least one variable"
                            .to_owned(),
                    });
                }
                if !vars.windows(2).all(|w| w[0] <= w[1]) {
                    return Err(LayoutError::InvalidSpec {
                        reason: "symbolic layout variables must be canonically sorted".to_owned(),
                    });
                }
                Ok(())
            }
        }
    }

    /// Evaluates `self` concretely under variable assignment `env` (`O(|vars|)`).
    pub fn eval(&self, env: &FastHashMap<LayoutDimVar, Int>) -> Result<Int, LayoutError> {
        match self {
            Self::Static(v) => Ok(v.clone()),
            Self::Symbolic { coeff, vars } => {
                let mut acc = coeff.clone();
                for &v in vars {
                    let val = env
                        .get(&v)
                        .ok_or(LayoutError::UnboundDynamicVar { var: v })?;
                    if val.is_negative() {
                        return Err(LayoutError::NegativeDimension { value: val.clone() });
                    }
                    acc = acc.mul(val);
                }
                Ok(acc)
            }
        }
    }
}

/// Degree-first topological total order on positive monomials:
/// whenever `a` divides or is dominated by `b`, `topo_cmp_dim(a, b) != Greater`.
pub(super) fn topo_cmp_dim(a: &LayoutDim, b: &LayoutDim) -> std::cmp::Ordering {
    fn key(d: &LayoutDim) -> (usize, &Int, &[LayoutDimVar]) {
        match d {
            LayoutDim::Static(c) => (0, c, &[]),
            LayoutDim::Symbolic { coeff, vars } => (vars.len(), coeff, vars.as_slice()),
        }
    }
    key(a).cmp(&key(b))
}

fn multiset_contains(sup: &[LayoutDimVar], sub: &[LayoutDimVar]) -> bool {
    if sub.len() > sup.len() {
        return false;
    }
    let (mut i, mut j) = (0usize, 0usize);
    while i < sup.len() && j < sub.len() {
        match sup[i].cmp(&sub[j]) {
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Equal => {
                i += 1;
                j += 1;
            }
            std::cmp::Ordering::Greater => return false,
        }
    }
    j == sub.len()
}

fn multiset_diff(sup: &[LayoutDimVar], sub: &[LayoutDimVar]) -> Option<Vec<LayoutDimVar>> {
    if sub.len() > sup.len() {
        return None;
    }
    let mut out = Vec::with_capacity(sup.len() - sub.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < sup.len() && j < sub.len() {
        match sup[i].cmp(&sub[j]) {
            std::cmp::Ordering::Less => {
                out.push(sup[i]);
                i += 1;
            }
            std::cmp::Ordering::Equal => {
                i += 1;
                j += 1;
            }
            std::cmp::Ordering::Greater => return None,
        }
    }
    if j < sub.len() {
        return None;
    }
    out.extend_from_slice(&sup[i..]);
    Some(out)
}

fn div_exact_int(a: &Int, b: &Int) -> Option<Int> {
    let Ok(rem) = a.rem_euclid(b) else {
        return None;
    };
    if !rem.is_zero() {
        return None;
    }
    a.div_floor(b).ok()
}

impl fmt::Display for LayoutDim {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Static(v) => write!(f, "{v}"),
            Self::Symbolic { coeff, vars } => {
                let names: Vec<String> = vars.iter().map(ToString::to_string).collect();
                let prod = names.join("*");
                if *coeff == Int::one() {
                    f.write_str(&prod)
                } else {
                    write!(f, "{coeff}*{prod}")
                }
            }
        }
    }
}
