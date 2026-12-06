//! Canonical sum-of-monomials symbolic cost expressions (`design/04-02 §2.4, §5.3`).
//!
//! Every finite [`CostExpr`] is a canonically sorted, deduplicated sum
//! `Σ c_j * m_j` with strictly positive exact `zed_num::Rat` coefficients and
//! Hardy logarithmico-exponential monomial ordering.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use zed_num::{Int, Rat};

/// Maximum monomial terms permitted in one canonical [`CostExpr`] (anti-OOM cap).
pub const MAX_COST_TERMS: usize = 256;
/// Maximum distinct variable factors per list inside one [`CostMonomial`].
pub const MAX_MONO_FACTORS: usize = 32;
/// Maximum polynomial exponent on a single size variable.
pub const MAX_POLY_EXP: u16 = 64;
/// Maximum base-2 logarithm exponent on a single size variable.
pub const MAX_LOG_EXP: u16 = 32;
/// Maximum exponent power inside an exponential factor `base^(var^var_power)`.
pub const MAX_EXP_POWER: u16 = 8;
/// Maximum bit-length of an exponential base `Int` (`base >= 2`).
pub const MAX_EXP_BASE_BITS: u64 = 128;

/// Symbolic size parameter referenced by a cost monomial.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SizeVar {
    /// Integer parameter value (0-based parameter index).
    Param(u16),
    /// Sequence/array/string length `xs::len` (0-based parameter index).
    Len(u16),
    /// Map/set/graph cardinality `m::card` (0-based parameter index).
    Card(u16),
    /// Tensor shape dimension `(param_index, axis_index)`.
    ShapeDim(u16, u8),
    /// Derived struct/graph field cardinality or length `(param_index, field_slot)`.
    FieldSize(u16, u16),
}

/// Exponential growth factor `base^(var^var_power)` with integer `base >= 2`, `var_power >= 1`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExpFactor {
    /// Size variable in the exponent.
    pub var: SizeVar,
    /// Positive exponent degree on `var` (`1` for `2^n`, `2` for `2^(n^2)`).
    pub var_power: u16,
    /// Exact integer base (`>= 2`).
    pub base: Int,
}

impl Ord for ExpFactor {
    fn cmp(&self, other: &Self) -> Ordering {
        self.var
            .cmp(&other.var)
            .then_with(|| self.var_power.cmp(&other.var_power))
            .then_with(|| self.base.cmp(&other.base))
    }
}

impl PartialOrd for ExpFactor {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Canonical symbolic monomial `∏ v_i^{p_i} * ∏ log2(u_j)^{l_j} * ∏ b_k^{w_k^{d_k}}`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct CostMonomial {
    /// Strictly ascending `(var, exp)` polynomial factors (`exp in 1..=MAX_POLY_EXP`).
    pub poly: Vec<(SizeVar, u16)>,
    /// Strictly ascending `(var, exp)` base-2 log factors (`exp in 1..=MAX_LOG_EXP`).
    pub logs: Vec<(SizeVar, u16)>,
    /// Strictly ascending by `(var, var_power)` exponential factors (`base >= 2`).
    pub exps: Vec<ExpFactor>,
}

impl CostMonomial {
    /// The unit constant monomial `1`.
    #[must_use]
    pub const fn one() -> Self {
        Self {
            poly: Vec::new(),
            logs: Vec::new(),
            exps: Vec::new(),
        }
    }

    /// Single linear polynomial factor `v`.
    #[must_use]
    pub fn var(v: SizeVar) -> Self {
        Self {
            poly: vec![(v, 1)],
            logs: Vec::new(),
            exps: Vec::new(),
        }
    }

    /// Single base-2 logarithm factor `log2(v)`.
    #[must_use]
    pub fn log_var(v: SizeVar) -> Self {
        Self {
            poly: Vec::new(),
            logs: vec![(v, 1)],
            exps: Vec::new(),
        }
    }

    /// Single exponential factor `base^(v^var_power)` (clamping invalid `base < 2` or `var_power == 0`).
    #[must_use]
    pub fn exp_var(var: SizeVar, base: Int, var_power: u16) -> Option<Self> {
        if base < Int::from(2)
            || base.bit_len() > MAX_EXP_BASE_BITS
            || var_power == 0
            || var_power > MAX_EXP_POWER
        {
            return None;
        }
        Some(Self {
            poly: Vec::new(),
            logs: Vec::new(),
            exps: vec![ExpFactor {
                var,
                var_power,
                base,
            }],
        })
    }

    /// Returns `true` iff this monomial is the constant `1`.
    #[must_use]
    pub fn is_const(&self) -> bool {
        self.poly.is_empty() && self.logs.is_empty() && self.exps.is_empty()
    }

    /// Total polynomial degree `Σ p_i`.
    #[must_use]
    pub fn total_poly_degree(&self) -> u32 {
        self.poly.iter().map(|(_, p)| u32::from(*p)).sum()
    }

    /// Total logarithm degree `Σ l_j`.
    #[must_use]
    pub fn total_log_degree(&self) -> u32 {
        self.logs.iter().map(|(_, l)| u32::from(*l)).sum()
    }

    /// Maximum exponential power `max(var_power)` (`0` when no exponential factor exists).
    #[must_use]
    pub fn max_exp_power(&self) -> u16 {
        self.exps.iter().map(|e| e.var_power).max().unwrap_or(0)
    }

    /// Returns `true` iff this monomial exceeds `O(n log n)` when all size variables collapse to `n`.
    #[must_use]
    pub fn exceeds_n_log_n(&self) -> bool {
        if !self.exps.is_empty() {
            return true;
        }
        let pd = self.total_poly_degree();
        pd > 1 || (pd == 1 && self.total_log_degree() > 1)
    }

    /// Validates canonical sortedness, deduplication, and exponent/base bounds.
    pub fn validate(&self) -> Result<(), &'static str> {
        if self.poly.len() > MAX_MONO_FACTORS
            || self.logs.len() > MAX_MONO_FACTORS
            || self.exps.len() > MAX_MONO_FACTORS
        {
            return Err("monomial exceeds factor cap");
        }
        validate_sorted_factors(&self.poly, MAX_POLY_EXP, "poly")?;
        validate_sorted_factors(&self.logs, MAX_LOG_EXP, "log")?;
        let two = Int::from(2);
        let mut prev: Option<(SizeVar, u16)> = None;
        for ef in &self.exps {
            if ef.var_power == 0 || ef.var_power > MAX_EXP_POWER {
                return Err("exponential var_power out of range");
            }
            if ef.base < two || ef.base.bit_len() > MAX_EXP_BASE_BITS {
                return Err("exponential base out of range");
            }
            let key = (ef.var, ef.var_power);
            if prev.is_some_and(|p| p >= key) {
                return Err("exponential factors not strictly sorted");
            }
            prev = Some(key);
        }
        Ok(())
    }
}

/// Total Hardy logarithmico-exponential order (higher growth compares `Greater`).
impl Ord for CostMonomial {
    fn cmp(&self, other: &Self) -> Ordering {
        self.max_exp_power()
            .cmp(&other.max_exp_power())
            .then_with(|| self.exps.len().cmp(&other.exps.len()))
            .then_with(|| self.total_poly_degree().cmp(&other.total_poly_degree()))
            .then_with(|| self.total_log_degree().cmp(&other.total_log_degree()))
            .then_with(|| self.exps.cmp(&other.exps))
            .then_with(|| self.poly.cmp(&other.poly))
            .then_with(|| self.logs.cmp(&other.logs))
    }
}

impl PartialOrd for CostMonomial {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn validate_sorted_factors(
    list: &[(SizeVar, u16)],
    max_exp: u16,
    label: &'static str,
) -> Result<(), &'static str> {
    let mut prev: Option<SizeVar> = None;
    for &(v, e) in list {
        if e == 0 || e > max_exp {
            return Err(if label == "poly" {
                "polynomial exponent out of range"
            } else {
                "logarithm exponent out of range"
            });
        }
        if prev.is_some_and(|p| p >= v) {
            return Err("monomial factors not strictly sorted");
        }
        prev = Some(v);
    }
    Ok(())
}

/// One positive term `coeff * monomial` inside a canonical [`CostExpr::Sum`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CostTerm {
    /// Strictly positive rational multiplier.
    pub coeff: Rat,
    /// Canonical symbolic monomial.
    pub monomial: CostMonomial,
}

/// Canonical sum-of-monomials symbolic cost expression or `#unbounded`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CostExpr {
    /// Strictly descending (highest Hardy order first) deduplicated sum of positive terms.
    Sum(Vec<CostTerm>),
    /// Unbounded top element of the cost domain (`#unbounded`).
    Unbounded,
}

impl CostExpr {
    /// Exact zero cost `0`.
    #[must_use]
    pub const fn zero() -> Self {
        Self::Sum(Vec::new())
    }

    /// Exact non-negative integer constant `c`.
    #[must_use]
    pub fn constant(c: u64) -> Self {
        if c == 0 {
            Self::zero()
        } else {
            Self::Sum(vec![CostTerm {
                coeff: Rat::from_int(Int::from(c)),
                monomial: CostMonomial::one(),
            }])
        }
    }

    /// Single linear size variable `1 * v`.
    #[must_use]
    pub fn var(v: SizeVar) -> Self {
        Self::Sum(vec![CostTerm {
            coeff: Rat::one(),
            monomial: CostMonomial::var(v),
        }])
    }

    /// Single base-2 logarithm `1 * log2(v)`.
    #[must_use]
    pub fn log_var(v: SizeVar) -> Self {
        Self::Sum(vec![CostTerm {
            coeff: Rat::one(),
            monomial: CostMonomial::log_var(v),
        }])
    }

    /// Builds a canonical `CostExpr` from raw terms (sorting, merging identical monomials,
    /// dropping zeros; promotes to `Unbounded` if term count exceeds `MAX_COST_TERMS`).
    #[must_use]
    pub fn from_terms(mut raw: Vec<CostTerm>) -> Self {
        raw.retain(|t| t.coeff.is_positive());
        raw.sort_by(|a, b| b.monomial.cmp(&a.monomial));
        let mut merged: Vec<CostTerm> = Vec::with_capacity(raw.len());
        for t in raw {
            if let Some(last) = merged.last_mut()
                && last.monomial == t.monomial
            {
                last.coeff = last.coeff.add(&t.coeff);
            } else {
                merged.push(t);
            }
        }
        if merged.len() > MAX_COST_TERMS {
            Self::Unbounded
        } else {
            Self::Sum(merged)
        }
    }

    /// Returns `true` iff `self` is `#unbounded`.
    #[must_use]
    pub const fn is_unbounded(&self) -> bool {
        matches!(self, Self::Unbounded)
    }

    /// Returns `true` iff `self` is exact `0`.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        matches!(self, Self::Sum(ts) if ts.is_empty())
    }

    /// Returns `true` iff `self` grows super-constantly (`Unbounded` or any non-constant monomial).
    #[must_use]
    pub fn is_super_constant(&self) -> bool {
        match self {
            Self::Unbounded => true,
            Self::Sum(ts) => ts.iter().any(|t| !t.monomial.is_const()),
        }
    }

    /// Returns `true` iff any monomial exceeds `O(n log n)` when all variables collapse to `n`.
    #[must_use]
    pub fn exceeds_n_log_n(&self) -> bool {
        match self {
            Self::Unbounded => true,
            Self::Sum(ts) => ts.iter().any(|t| t.monomial.exceeds_n_log_n()),
        }
    }

    /// Constant floor `u64` (exact ceiling/floor of constant term for `W_lb` projection).
    #[must_use]
    pub fn constant_floor_u64(&self) -> u64 {
        let Self::Sum(ts) = self else {
            return 0;
        };
        ts.iter()
            .find(|t| t.monomial.is_const())
            .map_or(0, |t| t.coeff.floor().to_u64().unwrap_or(u64::MAX))
    }

    /// Evaluates `self` as a ceiling `u64` iff it is purely constant (`None` if symbolic/unbounded).
    #[must_use]
    pub fn eval_const_u64(&self) -> Option<u64> {
        let Self::Sum(ts) = self else {
            return None;
        };
        if ts.is_empty() {
            return Some(0);
        }
        if ts.len() == 1 && ts[0].monomial.is_const() {
            return Some(ts[0].coeff.ceil().to_u64().unwrap_or(u64::MAX));
        }
        None
    }

    /// Validates canonical representation (strictly descending distinct monomials, `coeff > 0`).
    pub fn validate_canonical(&self) -> Result<(), &'static str> {
        let Self::Sum(ts) = self else {
            return Ok(());
        };
        if ts.len() > MAX_COST_TERMS {
            return Err("term count exceeds MAX_COST_TERMS");
        }
        let mut prev: Option<&CostMonomial> = None;
        for t in ts {
            if !t.coeff.is_positive() {
                return Err("term coefficient must be strictly positive");
            }
            t.monomial.validate()?;
            if prev.is_some_and(|p| p <= &t.monomial) {
                return Err("terms not strictly descending in Hardy order");
            }
            prev = Some(&t.monomial);
        }
        Ok(())
    }
}
