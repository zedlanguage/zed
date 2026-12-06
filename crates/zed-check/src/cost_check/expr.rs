//! Portable canonical sum-of-monomials symbolic cost expressions for
//! `zed-check::cost_check` (`design/04-02 §2.4, §5.3`, `design/04-06 §6`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use zed_num::{Int, Rat};

/// Maximum monomial terms permitted in one canonical [`CostExpr`].
pub const MAX_COST_TERMS: usize = 256;
/// Maximum distinct variable factors per factor list in one [`CostMonomial`].
pub const MAX_MONO_FACTORS: usize = 32;
/// Maximum polynomial exponent on one size variable.
pub const MAX_POLY_EXP: u16 = 64;
/// Maximum base-2 logarithm exponent on one size variable.
pub const MAX_LOG_EXP: u16 = 32;
/// Maximum exponent power in an exponential factor `base^(var^var_power)`.
pub const MAX_EXP_POWER: u16 = 8;
/// Maximum bit-length of an exponential integer base (`base >= 2`).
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
    /// Positive exponent degree on `var`.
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
    /// Strictly ascending `(var, exp)` polynomial factors.
    pub poly: Vec<(SizeVar, u16)>,
    /// Strictly ascending `(var, exp)` base-2 log factors.
    pub logs: Vec<(SizeVar, u16)>,
    /// Strictly ascending exponential factors.
    pub exps: Vec<ExpFactor>,
}

impl CostMonomial {
    /// Constant unit monomial `1`.
    #[must_use]
    pub const fn one() -> Self {
        Self {
            poly: Vec::new(),
            logs: Vec::new(),
            exps: Vec::new(),
        }
    }

    /// Linear variable monomial `v`.
    #[must_use]
    pub fn var(v: SizeVar) -> Self {
        Self {
            poly: vec![(v, 1)],
            logs: Vec::new(),
            exps: Vec::new(),
        }
    }

    /// Base-2 logarithm monomial `log2(v)`.
    #[must_use]
    pub fn log_var(v: SizeVar) -> Self {
        Self {
            poly: Vec::new(),
            logs: vec![(v, 1)],
            exps: Vec::new(),
        }
    }

    /// Exponential monomial `base^(var^var_power)`.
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

    /// Returns `true` iff this monomial is constant `1`.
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

    /// Maximum exponential power (`0` if no exponential factor).
    #[must_use]
    pub fn max_exp_power(&self) -> u16 {
        self.exps.iter().map(|e| e.var_power).max().unwrap_or(0)
    }

    /// Returns `true` iff this monomial exceeds `O(n log n)` when all variables collapse to `n`.
    #[must_use]
    pub fn exceeds_n_log_n(&self) -> bool {
        if !self.exps.is_empty() {
            return true;
        }
        let pd = self.total_poly_degree();
        pd > 1 || (pd == 1 && self.total_log_degree() > 1)
    }

    /// Multiplies two canonical monomials (`None` on cap overflow).
    #[must_use]
    pub fn mul(&self, other: &Self) -> Option<Self> {
        let poly = merge_pairs(&self.poly, &other.poly, MAX_POLY_EXP)?;
        let logs = merge_pairs(&self.logs, &other.logs, MAX_LOG_EXP)?;
        let exps = merge_exps(&self.exps, &other.exps)?;
        Some(Self { poly, logs, exps })
    }
}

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

fn merge_pairs(
    a: &[(SizeVar, u16)],
    b: &[(SizeVar, u16)],
    cap: u16,
) -> Option<Vec<(SizeVar, u16)>> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match a[i].0.cmp(&b[j].0) {
            Ordering::Less => {
                out.push(a[i]);
                i += 1;
            }
            Ordering::Greater => {
                out.push(b[j]);
                j += 1;
            }
            Ordering::Equal => {
                let s = a[i].1.checked_add(b[j].1)?;
                if s > cap {
                    return None;
                }
                out.push((a[i].0, s));
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    (out.len() <= MAX_MONO_FACTORS).then_some(out)
}

fn merge_exps(a: &[ExpFactor], b: &[ExpFactor]) -> Option<Vec<ExpFactor>> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match (a[i].var, a[i].var_power).cmp(&(b[j].var, b[j].var_power)) {
            Ordering::Less => {
                out.push(a[i].clone());
                i += 1;
            }
            Ordering::Greater => {
                out.push(b[j].clone());
                j += 1;
            }
            Ordering::Equal => {
                let prod = a[i].base.mul(&b[j].base);
                if prod.bit_len() > MAX_EXP_BASE_BITS {
                    return None;
                }
                out.push(ExpFactor {
                    var: a[i].var,
                    var_power: a[i].var_power,
                    base: prod,
                });
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    (out.len() <= MAX_MONO_FACTORS).then_some(out)
}

/// One positive term `coeff * monomial` in a canonical [`CostExpr`].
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
    /// Strictly descending deduplicated positive sum of monomials.
    Sum(Vec<CostTerm>),
    /// Unbounded top element (`#unbounded`).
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

    /// Single positive rational constant.
    #[must_use]
    pub fn from_rat(r: Rat) -> Self {
        if !r.is_positive() {
            Self::zero()
        } else {
            Self::Sum(vec![CostTerm {
                coeff: r,
                monomial: CostMonomial::one(),
            }])
        }
    }

    /// Linear size variable `1 * v`.
    #[must_use]
    pub fn var(v: SizeVar) -> Self {
        Self::Sum(vec![CostTerm {
            coeff: Rat::one(),
            monomial: CostMonomial::var(v),
        }])
    }

    /// Base-2 logarithm `1 * log2(v)`.
    #[must_use]
    pub fn log_var(v: SizeVar) -> Self {
        Self::Sum(vec![CostTerm {
            coeff: Rat::one(),
            monomial: CostMonomial::log_var(v),
        }])
    }

    /// Exponential `1 * base^(var^var_power)`.
    #[must_use]
    pub fn exp_var(var: SizeVar, base: Int, var_power: u16) -> Self {
        CostMonomial::exp_var(var, base, var_power).map_or(Self::Unbounded, |m| {
            Self::Sum(vec![CostTerm {
                coeff: Rat::one(),
                monomial: m,
            }])
        })
    }

    /// Canonicalizes raw terms (dropping non-positive, merging identical monomials).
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

    /// Returns `true` iff `#unbounded`.
    #[must_use]
    pub const fn is_unbounded(&self) -> bool {
        matches!(self, Self::Unbounded)
    }

    /// Returns `true` iff exact `0`.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        matches!(self, Self::Sum(ts) if ts.is_empty())
    }

    /// Returns `true` iff growth is super-constant.
    #[must_use]
    pub fn is_super_constant(&self) -> bool {
        match self {
            Self::Unbounded => true,
            Self::Sum(ts) => ts.iter().any(|t| !t.monomial.is_const()),
        }
    }

    /// Returns `true` iff any monomial exceeds `O(n log n)` under collapsed size `n`.
    #[must_use]
    pub fn exceeds_n_log_n(&self) -> bool {
        match self {
            Self::Unbounded => true,
            Self::Sum(ts) => ts.iter().any(|t| t.monomial.exceeds_n_log_n()),
        }
    }

    /// Constant floor `u64` of the constant term (used for `W_lb` projection).
    #[must_use]
    pub fn constant_floor_u64(&self) -> u64 {
        let Self::Sum(ts) = self else { return 0 };
        ts.iter()
            .find(|t| t.monomial.is_const())
            .map_or(0, |t| t.coeff.floor().to_u64().unwrap_or(u64::MAX))
    }

    /// Evaluates purely constant expression as ceiling `u64`.
    #[must_use]
    pub fn eval_const_u64(&self) -> Option<u64> {
        let Self::Sum(ts) = self else { return None };
        if ts.is_empty() {
            Some(0)
        } else if ts.len() == 1 && ts[0].monomial.is_const() {
            Some(ts[0].coeff.ceil().to_u64().unwrap_or(u64::MAX))
        } else {
            None
        }
    }
}
