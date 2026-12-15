//! Tiny-TCB first-order symbolic Taylor roundoff and fixed-point quantization
//! error-bound verifier (`R6-03/fptaylor-bounds`, `design/04-05 §4.3, §5`).
//!
//! Strictly iterative (`O(V + E)` forward interval + perturbed radius + reverse
//! VJP sensitivity + sound second-order remainder `R2`), `#![forbid(unsafe_code)]`,
//! over exact/outward-rounded [`zed_num::Rat`] intervals with canonical
//! BLAKE3-addressed [`FpTaylorCert`] replay.

#![forbid(unsafe_code)]

pub mod cert;
mod dyadic;
mod dyadic_iv;
mod elem;
pub mod fixed;
pub mod interval;
pub mod taylor;
mod taylor_ops;

use thiserror::Error;
use zed_num::{FloatFormat, Int, Rat};

pub use self::cert::{
    FPTAYLOR_CERT_HASH_TAG, FpTaylorCert, KIND_FPTAYLOR_CERT, certify_fptaylor, dag_digest,
    decode_fptaylor_cert, encode_fptaylor_cert, fptaylor_cert_digest, verify_fptaylor_cert,
};
pub use self::fixed::{
    FixedNodeSpec, FixedSynthesisPlan, FixedVerifyReport, IntContainer, fixed_container_bits,
    fixed_range, required_int_bits, synthesize_fixed_plan, verify_fixed_dag,
};
pub use self::interval::RatInterval;
pub use self::taylor::{FpTaylorReport, verify_fptaylor_dag};

/// Rounding format and error model for operations in an [`FpTaylorDag`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FpFormat {
    /// Exact real/rational arithmetic (zero rounding error).
    Exact,
    /// IEEE 754 binary16 (`u = 2^-11`, subnormal `eta = 2^-25`).
    F16,
    /// bfloat16 (`u = 2^-8`, subnormal `eta = 2^-134`).
    Bf16,
    /// IEEE 754 binary32 (`u = 2^-24`, subnormal `eta = 2^-150`).
    F32,
    /// IEEE 754 binary64 (`u = 2^-53`, subnormal `eta = 2^-1075`).
    F64,
    /// Extended GPU/CPU floating-point format (`f128`, `tf32`, `f8*`, `f6*`, `f4e2m1`, `e8m0`).
    ExtFloat(FloatFormat),
    /// Fixed-point `Fixed(m, n)` or `UFixed(m, n)` with half-ULP error `2^{-(n+1)}`.
    Fixed(FixedFormat),
}

/// Fixed-point binary Q-format specification (`Fixed(m, n)` / `UFixed(m, n)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FixedFormat {
    /// Integer bits `m` (includes sign bit when `signed == true`, so `m >= 1`).
    pub int_bits: u16,
    /// Fractional bits `n` (scale `2^-n`, ties-to-even shift error `<= 2^{-(n+1)}`).
    pub frac_bits: u16,
    /// `true` for signed `Fixed(m, n)`, `false` for unsigned `UFixed(m, n)`.
    pub signed: bool,
}

impl FixedFormat {
    /// Constructs a signed `Fixed(int_bits, frac_bits)` descriptor.
    #[must_use]
    pub const fn signed(int_bits: u16, frac_bits: u16) -> Self {
        Self {
            int_bits,
            frac_bits,
            signed: true,
        }
    }

    /// Constructs an unsigned `UFixed(int_bits, frac_bits)` descriptor.
    #[must_use]
    pub const fn unsigned(int_bits: u16, frac_bits: u16) -> Self {
        Self {
            int_bits,
            frac_bits,
            signed: false,
        }
    }

    /// Total bit width `m + n`.
    #[must_use]
    pub const fn total_bits(self) -> u16 {
        self.int_bits.saturating_add(self.frac_bits)
    }

    /// Returns `true` when bit widths are valid (`m >= 1` if signed, `m + n in 1..=128`).
    #[must_use]
    pub const fn is_valid(self) -> bool {
        let tot = self.int_bits as u32 + self.frac_bits as u32;
        (!self.signed || self.int_bits >= 1) && tot >= 1 && tot <= 128
    }
}

impl FpFormat {
    /// Returns the negative power-of-two exponent `k` for unit roundoff `u = 2^-k`,
    /// or `None` for exact/fixed formats with zero relative roundoff.
    #[must_use]
    pub const fn unit_roundoff_neg_exp2(self) -> Option<u16> {
        match self {
            Self::F16 => Some(11),
            Self::Bf16 => Some(8),
            Self::F32 => Some(24),
            Self::F64 => Some(53),
            Self::ExtFloat(fmt) => Some(fmt.spec().unit_roundoff_neg_exp2),
            Self::Exact | Self::Fixed(_) => None,
        }
    }

    /// Returns the negative power-of-two exponent `k` for absolute underflow/quantization
    /// error `eta = 2^-k`, or `None` for [`Self::Exact`].
    #[must_use]
    pub const fn abs_error_neg_exp2(self) -> Option<u16> {
        match self {
            Self::Exact => None,
            Self::F16 => Some(25),
            Self::Bf16 => Some(134),
            Self::F32 => Some(150),
            Self::F64 => Some(1075),
            Self::ExtFloat(fmt) => Some(fmt.spec().subnormal_eta_neg_exp2),
            Self::Fixed(f) => Some(f.frac_bits.saturating_add(1)),
        }
    }

    /// Exact rational unit roundoff `u` (`0` for exact and fixed-point formats).
    #[must_use]
    pub fn unit_roundoff(self) -> Rat {
        self.unit_roundoff_neg_exp2()
            .map_or_else(Rat::zero, rat_inv_pow2)
    }

    /// Exact rational absolute underflow/quantization floor `eta`.
    #[must_use]
    pub fn abs_floor(self) -> Rat {
        self.abs_error_neg_exp2()
            .map_or_else(Rat::zero, rat_inv_pow2)
    }
}

/// Exact rational `2^-shift`.
#[must_use]
pub fn rat_inv_pow2(shift: u16) -> Rat {
    Rat::new(Int::one(), Int::pow2(shift)).unwrap_or_default()
}

/// Exact rational `2^shift`.
#[must_use]
pub fn rat_pow2(shift: u16) -> Rat {
    Rat::from_int(Int::pow2(shift))
}

/// Pure arithmetic/elementary operation in an [`FpTaylorDag`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum FpOp {
    /// Bounded real/float input variable `index` with domain enclosure `domain`.
    Input {
        /// Positional input index (`0..input_count`).
        index: u32,
        /// Closed rational input enclosure `[lo, hi]`.
        domain: RatInterval,
    },
    /// Exact rational constant.
    Const(Rat),
    /// Exact unary negation `-a`.
    Neg(u32),
    /// Exact absolute value `|a|`.
    Abs(u32),
    /// Addition `a + b`.
    Add(u32, u32),
    /// Subtraction `a - b`.
    Sub(u32, u32),
    /// Multiplication `a * b`.
    Mul(u32, u32),
    /// Division `a / b` (requires `0 ∉ b`).
    Div(u32, u32),
    /// Single-rounding fused multiply-add `a * b + c`.
    Fma(u32, u32, u32),
    /// Square root `sqrt(a)` (requires `a > 0` for differentiable sensitivity).
    Sqrt(u32),
    /// Exponential `exp(a)`.
    Exp(u32),
    /// Natural logarithm `log(a)` (requires `a > 0`).
    Log(u32),
    /// Sine `sin(a)`.
    Sin(u32),
    /// Cosine `cos(a)`.
    Cos(u32),
}

/// One node in a topologically ordered [`FpTaylorDag`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FpNode {
    /// Operation and operand node indices (every operand index must be `< node_id`).
    pub op: FpOp,
    /// Rounding format applied to this node's result.
    pub format: FpFormat,
    /// Optional extra relative approximation bound (e.g. minimax/LUT `eps_rel`).
    pub extra_rel_err: Option<Rat>,
    /// Optional extra absolute approximation bound (e.g. CORDIC/LUT `eps_abs`).
    pub extra_abs_err: Option<Rat>,
}

impl FpNode {
    /// Constructs a node with standard format rounding and no extra approx error.
    #[must_use]
    pub const fn new(op: FpOp, format: FpFormat) -> Self {
        Self {
            op,
            format,
            extra_rel_err: None,
            extra_abs_err: None,
        }
    }

    /// Attaches an extra relative approximation error bound `eps_rel >= 0`.
    #[must_use]
    pub fn with_extra_rel(mut self, rel: Rat) -> Self {
        self.extra_rel_err = Some(rel);
        self
    }

    /// Attaches an extra absolute approximation error bound `eps_abs >= 0`.
    #[must_use]
    pub fn with_extra_abs(mut self, abs: Rat) -> Self {
        self.extra_abs_err = Some(abs);
        self
    }

    /// Returns `true` when this op is rounding-free in `self.format`.
    ///
    /// `Input`, `Neg`, and `Abs` are rounding-free; `Const(c)` is rounding-free
    /// iff `c` is exactly representable in `self.format` (`Exact`, binary float
    /// mantissa/exponent, or `Fixed(m, n)` binary grid).
    #[must_use]
    pub fn is_rounding_free(&self) -> bool {
        match &self.op {
            FpOp::Input { .. } | FpOp::Abs(_) => true,
            FpOp::Neg(_) => !matches!(self.format, FpFormat::ExtFloat(FloatFormat::E8M0)),
            FpOp::Const(c) => is_exact_const_in_format(c, self.format),
            _ => false,
        }
    }
}

/// Returns `true` iff rational `c` is represented with zero rounding error in `fmt`.
#[must_use]
pub fn is_exact_const_in_format(c: &Rat, fmt: FpFormat) -> bool {
    if matches!(fmt, FpFormat::Exact) {
        return true;
    }
    if matches!(fmt, FpFormat::ExtFloat(FloatFormat::E8M0)) && !c.is_positive() {
        return false;
    }
    if c.is_zero() {
        return true;
    }
    let den = c.den_ref();
    let db = den.bit_len();
    if db > 2049 {
        return false;
    }
    let k = (db - 1) as u16;
    if *den != Int::pow2(k) {
        return false;
    }
    match fmt {
        FpFormat::Fixed(f) => {
            k <= f.frac_bits && fixed_range(f).is_some_and(|r| *c >= r.lo && *c <= r.hi)
        }
        FpFormat::F16 => is_exact_binary_float(c.num_ref(), i64::from(k), 11, -14, 15),
        FpFormat::Bf16 => is_exact_binary_float(c.num_ref(), i64::from(k), 8, -126, 127),
        FpFormat::F32 => is_exact_binary_float(c.num_ref(), i64::from(k), 24, -126, 127),
        FpFormat::F64 => is_exact_binary_float(c.num_ref(), i64::from(k), 53, -1022, 1023),
        FpFormat::ExtFloat(ext) => {
            if c.abs() > ext.max_finite_rat() {
                return false;
            }
            let s = ext.spec();
            is_exact_binary_float(
                c.num_ref(),
                i64::from(k),
                u64::from(s.precision),
                i64::from(s.emin),
                i64::from(s.emax),
            )
        }
        FpFormat::Exact => true,
    }
}

fn is_exact_binary_float(num: &Int, k: i64, prec: u64, e_min: i64, e_max: i64) -> bool {
    let abs_n = num.abs();
    let nb = abs_n.bit_len();
    if nb > 2048 {
        return false;
    }
    let e = (nb as i64 - 1) - k;
    if e > e_max {
        return false;
    }
    let tz = int_trailing_zeros(&abs_n);
    let sig_bits = nb.saturating_sub(tz);
    if e >= e_min {
        sig_bits <= prec
    } else {
        let min_sub_k = (prec as i64 - 1) - e_min;
        k - (tz as i64) <= min_sub_k
    }
}

fn int_trailing_zeros(n: &Int) -> u64 {
    let mut cur = n.clone();
    let two = Int::from(2);
    let mut tz = 0u64;
    while cur.is_positive() {
        let half = cur.div_floor(&two).unwrap_or_default();
        if half.mul(&two) != cur {
            break;
        }
        cur = half;
        tz += 1;
    }
    tz
}

/// Topologically ordered expression DAG for symbolic Taylor error verification.
///
/// The final node (`nodes.len() - 1`) is the verified expression output.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FpTaylorDag {
    /// Topologically ordered nodes (operand indices strictly `< current index`).
    pub nodes: Vec<FpNode>,
}

impl FpTaylorDag {
    /// Constructs an empty DAG.
    #[must_use]
    pub const fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    /// Appends `node` and returns its assigned `u32` node id.
    pub fn push(&mut self, node: FpNode) -> u32 {
        let id = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        self.nodes.push(node);
        id
    }
}

impl Default for FpTaylorDag {
    fn default() -> Self {
        Self::new()
    }
}

/// Requested error budget verified against the proved symbolic Taylor bound.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ErrorBudget {
    /// Absolute error budget `|f_tilde(x) - f(x)| <= abs_err`.
    Abs(Rat),
    /// Relative error budget `|f_tilde(x) - f(x)| <= rel_err * |f(x)|` (requires `0 ∉ f(X)`).
    Rel(Rat),
    /// Simultaneous absolute and relative error budgets.
    Both {
        /// Maximum permitted absolute error.
        abs: Rat,
        /// Maximum permitted relative error.
        rel: Rat,
    },
}

/// Concrete input assignment witnessing a worst-case corner or overflow failure.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WitnessPoint {
    /// Input values ordered by `(input_index, value)`.
    pub inputs: Vec<(u32, Rat)>,
}

/// Errors returned by [`verify_fptaylor_dag`], [`verify_fixed_dag`], and [`verify_fptaylor_cert`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum FpTaylorError {
    /// Expression DAG contains zero nodes.
    #[error("FPTaylor DAG is empty")]
    EmptyDag,
    /// Node `node` references operand `operand >= node` (violates topological order).
    #[error("FPTaylor DAG node {node} has out-of-order operand {operand}")]
    InvalidOperand {
        /// Offending node index.
        node: u32,
        /// Out-of-order operand index.
        operand: u32,
    },
    /// Invalid interval (`lo > hi`) or invalid extra error bound (`< 0`).
    #[error("invalid domain or error parameter at node {node}: {reason}")]
    InvalidParameter {
        /// Node index (or `u32::MAX` for global budget).
        node: u32,
        /// Human-readable reason.
        reason: &'static str,
    },
    /// Division interval contains zero (either exact or under perturbation).
    #[error("division singularity at node {node}: denominator interval crosses zero")]
    DivisionByZero {
        /// Division node index.
        node: u32,
        /// Denominator interval that contained zero.
        interval: RatInterval,
    },
    /// Elementary function domain violation (`sqrt(x)` with `x < 0`, `log(x)` with `x <= 0`, or `exp` overflow).
    #[error("domain violation for `{op}` at node {node}")]
    DomainViolation {
        /// Operation name.
        op: &'static str,
        /// Node index.
        node: u32,
        /// Violating operand interval.
        interval: RatInterval,
    },
    /// Derivative singularity (`sqrt'(0) = inf`, or `relErr` budget when `0 ∈ f(X)`).
    #[error("singularity for `{op}` at node {node}")]
    DerivativeSingularity {
        /// Operation or budget name.
        op: &'static str,
        /// Node index.
        node: u32,
        /// Interval touching the singularity.
        interval: RatInterval,
    },
    /// Proved error bound exceeds the user-declared budget.
    #[error("proved error bound {proved} exceeds budget {budget}")]
    BudgetExceeded {
        /// Proved upper bound (absolute or relative).
        proved: Rat,
        /// Requested budget ceiling.
        budget: Rat,
        /// Concrete corner input witness where sensitivity peaks.
        witness: WitnessPoint,
    },
    /// Fixed-point container overflows at `node`.
    #[error(
        "fixed-point overflow at node {node}: needs {required_int_bits} int bits, declared {declared_int_bits}"
    )]
    FixedOverflow {
        /// Overflowing node index.
        node: u32,
        /// Minimum required integer bits.
        required_int_bits: u16,
        /// Declared integer bits.
        declared_int_bits: u16,
        /// Perturbed value interval at the overflowing node.
        interval: RatInterval,
        /// Concrete worst-case corner input witness.
        witness: WitnessPoint,
    },
    /// Auto-integerization could not fit the requested budget inside `i16..=i128`.
    #[error("cannot synthesize fixed-point container meeting budget {budget}")]
    FixedSynthesisFailed {
        /// Requested absolute error budget.
        budget: Rat,
    },
    /// Certificate replay mismatch (tampered DAG digest, bounds, remainder, or budget).
    #[error("FPTaylor certificate replay failed: {reason}")]
    CertMismatch {
        /// Exact mismatch description.
        reason: &'static str,
    },
}
