//! Scalar descriptors, `@approx` error budgets, static domains, and kernel
//! family enums for `R7-02b/approx-math`.

#![forbid(unsafe_code)]

use super::model::ApproxMathError;

/// Canonical BLAKE3 domain tag for [`super::ApproxMathPlan::plan_digest`].
pub const APPROX_MATH_PLAN_DOMAIN: &str = "zed.codegen.approx_math_plan.v1";

/// IEEE floating-point scalar carrier for vectorized `@approx` math lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ApproxFloatKind {
    /// IEEE 754 binary64 (`f64`, `F64X2`, `u = 2^-53`).
    F64,
    /// IEEE 754 binary32 (`f32`, `F32X4`, `u = 2^-24`).
    F32,
}

impl ApproxFloatKind {
    /// Unit roundoff `u` (`2^-53` for `f64`, `2^-24` for `f32`).
    #[inline]
    #[must_use]
    pub const fn unit_roundoff(self) -> f64 {
        match self {
            Self::F64 => 1.110_223_024_625_156_5e-16,
            Self::F32 => 5.960_464_477_539_063e-8,
        }
    }

    /// Number of SIMD lanes in a 128-bit Cranelift vector register (`2` or `4`).
    #[inline]
    #[must_use]
    pub const fn lanes_128(self) -> i64 {
        match self {
            Self::F64 => 2,
            Self::F32 => 4,
        }
    }

    /// Shift amount for element byte addressing (`3` for `f64`, `2` for `f32`).
    #[inline]
    #[must_use]
    pub const fn log2_bytes(self) -> i64 {
        match self {
            Self::F64 => 3,
            Self::F32 => 2,
        }
    }

    /// Canonical byte discriminant for BLAKE3 plan hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::F64 => 1,
            Self::F32 => 2,
        }
    }
}

/// User-declared `@approx` error budget (`design/04-05 §4`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ApproxBudget {
    /// Maximum absolute error bound `|f(x) - f_hat(x)| <= abs`.
    Abs(f64),
    /// Maximum relative error bound `|f(x) - f_hat(x)| / |f(x)| <= rel`.
    Rel(f64),
    /// Simultaneous absolute and relative error bounds.
    Both {
        /// Maximum absolute error bound.
        abs: f64,
        /// Maximum relative error bound.
        rel: f64,
    },
}

impl ApproxBudget {
    /// Validates that every bound component is finite, strictly positive, and
    /// at least the carrier unit roundoff `u` (`2^-53` or `2^-24`).
    pub fn validate(self, float_kind: ApproxFloatKind) -> Result<(), ApproxMathError> {
        let u = float_kind.unit_roundoff();
        let check = |val: f64| -> Result<(), ApproxMathError> {
            if !val.is_finite() || val <= 0.0 {
                return Err(ApproxMathError::InvalidBudget { value: val });
            }
            if val < u {
                return Err(ApproxMathError::BudgetBelowUnitRoundoff {
                    float_kind,
                    budget: val,
                    unit_roundoff: u,
                });
            }
            Ok(())
        };
        match self {
            Self::Abs(a) => check(a),
            Self::Rel(r) => check(r),
            Self::Both { abs, rel } => {
                check(abs)?;
                check(rel)
            }
        }
    }

    /// Returns `true` iff proved `(abs_err, rel_err)` satisfies every bound in `self`.
    #[must_use]
    pub fn is_satisfied(self, abs_err: f64, rel_err: f64) -> bool {
        match self {
            Self::Abs(a) => abs_err.is_finite() && abs_err <= a,
            Self::Rel(r) => rel_err.is_finite() && rel_err <= r,
            Self::Both { abs, rel } => {
                abs_err.is_finite() && rel_err.is_finite() && abs_err <= abs && rel_err <= rel
            }
        }
    }

    /// Returns the absolute budget when `self` constrains absolute error.
    #[must_use]
    pub const fn abs_limit(self) -> Option<f64> {
        match self {
            Self::Abs(a) | Self::Both { abs: a, .. } => Some(a),
            Self::Rel(_) => None,
        }
    }

    /// Returns the relative budget when `self` constrains relative error.
    #[must_use]
    pub const fn rel_limit(self) -> Option<f64> {
        match self {
            Self::Rel(r) | Self::Both { rel: r, .. } => Some(r),
            Self::Abs(_) => None,
        }
    }
}

/// Static closed finite input interval `[lo, hi]` for `@approx` synthesis.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ApproxDomain {
    /// Lower endpoint (finite, `<= hi`).
    pub lo: f64,
    /// Upper endpoint (finite, `>= lo`).
    pub hi: f64,
}

impl ApproxDomain {
    /// Constructs a validated finite domain `[lo, hi]` with `lo <= hi`.
    pub fn new(lo: f64, hi: f64) -> Result<Self, ApproxMathError> {
        if !lo.is_finite() || !hi.is_finite() || lo > hi {
            return Err(ApproxMathError::InvalidDomain { lo, hi });
        }
        Ok(Self { lo, hi })
    }
}

/// Elementary functions supported by Remez minimax polynomials and PWL LUTs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RemezFuncKind {
    /// Natural exponential `exp(x)`.
    Exp,
    /// Trigonometric sine `sin(x)`.
    Sin,
    /// Trigonometric cosine `cos(x)`.
    Cos,
    /// Hyperbolic tangent `tanh(x)`.
    Tanh,
    /// Logistic sigmoid `1 / (1 + exp(-x))`.
    Sigmoid,
    /// Exact Gaussian Error Linear Unit `0.5 * x * (1 + erf(x / sqrt(2)))`.
    Gelu,
}

impl RemezFuncKind {
    /// Complete list of all 6 supported elementary functions.
    pub const ALL: [Self; 6] = [
        Self::Exp,
        Self::Sin,
        Self::Cos,
        Self::Tanh,
        Self::Sigmoid,
        Self::Gelu,
    ];

    /// Primary reduced interval `[lo, hi]` where range reduction can be elided.
    #[must_use]
    pub const fn primary_domain(self) -> (f64, f64) {
        match self {
            Self::Exp => (-0.346_573_590_279_972_64, 0.346_573_590_279_972_64),
            Self::Sin | Self::Cos => (-core::f64::consts::FRAC_PI_4, core::f64::consts::FRAC_PI_4),
            Self::Tanh | Self::Sigmoid | Self::Gelu => (-1.0, 1.0),
        }
    }

    /// Returns `true` iff `domain` lies completely inside `primary_domain()`.
    #[must_use]
    pub fn fits_primary_domain(self, domain: ApproxDomain) -> bool {
        let (p_lo, p_hi) = self.primary_domain();
        domain.lo >= p_lo && domain.hi <= p_hi
    }

    /// Canonical byte discriminant for BLAKE3 plan hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Exp => 1,
            Self::Sin => 2,
            Self::Cos => 3,
            Self::Tanh => 4,
            Self::Sigmoid => 5,
            Self::Gelu => 6,
        }
    }
}

/// Polynomial evaluation schedule lowered into Cranelift SIMD IR.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PolyEvalScheme {
    /// Serial Horner's rule (`c_0 + x*(c_1 + x*(...))`).
    Horner,
    /// Parallel tree Estrin's scheme (`(c_0 + c_1*x) + x^2*(c_2 + c_3*x) + ...`).
    Estrin,
}

impl PolyEvalScheme {
    /// Canonical byte discriminant for BLAKE3 plan hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Horner => 1,
            Self::Estrin => 2,
        }
    }
}

/// Specification bundling the parameters for Remez minimax polynomial selection.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RemezSpec {
    /// Target elementary function.
    pub func: RemezFuncKind,
    /// IEEE floating-point carrier (`F64` or `F32`).
    pub float_kind: ApproxFloatKind,
    /// Static closed finite input interval `[lo, hi]`.
    pub domain: ApproxDomain,
    /// User-declared `@approx` error budget (`>= u`).
    pub budget: ApproxBudget,
    /// Polynomial evaluation schedule (`Horner` or `Estrin`).
    pub scheme: PolyEvalScheme,
}

/// Hardware seed + Newton–Raphson refinement function family.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NewtonFuncKind {
    /// Reciprocal `1 / x`.
    Rcp,
    /// Reciprocal square root `1 / sqrt(x)`.
    Rsqrt,
    /// Square root `sqrt(x)` (`x * rsqrt(x)` when refined, native `sqrt` on exact fallback).
    Sqrt,
}

impl NewtonFuncKind {
    /// Canonical byte discriminant for BLAKE3 plan hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Rcp => 1,
            Self::Rsqrt => 2,
            Self::Sqrt => 3,
        }
    }
}

/// Selected Newton–Raphson refinement strategy satisfying an `@approx` budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NewtonStrategy {
    /// Fast initial seed followed by `iterations` (`0`, `1`, or `2`) Newton–Raphson steps.
    Refined {
        /// Number of Newton–Raphson refinement steps (`0..=2`).
        iterations: u8,
    },
    /// Exact native IEEE `fdiv` / `sqrt` fallback when `@approx` budget is tighter than 2 NR steps.
    ExactIeeeFallback,
}

/// Native Cranelift bilinear multiplication kernel variants.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BilinearKernelKind {
    /// Gauss complex 3-mul (`i64`, 2 inputs -> 2 outputs per item, 3 scalar `imul`).
    GaussComplexI64,
    /// de Groote / Howell–Lafon quaternion 8-mul (`i64`, 4 inputs -> 4 outputs, exact `>> 1`, 8 `imul`).
    DeGrooteQuatI64,
    /// Karatsuba 2-limb 3-mul (`i64`, 2 inputs -> 3 outputs per item, 3 `imul`).
    Karatsuba2LimbI64,
    /// Strassen–Winograd 2x2 7-mul (`i64`, 4+4 inputs -> 4 outputs per item, 7 `imul`).
    StrassenWinograd2x2I64,
    /// `@approx` Strassen–Winograd 2x2 7-mul (`f64`, 4+4 inputs -> 4 outputs per item, 7 `fmul`).
    StrassenWinograd2x2F64,
    /// `@approx` Strassen–Winograd 2x2 7-mul (`f32`, 4+4 inputs -> 4 outputs per item, 7 `fmul`).
    StrassenWinograd2x2F32,
}

impl BilinearKernelKind {
    /// Returns the float carrier for floating-point bilinear kernels, or `None` for exact `i64`.
    #[inline]
    #[must_use]
    pub const fn float_kind(self) -> Option<ApproxFloatKind> {
        match self {
            Self::StrassenWinograd2x2F64 => Some(ApproxFloatKind::F64),
            Self::StrassenWinograd2x2F32 => Some(ApproxFloatKind::F32),
            Self::GaussComplexI64
            | Self::DeGrooteQuatI64
            | Self::Karatsuba2LimbI64
            | Self::StrassenWinograd2x2I64 => None,
        }
    }

    /// Number of scalar/block multiplications per item (`3`, `7`, or `8`).
    #[inline]
    #[must_use]
    pub const fn mul_count(self) -> usize {
        match self {
            Self::GaussComplexI64 | Self::Karatsuba2LimbI64 => 3,
            Self::StrassenWinograd2x2I64
            | Self::StrassenWinograd2x2F64
            | Self::StrassenWinograd2x2F32 => 7,
            Self::DeGrooteQuatI64 => 8,
        }
    }

    /// Number of elements consumed from each input slice (`a`, `b`) per batch item.
    #[inline]
    #[must_use]
    pub const fn in_stride(self) -> usize {
        match self {
            Self::GaussComplexI64 | Self::Karatsuba2LimbI64 => 2,
            Self::DeGrooteQuatI64
            | Self::StrassenWinograd2x2I64
            | Self::StrassenWinograd2x2F64
            | Self::StrassenWinograd2x2F32 => 4,
        }
    }

    /// Number of elements written to output slice `out` per batch item.
    #[inline]
    #[must_use]
    pub const fn out_stride(self) -> usize {
        match self {
            Self::GaussComplexI64 => 2,
            Self::Karatsuba2LimbI64 => 3,
            Self::DeGrooteQuatI64
            | Self::StrassenWinograd2x2I64
            | Self::StrassenWinograd2x2F64
            | Self::StrassenWinograd2x2F32 => 4,
        }
    }

    /// Canonical byte discriminant for BLAKE3 plan hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::GaussComplexI64 => 1,
            Self::DeGrooteQuatI64 => 2,
            Self::Karatsuba2LimbI64 => 3,
            Self::StrassenWinograd2x2I64 => 4,
            Self::StrassenWinograd2x2F64 => 5,
            Self::StrassenWinograd2x2F32 => 6,
        }
    }
}
