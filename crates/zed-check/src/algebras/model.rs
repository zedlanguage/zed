//! Core division-algebra types and exact [`AlgebraFlags`] truth table
//! (`design/04-05 §8.1`).

#![forbid(unsafe_code)]

use zed_domains::units::Unit;
use zed_intern::Interner;

use crate::unit_check::UnitCheckEnv;

/// Real scalar numeric carrier underlying a Hurwitz normed division algebra (`§8.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScalarCarrier {
    /// Arbitrary-precision exact integer ring (`int`).
    Int,
    /// Arbitrary-precision exact rational field (`rat`).
    Rat,
    /// IEEE 754 binary16 float (`f16`).
    F16,
    /// Brain floating-point 16-bit (`bf16`).
    Bf16,
    /// IEEE 754 binary32 float (`f32`).
    F32,
    /// IEEE 754 binary64 float (`f64`).
    F64,
}

impl ScalarCarrier {
    /// Returns `true` iff algebraic ring laws hold with zero rounding (`int` or `rat`).
    #[must_use]
    pub const fn is_exact(self) -> bool {
        matches!(self, Self::Int | Self::Rat)
    }

    /// Returns `true` iff this carrier is an IEEE / binary floating-point format.
    #[must_use]
    pub const fn is_float(self) -> bool {
        !self.is_exact()
    }

    /// Returns `true` iff multiplicative inverses and `/` are supported (`rat` or float).
    #[must_use]
    pub const fn supports_exact_div(self) -> bool {
        !matches!(self, Self::Int)
    }

    /// Parses a Zed primitive numeric type name into a [`ScalarCarrier`].
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "int" | "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" => Some(Self::Int),
            "rat" => Some(Self::Rat),
            "f16" => Some(Self::F16),
            "bf16" => Some(Self::Bf16),
            "f32" => Some(Self::F32),
            "f64" => Some(Self::F64),
            _ => None,
        }
    }

    /// Canonical Zed surface name of this carrier.
    #[must_use]
    pub const fn display_name(self) -> &'static str {
        match self {
            Self::Int => "int",
            Self::Rat => "rat",
            Self::F16 => "f16",
            Self::Bf16 => "bf16",
            Self::F32 => "f32",
            Self::F64 => "f64",
        }
    }
}

/// The four Hurwitz normed division algebras (`R -> C -> H -> O`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DivisionAlgebraKind {
    /// Dimension 1 (`T`, Cayley–Dickson rank 0).
    Real = 0,
    /// Dimension 2 (`complex(T)`, Cayley–Dickson rank 1).
    Complex = 1,
    /// Dimension 4 (`quat(T)`, Cayley–Dickson rank 2).
    Quat = 2,
    /// Dimension 8 (`oct(T)`, Cayley–Dickson rank 3).
    Oct = 3,
}

impl DivisionAlgebraKind {
    /// Real vector-space dimension (`1`, `2`, `4`, or `8`).
    #[must_use]
    pub const fn dimension(self) -> u8 {
        match self {
            Self::Real => 1,
            Self::Complex => 2,
            Self::Quat => 4,
            Self::Oct => 8,
        }
    }

    /// Imaginary part dimension (`0`, `1`, `3`, or `7`).
    #[must_use]
    pub const fn imag_dim(self) -> u8 {
        self.dimension() - 1
    }

    /// Cayley–Dickson doubling depth (`0`, `1`, `2`, or `3`).
    #[must_use]
    pub const fn cayley_dickson_rank(self) -> u8 {
        self as u8
    }

    /// Canonical Zed surface name for this algebra kind.
    #[must_use]
    pub const fn display_name(self) -> &'static str {
        match self {
            Self::Real => "real",
            Self::Complex => "complex",
            Self::Quat => "quat",
            Self::Oct => "oct",
        }
    }
}

/// Fully resolved division-algebra type paired with its scalar carrier and
/// optional whole-algebra physical unit (`complex(f64) with units("V")`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlgebraType {
    /// Hurwitz division algebra kind (`Real`, `Complex`, `Quat`, or `Oct`).
    pub kind: DivisionAlgebraKind,
    /// Underlying real numeric carrier (`int`, `rat`, `f16`, `bf16`, `f32`, `f64`).
    pub carrier: ScalarCarrier,
    /// Optional physical unit grading all components identically (`§8.1`).
    pub unit: Option<Unit>,
}

impl AlgebraType {
    /// Constructs a unitless real scalar type `T`.
    #[must_use]
    pub const fn real(carrier: ScalarCarrier) -> Self {
        Self {
            kind: DivisionAlgebraKind::Real,
            carrier,
            unit: None,
        }
    }

    /// Constructs a unitless `complex(T)` type.
    #[must_use]
    pub const fn complex(carrier: ScalarCarrier) -> Self {
        Self {
            kind: DivisionAlgebraKind::Complex,
            carrier,
            unit: None,
        }
    }

    /// Constructs a unitless `quat(T)` type.
    #[must_use]
    pub const fn quat(carrier: ScalarCarrier) -> Self {
        Self {
            kind: DivisionAlgebraKind::Quat,
            carrier,
            unit: None,
        }
    }

    /// Constructs a unitless `oct(T)` type.
    #[must_use]
    pub const fn oct(carrier: ScalarCarrier) -> Self {
        Self {
            kind: DivisionAlgebraKind::Oct,
            carrier,
            unit: None,
        }
    }

    /// Attaches an optional physical unit (normalizing dimensionless unkinded `1` to `None`).
    #[must_use]
    pub fn with_unit(mut self, unit: Option<Unit>) -> Self {
        self.unit = unit.filter(|u| !u.is_dimensionless_unkinded());
        self
    }

    /// Returns the exact [`AlgebraFlags`] characterizing this algebra and carrier.
    #[must_use]
    pub const fn flags(&self) -> AlgebraFlags {
        algebra_flags(self.kind, self.carrier)
    }

    /// Formats this algebra type for diagnostics (including its unit when present).
    #[must_use]
    pub fn format_type(&self, env: &UnitCheckEnv, interner: &Interner) -> String {
        let base = match self.kind {
            DivisionAlgebraKind::Real => self.carrier.display_name().to_owned(),
            DivisionAlgebraKind::Complex => format!("complex({})", self.carrier.display_name()),
            DivisionAlgebraKind::Quat => format!("quat({})", self.carrier.display_name()),
            DivisionAlgebraKind::Oct => format!("oct({})", self.carrier.display_name()),
        };
        match &self.unit {
            None => base,
            Some(u) => format!(
                "{base} with units(\"{}\")",
                env.format_unit_diag(u, interner)
            ),
        }
    }
}

/// Exact algebraic property flags for a Hurwitz normed division algebra over a
/// specific [`ScalarCarrier`] (`design/04-05 §8.1`).
///
/// `exact_ring_laws` is strictly `false` on IEEE floating-point carriers so
/// floating-point reassociation is **never** licensed without explicit opt-in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AlgebraFlags {
    /// Addition is commutative (`a + b == b + a`).
    pub add_comm: bool,
    /// Addition is algebraically associative (rewrite-licensed only when `exact_ring_laws`).
    pub add_assoc: bool,
    /// Multiplication is commutative (`true` on `Real` and `Complex`; `false` on `Quat` and `Oct`).
    pub mul_comm: bool,
    /// Multiplication is associative (`true` on `Real`, `Complex`, `Quat`; `false` on `Oct`).
    pub mul_assoc: bool,
    /// Algebra is alternative (`(x*x)*y == x*(x*y)` and `(y*x)*x == y*(x*x)`; `true` on all four).
    pub alternative: bool,
    /// Algebra is power-associative (`x^n` well-defined for all integers; `true` on all four).
    pub power_assoc: bool,
    /// Two-sided `/` operator is defined (`true` on `Real`/`Complex` over `rat`/float; `false` on
    /// `Quat`/`Oct`/`int`).
    pub has_div: bool,
    /// Algebra forms a commutative field over `rat`/float (`Real`, `Complex`).
    pub is_field: bool,
    /// Algebra forms a non-commutative skew field over `rat`/float (`Quat`).
    pub is_skew_field: bool,
    /// Ring/field laws hold exactly without rounding (`true` on `int`/`rat`; strictly `false` on
    /// IEEE floats).
    pub exact_ring_laws: bool,
}

impl AlgebraFlags {
    /// Returns `true` iff additive reassociation `(a + b) + c -> a + (b + c)` is licensed.
    #[must_use]
    pub const fn licenses_add_reassociation(self, opt_in_reals: bool) -> bool {
        self.add_assoc && (self.exact_ring_laws || opt_in_reals)
    }

    /// Returns `true` iff multiplicative reassociation `(a * b) * c -> a * (b * c)` is licensed.
    #[must_use]
    pub const fn licenses_mul_reassociation(self, opt_in_reals: bool) -> bool {
        self.mul_assoc && (self.exact_ring_laws || opt_in_reals)
    }

    /// Returns `true` iff multiplicative commutation `a * b -> b * a` is licensed.
    #[must_use]
    pub const fn licenses_mul_commutation(self, opt_in_reals: bool) -> bool {
        self.mul_comm && (self.exact_ring_laws || opt_in_reals)
    }

    /// Returns `true` iff `>< (*)` is associative yet non-commutative and must read level `order` (`Quat`).
    #[must_use]
    pub const fn requires_ordered_mul_reduction(self) -> bool {
        self.mul_assoc && !self.mul_comm
    }

    /// Returns `true` iff `>< (*)` must be statically rejected in favor of `foldl`/`foldr` (`Oct`).
    #[must_use]
    pub const fn rejects_unordered_mul_reduction(self) -> bool {
        !self.mul_assoc
    }
}

/// Computes the exact [`AlgebraFlags`] for `(kind, carrier)` (`design/04-05 §8.1`).
#[must_use]
pub const fn algebra_flags(kind: DivisionAlgebraKind, carrier: ScalarCarrier) -> AlgebraFlags {
    let exact_ring_laws = carrier.is_exact();
    let supports_div = carrier.supports_exact_div();
    let mul_comm = matches!(
        kind,
        DivisionAlgebraKind::Real | DivisionAlgebraKind::Complex
    );
    let mul_assoc = !matches!(kind, DivisionAlgebraKind::Oct);
    let has_div = mul_comm && supports_div;
    AlgebraFlags {
        add_comm: true,
        add_assoc: true,
        mul_comm,
        mul_assoc,
        alternative: true,
        power_assoc: true,
        has_div,
        is_field: has_div,
        is_skew_field: matches!(kind, DivisionAlgebraKind::Quat) && supports_div,
        exact_ring_laws,
    }
}

/// Binary arithmetic operations checked on division algebras.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AlgebraBinOp {
    /// Addition (`+`).
    Add,
    /// Subtraction (`-`).
    Sub,
    /// Multiplication (`*`).
    Mul,
    /// Division (`/`).
    Div,
    /// Integer power (`^ n`, power-associative across all four Hurwitz algebras).
    PowInt(i64),
}

/// Unary operations checked on division algebras.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AlgebraUnaryOp {
    /// Unary negation (`-x`).
    Neg,
    /// Cayley–Dickson conjugate (`conj(x)`).
    Conj,
    /// Real part extraction (`re(x)`).
    Re,
    /// Imaginary part extraction (`im(x)`).
    Im,
    /// Norm magnitude (`abs(x)` on float carriers).
    Abs,
    /// Squared norm (`normSq(x)`, exact on `int`/`rat`).
    NormSq,
    /// Multiplicative inverse (`inv(x) = conj(x) / normSq(x)`).
    Inv,
}

/// Reduction / fold form being checked for algebraic ordering laws.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReductionKind {
    /// Order-independent reduction (`><`).
    UnorderedReduce,
    /// Explicit left-associative fold (`foldl`).
    OrderedFoldL,
    /// Explicit right-associative fold (`foldr`).
    OrderedFoldR,
}

/// Binary combiner operator used in a reduction or fold.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReductionOp {
    /// Additive combiner (`+`).
    Add,
    /// Multiplicative combiner (`*`).
    Mul,
}

/// Static ordering and parallelization verdict for a reduction over a division algebra.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReductionDecision {
    /// Both commutative and associative under exact arithmetic (unconstrained reduction order).
    CommutativeAssociative,
    /// Associative but non-commutative (`quat` `>< (*)`): valid, reads level `order`.
    OrderedAssociativeReadsLevelOrder,
    /// Must preserve strict sequential left-to-right or right-to-left evaluation order.
    SequentialFoldOnly,
}
