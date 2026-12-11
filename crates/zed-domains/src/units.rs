//! Physical, information, and text units algebra (`R6-01a/unit-algebra`,
//! `design/04-type-system-and-verification/04-facets-units-and-security.md §4.1–§4.6, §4.8`).
//!
//! Models physical units as elements of the rational vector space `Q^n` over
//! declared coordinate axes ([`UnitVec`]), paired with an optional interned
//! kind atom ([`SymId`]) and algebraic form ([`UnitForm`]: linear, affine
//! point, or logarithmic) designed so `R6-01a/affine-log` (`units_affine.rs`)
//! layers directly onto the same data model without API changes.

mod def;
pub mod expand;
pub mod infer;
pub mod ops;
pub mod parse;
mod parse_num;
mod prefix;
pub mod prelude;
mod prelude_ext;
pub mod registry;
mod repairs;
pub mod vec;

use thiserror::Error;
use zed_intern::SymId;
use zed_num::{Int, Rat};

pub use expand::{BaseExpansion, UnitResolveResult};
pub use infer::{UnitConstraint, UnitInferSolver, UnitSolution, UnitTerm};
pub use ops::{UnitOp, UnitOpContext, check_unit_cmp, check_unit_op};
pub use parse::{
    ParsedUnitFactor, ParsedUnitLinear, ParsedUnitText, fold_unit_lookalikes, is_valid_unit_name,
    parse_unit_text,
};
pub use prelude::{
    PRELUDE_INFO_SPELLING_COUNT, PRELUDE_PHYSICAL_SPELLING_COUNT, PRELUDE_TOTAL_SPELLING_COUNT,
    PreludeIds, build_prelude_registry, register_prelude_into,
};
pub use registry::{
    PrefixDef, ResolvedUnitDef, SI_IEC_PREFIXES, UnitDeclKind, UnitDef, UnitDefTarget,
    UnitRegistry, UnitSpelling, UnitSpellingTarget, lookup_prefix,
};
pub use vec::UnitVec;

/// Dense identifier for a coordinate axis in `Q^n` (either a `#base` unit, a
/// scaled unit coordinate such as `km`/`kB`/`°`, or an affine point unit).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UnitAxisId(pub u32);

/// Dense identifier for a registered `UnitDef` declaration inside a [`UnitRegistry`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UnitDeclId(pub u32);

/// Dense identifier for a polymorphic unit variable during generic unit inference (`§4.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UnitVarId(pub u32);

/// Logarithmic base for logarithmic units (`§4.12`: `log`, `log2`, `log10`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LogBase {
    /// Natural logarithm `log(u)` (base `e`).
    Natural,
    /// Binary logarithm `log2(u)` (base `2`).
    Base2,
    /// Common logarithm `log10(u)` (base `10`).
    Base10,
}

/// Algebraic form of a resolved [`Unit`] (`§4.1`, `§4.10`, `§4.12`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnitForm {
    /// Standard linear unit in `Q^n`.
    Linear,
    /// Affine point unit (`offset != 0`, e.g. `°C` with offset `273.15 K`).
    Point {
        /// Point unit's own axis identifier in the registry.
        axis: UnitAxisId,
        /// Exact additive offset relative to the underlying linear unit.
        offset: Rat,
    },
    /// Logarithmic unit `log_b(u)` where `u != 1` is stored in [`Unit::vec`].
    Log {
        /// Logarithm base (`e`, `2`, or `10`).
        base: LogBase,
    },
}

/// Canonical resolved unit value (`§4.1`, `§4.8`, `§4.10`, `§4.12`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Unit {
    /// Sparse sorted non-zero rational exponent vector over declared coordinates.
    pub vec: UnitVec,
    /// Optional interned semantic kind atom (`#torque`, `#activity`, `#ratio`, ...).
    pub kind: Option<SymId>,
    /// Algebraic form (linear, affine point, or logarithmic).
    pub form: UnitForm,
}

impl Unit {
    /// Dimensionless unit `1` with no kind (`0 in Q^n`).
    #[must_use]
    pub const fn one() -> Self {
        Self {
            vec: UnitVec::one(),
            kind: None,
            form: UnitForm::Linear,
        }
    }

    /// Creates a linear unit with the given exponent vector and optional kind.
    #[must_use]
    pub const fn linear(vec: UnitVec, kind: Option<SymId>) -> Self {
        Self {
            vec,
            kind,
            form: UnitForm::Linear,
        }
    }

    /// Creates a linear single-axis unit `axis^1` with optional kind.
    #[must_use]
    pub fn axis(axis: UnitAxisId, kind: Option<SymId>) -> Self {
        Self {
            vec: UnitVec::from_axis(axis),
            kind,
            form: UnitForm::Linear,
        }
    }

    /// Creates an affine point unit (`§4.10`).
    #[must_use]
    pub fn point(axis: UnitAxisId, offset: Rat, kind: Option<SymId>) -> Self {
        Self {
            vec: UnitVec::from_axis(axis),
            kind,
            form: UnitForm::Point { axis, offset },
        }
    }

    /// Creates a logarithmic unit `log_base(vec)`, normalizing `log_b(1)` to `1` (`§4.12`).
    #[must_use]
    pub fn log(base: LogBase, vec: UnitVec) -> Self {
        if vec.is_one() {
            Self::one()
        } else {
            Self {
                vec,
                kind: None,
                form: UnitForm::Log { base },
            }
        }
    }

    /// Returns `true` iff this unit is dimensionless `1` with no kind and linear form.
    #[must_use]
    pub fn is_dimensionless_unkinded(&self) -> bool {
        self.form == UnitForm::Linear && self.vec.is_one() && self.kind.is_none()
    }

    /// Returns `true` iff this unit has [`UnitForm::Linear`].
    #[must_use]
    pub fn is_linear(&self) -> bool {
        self.form == UnitForm::Linear
    }

    /// Returns `true` iff this unit has [`UnitForm::Point`].
    #[must_use]
    pub fn is_point(&self) -> bool {
        matches!(self.form, UnitForm::Point { .. })
    }

    /// Returns `true` iff this unit has [`UnitForm::Log`].
    #[must_use]
    pub fn is_log(&self) -> bool {
        matches!(self.form, UnitForm::Log { .. })
    }
}

/// Unit paired with the `§4.6` one-bit `assumedUnits(u)` assumption flag.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GradedUnit {
    /// Underlying resolved unit.
    pub unit: Unit,
    /// `true` when declared via `assumedUnits(u)` (`§4.6`), `false` for strict `units(u)`.
    pub assumed: bool,
}

impl GradedUnit {
    /// Strict `units(u)` annotation (`assumed = false`).
    #[must_use]
    pub const fn strict(unit: Unit) -> Self {
        Self {
            unit,
            assumed: false,
        }
    }

    /// `assumedUnits(u)` annotation (`assumed = true`).
    #[must_use]
    pub const fn assumed(unit: Unit) -> Self {
        Self {
            unit,
            assumed: true,
        }
    }
}

/// Typed error enum for unit parsing, registration, expansion, algebra, and inference.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum UnitError {
    /// Malformed `UnitText` grammar with optional closed repair suggestions (`§4.2`).
    #[error("invalid unit text `{input}`: {reason}")]
    ParseError {
        /// Original unit text.
        input: String,
        /// Human-readable reason.
        reason: String,
        /// Closed deterministic repair suggestions (e.g. `J/(kg K)`, `m^(3/2)`, `m/s`, `log(m)`, `K`).
        repairs: Vec<String>,
    },
    /// Unit name not declared in the active [`UnitRegistry`] (`§4.3`–`§4.6`).
    #[error("undeclared unit `{name}`")]
    UndeclaredUnit {
        /// Undeclared unit spelling.
        name: String,
        /// Closed deterministic repair suggestions (e.g. `m^2`, `Mbit`/`MB`, `kB`/`KiB`, `char16`/`codepoint`).
        repairs: Vec<String>,
    },
    /// `UnitDef` violates `law positive(): factor > 0r` (`§4.3`).
    #[error("unit `{name}` has non-positive scale factor `{factor}`")]
    NonPositiveFactor {
        /// Declaration name.
        name: String,
        /// Invalid factor.
        factor: Rat,
    },
    /// `UnitDef` violates `law baseIsOne()` (`§4.3`).
    #[error("base unit `{name}` must have factor 1, piPower 0, and offset 0")]
    BaseNotUnitScale {
        /// Declaration name.
        name: String,
    },
    /// `UnitDef` violates `law pointUnprefixed()` (`§4.3`).
    #[error("point unit `{name}` with non-zero offset cannot declare prefixes")]
    PointUnitHasPrefixes {
        /// Declaration name.
        name: String,
    },
    /// `UnitDef` declared an unknown prefix outside the normative SI/IEC table (`§4.4`).
    #[error("unit `{name}` references unknown prefix `{prefix}`")]
    UnknownPrefix {
        /// Declaration name.
        name: String,
        /// Unknown prefix symbol.
        prefix: String,
    },
    /// `UnitDef` or `UnitSpelling` uses a string that fails the `UnitName` grammar (`§4.2`).
    #[error("invalid unit name `{name}` in declaration `{decl}`")]
    InvalidUnitName {
        /// Enclosing declaration name.
        decl: String,
        /// Invalid unit name.
        name: String,
    },
    /// Conflicting redeclaration of a `UnitDef` or `UnitSpelling` (`§4.3`).
    #[error("conflicting unit declaration for `{name}`")]
    ConflictingDeclaration {
        /// Conflicting declaration name.
        name: String,
    },
    /// Two distinct unit meanings collide on the same spelling or Unicode lookalike (`§4.4`).
    #[error("spelling `{spelling}` collides between `{first}` and `{second}`")]
    SpellingCollision {
        /// Colliding spelling (or folded lookalike spelling).
        spelling: String,
        /// First declaration name.
        first: String,
        /// Second declaration name.
        second: String,
    },
    /// Cyclic alias chain detected during memoized DFS expansion (`§4.3`).
    #[error("cyclic unit alias definition: {}", cycle.join(" -> "))]
    AliasCycle {
        /// Every declaration on the cycle in traversal order (closing on the repeated head).
        cycle: Vec<String>,
    },
    /// Point unit used inside a compound product, power, or logarithmic unit (`§4.10`, `§4.12`).
    #[error("point unit `{name}` cannot appear in a compound, power, or logarithmic unit")]
    PointUnitInCompound {
        /// Offending point unit spelling.
        name: String,
    },
    /// Logarithmic unit used inside a compound product, power, scaled/point declaration, or nested `log(...)` (`§4.12`).
    #[error(
        "logarithmic unit `{name}` cannot appear in a compound, power, scaled/point, or nested logarithmic unit"
    )]
    LogUnitInCompound {
        /// Offending logarithmic unit spelling.
        name: String,
    },
    /// Conflicting or duplicate kind atom on one `UnitText` (`§4.2`, `§4.8`).
    #[error("unit text specifies conflicting kinds")]
    ConflictingKinds,
    /// Operator transfer rule violation (`§4.1`, `§4.8`, `§4.10`, `§4.11`, `§4.12`).
    #[error("unit operation `{op}` rejected: {reason}")]
    InvalidOp {
        /// Operator name.
        op: &'static str,
        /// Concrete reason.
        reason: String,
    },
    /// Unsatisfiable linear unit constraint system during Gaussian elimination (`§4.1`).
    #[error("unsatisfiable unit constraints (conflicting axes: {mismatch_axes:?})")]
    DimensionMismatch {
        /// Non-zero residual exponent vector showing exact conflicting axes (`0 = mismatch`).
        mismatch: UnitVec,
        /// Axis IDs present in `mismatch` for quick diagnostics.
        mismatch_axes: Vec<UnitAxisId>,
        /// Index of the constraint row where inconsistency emerged.
        constraint_index: usize,
    },
    /// Negative or unsupported constant count (e.g. negative length in `ProdReduce`).
    #[error("invalid constant length `{len}` for product reduction")]
    InvalidReduceLen {
        /// Offending length.
        len: Int,
    },
}
