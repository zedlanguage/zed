//! Explicit edge facts carried on every [`crate::ValueId`] in canonical ZIR.
//!
//! Every value edge carries an [`EdgeFact`] storing its static [`ZirType`],
//! optional [`DomainSummary`], [`AliasClass`], [`Purity`], [`CostHint`], and
//! optional content-addressed [`FactAddress`].

use zed_hash::Digest;
use zed_intern::SymId;
use zed_num::Int;

use crate::ir::RegionId;

/// Static type attached to a ZIR value edge.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum ZirType {
    /// Unspecified or polymorphic type (`_`).
    #[default]
    Unknown,
    /// Unit value (`()`).
    Unit,
    /// Boolean (`bool`).
    Bool,
    /// Arbitrary-precision exact integer (`int`).
    Int,
    /// Arbitrary-precision exact rational (`rat`).
    Rat,
    /// Canonical IEEE 754 binary64 float (`f64`).
    F64,
    /// Canonical IEEE 754 binary32 float (`f32`).
    F32,
    /// UTF-8 string (`Utf8String`).
    Str,
    /// Raw byte sequence (`Bytes`).
    Bytes,
    /// Failure or tag atom (`#_` when `None`, `#name` when `Some`).
    Atom(Option<SymId>),
    /// Linear state token ordering operations on a named port.
    State(SymId),
    /// Positional tuple of element types.
    Tuple(Vec<ZirType>),
    /// Homogeneous array of elements.
    Array(Box<ZirType>),
    /// Function/closure signature `(params) -> (results)`.
    Function {
        /// Parameter types.
        params: Vec<ZirType>,
        /// Result types.
        results: Vec<ZirType>,
    },
    /// Set-theoretic union type (e.g. `int | #divByZero`).
    Union(Vec<ZirType>),
}

/// Exact closed or half-open integer interval `[lo..=hi]`.
///
/// `None` on either side denotes an unbounded endpoint (`-inf` or `+inf`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct IntInterval {
    /// Inclusive lower bound (`None` = unbounded below).
    pub lo: Option<Int>,
    /// Inclusive upper bound (`None` = unbounded above).
    pub hi: Option<Int>,
}

impl IntInterval {
    /// Creates a closed interval `[lo..=hi]`.
    #[must_use]
    pub const fn closed(lo: Int, hi: Int) -> Self {
        Self {
            lo: Some(lo),
            hi: Some(hi),
        }
    }

    /// Creates a lower-bounded interval `[lo..]`.
    #[must_use]
    pub const fn at_least(lo: Int) -> Self {
        Self {
            lo: Some(lo),
            hi: None,
        }
    }

    /// Creates an upper-bounded interval `[..=hi]`.
    #[must_use]
    pub const fn at_most(hi: Int) -> Self {
        Self {
            lo: None,
            hi: Some(hi),
        }
    }

    /// Returns `true` when both endpoints are present and `lo > hi`.
    #[must_use]
    pub fn is_inverted(&self) -> bool {
        match (&self.lo, &self.hi) {
            (Some(lo), Some(hi)) => lo > hi,
            _ => false,
        }
    }
}

/// Exact integer congruence class `x ≡ rem (mod modulus)`.
///
/// Invariant for valid facts: `modulus >= 0`; when `modulus > 0`, `0 <= rem < modulus`.
/// `modulus == 0` denotes the exact singleton `{rem}`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Congruence {
    /// Canonical remainder (or exact constant when `modulus == 0`).
    pub rem: Int,
    /// Non-negative modulus (`0` for singleton constant).
    pub modulus: Int,
}

impl Congruence {
    /// Constructs a canonical congruence `rem mod modulus` when `modulus >= 0`.
    #[must_use]
    pub fn new(rem: Int, modulus: Int) -> Option<Self> {
        if modulus.is_negative() {
            return None;
        }
        if modulus.is_zero() {
            return Some(Self { rem, modulus });
        }
        let canon_rem = rem.mod_floor(&modulus).ok()?;
        Some(Self {
            rem: canon_rem,
            modulus,
        })
    }

    /// Returns `true` when this congruence satisfies its canonical invariants.
    #[must_use]
    pub fn is_valid(&self) -> bool {
        if self.modulus.is_negative() {
            return false;
        }
        if self.modulus.is_zero() {
            return true;
        }
        !self.rem.is_negative() && self.rem < self.modulus
    }
}

/// Abstract domain refinement summary attached to a value edge.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DomainSummary {
    /// Optional integer interval bound.
    pub interval: Option<IntInterval>,
    /// Optional modular congruence class.
    pub congruence: Option<Congruence>,
    /// Optional small finite set of exact integer values (canonical sorted order).
    pub finite_set: Option<Vec<Int>>,
    /// `true` when the value domain is statically unreachable (bottom / empty).
    pub is_bottom: bool,
}

impl DomainSummary {
    /// Creates a domain summary carrying only an integer interval.
    #[must_use]
    pub const fn from_interval(interval: IntInterval) -> Self {
        Self {
            interval: Some(interval),
            congruence: None,
            finite_set: None,
            is_bottom: false,
        }
    }

    /// Creates a bottom (empty/unreachable) domain summary.
    #[must_use]
    pub const fn bottom() -> Self {
        Self {
            interval: None,
            congruence: None,
            finite_set: None,
            is_bottom: true,
        }
    }
}

/// Static aliasing classification for a value edge.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AliasClass {
    /// Aliasing status not yet refined.
    #[default]
    Unknown,
    /// Value has a single unique owner (eligible for in-place reuse).
    Unique,
    /// Value may be shared across multiple owners.
    Shared,
    /// Value is borrowed without transferring ownership.
    Borrowed,
    /// Value lifetime is confined to a specific region.
    Region(RegionId),
}

/// Static purity / effect classification for a value or operation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Purity {
    /// Referentially transparent with no observable effects.
    #[default]
    Pure,
    /// Reads ambient state without mutating or pushing to ports.
    ReadOnly,
    /// Performs observable port I/O or state transitions.
    Impure,
}

/// Static asymptotic or bounded cost annotation for a value edge.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CostHint {
    /// Cost not statically classified.
    #[default]
    Unknown,
    /// Constant `O(1)` work with an exact abstract step count.
    Constant(u64),
    /// Linear `O(n)` cost.
    Linear,
    /// Linearithmic `O(n log n)` cost.
    LinearLog,
    /// Explicit upper bound on work units and allocated heap bytes.
    Bounded {
        /// Abstract CPU work upper bound.
        work: u64,
        /// Heap allocation upper bound in bytes.
        alloc_bytes: u64,
    },
}

/// Content-addressed BLAKE3 digest referencing an independently verifiable proof/fact record.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FactAddress(pub Digest);

/// Complete derived fact record carried explicitly on every [`crate::ValueId`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EdgeFact {
    /// Static type of the value.
    pub ty: ZirType,
    /// Optional numeric/domain refinement summary.
    pub domain: Option<DomainSummary>,
    /// Static aliasing classification.
    pub alias: AliasClass,
    /// Static purity classification.
    pub purity: Purity,
    /// Static cost hint.
    pub cost: CostHint,
    /// Optional content-addressed fact digest for re-verification.
    pub fact_addr: Option<FactAddress>,
}

impl EdgeFact {
    /// Creates an unrefined edge fact with [`ZirType::Unknown`].
    #[must_use]
    pub const fn unknown() -> Self {
        Self {
            ty: ZirType::Unknown,
            domain: None,
            alias: AliasClass::Unknown,
            purity: Purity::Pure,
            cost: CostHint::Unknown,
            fact_addr: None,
        }
    }

    /// Creates an edge fact initialized with `ty` and default metadata.
    #[must_use]
    pub const fn typed(ty: ZirType) -> Self {
        Self {
            ty,
            domain: None,
            alias: AliasClass::Unknown,
            purity: Purity::Pure,
            cost: CostHint::Unknown,
            fact_addr: None,
        }
    }

    /// Attaches a [`DomainSummary`] refinement.
    #[must_use]
    pub fn with_domain(mut self, domain: DomainSummary) -> Self {
        self.domain = Some(domain);
        self
    }

    /// Attaches an [`AliasClass`].
    #[must_use]
    pub const fn with_alias(mut self, alias: AliasClass) -> Self {
        self.alias = alias;
        self
    }

    /// Attaches a [`Purity`] classification.
    #[must_use]
    pub const fn with_purity(mut self, purity: Purity) -> Self {
        self.purity = purity;
        self
    }

    /// Attaches a [`CostHint`].
    #[must_use]
    pub const fn with_cost(mut self, cost: CostHint) -> Self {
        self.cost = cost;
        self
    }

    /// Attaches a [`FactAddress`].
    #[must_use]
    pub const fn with_fact_addr(mut self, addr: FactAddress) -> Self {
        self.fact_addr = Some(addr);
        self
    }
}
