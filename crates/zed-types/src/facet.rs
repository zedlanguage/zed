//! Unified compile-time facet algebra, finite lattice verification, prelude
//! facet catalog, language-defined fact classification, and content-addressed
//! reduction registry (`design/04-04 §2` & `§3`).
//!
//! Every facet and reduction is identified by a domain-separated BLAKE3
//! content address ([`FacetId`], [`ReductionId`]) that is strictly invariant
//! to declaration and registration order.

#![forbid(unsafe_code)]

mod defs;
mod error;
mod lattice;
mod prelude;
mod prelude_facts;
mod registry;

use std::fmt;

use zed_hash::{Digest, Hasher};

pub use self::defs::{FacetDef, FacetDefInput, ReductionDef, ReductionDefInput, TypeChangeKind};
pub use self::error::FacetError;
pub use self::lattice::{FiniteLattice, LatticeLawKind};
pub use self::prelude::{PRELUDE_FACET_COUNT, prelude_facet_defs};
pub use self::prelude_facts::{LangFactCategory, LangFactDef, language_defined_facts};
pub use self::registry::{
    AttachOutcome, FacetAttachment, FacetOrigin, FacetRegistry, FacetSet, RepeatablePairValidator,
};

/// Domain-separated BLAKE3 content address of a canonical [`FacetDef`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FacetId(pub Digest);

impl FacetId {
    /// Returns the underlying BLAKE3 [`Digest`].
    #[must_use]
    pub const fn digest(self) -> Digest {
        self.0
    }
}

impl fmt::Display for FacetId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "facet:{}", self.0.to_short_hex())
    }
}

/// Domain-separated BLAKE3 content address of a canonical [`ReductionDef`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ReductionId(pub Digest);

impl ReductionId {
    /// Returns the underlying BLAKE3 [`Digest`].
    #[must_use]
    pub const fn digest(self) -> Digest {
        self.0
    }
}

impl fmt::Display for ReductionId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "reduction:{}", self.0.to_short_hex())
    }
}

/// Three normative facet kinds governing typing, equality, and proof power (`design/04-04 §2.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum FacetKind {
    /// Participates in typing and (except `order`) value equality; never licenses rewrites.
    Semantic = 0,
    /// Backed by a concretization predicate `holds: (E, V) -> bool`; never enters value equality.
    Evidence = 1,
    /// Compile-time hint steering optimization/placement; never changes program meaning.
    Hint = 2,
}

impl FacetKind {
    /// Returns the canonical surface atom spelling (`#semantic`, `#evidence`, `#hint`).
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Semantic => "#semantic",
            Self::Evidence => "#evidence",
            Self::Hint => "#hint",
        }
    }

    /// Returns `true` iff facts of this kind participate in value equality
    /// (`order` is the sole `#semantic` exception per `design/04-04 §2.1` & `§5`).
    #[must_use]
    pub const fn enters_value_equality(self, is_order_facet: bool) -> bool {
        matches!(self, Self::Semantic) && !is_order_facet
    }

    /// Returns `true` iff `::` reads of this facet are compile-time-stage only.
    #[must_use]
    pub const fn is_compile_time_only_read(self) -> bool {
        matches!(self, Self::Evidence)
    }
}

/// Five orthogonal propagation transfer classes (`design/04-04 §2.5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum TransferClass {
    /// Physical quantities (`units`, `assumedUnits`).
    Quantity = 0,
    /// Monotone data-flow labels (`taint`, `inexact`, `precision`, `mustConsume`).
    Flow = 1,
    /// Declared-type representation properties (`bits`, `endian`, `layout`, `store`, `reducer`).
    Representation = 2,
    /// Algebraic evidence and compiler hints (default to `top` unless `transfer` names the op).
    EvidenceHint = 3,
    /// Collection level metadata (`names`, `order`).
    Level = 4,
}

/// Canonical diagnostic and formatter printing spelling (`design/04-04 §2.3.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum PrintedForm {
    /// Prefix `@name(args)` spelling (facts inside type positions still print with `with`).
    Annotation = 0,
    /// Postfix `with name(args)` spelling (default).
    With = 1,
}

impl PrintedForm {
    /// Returns the effective printed form for a fact appearing in a type position
    /// (normatively always [`PrintedForm::With`] per `design/04-04 §2.3.1`).
    #[must_use]
    pub const fn for_type_position(self) -> Self {
        Self::With
    }
}

/// Bitmask of target categories a facet may attach to (`design/04-04 §2.3.2`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FacetTarget(u8);

impl FacetTarget {
    /// Empty target mask.
    pub const NONE: Self = Self(0);
    /// Attaches to value expressions / runtime values.
    pub const VALUE: Self = Self(1 << 0);
    /// Attaches to types.
    pub const TYPE: Self = Self(1 << 1);
    /// Attaches to functions / callables.
    pub const FUNCTION: Self = Self(1 << 2);
    /// Attaches to evaluations / calls (does not persist on result value; applies `typeChange`).
    pub const EVAL: Self = Self(1 << 3);
    /// Attaches to ports / capabilities.
    pub const PORT: Self = Self(1 << 4);
    /// Attaches to declarations.
    pub const DECL: Self = Self(1 << 5);
    /// All six target categories combined.
    pub const ALL: Self = Self(0b0011_1111);

    /// Returns the raw bit representation.
    #[must_use]
    pub const fn bits(self) -> u8 {
        self.0
    }

    /// Returns `true` iff no target category bit is set.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Returns the union of two target bitmasks.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Returns `true` iff every bit in `other` is set in `self`.
    #[must_use]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    /// Returns `true` iff `self` and `other` share at least one target bit.
    #[must_use]
    pub const fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    /// Formats the set target categories in canonical order for diagnostics.
    #[must_use]
    pub fn display_list(self) -> String {
        let mut names = Vec::new();
        for (bit, label) in [
            (Self::VALUE, "value"),
            (Self::TYPE, "type"),
            (Self::FUNCTION, "function"),
            (Self::EVAL, "eval"),
            (Self::PORT, "port"),
            (Self::DECL, "decl"),
        ] {
            if self.contains(bit) {
                names.push(label);
            }
        }
        if names.is_empty() {
            "none".to_owned()
        } else {
            names.join(" | ")
        }
    }
}

/// Core unary operator enum for `Facet(E, V)` transfer/projection laws (`design/04-04 §2.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum FacetOpUnary {
    /// Arithmetic negation `#neg`.
    Neg = 0,
    /// Absolute value `#abs`.
    Abs = 1,
    /// Logical/bitwise negation `#not`.
    Not = 2,
}

impl FacetOpUnary {
    /// Every core unary operator in canonical order.
    pub const ALL: [Self; 3] = [Self::Neg, Self::Abs, Self::Not];

    /// Surface atom spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Neg => "#neg",
            Self::Abs => "#abs",
            Self::Not => "#not",
        }
    }
}

/// Core binary operator enum for `Facet(E, V)` transfer/projection laws (`design/04-04 §2.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum FacetOpBinary {
    /// Addition `#add`.
    Add = 0,
    /// Subtraction `#sub`.
    Sub = 1,
    /// Multiplication `#mul`.
    Mul = 2,
    /// Division `#div`.
    Div = 3,
    /// Remainder/modulo `#mod`.
    Mod = 4,
    /// Conjunction `#and`.
    And = 5,
    /// Disjunction `#or`.
    Or = 6,
}

impl FacetOpBinary {
    /// Every core binary operator in canonical order.
    pub const ALL: [Self; 7] = [
        Self::Add,
        Self::Sub,
        Self::Mul,
        Self::Div,
        Self::Mod,
        Self::And,
        Self::Or,
    ];

    /// Surface atom spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Add => "#add",
            Self::Sub => "#sub",
            Self::Mul => "#mul",
            Self::Div => "#div",
            Self::Mod => "#mod",
            Self::And => "#and",
            Self::Or => "#or",
        }
    }
}

/// Canonical compile-time facet argument value for equality, hashing, and `without` matching.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FacetArg {
    /// No argument / unit `()`.
    Unit,
    /// Boolean literal argument.
    Bool(bool),
    /// Signed 64-bit integer literal argument.
    Int(i64),
    /// Interned/named atom literal (without leading `#`).
    Atom(String),
    /// String literal argument (e.g., `"m/s"` or C export symbol `"zed_add"`).
    Str(String),
    /// Dense lattice element index in the owning facet's [`FiniteLattice`].
    LatticeElem(u16),
    /// Ordered argument list.
    List(Vec<Self>),
    /// Named argument tuple sorted canonically by field name.
    Named(Vec<(String, Self)>),
}

impl FacetArg {
    /// Writes this argument into a length-framed [`Hasher`] injectively.
    pub fn write_hash(&self, h: &mut Hasher) {
        let mut stack = vec![self];
        while let Some(cur) = stack.pop() {
            match cur {
                Self::Unit => h.write_tag(0),
                Self::Bool(b) => {
                    h.write_tag(1);
                    h.write_bool(*b);
                }
                Self::Int(n) => {
                    h.write_tag(2);
                    h.write_i64(*n);
                }
                Self::Atom(a) => {
                    h.write_tag(3);
                    h.write_str(a);
                }
                Self::Str(s) => {
                    h.write_tag(4);
                    h.write_str(s);
                }
                Self::LatticeElem(e) => {
                    h.write_tag(5);
                    h.write_u32(u32::from(*e));
                }
                Self::List(items) => {
                    h.write_tag(6);
                    h.write_u64(items.len() as u64);
                    for item in items.iter().rev() {
                        stack.push(item);
                    }
                }
                Self::Named(fields) => {
                    h.write_tag(7);
                    h.write_u64(fields.len() as u64);
                    for (k, v) in fields.iter().rev() {
                        h.write_str(k);
                        stack.push(v);
                    }
                }
            }
        }
    }
}

impl fmt::Display for FacetArg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        enum Step<'a> {
            Arg(&'a FacetArg),
            Str(&'static str),
            Key(&'a str),
        }
        let mut stack = vec![Step::Arg(self)];
        while let Some(step) = stack.pop() {
            match step {
                Step::Str(s) => f.write_str(s)?,
                Step::Key(k) => write!(f, "{k}: ")?,
                Step::Arg(Self::Unit) => f.write_str("()")?,
                Step::Arg(Self::Bool(b)) => write!(f, "{b}")?,
                Step::Arg(Self::Int(n)) => write!(f, "{n}")?,
                Step::Arg(Self::Atom(a)) => write!(f, "#{a}")?,
                Step::Arg(Self::Str(s)) => write!(f, "\"{s}\"")?,
                Step::Arg(Self::LatticeElem(e)) => write!(f, "e{e}")?,
                Step::Arg(Self::List(xs)) => {
                    f.write_str("[")?;
                    stack.push(Step::Str("]"));
                    for (i, item) in xs.iter().enumerate().rev() {
                        stack.push(Step::Arg(item));
                        if i > 0 {
                            stack.push(Step::Str(", "));
                        }
                    }
                }
                Step::Arg(Self::Named(fs)) => {
                    f.write_str("(")?;
                    stack.push(Step::Str(")"));
                    for (i, (k, v)) in fs.iter().enumerate().rev() {
                        stack.push(Step::Arg(v));
                        stack.push(Step::Key(k));
                        if i > 0 {
                            stack.push(Step::Str(", "));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}
