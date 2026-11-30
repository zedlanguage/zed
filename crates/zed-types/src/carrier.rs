//! Wide disjoint value carriers, [`CarrierMask`] bitset, and scalar-vs-heap
//! representation classification for Perceus RC lowering.

use std::fmt;
use std::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign};

/// Disjoint runtime value carrier in Zed's set-theoretic type universe.
///
/// Every concrete runtime value belongs to exactly one [`Carrier`]. Distinct
/// carriers never share any value, so intersection of disjoint carriers is
/// immediately empty (`never`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Carrier {
    /// Unit value `()`.
    Unit = 0,
    /// Boolean values `false` and `true`.
    Bool = 1,
    /// Arbitrary-precision exact integers (`int`).
    Int = 2,
    /// Exact reduced rationals (`rat`).
    Rat = 3,
    /// IEEE 754 binary16 floats (`f16`).
    F16 = 4,
    /// IEEE bfloat16 floats (`bf16`).
    Bf16 = 5,
    /// IEEE 754 binary32 floats (`f32`).
    F32 = 6,
    /// IEEE 754 binary64 floats (`f64`).
    F64 = 7,
    /// Immutable UTF-8 strings (`Utf8String`).
    Utf8String = 8,
    /// Immutable byte slices (`Bytes`).
    Bytes = 9,
    /// Fixed-arity tuples `(T0, ...)`.
    Tuple = 10,
    /// Structural records / structs `{ f: T, ... }`.
    Struct = 11,
    /// Indexed arrays `[T]`.
    Array = 12,
    /// Finite/partial morphisms and maps `K -> V` / `K ->? V`.
    Map = 13,
    /// Self-map sets `Set(T)`.
    Set = 14,
    /// First-class functions `(P0, ...) -> R`.
    Fn = 15,
    /// Bare and payload-carrying atoms (`#tag`, `#tag(v)`).
    Atom = 16,
    /// Integer or ordered interval ranges (`Range(T)`).
    Range = 17,
}

/// Number of defined [`Carrier`] variants.
pub const CARRIER_COUNT: usize = 18;

/// All carriers in canonical ascending bit order.
pub const ALL_CARRIERS: [Carrier; CARRIER_COUNT] = [
    Carrier::Unit,
    Carrier::Bool,
    Carrier::Int,
    Carrier::Rat,
    Carrier::F16,
    Carrier::Bf16,
    Carrier::F32,
    Carrier::F64,
    Carrier::Utf8String,
    Carrier::Bytes,
    Carrier::Tuple,
    Carrier::Struct,
    Carrier::Array,
    Carrier::Map,
    Carrier::Set,
    Carrier::Fn,
    Carrier::Atom,
    Carrier::Range,
];

/// Low-level memory representation category for Perceus RC and codegen.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ValueRepr {
    /// Value fits unconditionally in an unboxed machine word with zero RC ops.
    UnboxedScalar,
    /// Value always requires a reference-counted heap object.
    HeapRc,
    /// Value may be either unboxed or heap-allocated depending on runtime tag
    /// or numeric magnitude (requires tag-checked RC).
    Mixed,
}

impl ValueRepr {
    /// Combines the representation categories of two union branches.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        match (self, other) {
            (Self::UnboxedScalar, Self::UnboxedScalar) => Self::UnboxedScalar,
            (Self::HeapRc, Self::HeapRc) => Self::HeapRc,
            _ => Self::Mixed,
        }
    }
}

impl Carrier {
    /// Converts a bit index `0..CARRIER_COUNT` back into a [`Carrier`].
    #[must_use]
    pub const fn from_bit(bit: u32) -> Option<Self> {
        match bit {
            0 => Some(Self::Unit),
            1 => Some(Self::Bool),
            2 => Some(Self::Int),
            3 => Some(Self::Rat),
            4 => Some(Self::F16),
            5 => Some(Self::Bf16),
            6 => Some(Self::F32),
            7 => Some(Self::F64),
            8 => Some(Self::Utf8String),
            9 => Some(Self::Bytes),
            10 => Some(Self::Tuple),
            11 => Some(Self::Struct),
            12 => Some(Self::Array),
            13 => Some(Self::Map),
            14 => Some(Self::Set),
            15 => Some(Self::Fn),
            16 => Some(Self::Atom),
            17 => Some(Self::Range),
            _ => None,
        }
    }

    /// Returns the zero-based bit index for this carrier.
    #[must_use]
    pub const fn bit_index(self) -> u32 {
        self as u32
    }

    /// Returns the single-bit [`CarrierMask`] containing only `self`.
    #[must_use]
    pub const fn mask(self) -> CarrierMask {
        CarrierMask(1u32 << (self as u32))
    }

    /// Returns the canonical surface rank used for deterministic type printing.
    #[must_use]
    pub const fn rank(self) -> u8 {
        self as u8
    }

    /// Returns the canonical human-readable name for this carrier.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Unit => "()",
            Self::Bool => "bool",
            Self::Int => "int",
            Self::Rat => "rat",
            Self::F16 => "f16",
            Self::Bf16 => "bf16",
            Self::F32 => "f32",
            Self::F64 => "f64",
            Self::Utf8String => "Utf8String",
            Self::Bytes => "Bytes",
            Self::Tuple => "tuple",
            Self::Struct => "struct",
            Self::Array => "array",
            Self::Map => "map",
            Self::Set => "Set",
            Self::Fn => "fn",
            Self::Atom => "atom",
            Self::Range => "Range",
        }
    }

    /// Returns `true` when values of this carrier are always unboxed scalars
    /// requiring no reference-counting operations.
    #[must_use]
    pub const fn is_unboxed_scalar(self) -> bool {
        matches!(
            self,
            Self::Unit | Self::Bool | Self::F16 | Self::Bf16 | Self::F32 | Self::F64
        )
    }

    /// Returns `true` when values of this carrier always live on the RC heap.
    #[must_use]
    pub const fn is_heap_rc(self) -> bool {
        matches!(
            self,
            Self::Rat
                | Self::Utf8String
                | Self::Bytes
                | Self::Tuple
                | Self::Struct
                | Self::Array
                | Self::Map
                | Self::Set
                | Self::Fn
                | Self::Range
        )
    }

    /// Returns the representation category of an unconstrained value of this carrier.
    ///
    /// `Int` (inline machine integer vs arbitrary-precision big integer) and
    /// `Atom` (bare tag vs payload-carrying atom) report [`ValueRepr::Mixed`] at
    /// the coarse carrier level; use `TypeArena::classify_repr` for refinement-
    /// aware classification (for example, `int[0..=255]` and bare `#err` are
    /// [`ValueRepr::UnboxedScalar`]).
    #[must_use]
    pub const fn repr(self) -> ValueRepr {
        if self.is_unboxed_scalar() {
            ValueRepr::UnboxedScalar
        } else if self.is_heap_rc() {
            ValueRepr::HeapRc
        } else {
            ValueRepr::Mixed
        }
    }

    /// Returns `true` for the four IEEE floating-point carriers.
    #[must_use]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::F16 | Self::Bf16 | Self::F32 | Self::F64)
    }

    /// Returns `true` for scalar-like carriers handled directly without
    /// structural compound decomposition.
    #[must_use]
    pub const fn is_compound(self) -> bool {
        matches!(
            self,
            Self::Tuple
                | Self::Struct
                | Self::Array
                | Self::Map
                | Self::Set
                | Self::Fn
                | Self::Range
        )
    }
}

impl fmt::Display for Carrier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Wide `u32` bitset over all [`CARRIER_COUNT`] disjoint value carriers.
///
/// Uses 17 bits today with 15 spare bits for future carriers, avoiding cramped
/// 8-bit overflow bugs while remaining `Copy` and register-sized.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CarrierMask(u32);

impl CarrierMask {
    /// Empty carrier set (inhabited by no values: `never`).
    pub const EMPTY: Self = Self(0);
    /// Universal carrier set containing all [`CARRIER_COUNT`] carriers (`any`).
    pub const ALL: Self = Self((1u32 << CARRIER_COUNT) - 1);
    /// All four IEEE floating-point carriers (`f16 | bf16 | f32 | f64`).
    pub const FLOATS: Self = Self(
        (1u32 << Carrier::F16 as u32)
            | (1u32 << Carrier::Bf16 as u32)
            | (1u32 << Carrier::F32 as u32)
            | (1u32 << Carrier::F64 as u32),
    );
    /// All numeric carriers (`int | rat | f16 | bf16 | f32 | f64`).
    pub const NUMERIC: Self =
        Self((1u32 << Carrier::Int as u32) | (1u32 << Carrier::Rat as u32) | Self::FLOATS.0);
    /// All carriers that are unconditionally unboxed scalars.
    pub const ALWAYS_UNBOXED: Self = Self(
        (1u32 << Carrier::Unit as u32)
            | (1u32 << Carrier::Bool as u32)
            | (1u32 << Carrier::F16 as u32)
            | (1u32 << Carrier::Bf16 as u32)
            | (1u32 << Carrier::F32 as u32)
            | (1u32 << Carrier::F64 as u32),
    );
    /// All carriers that are unconditionally heap reference-counted.
    pub const ALWAYS_HEAP_RC: Self = Self(
        (1u32 << Carrier::Rat as u32)
            | (1u32 << Carrier::Utf8String as u32)
            | (1u32 << Carrier::Bytes as u32)
            | (1u32 << Carrier::Tuple as u32)
            | (1u32 << Carrier::Struct as u32)
            | (1u32 << Carrier::Array as u32)
            | (1u32 << Carrier::Map as u32)
            | (1u32 << Carrier::Set as u32)
            | (1u32 << Carrier::Fn as u32)
            | (1u32 << Carrier::Range as u32),
    );

    /// Constructs a singleton mask for `carrier`.
    #[must_use]
    pub const fn from_carrier(carrier: Carrier) -> Self {
        carrier.mask()
    }

    /// Returns the raw `u32` bit representation.
    #[must_use]
    pub const fn bits(self) -> u32 {
        self.0
    }

    /// Returns `true` when no carrier bits are set.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Returns `true` when all defined carrier bits are set.
    #[must_use]
    pub const fn is_all(self) -> bool {
        self.0 == Self::ALL.0
    }

    /// Returns `true` when `carrier` is set in `self`.
    #[must_use]
    pub const fn contains(self, carrier: Carrier) -> bool {
        (self.0 & carrier.mask().0) != 0
    }

    /// Returns `true` when `self` and `other` share at least one carrier.
    #[must_use]
    pub const fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    /// Returns the number of carriers in `self`.
    #[must_use]
    pub const fn count(self) -> u32 {
        self.0.count_ones()
    }

    /// Returns the sole carrier if exactly one bit is set.
    #[must_use]
    pub const fn single(self) -> Option<Carrier> {
        if self.0.count_ones() == 1 {
            Carrier::from_bit(self.0.trailing_zeros())
        } else {
            None
        }
    }

    /// Set union `self | other`.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Set intersection `self & other`.
    #[must_use]
    pub const fn inter(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    /// Set difference `self \ other`.
    #[must_use]
    pub const fn diff(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    /// Complement within [`Self::ALL`].
    #[must_use]
    pub const fn complement(self) -> Self {
        Self(Self::ALL.0 & !self.0)
    }

    /// Returns the coarse [`ValueRepr`] across all carriers in this mask.
    #[must_use]
    pub const fn repr(self) -> ValueRepr {
        if self.is_empty() || (self.0 & !Self::ALWAYS_UNBOXED.0) == 0 {
            ValueRepr::UnboxedScalar
        } else if (self.0 & !Self::ALWAYS_HEAP_RC.0) == 0 {
            ValueRepr::HeapRc
        } else {
            ValueRepr::Mixed
        }
    }

    /// Iterates over all set carriers in strictly ascending canonical order.
    #[must_use]
    pub const fn iter(self) -> CarrierIter {
        CarrierIter { remaining: self.0 }
    }
}

impl BitOr for CarrierMask {
    type Output = Self;
    fn bitor(self, rhs: Self) -> Self::Output {
        self.union(rhs)
    }
}

impl BitOrAssign for CarrierMask {
    fn bitor_assign(&mut self, rhs: Self) {
        self.0 |= rhs.0;
    }
}

impl BitAnd for CarrierMask {
    type Output = Self;
    fn bitand(self, rhs: Self) -> Self::Output {
        self.inter(rhs)
    }
}

impl BitAndAssign for CarrierMask {
    fn bitand_assign(&mut self, rhs: Self) {
        self.0 &= rhs.0;
    }
}

/// Deterministic ascending iterator over carriers set in a [`CarrierMask`].
#[derive(Clone, Copy, Debug)]
pub struct CarrierIter {
    remaining: u32,
}

impl Iterator for CarrierIter {
    type Item = Carrier;

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        let bit = self.remaining.trailing_zeros();
        self.remaining &= self.remaining - 1;
        Carrier::from_bit(bit)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.remaining.count_ones() as usize;
        (n, Some(n))
    }
}

impl ExactSizeIterator for CarrierIter {}
