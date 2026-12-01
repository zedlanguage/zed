//! Monotonicity composition algebra and monotone order-transfer rule
//! ([`propagate_monotone_order`]) for `R3-02b2`.

use crate::order::lattice::{OrderDir, OrderKeyId, OrderRelation, SeqOrderFact};

/// Monotonicity classification of a scalar/key transformation `f`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Monotonicity {
    /// `x < y => f(x) < f(y)` (preserves direction and strictness).
    StrictIncreasing,
    /// `x < y => f(x) > f(y)` (flips direction, preserves strictness).
    StrictDecreasing,
    /// `x <= y => f(x) <= f(y)` (preserves direction, drops strictness).
    WeakIncreasing,
    /// `x <= y => f(x) >= f(y)` (flips direction, drops strictness).
    WeakDecreasing,
    /// `f(x) = c` for all `x` (produces non-strict constant-key order).
    Constant,
    /// Not statically proven monotone (destroys static order).
    NonMonotone,
}

impl Monotonicity {
    /// Returns `true` for any proven monotone or constant transformation.
    #[must_use]
    pub const fn is_monotone(self) -> bool {
        !matches!(self, Self::NonMonotone)
    }

    /// Returns `true` iff strictly monotone (injective and order-preserving/reversing).
    #[must_use]
    pub const fn is_strict(self) -> bool {
        matches!(self, Self::StrictIncreasing | Self::StrictDecreasing)
    }

    /// Composes `self ∘ inner` (`x -> self(inner(x))`).
    #[must_use]
    pub const fn compose(self, inner: Self) -> Self {
        use Monotonicity::{
            Constant, NonMonotone, StrictDecreasing, StrictIncreasing, WeakDecreasing,
            WeakIncreasing,
        };
        match (self, inner) {
            (Constant, _) | (_, Constant) => Constant,
            (NonMonotone, _) | (_, NonMonotone) => NonMonotone,
            (StrictIncreasing, x) | (x, StrictIncreasing) => x,
            (StrictDecreasing, StrictDecreasing) => StrictIncreasing,
            (StrictDecreasing, WeakIncreasing) | (WeakIncreasing, StrictDecreasing) => {
                WeakDecreasing
            }
            (StrictDecreasing, WeakDecreasing)
            | (WeakDecreasing, StrictDecreasing)
            | (WeakDecreasing, WeakDecreasing)
            | (WeakIncreasing, WeakIncreasing) => WeakIncreasing,
            (WeakIncreasing, WeakDecreasing) | (WeakDecreasing, WeakIncreasing) => WeakDecreasing,
        }
    }

    /// Returns the canonical human-readable label for witness rationales.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::StrictIncreasing => "strictly increasing",
            Self::StrictDecreasing => "strictly decreasing",
            Self::WeakIncreasing => "weakly increasing",
            Self::WeakDecreasing => "weakly decreasing",
            Self::Constant => "constant",
            Self::NonMonotone => "non-monotone",
        }
    }

    pub(crate) const fn hash_tag(self) -> u8 {
        match self {
            Self::StrictIncreasing => 1,
            Self::StrictDecreasing => 2,
            Self::WeakIncreasing => 3,
            Self::WeakDecreasing => 4,
            Self::Constant => 5,
            Self::NonMonotone => 6,
        }
    }
}

/// Propagates `input` through an element-wise transformation `f` classified with
/// `mono`, assuming `input` is ordered on its identity key (or already projected
/// onto the input coordinate of `f`).
#[must_use]
pub fn propagate_monotone_order(input: &SeqOrderFact, mono: Monotonicity) -> SeqOrderFact {
    match input {
        SeqOrderFact::Trivial => SeqOrderFact::Trivial,
        SeqOrderFact::Unknown => match mono {
            Monotonicity::Constant => {
                SeqOrderFact::Ordered(OrderRelation::stable_asc(OrderKeyId::identity()))
            }
            _ => SeqOrderFact::Unknown,
        },
        SeqOrderFact::Ordered(rel) => match mono {
            Monotonicity::StrictIncreasing => SeqOrderFact::Ordered(OrderRelation::new(
                OrderKeyId::identity(),
                rel.dir,
                rel.strict,
                rel.stable,
            )),
            Monotonicity::StrictDecreasing => SeqOrderFact::Ordered(OrderRelation::new(
                OrderKeyId::identity(),
                rel.dir.flip(),
                rel.strict,
                rel.strict,
            )),
            Monotonicity::WeakIncreasing => SeqOrderFact::Ordered(OrderRelation::new(
                OrderKeyId::identity(),
                rel.dir,
                false,
                rel.stable,
            )),
            Monotonicity::WeakDecreasing => SeqOrderFact::Ordered(OrderRelation::new(
                OrderKeyId::identity(),
                rel.dir.flip(),
                false,
                false,
            )),
            Monotonicity::Constant => SeqOrderFact::Ordered(OrderRelation::new(
                OrderKeyId::identity(),
                OrderDir::Asc,
                false,
                rel.stable,
            )),
            Monotonicity::NonMonotone => SeqOrderFact::Unknown,
        },
    }
}
