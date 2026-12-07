//! Monotone finite taint lattice (`#clean < #untrusted` plus user-extensible
//! custom labels) using Birkhoff downward-closed `u128` ideals (`design/04-04 §6.1`).
//!
//! All lattice operations (`le`, `join`, `meet`, `is_clean`) run in `O(1)` time
//! and `0 B` heap allocations, satisfying reflexivity, antisymmetry, transitivity,
//! bottom `#clean`, and monotone join/meet laws by construction.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::{FastHashMap, Hasher};
use zed_types::FiniteLattice;

/// Maximum number of non-`#clean` labels supported in a single [`TaintLattice`].
pub const MAX_TAINT_LABELS: usize = 128;

/// Dense identifier for a registered taint label inside a [`TaintLattice`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TaintLabelId(pub u16);

impl TaintLabelId {
    /// Prelude bottom label `#clean`.
    pub const CLEAN: Self = Self(0);
    /// Prelude external-input label `#untrusted`.
    pub const UNTRUSTED: Self = Self(1);

    /// Returns `true` iff this handle is `#clean` (lattice bottom).
    #[must_use]
    pub const fn is_clean(self) -> bool {
        self.0 == 0
    }
}

/// Compact `Copy` downward-closed taint element (`u128` bitmask over non-`#clean`
/// labels). `TaintSet::CLEAN` (`0`) is the exact lattice bottom `#clean`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TaintSet(u128);

impl TaintSet {
    /// Bottom element `#clean` (empty downward-closed ideal).
    pub const CLEAN: Self = Self(0);
    /// Prelude `#untrusted` element (`bit 0`).
    pub const UNTRUSTED: Self = Self(1u128 << 0);
    /// Fail-closed top element covering every lattice label (used on capacity overflow).
    pub const TOP: Self = Self(u128::MAX);

    /// Returns `true` iff this element is `#clean` (lattice bottom).
    #[must_use]
    pub const fn is_clean(self) -> bool {
        self.0 == 0
    }

    /// Returns the raw downward-closed bitmask.
    #[must_use]
    pub const fn raw_bits(self) -> u128 {
        self.0
    }

    /// Least upper bound (`join = self | other`) in `O(1)`, zero allocations.
    #[must_use]
    pub const fn join(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Greatest lower bound (`meet = self & other`) in `O(1)`, zero allocations.
    #[must_use]
    pub const fn meet(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    /// Partial-order predicate `self <= other` (`self ⊆ other`) in `O(1)`, zero allocations.
    #[must_use]
    pub const fn le(self, other: Self) -> bool {
        (self.0 & !other.0) == 0
    }

    /// Number of non-`#clean` labels in the downward-closed ideal.
    #[must_use]
    pub const fn ideal_size(self) -> u32 {
        self.0.count_ones()
    }
}

/// Typed error returned when extending or ordering a [`TaintLattice`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum TaintLatticeError {
    /// Attempted to register an empty taint label name.
    #[error("taint label name must not be empty")]
    EmptyLabelName,
    /// Attempted to place a non-`#clean` label below `#clean`.
    #[error("non-clean taint label `#{label}` cannot be ordered below `#clean`")]
    BelowClean {
        /// Label that attempted to order below `#clean`.
        label: String,
    },
    /// Attempted to introduce a cycle into the taint partial order.
    #[error("ordering `#{lower} <= #{upper}` would create a cycle in the taint lattice")]
    CycleInOrder {
        /// Lower label in the rejected edge.
        lower: String,
        /// Upper label in the rejected edge.
        upper: String,
    },
    /// Attempted to register more than [`MAX_TAINT_LABELS`] non-`#clean` labels.
    #[error("taint lattice capacity exceeded (max {max} non-clean labels)")]
    CapacityExceeded {
        /// Maximum permitted non-`#clean` labels.
        max: usize,
    },
    /// Referenced an unregistered [`TaintLabelId`].
    #[error("unknown taint label id {}", id.0)]
    UnknownLabel {
        /// Missing label handle.
        id: TaintLabelId,
    },
}

/// Finite monotone taint lattice starting from `#clean < #untrusted` and
/// supporting custom program labels (`#user`, `#pii`, `#secret`, `#tenantA`, ...)
/// with explicit partial-order edges (`design/04-04 §6.1`).
#[derive(Clone, Debug)]
pub struct TaintLattice {
    names: Vec<String>,
    by_name: FastHashMap<String, TaintLabelId>,
    down_closure: Vec<u128>,
    overflowed: bool,
}

impl Default for TaintLattice {
    fn default() -> Self {
        Self::standard()
    }
}

impl TaintLattice {
    /// Creates the standard prelude taint lattice `#clean < #untrusted`.
    #[must_use]
    pub fn standard() -> Self {
        let mut by_name = FastHashMap::default();
        by_name.insert("clean".to_owned(), TaintLabelId::CLEAN);
        by_name.insert("untrusted".to_owned(), TaintLabelId::UNTRUSTED);
        Self {
            names: vec!["clean".to_owned(), "untrusted".to_owned()],
            by_name,
            down_closure: vec![0, 1u128 << 0],
            overflowed: false,
        }
    }

    /// Returns `true` iff a label registration overflowed capacity or failed validation.
    #[must_use]
    pub const fn overflowed(&self) -> bool {
        self.overflowed
    }

    /// Registers `raw_name` or fails closed to [`TaintSet::TOP`] while recording
    /// [`TaintLattice::overflowed`] when the lattice is at capacity or the name is empty.
    pub fn label_set_or_top(&mut self, raw_name: &str) -> TaintSet {
        match self.register_label(raw_name) {
            Ok(id) => self.singleton(id),
            Err(_) => {
                self.overflowed = true;
                TaintSet::TOP
            }
        }
    }

    /// Registers a taint label by name (stripping an optional leading `#`),
    /// returning its existing [`TaintLabelId`] if already registered.
    pub fn register_label(&mut self, raw_name: &str) -> Result<TaintLabelId, TaintLatticeError> {
        let name = strip_hash(raw_name);
        if name.is_empty() {
            return Err(TaintLatticeError::EmptyLabelName);
        }
        if let Some(&id) = self.by_name.get(name) {
            return Ok(id);
        }
        let non_clean = self.names.len().saturating_sub(1);
        if non_clean >= MAX_TAINT_LABELS {
            return Err(TaintLatticeError::CapacityExceeded {
                max: MAX_TAINT_LABELS,
            });
        }
        let id = TaintLabelId(self.names.len() as u16);
        let bit = 1u128 << non_clean;
        self.names.push(name.to_owned());
        self.by_name.insert(name.to_owned(), id);
        self.down_closure.push(bit);
        Ok(id)
    }

    /// Declares a partial-order edge `lower <= upper` and transitively closes
    /// all downward ideals while rejecting cycles and edges below `#clean`.
    pub fn add_order(
        &mut self,
        lower: TaintLabelId,
        upper: TaintLabelId,
    ) -> Result<(), TaintLatticeError> {
        self.validate_id(lower)?;
        self.validate_id(upper)?;
        if lower == upper || lower.is_clean() {
            return Ok(());
        }
        if upper.is_clean() {
            return Err(TaintLatticeError::BelowClean {
                label: self.names[usize::from(lower.0)].clone(),
            });
        }
        let lo_bits = self.down_closure[usize::from(lower.0)];
        let hi_bits = self.down_closure[usize::from(upper.0)];
        if (hi_bits & !lo_bits) == 0 {
            return Err(TaintLatticeError::CycleInOrder {
                lower: self.names[usize::from(lower.0)].clone(),
                upper: self.names[usize::from(upper.0)].clone(),
            });
        }
        let upper_own = own_bit(upper);
        for closure in &mut self.down_closure[1..] {
            if (*closure & upper_own) != 0 {
                *closure |= lo_bits;
            }
        }
        Ok(())
    }

    /// Returns the exact lattice element (`TaintSet`) representing `id`.
    #[must_use]
    pub fn singleton(&self, id: TaintLabelId) -> TaintSet {
        let bits = self
            .down_closure
            .get(usize::from(id.0))
            .copied()
            .unwrap_or(0);
        TaintSet(bits)
    }

    /// Looks up a registered label by name (stripping an optional leading `#`).
    #[must_use]
    pub fn lookup_name(&self, raw_name: &str) -> Option<TaintLabelId> {
        self.by_name.get(strip_hash(raw_name)).copied()
    }

    /// Returns the canonical name (without `#`) of `id`, if registered.
    #[must_use]
    pub fn label_name(&self, id: TaintLabelId) -> Option<&str> {
        self.names.get(usize::from(id.0)).map(String::as_str)
    }

    /// Returns total registered labels including `#clean` and `#untrusted`.
    #[must_use]
    pub fn len(&self) -> usize {
        self.names.len()
    }

    /// Always `false` since `#clean` and `#untrusted` are built in.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    /// Evaluates partial order `a <= b` in `O(1)`.
    #[must_use]
    pub const fn le(&self, a: TaintSet, b: TaintSet) -> bool {
        a.le(b)
    }

    /// Evaluates join `a | b` in `O(1)`.
    #[must_use]
    pub const fn join(&self, a: TaintSet, b: TaintSet) -> TaintSet {
        a.join(b)
    }

    /// Evaluates meet `a & b` in `O(1)`.
    #[must_use]
    pub const fn meet(&self, a: TaintSet, b: TaintSet) -> TaintSet {
        a.meet(b)
    }

    /// Returns the canonical sorted list of maximal label names representing `set`
    /// (empty for `#clean`), invariant to label registration order.
    #[must_use]
    pub fn minimal_upper_names(&self, set: TaintSet) -> Vec<&str> {
        if set.is_clean() {
            return Vec::new();
        }
        let mut members: Vec<usize> = Vec::new();
        for idx in 1..self.names.len() {
            let own = 1u128 << (idx - 1);
            if (set.0 & own) != 0 {
                members.push(idx);
            }
        }
        let mut maximal: Vec<&str> = Vec::with_capacity(members.len());
        for &cand in &members {
            let cand_own = 1u128 << (cand - 1);
            let strictly_dominated = members
                .iter()
                .any(|&other| other != cand && (self.down_closure[other] & cand_own) != 0);
            if !strictly_dominated {
                maximal.push(self.names[cand].as_str());
            }
        }
        maximal.sort_unstable();
        maximal
    }

    /// Formats `set` canonically for diagnostics (`#clean`, `#untrusted`, `#pii | #user`).
    #[must_use]
    pub fn format_set(&self, set: TaintSet) -> String {
        let names = self.minimal_upper_names(set);
        if names.is_empty() {
            return "#clean".to_owned();
        }
        let mut out = String::new();
        for (i, name) in names.iter().enumerate() {
            if i > 0 {
                out.push_str(" | ");
            }
            out.push('#');
            out.push_str(name);
        }
        out
    }

    /// Writes `set` into `h` by sorted canonical label names so digests are
    /// completely independent of label registration order.
    pub fn write_canonical_set(&self, h: &mut Hasher, set: TaintSet) {
        let names = self.minimal_upper_names(set);
        h.write_u64(names.len() as u64);
        for name in names {
            h.write_str(name);
        }
        if self.overflowed && set == TaintSet::TOP {
            h.write_str("<overflow>");
        }
    }

    /// Builds the prelude 2-element [`FiniteLattice`] (`#clean < #untrusted`)
    /// matching `zed_types::prelude_facet_defs()` (`R6-01a/facet-core`).
    #[must_use]
    pub fn prelude_finite_lattice() -> FiniteLattice {
        match FiniteLattice::new(
            vec!["clean".to_owned(), "untrusted".to_owned()],
            1,
            vec![true, true, false, true],
            vec![0, 1, 1, 1],
            Some(vec![Some(0), Some(0), Some(0), Some(1)]),
            None,
            None,
        ) {
            Ok(lat) => lat,
            Err(_) => FiniteLattice::trivial("untrusted"),
        }
    }

    fn validate_id(&self, id: TaintLabelId) -> Result<(), TaintLatticeError> {
        if usize::from(id.0) < self.names.len() {
            Ok(())
        } else {
            Err(TaintLatticeError::UnknownLabel { id })
        }
    }
}

const fn own_bit(id: TaintLabelId) -> u128 {
    1u128 << (id.0 as usize).saturating_sub(1)
}

fn strip_hash(name: &str) -> &str {
    let trimmed = name.trim();
    trimmed.strip_prefix('#').unwrap_or(trimmed)
}
