//! Carrier-partitioned canonical DNF normalizer (`O(n log n)` closed Boolean
//! algebra on all scalar carriers + factored compound clauses).

use crate::carrier::{Carrier, CarrierMask};
use crate::dnf_atom::AtomSet;
use crate::dnf_compound::CompoundDnf;
pub(crate) use crate::dnf_eval::normalize_payload_dnf;
pub use crate::dnf_eval::{normalize_conj_diff_dnf, normalize_diff_dnf, normalize_dnf};
pub use crate::dnf_scalar::{FloatSet, IntClause, IntSet};
use crate::error::TypeRefusal;
use crate::float_domain::FloatKind;

/// Complete carrier-partitioned DNF for a type expression.
#[derive(Clone, Debug)]
pub struct Dnf {
    /// Unit carrier membership.
    pub unit: bool,
    /// Bool carrier 2-bit mask (`0b01 = false`, `0b10 = true`).
    pub bool_bits: u8,
    /// Integer carrier subset.
    pub int: IntSet,
    /// Rational carrier membership.
    pub rat: bool,
    /// IEEE `f16` carrier subset.
    pub f16: FloatSet,
    /// IEEE `bf16` carrier subset.
    pub bf16: FloatSet,
    /// IEEE `f32` carrier subset.
    pub f32: FloatSet,
    /// IEEE `f64` carrier subset.
    pub f64: FloatSet,
    /// `Utf8String` carrier membership.
    pub str_ty: bool,
    /// `Bytes` carrier membership.
    pub bytes_ty: bool,
    /// Atom carrier closed Boolean subset.
    pub atoms: AtomSet,
    /// Tuple carrier factored DNF.
    pub tuples: CompoundDnf,
    /// Function carrier factored DNF.
    pub fns: CompoundDnf,
    /// Array carrier factored DNF.
    pub arrays: CompoundDnf,
    /// Set carrier factored DNF.
    pub sets: CompoundDnf,
    /// Morphism/Map carrier factored DNF.
    pub maps: CompoundDnf,
    /// Structural record / struct carrier factored DNF.
    pub structs: CompoundDnf,
    /// Ordered interval range carrier factored DNF.
    pub ranges: CompoundDnf,
}

impl Dnf {
    /// Empty DNF (`never`).
    #[must_use]
    pub fn empty() -> Self {
        Self {
            unit: false,
            bool_bits: 0,
            int: IntSet::empty(),
            rat: false,
            f16: FloatSet::empty(),
            bf16: FloatSet::empty(),
            f32: FloatSet::empty(),
            f64: FloatSet::empty(),
            str_ty: false,
            bytes_ty: false,
            atoms: AtomSet::empty(),
            tuples: CompoundDnf::Empty,
            fns: CompoundDnf::Empty,
            arrays: CompoundDnf::Empty,
            sets: CompoundDnf::Empty,
            maps: CompoundDnf::Empty,
            structs: CompoundDnf::Empty,
            ranges: CompoundDnf::Empty,
        }
    }

    /// Universal DNF (`any`).
    #[must_use]
    pub fn full() -> Self {
        Self {
            unit: true,
            bool_bits: 0b11,
            int: IntSet::full(),
            rat: true,
            f16: FloatSet::full(FloatKind::F16),
            bf16: FloatSet::full(FloatKind::Bf16),
            f32: FloatSet::full(FloatKind::F32),
            f64: FloatSet::full(FloatKind::F64),
            str_ty: true,
            bytes_ty: true,
            atoms: AtomSet::all(),
            tuples: CompoundDnf::UniverseMinus(Vec::new()),
            fns: CompoundDnf::UniverseMinus(Vec::new()),
            arrays: CompoundDnf::UniverseMinus(Vec::new()),
            sets: CompoundDnf::UniverseMinus(Vec::new()),
            maps: CompoundDnf::UniverseMinus(Vec::new()),
            structs: CompoundDnf::UniverseMinus(Vec::new()),
            ranges: CompoundDnf::UniverseMinus(Vec::new()),
        }
    }

    /// Componentwise complement `!self`.
    pub fn complement(self) -> Result<Self, TypeRefusal> {
        Ok(Self {
            unit: !self.unit,
            bool_bits: (!self.bool_bits) & 0b11,
            int: self.int.complement()?,
            rat: !self.rat,
            f16: self.f16.neg(FloatKind::F16),
            bf16: self.bf16.neg(FloatKind::Bf16),
            f32: self.f32.neg(FloatKind::F32),
            f64: self.f64.neg(FloatKind::F64),
            str_ty: !self.str_ty,
            bytes_ty: !self.bytes_ty,
            atoms: self.atoms.complement(),
            tuples: self.tuples.neg(Carrier::Tuple)?,
            fns: self.fns.neg(Carrier::Fn)?,
            arrays: self.arrays.neg(Carrier::Array)?,
            sets: self.sets.neg(Carrier::Set)?,
            maps: self.maps.neg(Carrier::Map)?,
            structs: self.structs.neg(Carrier::Struct)?,
            ranges: self.ranges.neg(Carrier::Range)?,
        })
    }

    /// Componentwise `O(n log n)` union of an iterator of [`Dnf`]s (accumulates
    /// float ranges and pure integer spans before sorting once at the end).
    #[must_use]
    pub fn union_many(items: impl IntoIterator<Item = Self>) -> Self {
        let mut acc = Self::empty();
        let mut int_items = Vec::new();
        for item in items {
            acc.unit |= item.unit;
            acc.bool_bits |= item.bool_bits;
            if !item.int.is_syntactically_empty() {
                int_items.push(item.int);
            }
            acc.rat |= item.rat;
            acc.f16.push_unmerged(item.f16);
            acc.bf16.push_unmerged(item.bf16);
            acc.f32.push_unmerged(item.f32);
            acc.f64.push_unmerged(item.f64);
            acc.str_ty |= item.str_ty;
            acc.bytes_ty |= item.bytes_ty;
            acc.atoms = acc.atoms.union(item.atoms);
            acc.tuples = acc.tuples.union(item.tuples);
            acc.fns = acc.fns.union(item.fns);
            acc.arrays = acc.arrays.union(item.arrays);
            acc.sets = acc.sets.union(item.sets);
            acc.maps = acc.maps.union(item.maps);
            acc.structs = acc.structs.union(item.structs);
            acc.ranges = acc.ranges.union(item.ranges);
        }
        acc.int = IntSet::union_many(int_items);
        acc.f16.finish_merge();
        acc.bf16.finish_merge();
        acc.f32.finish_merge();
        acc.f64.finish_merge();
        acc
    }

    /// Componentwise union `self | other` without intermediate vector allocation.
    #[must_use]
    pub fn union(self, other: Self) -> Self {
        Self {
            unit: self.unit || other.unit,
            bool_bits: self.bool_bits | other.bool_bits,
            int: self.int.union(other.int),
            rat: self.rat || other.rat,
            f16: self.f16.union(other.f16),
            bf16: self.bf16.union(other.bf16),
            f32: self.f32.union(other.f32),
            f64: self.f64.union(other.f64),
            str_ty: self.str_ty || other.str_ty,
            bytes_ty: self.bytes_ty || other.bytes_ty,
            atoms: self.atoms.union(other.atoms),
            tuples: self.tuples.union(other.tuples),
            fns: self.fns.union(other.fns),
            arrays: self.arrays.union(other.arrays),
            sets: self.sets.union(other.sets),
            maps: self.maps.union(other.maps),
            structs: self.structs.union(other.structs),
            ranges: self.ranges.union(other.ranges),
        }
    }

    /// Balanced pairwise intersection of an iterator of [`Dnf`] values so
    /// `n`-way compound intersections copy `O(n log n)` literals instead of `O(n^2)`.
    pub fn inter_many(items: impl IntoIterator<Item = Self>) -> Result<Self, TypeRefusal> {
        let mut iter = items.into_iter();
        let Some(first) = iter.next() else {
            return Ok(Self::full());
        };
        let Some(second) = iter.next() else {
            return Ok(first);
        };
        let Some(third) = iter.next() else {
            return first.inter(second);
        };
        let mut layer: Vec<Self> = Vec::with_capacity(iter.size_hint().0 + 3);
        layer.push(first);
        layer.push(second);
        layer.push(third);
        layer.extend(iter);
        while layer.len() > 1 {
            let mut next = Vec::with_capacity(layer.len().div_ceil(2));
            let mut iter = layer.into_iter();
            while let Some(a) = iter.next() {
                if let Some(b) = iter.next() {
                    next.push(a.inter(b)?);
                } else {
                    next.push(a);
                }
            }
            layer = next;
        }
        Ok(layer.pop().unwrap_or_else(Self::full))
    }

    /// Componentwise intersection `self & other`.
    pub fn inter(self, other: Self) -> Result<Self, TypeRefusal> {
        Ok(Self {
            unit: self.unit && other.unit,
            bool_bits: self.bool_bits & other.bool_bits,
            int: self.int.inter(other.int)?,
            rat: self.rat && other.rat,
            f16: self.f16.inter(&other.f16),
            bf16: self.bf16.inter(&other.bf16),
            f32: self.f32.inter(&other.f32),
            f64: self.f64.inter(&other.f64),
            str_ty: self.str_ty && other.str_ty,
            bytes_ty: self.bytes_ty && other.bytes_ty,
            atoms: self.atoms.inter(other.atoms),
            tuples: self.tuples.inter(other.tuples, Carrier::Tuple)?,
            fns: self.fns.inter(other.fns, Carrier::Fn)?,
            arrays: self.arrays.inter(other.arrays, Carrier::Array)?,
            sets: self.sets.inter(other.sets, Carrier::Set)?,
            maps: self.maps.inter(other.maps, Carrier::Map)?,
            structs: self.structs.inter(other.structs, Carrier::Struct)?,
            ranges: self.ranges.inter(other.ranges, Carrier::Range)?,
        })
    }

    /// Returns the mask of carriers syntactically present in `self`.
    #[must_use]
    pub fn active_carriers(&self) -> CarrierMask {
        let flags = [
            (self.unit, Carrier::Unit),
            (self.bool_bits != 0, Carrier::Bool),
            (!self.int.is_syntactically_empty(), Carrier::Int),
            (self.rat, Carrier::Rat),
            (!self.f16.is_empty(), Carrier::F16),
            (!self.bf16.is_empty(), Carrier::Bf16),
            (!self.f32.is_empty(), Carrier::F32),
            (!self.f64.is_empty(), Carrier::F64),
            (self.str_ty, Carrier::Utf8String),
            (self.bytes_ty, Carrier::Bytes),
            (!self.atoms.is_syntactically_empty(), Carrier::Atom),
            (!self.tuples.is_empty(), Carrier::Tuple),
            (!self.fns.is_empty(), Carrier::Fn),
            (!self.arrays.is_empty(), Carrier::Array),
            (!self.sets.is_empty(), Carrier::Set),
            (!self.maps.is_empty(), Carrier::Map),
            (!self.structs.is_empty(), Carrier::Struct),
            (!self.ranges.is_empty(), Carrier::Range),
        ];
        flags.into_iter().fold(CarrierMask::EMPTY, |acc, (on, c)| {
            if on { acc.union(c.mask()) } else { acc }
        })
    }
}
