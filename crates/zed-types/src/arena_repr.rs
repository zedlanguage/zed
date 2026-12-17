//! Carrier-mask computation and Perceus RC value representation classification
//! for [`TypeArena`].

use zed_domains::{
    Bound, Congruence, FiniteSet, FloatInterval16, FloatInterval32, FloatInterval64,
    FloatIntervalBf16, IntDomain, Interval,
};
use zed_hash::FastHashSet;
use zed_num::Int;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::arena_ops::{build_diff, build_inter, build_union};
use crate::carrier::{Carrier, CarrierMask, ValueRepr};
use crate::coll_rules::is_finite_type;
use crate::float_domain::FloatDomain;
use crate::mu::compute_mu_carriers_and_full;

pub(crate) fn compute_node_carriers(
    arena: &TypeArena,
    node: &TypeNode,
) -> (CarrierMask, CarrierMask) {
    if let TypeNode::Mu { body, .. } = node {
        return compute_mu_carriers_and_full(arena, *body);
    }
    (
        compute_carriers(arena, node),
        compute_full_carriers(arena, node),
    )
}

pub(crate) fn compute_carriers(arena: &TypeArena, node: &TypeNode) -> CarrierMask {
    match node {
        TypeNode::Never => CarrierMask::EMPTY,
        TypeNode::Any => CarrierMask::ALL,
        TypeNode::Unit => Carrier::Unit.mask(),
        TypeNode::Bool | TypeNode::BoolLit(_) => Carrier::Bool.mask(),
        TypeNode::Int(_) => Carrier::Int.mask(),
        TypeNode::Rat => Carrier::Rat.mask(),
        TypeNode::Float(fd) => fd.carrier().mask(),
        TypeNode::Utf8String => Carrier::Utf8String.mask(),
        TypeNode::Bytes => Carrier::Bytes.mask(),
        TypeNode::AnyAtom | TypeNode::Atom(_) | TypeNode::AtomPayload { .. } => {
            Carrier::Atom.mask()
        }
        TypeNode::Tuple(_) => Carrier::Tuple.mask(),
        TypeNode::Record(_) => Carrier::Struct.mask(),
        TypeNode::Fn { params, .. } => {
            if params.len() == 1 {
                Carrier::Fn
                    .mask()
                    .union(Carrier::Map.mask())
                    .union(Carrier::Array.mask())
                    .union(Carrier::Set.mask())
            } else {
                Carrier::Fn.mask()
            }
        }
        TypeNode::Array { .. } => Carrier::Array.mask(),
        TypeNode::Set(_) => Carrier::Set.mask(),
        TypeNode::Morphism { .. } => Carrier::Map.mask().union(Carrier::Set.mask()),
        TypeNode::BiMap { .. } => Carrier::Map.mask(),
        TypeNode::Range { .. } => Carrier::Range.mask(),
        TypeNode::Union(items) => items
            .iter()
            .fold(CarrierMask::EMPTY, |acc, &id| acc.union(arena.carriers(id))),
        TypeNode::Inter(items) => items
            .iter()
            .fold(CarrierMask::ALL, |acc, &id| acc.inter(arena.carriers(id))),
        TypeNode::Neg(inner) => CarrierMask::ALL.diff(arena.full_carriers(*inner)),
        TypeNode::Diff(lhs, rhs) => arena.carriers(*lhs).diff(arena.full_carriers(*rhs)),
        TypeNode::MuVar(_) => CarrierMask::ALL,
        TypeNode::Mu { body, .. } => compute_mu_carriers_and_full(arena, *body).0,
    }
}

pub(crate) fn compute_full_carriers(arena: &TypeArena, node: &TypeNode) -> CarrierMask {
    match node {
        TypeNode::Any => CarrierMask::ALL,
        TypeNode::Unit => Carrier::Unit.mask(),
        TypeNode::Bool => Carrier::Bool.mask(),
        TypeNode::Int(dom) if is_int_top(dom) => Carrier::Int.mask(),
        TypeNode::Rat => Carrier::Rat.mask(),
        TypeNode::Float(fd) if fd.is_top() => fd.carrier().mask(),
        TypeNode::Utf8String => Carrier::Utf8String.mask(),
        TypeNode::Bytes => Carrier::Bytes.mask(),
        TypeNode::AnyAtom => Carrier::Atom.mask(),
        TypeNode::Record(rec) if rec.is_any_struct() => Carrier::Struct.mask(),
        TypeNode::Union(items) => items.iter().fold(CarrierMask::EMPTY, |acc, &id| {
            acc.union(arena.full_carriers(id))
        }),
        TypeNode::Inter(items) => items.iter().fold(CarrierMask::ALL, |acc, &id| {
            acc.inter(arena.full_carriers(id))
        }),
        TypeNode::Neg(inner) => arena.carriers(*inner).complement(),
        TypeNode::Diff(lhs, rhs) => arena.full_carriers(*lhs).diff(arena.carriers(*rhs)),
        _ => CarrierMask::EMPTY,
    }
}

pub(crate) fn classify_type_repr(arena: &TypeArena, id: TypeId) -> ValueRepr {
    let mut stack = vec![id];
    let mut visited = FastHashSet::default();
    let mut acc: Option<ValueRepr> = None;
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let Some(node) = arena.get(cur) else {
            return ValueRepr::Mixed;
        };
        let part = match node {
            TypeNode::Never => continue,
            TypeNode::Unit
            | TypeNode::Bool
            | TypeNode::BoolLit(_)
            | TypeNode::Float(_)
            | TypeNode::Atom(_) => ValueRepr::UnboxedScalar,
            TypeNode::Int(dom) => {
                if int_fits_machine_word(dom) {
                    ValueRepr::UnboxedScalar
                } else {
                    ValueRepr::Mixed
                }
            }
            TypeNode::Rat
            | TypeNode::Utf8String
            | TypeNode::Bytes
            | TypeNode::AtomPayload { .. }
            | TypeNode::Tuple(_)
            | TypeNode::Record(_)
            | TypeNode::Fn { .. }
            | TypeNode::Array { .. }
            | TypeNode::Set(_)
            | TypeNode::Morphism { .. }
            | TypeNode::BiMap { .. }
            | TypeNode::Range { .. } => ValueRepr::HeapRc,
            TypeNode::Union(items) => {
                stack.extend(items.iter().copied());
                continue;
            }
            TypeNode::Diff(lhs, _) => {
                stack.push(*lhs);
                continue;
            }
            TypeNode::Mu { body, .. } => {
                stack.push(arena.unfolded_mu(cur).unwrap_or(*body));
                continue;
            }
            TypeNode::MuVar(_) => ValueRepr::Mixed,
            TypeNode::Inter(_) | TypeNode::Neg(_) | TypeNode::Any | TypeNode::AnyAtom => {
                arena.carriers(cur).repr()
            }
        };
        acc = Some(match acc {
            None => part,
            Some(prev) => prev.union(part),
        });
        if acc == Some(ValueRepr::Mixed) {
            return ValueRepr::Mixed;
        }
    }
    acc.unwrap_or(ValueRepr::UnboxedScalar)
}

fn int_fits_machine_word(dom: &IntDomain) -> bool {
    let (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) =
        (dom.interval().lo(), dom.interval().hi())
    else {
        return false;
    };
    let fits_i64 = *lo >= Int::from(i64::MIN) && *hi <= Int::from(i64::MAX);
    let fits_u64 = !lo.is_negative() && *hi <= Int::from(u64::MAX);
    fits_i64 || fits_u64
}

impl TypeArena {
    /// Interns a refined integer interval (collapsing empty to `never`).
    pub fn int_interval(&mut self, interval: Interval) -> TypeId {
        match IntDomain::reduce(interval, Congruence::top(), None) {
            Some(dom) => self.int_domain(dom),
            None => self.never,
        }
    }

    /// Interns a non-empty [`IntDomain`] (reusing `self.int_ty` when unconstrained).
    pub fn int_domain(&mut self, domain: IntDomain) -> TypeId {
        if is_int_top(&domain) {
            self.int_ty
        } else {
            self.intern_raw(TypeNode::Int(domain))
        }
    }

    /// Interns an exact singleton integer `{n}`.
    pub fn int_singleton(&mut self, n: Int) -> TypeId {
        self.int_domain(IntDomain::singleton(n))
    }

    /// Interns an exact finite integer set `{v1, v2, ...}` (empty -> `never`).
    pub fn int_set(&mut self, set: FiniteSet<Int>) -> TypeId {
        match IntDomain::reduce(Interval::top(), Congruence::top(), Some(set)) {
            Some(dom) => self.int_domain(dom),
            None => self.never,
        }
    }

    /// Interns a modular congruence `x ≡ residue (mod modulus)` over all integers.
    pub fn int_congruence(&mut self, cong: Congruence) -> TypeId {
        match IntDomain::reduce(Interval::top(), cong, None) {
            Some(dom) => self.int_domain(dom),
            None => self.never,
        }
    }

    /// Interns an unconstrained-length array / persistent vector type `[elem]`.
    pub fn array(&mut self, elem: TypeId) -> TypeId {
        self.intern_raw(TypeNode::Array { elem, len: None })
    }

    /// Interns a length-refined array / persistent vector type `[elem; len]`.
    ///
    /// Intersects `len` with `int[0..]`, collapsing empty length domains to `never`
    /// and unconstrained `int[0..]` to `len: None`.
    pub fn array_len(&mut self, elem: TypeId, len: IntDomain) -> TypeId {
        let Some(reduced) = clip_int_domain_ge(&len, Int::zero()) else {
            return self.never;
        };
        let stored = if is_unconstrained_nonneg(&reduced) {
            None
        } else {
            Some(reduced)
        };
        self.intern_raw(TypeNode::Array { elem, len: stored })
    }

    /// Interns an exact-length array type `[elem; n]`.
    pub fn array_exact_len(&mut self, elem: TypeId, n: usize) -> TypeId {
        let len_int = Int::from(i128::try_from(n).unwrap_or(i128::MAX));
        self.array_len(elem, IntDomain::singleton(len_int))
    }

    /// Interns a set type `Set(elem)`.
    pub fn set(&mut self, elem: TypeId) -> TypeId {
        self.intern_raw(TypeNode::Set(elem))
    }

    /// Interns a finite canonical map type `Map(key, val)` (`guarantee = never`,
    /// `permission = key`, `finite = true`).
    pub fn map(&mut self, key: TypeId, val: TypeId) -> TypeId {
        self.intern_raw(TypeNode::Morphism {
            guarantee: self.never,
            permission: key,
            val,
            finite: true,
        })
    }

    /// Interns a morphism type `key -> val` (exact) or `key ->? val` (partial).
    pub fn morphism(&mut self, key: TypeId, val: TypeId, partial: bool) -> TypeId {
        let guarantee = if partial { self.never } else { key };
        self.intern_raw(TypeNode::Morphism {
            guarantee,
            permission: key,
            val,
            finite: false,
        })
    }

    /// Interns a general two-bound morphism `(guarantee .. permission) -> val`
    /// with optional static finiteness (`finite`).
    pub fn bounded_morphism(
        &mut self,
        guarantee: TypeId,
        permission: TypeId,
        val: TypeId,
        finite: bool,
    ) -> TypeId {
        self.intern_raw(TypeNode::Morphism {
            guarantee,
            permission,
            val,
            finite,
        })
    }

    /// Interns a first-class bijective map type `K <-> V` (`total = true` guarantees
    /// exact forward and inverse totality on `key` and `val`).
    pub fn bimap(&mut self, key: TypeId, val: TypeId, total: bool) -> TypeId {
        self.intern_raw(TypeNode::BiMap { key, val, total })
    }

    /// Returns the O(1) inverse view `V <-> K` for a [`TypeNode::BiMap`], satisfying
    /// `bimap_inv(bimap_inv(m)) == Some(m)` by hash-consing.
    pub fn bimap_inv(&mut self, tid: TypeId) -> Option<TypeId> {
        let TypeNode::BiMap { key, val, total } = *self.get(tid)? else {
            return None;
        };
        Some(self.bimap(val, key, total))
    }

    /// Interns a range type `Range(elem)` (canonicalizing `finite = true` when
    /// `elem` is statically finite).
    pub fn range(&mut self, elem: TypeId) -> TypeId {
        let finite = is_finite_type(self, elem);
        self.intern_raw(TypeNode::Range { elem, finite })
    }

    /// Interns a statically finite range type `Range(elem)[finite]`.
    pub fn finite_range(&mut self, elem: TypeId) -> TypeId {
        self.intern_raw(TypeNode::Range { elem, finite: true })
    }

    /// Interns a refined `f16` interval.
    pub fn f16_interval(&mut self, iv: FloatInterval16) -> TypeId {
        self.float(FloatDomain::F16(iv))
    }

    /// Interns a refined `bf16` interval.
    pub fn bf16_interval(&mut self, iv: FloatIntervalBf16) -> TypeId {
        self.float(FloatDomain::Bf16(iv))
    }

    /// Interns a refined `f32` interval.
    pub fn f32_interval(&mut self, iv: FloatInterval32) -> TypeId {
        self.float(FloatDomain::F32(iv))
    }

    /// Interns a refined `f64` interval.
    pub fn f64_interval(&mut self, iv: FloatInterval64) -> TypeId {
        self.float(FloatDomain::F64(iv))
    }

    /// Classifies the low-level memory representation (`UnboxedScalar`, `HeapRc`,
    /// or `Mixed`) of `id` for Perceus RC and native codegen.
    #[must_use]
    pub fn classify_repr(&self, id: TypeId) -> ValueRepr {
        classify_type_repr(self, id)
    }

    /// Returns `true` when every inhabitant of `id` is an unboxed scalar (zero RC ops).
    #[must_use]
    pub fn is_unboxed_scalar(&self, id: TypeId) -> bool {
        self.classify_repr(id) == ValueRepr::UnboxedScalar
    }

    /// Returns `true` when every inhabitant of `id` is a heap RC object.
    #[must_use]
    pub fn is_heap_rc(&self, id: TypeId) -> bool {
        self.classify_repr(id) == ValueRepr::HeapRc
    }
}

pub(crate) fn is_int_top(dom: &IntDomain) -> bool {
    dom.interval().is_top() && dom.congruence().is_top() && dom.finite_set().is_none()
}

/// Clips `dom` to `[min_val, +∞)` directly without invoking CRT modular
/// combination, avoiding spurious `ModulusOverflow` on wide congruences.
#[must_use]
pub(crate) fn clip_int_domain_ge(dom: &IntDomain, min_val: Int) -> Option<IntDomain> {
    let clipped_iv = dom.interval().meet(&Interval::at_least(min_val.clone()));
    if clipped_iv.is_empty() {
        return None;
    }
    let filtered_set = dom.finite_set().map(|set| {
        let kept: Vec<Int> = set.iter().filter(|x| **x >= min_val).cloned().collect();
        FiniteSet::from_vec(kept)
    });
    if filtered_set.as_ref().is_some_and(FiniteSet::is_empty) {
        return None;
    }
    IntDomain::reduce(clipped_iv, dom.congruence().clone(), filtered_set)
}

/// Returns the canonical non-negative integer domain `int[0..]`.
#[must_use]
pub(crate) fn nonneg_int_domain() -> IntDomain {
    IntDomain::reduce(Interval::at_least(Int::zero()), Congruence::top(), None)
        .unwrap_or_else(IntDomain::top)
}

/// Returns `true` when `dom` represents the unconstrained domain `int[0..]`.
#[must_use]
pub(crate) fn is_unconstrained_nonneg(dom: &IntDomain) -> bool {
    dom.finite_set().is_none()
        && dom.congruence().is_top()
        && matches!(
            dom.interval(),
            Interval::Range {
                lo: Bound::Finite(lo),
                hi: Bound::PosInf,
            } if lo.is_zero()
        )
}

impl TypeArena {
    /// Interns canonical complement `!inner` (`!never = any`, `!any = never`, `!!T = T`).
    pub fn neg(&mut self, inner: TypeId) -> TypeId {
        self.try_neg(inner).unwrap_or(self.never)
    }

    /// Interns a canonical set-theoretic union `A | B | ...` in `O(k log k)`.
    pub fn union(&mut self, members: impl IntoIterator<Item = TypeId>) -> TypeId {
        build_union(self, members.into_iter().collect())
    }

    /// Interns a canonical set-theoretic intersection `A & B & ...` in `O(k log k)`.
    pub fn inter(&mut self, members: impl IntoIterator<Item = TypeId>) -> TypeId {
        build_inter(self, members.into_iter().collect())
    }

    /// Interns a canonical set-theoretic difference `lhs \ rhs`.
    pub fn diff(&mut self, lhs: TypeId, rhs: TypeId) -> TypeId {
        build_diff(self, lhs, rhs)
    }
}
