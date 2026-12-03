//! `O(n log n)` fast pairwise parameter-domain disjointness proof for
//! overloaded function arrow intersections (`empty_fn_multi`).

use zed_domains::Bound;
use zed_hash::FastHashSet;
use zed_intern::SymId;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::carrier::{Carrier, CarrierMask};
use crate::float_domain::FloatKind;

/// Returns `true` when every pair of equal-arity arrows in `arrows` is provably
/// domain-disjoint in `O(n log n)` via single-coordinate sweep over disjoint
/// integer spans, bare/payload atoms, booleans, non-NaN float intervals, and
/// disjoint carriers.
pub(crate) fn all_arrows_fast_pairwise_disjoint(
    arena: &TypeArena,
    arrows: &[(Vec<TypeId>, TypeId)],
) -> bool {
    let Some((first_params, _)) = arrows.first() else {
        return true;
    };
    let arity = first_params.len();
    if arrows.len() < 2 {
        return true;
    }
    if arity == 0 {
        return false;
    }
    (0..arity).any(|coord| {
        let mut buckets = CoordBuckets::default();
        arrows
            .iter()
            .all(|(params, _)| buckets.insert(arena, params[coord]))
            && buckets.verify_disjoint()
    })
}

/// Same sound `O(n log n)` pairwise disjointness check restricted to `active`
/// indices into equal-arity `arrows`.
pub(crate) fn active_arrows_fast_pairwise_disjoint(
    arena: &TypeArena,
    arrows: &[(Vec<TypeId>, TypeId)],
    active: &[usize],
) -> bool {
    if active.len() < 2 {
        return true;
    }
    let arity = arrows[active[0]].0.len();
    if arity == 0 {
        return false;
    }
    (0..arity).any(|coord| {
        let mut buckets = CoordBuckets::default();
        active
            .iter()
            .all(|&idx| buckets.insert(arena, arrows[idx].0[coord]))
            && buckets.verify_disjoint()
    })
}

#[derive(Default)]
struct CoordBuckets {
    int_spans: Vec<(Bound, Bound)>,
    has_other_int: bool,
    bare_atoms: FastHashSet<SymId>,
    payload_atoms: FastHashSet<SymId>,
    has_any_atom: bool,
    bool_seen: [bool; 2],
    has_full_bool: bool,
    float_spans: [Vec<(u64, u64)>; 4],
    has_other_float: [bool; 4],
    other_carriers: CarrierMask,
}

impl CoordBuckets {
    fn insert(&mut self, arena: &TypeArena, ty: TypeId) -> bool {
        if ty == arena.never {
            return true;
        }
        match arena.get(ty) {
            Some(TypeNode::Int(dom)) => self.insert_int(dom),
            Some(TypeNode::Atom(sym)) => !self.has_any_atom && self.bare_atoms.insert(*sym),
            Some(TypeNode::AtomPayload { tag, .. }) => {
                !self.has_any_atom && self.payload_atoms.insert(*tag)
            }
            Some(TypeNode::AnyAtom) => {
                if self.has_any_atom
                    || !self.bare_atoms.is_empty()
                    || !self.payload_atoms.is_empty()
                {
                    return false;
                }
                self.has_any_atom = true;
                true
            }
            Some(TypeNode::BoolLit(b)) => {
                let idx = usize::from(*b);
                if self.has_full_bool || self.bool_seen[idx] {
                    return false;
                }
                self.bool_seen[idx] = true;
                true
            }
            Some(TypeNode::Bool) => {
                if self.has_full_bool || self.bool_seen[0] || self.bool_seen[1] {
                    return false;
                }
                self.has_full_bool = true;
                true
            }
            Some(TypeNode::Float(fd)) => self.insert_float(*fd),
            _ => {
                let mask = arena.carriers(ty);
                if mask.is_empty() {
                    return true;
                }
                if self.other_carriers.intersects(mask) {
                    return false;
                }
                self.other_carriers = self.other_carriers.union(mask);
                true
            }
        }
    }

    fn insert_int(&mut self, dom: &zed_domains::IntDomain) -> bool {
        if dom.interval().is_empty() {
            return true;
        }
        if let Some(set) = dom.finite_set() {
            if self.has_other_int {
                return false;
            }
            for x in set.iter() {
                let b = Bound::Finite(x.clone());
                self.int_spans.push((b.clone(), b));
            }
            return true;
        }
        if dom.congruence().is_top()
            && let (Some(lo), Some(hi)) = (dom.interval().lo(), dom.interval().hi())
        {
            if self.has_other_int {
                return false;
            }
            self.int_spans.push((lo.clone(), hi.clone()));
            return true;
        }
        if self.has_other_int || !self.int_spans.is_empty() {
            return false;
        }
        self.has_other_int = true;
        true
    }

    fn insert_float(&mut self, fd: crate::float_domain::FloatDomain) -> bool {
        let fi = float_kind_idx(fd.kind());
        if !fd.may_nan()
            && let Some((lo, hi)) = fd.key_range()
        {
            if self.has_other_float[fi] {
                return false;
            }
            self.float_spans[fi].push((lo, hi));
            return true;
        }
        if self.has_other_float[fi] || !self.float_spans[fi].is_empty() {
            return false;
        }
        self.has_other_float[fi] = true;
        true
    }

    fn verify_disjoint(mut self) -> bool {
        let mut refined = CarrierMask::EMPTY;
        if !self.int_spans.is_empty() || self.has_other_int {
            refined = refined.union(Carrier::Int.mask());
        }
        if !self.bare_atoms.is_empty() || !self.payload_atoms.is_empty() || self.has_any_atom {
            refined = refined.union(Carrier::Atom.mask());
        }
        if self.bool_seen[0] || self.bool_seen[1] || self.has_full_bool {
            refined = refined.union(Carrier::Bool.mask());
        }
        let f_carriers = [Carrier::F16, Carrier::Bf16, Carrier::F32, Carrier::F64];
        for (fi, c) in f_carriers.into_iter().enumerate() {
            if !self.float_spans[fi].is_empty() || self.has_other_float[fi] {
                refined = refined.union(c.mask());
            }
        }
        if self.other_carriers.intersects(refined) {
            return false;
        }
        if self.int_spans.len() >= 2 {
            self.int_spans.sort_unstable();
            if self.int_spans.windows(2).any(|w| w[0].1 >= w[1].0) {
                return false;
            }
        }
        for spans in &mut self.float_spans {
            if spans.len() >= 2 {
                spans.sort_unstable();
                if spans.windows(2).any(|w| w[0].1 >= w[1].0) {
                    return false;
                }
            }
        }
        true
    }
}

const fn float_kind_idx(kind: FloatKind) -> usize {
    match kind {
        FloatKind::F16 => 0,
        FloatKind::Bf16 => 1,
        FloatKind::F32 => 2,
        FloatKind::F64 => 3,
    }
}
