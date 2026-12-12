//! Canonical `O(k log k)` algebraic normalization for [`TypeArena::union`],
//! [`TypeArena::inter`], and [`TypeArena::diff`].

use zed_domains::{Bound, Congruence, FiniteSet, IntDomain, Interval};
use zed_num::{DEFAULT_CRT_MAX_BITS, Int};

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::carrier::{Carrier, CarrierMask};
use crate::float_domain::{FloatDomain, FloatKind, merge_float_domains};
use crate::int_set::{IntSpan, merge_int_spans};
use crate::record::{RecordType, intersect_records};

/// Iteratively flattens nested `Union` nodes and canonicalizes in `O(k log k)`.
pub(crate) fn build_union(arena: &mut TypeArena, mut stack: Vec<TypeId>) -> TypeId {
    let mut flat = Vec::new();
    while let Some(id) = stack.pop() {
        if id == arena.never {
            continue;
        }
        if id == arena.any {
            return arena.any;
        }
        if let Some(TypeNode::Union(children)) = arena.get(id) {
            stack.extend(children.iter().copied());
        } else {
            flat.push(id);
        }
    }
    if flat.is_empty() {
        return arena.never;
    }
    flat.sort_unstable();
    flat.dedup();
    if has_complementary_pair(arena, &flat) {
        return arena.any;
    }
    let normalized = merge_union_members(arena, &flat);
    finalize_union(arena, normalized)
}

fn merge_union_members(arena: &mut TypeArena, flat: &[TypeId]) -> Vec<TypeId> {
    let mut bool_bits = 0u8;
    let mut pure_int_spans: Vec<IntSpan> = Vec::new();
    let mut finite_int_elems: Vec<Int> = Vec::new();
    let mut float_buckets: [Vec<FloatDomain>; 4] = Default::default();
    let mut has_any_atom = false;
    let mut has_any_struct = false;
    let mut rest: Vec<TypeId> = Vec::new();

    for &id in flat {
        let Some(node) = arena.get(id) else {
            continue;
        };
        match node {
            TypeNode::Bool => bool_bits = 0b11,
            TypeNode::BoolLit(false) => bool_bits |= 0b01,
            TypeNode::BoolLit(true) => bool_bits |= 0b10,
            TypeNode::Int(dom) => {
                if let Some(set) = dom.finite_set() {
                    finite_int_elems.extend(set.iter().cloned());
                } else if dom.congruence().is_top() {
                    if let Some(sp) = IntSpan::from_interval(dom.interval()) {
                        pure_int_spans.push(sp);
                    }
                } else {
                    rest.push(id);
                }
            }
            TypeNode::Float(fd) => float_buckets[float_bucket_idx(fd.kind())].push(*fd),
            TypeNode::AnyAtom => {
                has_any_atom = true;
                rest.push(id);
            }
            TypeNode::Record(rec) if rec.is_any_struct() => {
                has_any_struct = true;
                rest.push(id);
            }
            _ => rest.push(id),
        }
    }

    if has_any_atom {
        rest.retain(|&id| {
            !matches!(
                arena.get(id),
                Some(TypeNode::Atom(_) | TypeNode::AtomPayload { .. })
            )
        });
    }
    if has_any_struct {
        rest.retain(|&id| {
            id == arena.any_struct || !matches!(arena.get(id), Some(TypeNode::Record(_)))
        });
    }
    emit_bool_union(arena, bool_bits, &mut rest);
    emit_int_union(arena, pure_int_spans, finite_int_elems, &mut rest);
    emit_float_unions(arena, &float_buckets, &mut rest);
    rest
}

fn emit_bool_union(arena: &TypeArena, bits: u8, out: &mut Vec<TypeId>) {
    match bits {
        0b01 => out.push(arena.bool_false),
        0b10 => out.push(arena.bool_true),
        0b11 => out.push(arena.bool_ty),
        _ => {}
    }
}

fn emit_int_union(
    arena: &mut TypeArena,
    mut spans: Vec<IntSpan>,
    mut finite_elems: Vec<Int>,
    out: &mut Vec<TypeId>,
) {
    if spans.is_empty() && finite_elems.is_empty() {
        return;
    }
    // Fold contiguous finite-element runs that overlap or touch a span in
    // O((S + F) log(S + F)) so unions like `int[0..=5] | {6, 7}` collapse
    // associatively into `int[0..=7]`.
    if !spans.is_empty() {
        merge_int_spans(&mut spans);
        let base_len = spans.len();
        let mut remaining = Vec::new();
        if !finite_elems.is_empty() {
            finite_elems.sort();
            finite_elems.dedup();
            let one = Int::one();
            let mut i = 0usize;
            while i < finite_elems.len() {
                let mut j = i + 1;
                while j < finite_elems.len() && finite_elems[j - 1].add(&one) == finite_elems[j] {
                    j += 1;
                }
                let r_lo = &finite_elems[i];
                let r_hi = &finite_elems[j - 1];
                let lo_key = Bound::Finite(r_lo.clone());
                let idx = spans[..base_len].partition_point(|sp| sp.hi < lo_key);
                let touches_right = idx < base_len && matches!(&spans[idx].lo, Bound::NegInf)
                    || (idx < base_len
                        && matches!(&spans[idx].lo, Bound::Finite(lo) if r_hi.add(&one) >= *lo));
                let touches_left = idx > 0
                    && matches!(&spans[idx - 1].hi, Bound::Finite(hi) if hi.add(&one) >= *r_lo);
                if touches_left || touches_right {
                    spans.push(IntSpan {
                        lo: Bound::Finite(r_lo.clone()),
                        hi: Bound::Finite(r_hi.clone()),
                    });
                } else {
                    remaining.extend_from_slice(&finite_elems[i..j]);
                }
                i = j;
            }
            merge_int_spans(&mut spans);
        }
        for sp in spans {
            out.push(arena.int_interval(sp.to_interval()));
        }
        if !remaining.is_empty() {
            out.push(arena.int_set(FiniteSet::from_vec(remaining)));
        }
        return;
    }
    if !finite_elems.is_empty() {
        let set = FiniteSet::from_vec(finite_elems);
        out.push(arena.int_set(set));
    }
}

fn emit_float_unions(
    arena: &mut TypeArena,
    buckets: &[Vec<FloatDomain>; 4],
    out: &mut Vec<TypeId>,
) {
    const KINDS: [FloatKind; 4] = [
        FloatKind::F16,
        FloatKind::Bf16,
        FloatKind::F32,
        FloatKind::F64,
    ];
    for (kind, items) in KINDS.into_iter().zip(buckets.iter()) {
        if items.is_empty() {
            continue;
        }
        for merged in merge_float_domains(kind, items) {
            out.push(arena.float(merged));
        }
    }
}

fn finalize_union(arena: &mut TypeArena, mut members: Vec<TypeId>) -> TypeId {
    members.sort_unstable();
    members.dedup();
    match members.as_slice() {
        [] => arena.never,
        [only] => *only,
        _ => arena.intern_raw(TypeNode::Union(members.into_boxed_slice())),
    }
}

/// Iteratively flattens nested `Inter` nodes and canonicalizes in `O(k log k)`.
pub(crate) fn build_inter(arena: &mut TypeArena, mut stack: Vec<TypeId>) -> TypeId {
    let mut flat = Vec::new();
    while let Some(id) = stack.pop() {
        if id == arena.any {
            continue;
        }
        if id == arena.never {
            return arena.never;
        }
        if let Some(TypeNode::Inter(children)) = arena.get(id) {
            stack.extend(children.iter().copied());
        } else {
            flat.push(id);
        }
    }
    if flat.is_empty() {
        return arena.any;
    }
    flat.sort_unstable();
    flat.dedup();
    if has_complementary_pair(arena, &flat) {
        return arena.never;
    }
    let mask = flat
        .iter()
        .fold(CarrierMask::ALL, |acc, &id| acc.inter(arena.carriers(id)));
    if mask.is_empty() {
        return arena.never;
    }
    // Positive carrier mask excluding `Neg(_)` operands so a negation never
    // eliminates itself when testing whether it is redundant.
    let pos_mask = flat.iter().fold(CarrierMask::ALL, |acc, &id| {
        if matches!(arena.get(id), Some(TypeNode::Neg(_))) {
            acc
        } else {
            acc.inter(arena.carriers(id))
        }
    });
    simplify_inter(arena, &flat, pos_mask)
}

struct InterAcc {
    bool_bits: u8,
    has_bool: bool,
    int_acc: Option<IntDomain>,
    float_acc: Option<FloatDomain>,
    bare_atom: Option<zed_intern::SymId>,
    payload_tag: Option<zed_intern::SymId>,
    payload_parts: Vec<TypeId>,
    records: Vec<RecordType>,
    rest: Vec<TypeId>,
}

impl InterAcc {
    fn new() -> Self {
        Self {
            bool_bits: 0b11,
            has_bool: false,
            int_acc: None,
            float_acc: None,
            bare_atom: None,
            payload_tag: None,
            payload_parts: Vec::new(),
            records: Vec::new(),
            rest: Vec::new(),
        }
    }

    fn absorb(&mut self, arena: &TypeArena, id: TypeId, pos_mask: CarrierMask) -> bool {
        let Some(node) = arena.get(id) else {
            return true;
        };
        match node {
            TypeNode::Bool => self.has_bool = true,
            TypeNode::BoolLit(b) => {
                self.has_bool = true;
                self.bool_bits &= if *b { 0b10 } else { 0b01 };
            }
            TypeNode::Int(dom) => match &self.int_acc {
                None => self.int_acc = Some(dom.clone()),
                Some(prev) => match prev.meet(dom, DEFAULT_CRT_MAX_BITS) {
                    Ok(Some(m)) => self.int_acc = Some(m),
                    Ok(None) => return false,
                    Err(_) => self.rest.push(id),
                },
            },
            TypeNode::Float(fd) => match self.float_acc {
                None => self.float_acc = Some(*fd),
                Some(prev) => match prev.meet(*fd) {
                    Some(m) => self.float_acc = Some(m),
                    None => return false,
                },
            },
            TypeNode::Atom(sym) => {
                if self.payload_tag.is_some() || self.bare_atom.is_some_and(|prev| prev != *sym) {
                    return false;
                }
                self.bare_atom = Some(*sym);
            }
            TypeNode::AtomPayload { tag, payload } => {
                if self.bare_atom.is_some() || self.payload_tag.is_some_and(|prev| prev != *tag) {
                    return false;
                }
                self.payload_tag = Some(*tag);
                self.payload_parts.push(*payload);
            }
            TypeNode::AnyAtom => {
                if self.bare_atom.is_none() && self.payload_tag.is_none() {
                    self.rest.push(id);
                }
            }
            TypeNode::Record(rec) => self.records.push(rec.clone()),
            TypeNode::Neg(inner) => self.absorb_neg(arena, id, *inner, pos_mask),
            _ => self.rest.push(id),
        }
        true
    }

    fn absorb_neg(&mut self, arena: &TypeArena, id: TypeId, inner: TypeId, pos_mask: CarrierMask) {
        if !arena.carriers(inner).intersects(pos_mask) {
            return;
        }
        if pos_mask == Carrier::Bool.mask()
            && let Some(TypeNode::BoolLit(b)) = arena.get(inner)
        {
            self.has_bool = true;
            self.bool_bits &= if *b { 0b01 } else { 0b10 };
            return;
        }
        self.rest.push(id);
    }

    fn finish(mut self, arena: &mut TypeArena) -> TypeId {
        if self.has_bool {
            match self.bool_bits {
                0 => return arena.never,
                0b01 => self.rest.push(arena.bool_false),
                0b10 => self.rest.push(arena.bool_true),
                _ => self.rest.push(arena.bool_ty),
            }
        }
        if let Some(dom) = self.int_acc {
            self.rest.push(arena.int_domain(dom));
        }
        if let Some(fd) = self.float_acc {
            self.rest.push(arena.float(fd));
        }
        if let Some(sym) = self.bare_atom {
            self.rest.retain(|&id| id != arena.any_atom);
            self.rest.push(arena.atom(sym));
        }
        if let Some(tag) = self.payload_tag {
            self.rest.retain(|&id| id != arena.any_atom);
            let merged_payload = arena.inter(self.payload_parts);
            let atom_id = arena.atom_payload(tag, merged_payload);
            if atom_id == arena.never {
                return arena.never;
            }
            self.rest.push(atom_id);
        }
        if !self.records.is_empty() {
            let Some(merged) = intersect_records(arena, &self.records) else {
                return arena.never;
            };
            let rec_id = if merged.is_any_struct() {
                arena.any_struct
            } else {
                arena.intern_raw(TypeNode::Record(merged))
            };
            self.rest.push(rec_id);
        }
        finalize_inter(arena, self.rest)
    }
}

fn simplify_inter(arena: &mut TypeArena, flat: &[TypeId], pos_mask: CarrierMask) -> TypeId {
    let mut acc = InterAcc::new();
    for &id in flat {
        if !acc.absorb(arena, id, pos_mask) {
            return arena.never;
        }
    }
    acc.finish(arena)
}

fn finalize_inter(arena: &mut TypeArena, mut members: Vec<TypeId>) -> TypeId {
    members.sort_unstable();
    members.dedup();
    match members.as_slice() {
        [] => arena.any,
        [only] => *only,
        _ => arena.intern_raw(TypeNode::Inter(members.into_boxed_slice())),
    }
}

/// Canonical constructor for set difference `lhs \ rhs`.
pub(crate) fn build_diff(arena: &mut TypeArena, lhs: TypeId, rhs: TypeId) -> TypeId {
    if lhs == arena.never || rhs == arena.any || lhs == rhs {
        return arena.never;
    }
    if rhs == arena.never {
        return lhs;
    }
    if lhs == arena.any {
        return arena.neg(rhs);
    }
    if !arena.carriers(lhs).intersects(arena.carriers(rhs)) {
        return lhs;
    }
    if arena
        .carriers(lhs)
        .diff(arena.full_carriers(rhs))
        .is_empty()
    {
        return arena.never;
    }
    if let (Some(TypeNode::Bool), Some(TypeNode::BoolLit(b))) = (arena.get(lhs), arena.get(rhs)) {
        return arena.bool_lit(!*b);
    }
    if let (Some(TypeNode::Int(a)), Some(TypeNode::Int(b))) = (arena.get(lhs), arena.get(rhs))
        && let Some(reduced) = try_exact_int_diff(a, b)
    {
        return match reduced {
            None => arena.never,
            Some(dom) => arena.int_domain(dom),
        };
    }
    arena.intern_raw(TypeNode::Diff(lhs, rhs))
}

fn try_exact_int_diff(lhs: &IntDomain, rhs: &IntDomain) -> Option<Option<IntDomain>> {
    if lhs.is_subset_of(rhs) {
        return Some(None);
    }
    if let Some(lhs_set) = lhs.finite_set() {
        let filtered = lhs_set.filter(|x| !rhs.contains(x));
        return Some(IntDomain::reduce(
            Interval::top(),
            Congruence::top(),
            Some(filtered),
        ));
    }
    None
}

fn has_complementary_pair(arena: &TypeArena, sorted: &[TypeId]) -> bool {
    for &id in sorted {
        if let Some(TypeNode::Neg(inner)) = arena.get(id)
            && sorted.binary_search(inner).is_ok()
        {
            return true;
        }
    }
    false
}

const fn float_bucket_idx(kind: FloatKind) -> usize {
    match kind {
        FloatKind::F16 => 0,
        FloatKind::Bf16 => 1,
        FloatKind::F32 => 2,
        FloatKind::F64 => 3,
    }
}
