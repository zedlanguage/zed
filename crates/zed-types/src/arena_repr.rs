//! Carrier-mask computation and Perceus RC value representation classification
//! for [`TypeArena`].

use zed_domains::{Bound, IntDomain};
use zed_num::Int;

use crate::arena::{TypeArena, TypeId, TypeNode, is_int_top};
use crate::carrier::{Carrier, CarrierMask, ValueRepr};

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
        TypeNode::Fn { .. } => Carrier::Fn.mask(),
        TypeNode::Array(_) => Carrier::Array.mask(),
        TypeNode::Set(_) => Carrier::Set.mask(),
        TypeNode::Morphism { .. } => Carrier::Map.mask(),
        TypeNode::Union(items) => items
            .iter()
            .fold(CarrierMask::EMPTY, |acc, &id| acc.union(arena.carriers(id))),
        TypeNode::Inter(items) => items
            .iter()
            .fold(CarrierMask::ALL, |acc, &id| acc.inter(arena.carriers(id))),
        TypeNode::Neg(inner) => CarrierMask::ALL.diff(arena.full_carriers(*inner)),
        TypeNode::Diff(lhs, rhs) => arena.carriers(*lhs).diff(arena.full_carriers(*rhs)),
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
    let mut acc: Option<ValueRepr> = None;
    while let Some(cur) = stack.pop() {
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
            | TypeNode::Array(_)
            | TypeNode::Set(_)
            | TypeNode::Morphism { .. } => ValueRepr::HeapRc,
            TypeNode::Union(items) => {
                stack.extend(items.iter().copied());
                continue;
            }
            TypeNode::Diff(lhs, _) => {
                stack.push(*lhs);
                continue;
            }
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
