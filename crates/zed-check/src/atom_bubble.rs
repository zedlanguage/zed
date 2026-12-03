//! Unified tag-level failure-atom bubbling policies shared by struct
//! constructors, direct/overload/UFCS/prelude calls, ZIR lowering, and
//! `zed-kernel` oracle lowering.

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_types::{
    Carrier, TypeArena, TypeId, TypeNode, atom_tags, extract_atoms, has_atoms, is_empty,
    is_subtype, without_atom_tag, without_atoms,
};

/// Runtime failure-atom bubbling policy for a single call or constructor
/// argument slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AtomBubblePolicy {
    /// No runtime guard required (`arg_ty <: expected_ty`).
    None,
    /// Bubble only atoms whose tag is in this sorted deduplicated set.
    OnlyTags(Vec<SymId>),
    /// Bubble any atom whose tag is not in this sorted deduplicated allowed set.
    AllExcept(Vec<SymId>),
}

impl AtomBubblePolicy {
    /// Returns `true` when no runtime atom-bubbling check is required.
    #[must_use]
    pub const fn is_none(&self) -> bool {
        matches!(self, Self::None)
    }

    /// Returns `true` when a runtime atom value carrying `tag` must bubble out
    /// instead of entering the callee or constructor.
    #[must_use]
    pub fn should_bubble_tag(&self, tag: SymId) -> bool {
        match self {
            Self::None => false,
            Self::OnlyTags(tags) => tags.contains(&tag),
            Self::AllExcept(allowed) => !allowed.contains(&tag),
        }
    }
}

/// Computes `(arg_is_str, identity_ok)` for prelude call lowering after
/// stripping failure-atom carriers, so atom-carrying arguments (`Utf8String | #e`,
/// `int | #e`, or `#e`) lower their inner prelude body under the call-site guard.
#[must_use]
pub(crate) fn prelude_arg_flags(
    arena: &TypeArena,
    name: &str,
    first_ty: Option<TypeId>,
) -> (bool, bool) {
    let Some(ty) = first_ty else {
        return (false, false);
    };
    let non_atom = arena.carriers(ty).diff(Carrier::Atom.mask());
    let arg_is_str = non_atom.diff(Carrier::Utf8String.mask()).is_empty()
        || non_atom.diff(Carrier::Bytes.mask()).is_empty();
    let identity_ok = match name {
        "int" => non_atom.diff(Carrier::Int.mask()).is_empty(),
        "f64" => non_atom.diff(Carrier::F64.mask()).is_empty(),
        "f32" => non_atom.diff(Carrier::F32.mask()).is_empty(),
        "Utf8String" => non_atom.diff(Carrier::Utf8String.mask()).is_empty(),
        _ => false,
    };
    (arg_is_str, identity_ok)
}

/// Tag-level atom split shared by typechecking, ZIR, and kernel lowering:
/// tag `t` is kept iff every atom of tag `t` in `arg_ty` is accepted by
/// `expected_ty`; otherwise the entire tag `t` bubbles out unchanged.
pub(crate) fn split_arg_atoms(
    arena: &mut TypeArena,
    arg_ty: TypeId,
    expected_ty: TypeId,
) -> Option<(TypeId, TypeId, AtomBubblePolicy)> {
    if !has_atoms(arena, arg_ty) {
        return None;
    }
    let arg_atoms = extract_atoms(arena, arg_ty);
    if arg_atoms == arena.never {
        return None;
    }
    let pure = without_atoms(arena, arg_ty);
    if !is_subtype(arena, pure, expected_ty).unwrap_or(false) {
        return None;
    }
    let exp_atoms = extract_atoms(arena, expected_ty);
    let has_any = has_any_atom_carrier(arena, arg_atoms);
    if exp_atoms == arena.never {
        let bubble = if has_any {
            AtomBubblePolicy::AllExcept(Vec::new())
        } else {
            AtomBubblePolicy::OnlyTags(atom_tags(arena, arg_atoms))
        };
        return Some((pure, arg_atoms, bubble));
    }
    if has_any {
        split_any_atom_arg(arena, pure, arg_atoms, exp_atoms, expected_ty)
    } else {
        split_tagged_atom_arg(arena, pure, arg_atoms, exp_atoms, expected_ty)
    }
}

fn has_any_atom_carrier(arena: &TypeArena, ty: TypeId) -> bool {
    let mut stack = vec![ty];
    let mut seen: FastHashSet<TypeId> = FastHashSet::default();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) || !arena.carriers(cur).contains(Carrier::Atom) {
            continue;
        }
        match arena.get(cur) {
            Some(TypeNode::AnyAtom | TypeNode::Any | TypeNode::Neg(_)) => return true,
            Some(TypeNode::Union(items) | TypeNode::Inter(items)) => {
                stack.extend(items.iter().copied());
            }
            Some(TypeNode::Diff(lhs, _)) => stack.push(*lhs),
            _ => {}
        }
    }
    false
}

fn atom_tag_universe(arena: &mut TypeArena, tag: SymId) -> TypeId {
    let bare = arena.atom(tag);
    let pay = arena.atom_any_payload(tag);
    arena.union([bare, pay])
}

fn finish_atom_split(
    arena: &mut TypeArena,
    pure: TypeId,
    kept_atoms: Vec<TypeId>,
    disallowed: TypeId,
    expected_ty: TypeId,
    bubble: AtomBubblePolicy,
) -> Option<(TypeId, TypeId, AtomBubblePolicy)> {
    let kept = if kept_atoms.is_empty() {
        pure
    } else {
        let ka = arena.union(kept_atoms);
        arena.union([pure, ka])
    };
    is_subtype(arena, kept, expected_ty)
        .unwrap_or(false)
        .then_some((kept, disallowed, bubble))
}

fn split_any_atom_arg(
    arena: &mut TypeArena,
    pure: TypeId,
    arg_atoms: TypeId,
    exp_atoms: TypeId,
    expected_ty: TypeId,
) -> Option<(TypeId, TypeId, AtomBubblePolicy)> {
    let (mut allowed, mut kept_atoms, mut disallowed) = (Vec::new(), Vec::new(), arg_atoms);
    for tag in atom_tags(arena, exp_atoms) {
        let tag_all = atom_tag_universe(arena, tag);
        let at_tag = arena.inter([arg_atoms, tag_all]);
        if !is_empty(arena, at_tag).unwrap_or(true)
            && is_subtype(arena, at_tag, exp_atoms).unwrap_or(false)
        {
            allowed.push(tag);
            kept_atoms.push(at_tag);
            disallowed = without_atom_tag(arena, disallowed, tag);
        }
    }
    if is_empty(arena, disallowed).unwrap_or(true) {
        return None;
    }
    finish_atom_split(
        arena,
        pure,
        kept_atoms,
        disallowed,
        expected_ty,
        AtomBubblePolicy::AllExcept(allowed),
    )
}

fn split_tagged_atom_arg(
    arena: &mut TypeArena,
    pure: TypeId,
    arg_atoms: TypeId,
    exp_atoms: TypeId,
    expected_ty: TypeId,
) -> Option<(TypeId, TypeId, AtomBubblePolicy)> {
    let (mut kept_atoms, mut bad_atoms, mut bad_tags) = (Vec::new(), Vec::new(), Vec::new());
    for tag in atom_tags(arena, arg_atoms) {
        let tag_all = atom_tag_universe(arena, tag);
        let at_tag = arena.inter([arg_atoms, tag_all]);
        if is_empty(arena, at_tag).unwrap_or(true) {
            continue;
        }
        if is_subtype(arena, at_tag, exp_atoms).unwrap_or(false) {
            kept_atoms.push(at_tag);
        } else {
            bad_atoms.push(at_tag);
            bad_tags.push(tag);
        }
    }
    if bad_tags.is_empty() {
        return None;
    }
    let disallowed = arena.union(bad_atoms);
    finish_atom_split(
        arena,
        pure,
        kept_atoms,
        disallowed,
        expected_ty,
        AtomBubblePolicy::OnlyTags(bad_tags),
    )
}

/// Extracts all atom member types that `merge_failure_atoms` may flatten out of
/// `#errs(payload)` (flattening occurs strictly iff `payload` is a non-empty
/// `Set` whose elements are all atoms).
fn collect_errs_set_atoms(arena: &mut TypeArena, payload: TypeId, out: &mut Vec<TypeId>) {
    let mut seen = FastHashSet::default();
    let mut stack = vec![payload];
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) || !arena.carriers(cur).contains(Carrier::Set) {
            continue;
        }
        match arena.get(cur).cloned() {
            Some(TypeNode::Set(inner)) => {
                let inner_atoms = extract_atoms(arena, inner);
                if inner_atoms != arena.never {
                    out.push(inner_atoms);
                }
            }
            Some(TypeNode::Union(ms) | TypeNode::Inter(ms)) => stack.extend(ms.iter().copied()),
            Some(TypeNode::Diff(lhs, _)) => stack.push(lhs),
            Some(TypeNode::Any | TypeNode::Neg(_)) => out.push(arena.any_atom),
            _ => {}
        }
    }
}

/// Computes the exact failure-atom union produced when strict multi-operand
/// primitives merge simultaneously failing operands via `merge_failure_atoms`.
///
/// Precondition: each entry of `operand_atoms` represents one runtime operand
/// that may fail independently. Callers folding a multi-element collection
/// (such as `rangeSummary`) must pass the element failure-atom type twice so
/// simultaneous failure of `>= 2` elements is modeled soundly.
#[must_use]
pub fn merge_operand_atoms(
    arena: &mut TypeArena,
    errs_sym: SymId,
    operand_atoms: &[TypeId],
) -> TypeId {
    let present: Vec<TypeId> = operand_atoms
        .iter()
        .copied()
        .filter(|&a| a != arena.never)
        .collect();
    if present.is_empty() {
        return arena.never;
    }
    if present.len() == 1 {
        return present[0];
    }
    let base_union = arena.union(present);
    let mut elem_parts = Vec::new();
    // When >= 2 operands fail, `merge_failure_atoms` flattens non-empty all-atom
    // `#errs` sets and unwraps any runtime singleton set to its bare member
    // (including nested `#errs(Set(#errs(Set(...))))`), while keeping empty,
    // non-set, or non-atom-bearing `#errs(payload)` values opaque.
    let mut with_bare = vec![base_union];
    let mut seen = FastHashSet::default();
    let mut stack = vec![base_union];
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        match arena.get(cur).cloned() {
            Some(TypeNode::Union(ms) | TypeNode::Inter(ms)) => stack.extend(ms.iter().copied()),
            Some(TypeNode::Diff(lhs, _)) => stack.push(lhs),
            Some(TypeNode::AtomPayload { tag, payload }) if tag == errs_sym => {
                elem_parts.push(cur);
                let mut unwrapped = Vec::new();
                collect_errs_set_atoms(arena, payload, &mut unwrapped);
                for inner in unwrapped {
                    with_bare.push(inner);
                    stack.push(inner);
                }
            }
            _ => elem_parts.push(cur),
        }
    }
    let with_bare = arena.union(with_bare);
    let elem_ty = arena.union(elem_parts);
    if matches!(arena.get(elem_ty), Some(TypeNode::Atom(_))) {
        return with_bare;
    }
    let set_ty = arena.set(elem_ty);
    let errs_ty = arena.atom_payload(errs_sym, set_ty);
    arena.union([with_bare, errs_ty])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prelude_flags_and_split_edge_cases_cover_all_branches() {
        let mut arena = TypeArena::new();
        let (int_ty, str_ty, f64_ty, f32_ty) =
            (arena.int_ty, arena.str_ty, arena.f64_ty, arena.f32_ty);
        let (ok, bad) = (SymId(1), SymId(2));
        let ok_ty = arena.atom(ok);
        let bad_ty = arena.atom(bad);

        assert_eq!(prelude_arg_flags(&arena, "int", None), (false, false));
        assert_eq!(
            prelude_arg_flags(&arena, "int", Some(int_ty)),
            (false, true)
        );
        assert_eq!(
            prelude_arg_flags(&arena, "f64", Some(f64_ty)),
            (false, true)
        );
        assert_eq!(
            prelude_arg_flags(&arena, "f32", Some(f32_ty)),
            (false, true)
        );
        assert_eq!(
            prelude_arg_flags(&arena, "len", Some(str_ty)),
            (true, false)
        );

        // Pure non-atom and mismatched pure carrier return None.
        assert!(split_arg_atoms(&mut arena, int_ty, int_ty).is_none());
        let str_or_bad = arena.union([str_ty, bad_ty]);
        assert!(split_arg_atoms(&mut arena, str_or_bad, int_ty).is_none());

        // All tagged atoms already accepted -> None.
        let int_or_ok = arena.union([int_ty, ok_ty]);
        assert!(split_arg_atoms(&mut arena, int_or_ok, int_or_ok).is_none());

        // Diff over AnyAtom exercises TypeNode::Diff and non-atom skip in has_any_atom_carrier.
        let any_atom = arena.any_atom;
        let diff_atoms = arena.diff(any_atom, bad_ty);
        assert!(has_any_atom_carrier(&arena, diff_atoms));
        let int_or_diff = arena.union([int_ty, diff_atoms]);
        assert!(has_any_atom_carrier(&arena, int_or_diff));
        let split = split_arg_atoms(&mut arena, int_or_diff, int_ty);
        assert!(matches!(split, Some((_, _, AtomBubblePolicy::AllExcept(v))) if v.is_empty()));

        // Inter of AnyAtom with a single tag universe accepted by expected_ty -> disallowed empty -> None.
        let ok_all = atom_tag_universe(&mut arena, ok);
        let only_ok_via_any = arena.inter([any_atom, ok_all]);
        let arg_inter = arena.union([int_ty, only_ok_via_any]);
        let exp_ok_all = arena.union([int_ty, ok_all]);
        assert!(split_arg_atoms(&mut arena, arg_inter, exp_ok_all).is_none());
    }

    #[test]
    fn merge_operand_atoms_covers_all_collapse_and_errs_branches() {
        let mut arena = TypeArena::new();
        let (int_ty, any_atom) = (arena.int_ty, arena.any_atom);
        let (ok, bad, errs) = (SymId(1), SymId(2), SymId(99));
        let ok_ty = arena.atom(ok);
        let bad_ty = arena.atom(bad);
        assert_eq!(merge_operand_atoms(&mut arena, errs, &[]), arena.never);
        assert_eq!(merge_operand_atoms(&mut arena, errs, &[ok_ty]), ok_ty);
        assert_eq!(
            merge_operand_atoms(&mut arena, errs, &[ok_ty, ok_ty]),
            ok_ty
        );
        let merged = merge_operand_atoms(&mut arena, errs, &[ok_ty, bad_ty]);
        let u_ob = arena.union([ok_ty, bad_ty]);
        let set_ob = arena.set(u_ob);
        let errs_ob = arena.atom_payload(errs, set_ob);
        let exp_merged = arena.union([ok_ty, bad_ty, errs_ob]);
        assert_eq!(merged, exp_merged);
        let set_ok = arena.set(ok_ty);
        let errs_ok_only = arena.atom_payload(errs, set_ok);
        assert_eq!(
            merge_operand_atoms(&mut arena, errs, &[errs_ok_only]),
            errs_ok_only
        );
        // `#errs(Set(#ok)) + #ok` may unwrap `{#ok}` -> `#ok` OR keep empty `{}` opaque
        // as `#errs({#errs({}), #ok})`.
        let u_eo = arena.union([errs_ok_only, ok_ty]);
        let set_eo = arena.set(u_eo);
        let errs_eo = arena.atom_payload(errs, set_eo);
        let exp_eo = arena.union([errs_ok_only, ok_ty, errs_eo]);
        assert_eq!(
            merge_operand_atoms(&mut arena, errs, &[errs_ok_only, ok_ty]),
            exp_eo
        );
        assert_eq!(
            merge_operand_atoms(&mut arena, errs, &[errs_ok_only, errs_ok_only]),
            exp_eo
        );
        // Non-set `#errs(int)` never unwraps to bare atoms; stays opaque in `#errs(Set(...))`.
        let errs_non_set = arena.atom_payload(errs, int_ty);
        let merged_non_set = merge_operand_atoms(&mut arena, errs, &[errs_non_set, bad_ty]);
        let u_ns = arena.union([errs_non_set, bad_ty]);
        let set_ns = arena.set(u_ns);
        let errs_ns = arena.atom_payload(errs, set_ns);
        assert_eq!(merged_non_set, arena.union([errs_non_set, bad_ty, errs_ns]));
        // `#errs(Set(#ok) | Set(#bad))` and `#errs(Any)` unwrap bare atoms into `with_bare`.
        let set_bad = arena.set(bad_ty);
        let union_sets = arena.union([set_ok, set_bad]);
        let errs_union_sets = arena.atom_payload(errs, union_sets);
        let merged_us = merge_operand_atoms(&mut arena, errs, &[errs_union_sets, errs_union_sets]);
        assert!(is_subtype(&arena, ok_ty, merged_us).unwrap_or(false));
        assert!(is_subtype(&arena, bad_ty, merged_us).unwrap_or(false));
        let any_ty = arena.any;
        let errs_any_pay = arena.atom_payload(errs, any_ty);
        let merged_any = merge_operand_atoms(&mut arena, errs, &[errs_any_pay, errs_any_pay]);
        assert!(is_subtype(&arena, any_atom, merged_any).unwrap_or(false));
        // `Diff` and `Inter` on `#errs` payload and operand unwrap cleanly too.
        let diff_set = arena.diff(union_sets, set_bad);
        let errs_diff = arena.atom_payload(errs, diff_set);
        let merged_diff = merge_operand_atoms(&mut arena, errs, &[errs_diff, errs_diff]);
        assert!(is_subtype(&arena, ok_ty, merged_diff).unwrap_or(false));
        let inter_op = arena.inter([errs_union_sets, any_atom]);
        let diff_op = arena.diff(errs_ok_only, bad_ty);
        let merged_id = merge_operand_atoms(&mut arena, errs, &[inter_op, diff_op]);
        assert!(is_subtype(&arena, ok_ty, merged_id).unwrap_or(false));
        // `#errs(Set(int))` contains no atoms and must never unwrap `int`.
        let set_int = arena.set(int_ty);
        let errs_set_int = arena.atom_payload(errs, set_int);
        let merged_si = merge_operand_atoms(&mut arena, errs, &[errs_set_int, errs_set_int]);
        assert!(!is_subtype(&arena, int_ty, merged_si).unwrap_or(true));
    }
}
