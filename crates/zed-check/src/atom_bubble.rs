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

    /// Returns the pointwise union of two bubbling policies (`self || other`).
    #[must_use]
    pub(crate) fn union_with(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::None, p) | (p, Self::None) => p.clone(),
            (Self::OnlyTags(a), Self::OnlyTags(b)) => {
                let mut tags = a.clone();
                tags.extend_from_slice(b);
                tags.sort_unstable();
                tags.dedup();
                Self::OnlyTags(tags)
            }
            (Self::AllExcept(a), Self::AllExcept(b)) => {
                Self::AllExcept(a.iter().copied().filter(|t| b.contains(t)).collect())
            }
            (Self::AllExcept(allowed), Self::OnlyTags(extra))
            | (Self::OnlyTags(extra), Self::AllExcept(allowed)) => Self::AllExcept(
                allowed
                    .iter()
                    .copied()
                    .filter(|t| !extra.contains(t))
                    .collect(),
            ),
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
/// `Set` or identity `Map` `k -> k` whose elements/keys are all atoms).
///
/// Soundly over-approximates intersections by traversing each operand and
/// unfolds recursive `TypeNode::Mu` binders via the arena's one-step cache.
fn collect_errs_set_atoms(arena: &mut TypeArena, payload: TypeId, out: &mut Vec<TypeId>) {
    let mut seen = FastHashSet::default();
    let mut stack = vec![payload];
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) || !arena.carriers(cur).contains(Carrier::Set) {
            continue;
        }
        match arena.get(cur) {
            Some(TypeNode::Set(inner)) => {
                let inner_atoms = extract_atoms(arena, *inner);
                if inner_atoms != arena.never {
                    out.push(inner_atoms);
                }
            }
            // `Set(T)` denotes partial self-maps `T ->? T` (`design/04-01 §4.3`),
            // so bounded identity maps flatten keys in their permission and codomain.
            Some(TypeNode::Morphism {
                permission, val, ..
            }) => {
                let keys = arena.inter([*permission, *val]);
                let key_atoms = extract_atoms(arena, keys);
                if key_atoms != arena.never {
                    out.push(key_atoms);
                }
            }
            Some(TypeNode::Fn { params, ret }) if params.len() == 1 => {
                // Callables carry open permission; atom-only self-map keys lie in `ret`.
                let key_atoms = extract_atoms(arena, *ret);
                let family = arena.set(key_atoms);
                let possible = arena.inter([cur, family]);
                if key_atoms != arena.never && is_empty(arena, possible) != Ok(true) {
                    out.push(key_atoms);
                }
            }
            Some(TypeNode::Union(ms) | TypeNode::Inter(ms)) => stack.extend(ms.iter().copied()),
            Some(TypeNode::Diff(lhs, _)) => stack.push(*lhs),
            Some(TypeNode::Mu { .. }) => {
                stack.push(arena.unfolded_mu(cur).unwrap_or(arena.any));
            }
            Some(TypeNode::Any | TypeNode::Neg(_) | TypeNode::MuVar(_)) => out.push(arena.any_atom),
            _ => {}
        }
    }
}

/// Computes a sound failure-atom union (exact on `Set`/self-map/`Union` payloads,
/// conservative on intersections and open recursive types) produced when strict
/// multi-operand primitives merge simultaneously failing operands via `merge_failure_atoms`.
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
        match arena.get(cur) {
            Some(TypeNode::Union(ms) | TypeNode::Inter(ms)) => stack.extend(ms.iter().copied()),
            Some(TypeNode::Diff(lhs, _)) => stack.push(*lhs),
            Some(TypeNode::Mu { body, .. }) => {
                stack.push(arena.unfolded_mu(cur).unwrap_or(*body));
            }
            Some(TypeNode::AtomPayload { tag, payload }) if *tag == errs_sym => {
                let pay = *payload;
                elem_parts.push(cur);
                let mut unwrapped = Vec::new();
                collect_errs_set_atoms(arena, pay, &mut unwrapped);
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
        let mut a = TypeArena::new();
        let (int_ty, str_ty, f64_ty, f32_ty) = (a.int_ty, a.str_ty, a.f64_ty, a.f32_ty);
        let (ok, bad) = (SymId(1), SymId(2));
        let (ok_ty, bad_ty, any_atom) = (a.atom(ok), a.atom(bad), a.any_atom);
        for (name, ty, exp) in [
            ("int", None, (false, false)),
            ("int", Some(int_ty), (false, true)),
            ("f64", Some(f64_ty), (false, true)),
            ("f32", Some(f32_ty), (false, true)),
            ("len", Some(str_ty), (true, false)),
        ] {
            assert_eq!(prelude_arg_flags(&a, name, ty), exp);
        }
        assert!(split_arg_atoms(&mut a, int_ty, int_ty).is_none());
        let str_or_bad = a.union([str_ty, bad_ty]);
        assert!(split_arg_atoms(&mut a, str_or_bad, int_ty).is_none());
        let int_or_ok = a.union([int_ty, ok_ty]);
        assert!(split_arg_atoms(&mut a, int_or_ok, int_or_ok).is_none());
        let diff_atoms = a.diff(any_atom, bad_ty);
        let int_or_diff = a.union([int_ty, diff_atoms]);
        assert!(has_any_atom_carrier(&a, diff_atoms) && has_any_atom_carrier(&a, int_or_diff));
        let sp = split_arg_atoms(&mut a, int_or_diff, int_ty);
        assert!(matches!(sp, Some((_, _, AtomBubblePolicy::AllExcept(v))) if v.is_empty()));
        let ok_all = atom_tag_universe(&mut a, ok);
        let only_ok = a.inter([any_atom, ok_all]);
        let arg_i = a.union([int_ty, only_ok]);
        let exp_i = a.union([int_ty, ok_all]);
        assert!(split_arg_atoms(&mut a, arg_i, exp_i).is_none());
    }

    #[test]
    fn merge_operand_atoms_covers_all_collapse_and_errs_branches() {
        let mut a = TypeArena::new();
        let (int_ty, any_atom) = (a.int_ty, a.any_atom);
        let (ok, bad, errs) = (SymId(1), SymId(2), SymId(99));
        let (ok_ty, bad_ty) = (a.atom(ok), a.atom(bad));
        let sub = |ar: &TypeArena, l, r| is_subtype(ar, l, r).unwrap_or(false);
        assert_eq!(merge_operand_atoms(&mut a, errs, &[]), a.never);
        assert_eq!(merge_operand_atoms(&mut a, errs, &[ok_ty]), ok_ty);
        assert_eq!(merge_operand_atoms(&mut a, errs, &[ok_ty, ok_ty]), ok_ty);
        let u_ob = a.union([ok_ty, bad_ty]);
        let set_ob = a.set(u_ob);
        let errs_ob = a.atom_payload(errs, set_ob);
        assert_eq!(
            merge_operand_atoms(&mut a, errs, &[ok_ty, bad_ty]),
            a.union([ok_ty, bad_ty, errs_ob])
        );
        let (set_ok, set_bad) = (a.set(ok_ty), a.set(bad_ty));
        let errs_ok = a.atom_payload(errs, set_ok);
        assert_eq!(merge_operand_atoms(&mut a, errs, &[errs_ok]), errs_ok);
        let u_eo = a.union([errs_ok, ok_ty]);
        let set_eo = a.set(u_eo);
        let errs_eo = a.atom_payload(errs, set_eo);
        let exp_eo = a.union([errs_ok, ok_ty, errs_eo]);
        assert_eq!(merge_operand_atoms(&mut a, errs, &[errs_ok, ok_ty]), exp_eo);
        assert_eq!(
            merge_operand_atoms(&mut a, errs, &[errs_ok, errs_ok]),
            exp_eo
        );
        let errs_ns = a.atom_payload(errs, int_ty);
        let u_ns = a.union([errs_ns, bad_ty]);
        let set_ns = a.set(u_ns);
        let wrap_ns = a.atom_payload(errs, set_ns);
        assert_eq!(
            merge_operand_atoms(&mut a, errs, &[errs_ns, bad_ty]),
            a.union([errs_ns, bad_ty, wrap_ns])
        );
        let union_sets = a.union([set_ok, set_bad]);
        let errs_us = a.atom_payload(errs, union_sets);
        let m_us = merge_operand_atoms(&mut a, errs, &[errs_us, errs_us]);
        assert!(sub(&a, ok_ty, m_us) && sub(&a, bad_ty, m_us));
        let errs_any = a.atom_payload(errs, a.any);
        let m_any = merge_operand_atoms(&mut a, errs, &[errs_any, errs_any]);
        assert!(sub(&a, any_atom, m_any));
        let diff_set = a.diff(union_sets, set_bad);
        let errs_diff = a.atom_payload(errs, diff_set);
        let m_diff = merge_operand_atoms(&mut a, errs, &[errs_diff, errs_diff]);
        assert!(sub(&a, ok_ty, m_diff));
        let inter_op = a.inter([errs_us, any_atom]);
        let diff_op = a.diff(errs_ok, bad_ty);
        let m_id = merge_operand_atoms(&mut a, errs, &[inter_op, diff_op]);
        assert!(sub(&a, ok_ty, m_id));
        let set_int = a.set(int_ty);
        let errs_si = a.atom_payload(errs, set_int);
        let m_si = merge_operand_atoms(&mut a, errs, &[errs_si, errs_si]);
        assert!(!sub(&a, int_ty, m_si));
    }

    #[test]
    fn errs_mu_self_map_and_policy_union_cover_all_branches() {
        let mut a = TypeArena::new();
        let (ok, bad, errs) = (SymId(1), SymId(2), SymId(99));
        let (ok_ty, any_atom) = (a.atom(ok), a.any_atom);
        let sub = |ar: &TypeArena, l, r| is_subtype(ar, l, r).unwrap_or(false);
        let set_ok = a.set(ok_ty);
        let mv = a.mu_var(0);
        let more = a.atom_payload(bad, mv);
        let body = a.union([set_ok, more]);
        let mu_ty = a.mu(None, body).expect("productive mu");
        let e_mu = a.atom_payload(errs, mu_ty);
        let m_mu = merge_operand_atoms(&mut a, errs, &[e_mu, e_mu]);
        assert!(sub(&a, ok_ty, m_mu));
        let e_mv = a.atom_payload(errs, mv);
        let m_mv = merge_operand_atoms(&mut a, errs, &[e_mv, e_mv]);
        assert!(sub(&a, any_atom, m_mv));
        let map_ty = a.map(ok_ty, ok_ty);
        let e_map = a.atom_payload(errs, map_ty);
        let m_map = merge_operand_atoms(&mut a, errs, &[e_map, e_map]);
        assert!(sub(&a, ok_ty, m_map));
        let fn_ty = a.func(vec![ok_ty], ok_ty);
        let e_fn = a.atom_payload(errs, fn_ty);
        let m_fn = merge_operand_atoms(&mut a, errs, &[e_fn, e_fn]);
        assert!(sub(&a, ok_ty, m_fn));
        let (p0, pa, pb) = (
            AtomBubblePolicy::None,
            AtomBubblePolicy::OnlyTags(vec![ok]),
            AtomBubblePolicy::OnlyTags(vec![bad]),
        );
        let (ae_ab, ae_b) = (
            AtomBubblePolicy::AllExcept(vec![ok, bad]),
            AtomBubblePolicy::AllExcept(vec![bad]),
        );
        assert_eq!(p0.union_with(&pa), pa);
        assert_eq!(
            pa.union_with(&pb),
            AtomBubblePolicy::OnlyTags(vec![ok, bad])
        );
        assert_eq!(ae_ab.union_with(&ae_b), ae_b);
        assert_eq!(ae_ab.union_with(&pa), ae_b);
        assert_eq!(pa.union_with(&ae_ab), ae_b);
    }
}
