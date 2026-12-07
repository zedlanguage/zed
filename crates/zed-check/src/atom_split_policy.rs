//! Fail-closed atom-split and refusal-propagation helpers.
//!
//! Ensures solver [`TypeRefusal`] errors during atom bubbling never silently
//! drop failure atoms into `AtomBubblePolicy::None`.

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_span::Span;
use zed_types::{
    Carrier, TypeArena, TypeId, TypeNode, TypeRefusal, extract_atoms, is_empty, without_atoms,
};

use crate::atom_bubble::AtomBubblePolicy;
use crate::diag::refusal_diag;
use crate::env::TypeEnv;

/// Returns `true` when `ty` may carry an open-ended atom carrier (`AnyAtom`,
/// `Any`, or negated types).
pub(crate) fn has_any_atom_carrier(arena: &TypeArena, ty: TypeId) -> bool {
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

/// Union of bare `#tag` and any payload-carrying `#tag(..)` for `tag`.
pub(crate) fn atom_tag_universe(arena: &mut TypeArena, tag: SymId) -> TypeId {
    let bare = arena.atom(tag);
    let pay = arena.atom_any_payload(tag);
    arena.union([bare, pay])
}

/// Checks whether `at_tag` is non-empty, propagating solver [`TypeRefusal`]
/// instead of silently treating refusal as empty.
pub(crate) fn tag_present(arena: &mut TypeArena, at_tag: TypeId) -> Result<bool, TypeRefusal> {
    Ok(!is_empty(arena, at_tag)?)
}

/// Conservative fail-closed split used when a non-diagnostic fallback encounters
/// a solver refusal: bubbles every atom carried by `arg_ty`.
pub(crate) fn conservative_bubble_all_atoms(
    arena: &mut TypeArena,
    arg_ty: TypeId,
) -> Option<(TypeId, TypeId, AtomBubblePolicy)> {
    let arg_atoms = extract_atoms(arena, arg_ty);
    if arg_atoms == arena.never {
        return None;
    }
    let pure = without_atoms(arena, arg_ty);
    Some((pure, arg_atoms, AtomBubblePolicy::AllExcept(Vec::new())))
}

/// Records `refusal_diag` on `env` and returns a conservative bubble policy and
/// disallowed atom union so failure atoms are never silently dropped.
pub(crate) fn bubble_on_refusal(
    env: &mut TypeEnv,
    span: Span,
    arg_ty: TypeId,
    refusal: &TypeRefusal,
) -> (TypeId, AtomBubblePolicy) {
    env.push_diag(refusal_diag(span, refusal));
    let arg_atoms = extract_atoms(&mut env.arena, arg_ty);
    if arg_atoms == env.arena.never {
        (env.arena.never, AtomBubblePolicy::None)
    } else {
        (arg_atoms, AtomBubblePolicy::AllExcept(Vec::new()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_resolve::{PreludeConfig, resolve_unit};
    use zed_span::FileId;
    use zed_syntax::parse_module;

    #[test]
    fn bubble_on_refusal_emits_diag_and_preserves_atoms() {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), "", &mut interner);
        let resolved = resolve_unit(
            &parsed.arena,
            &parsed.top_decls,
            &interner,
            &PreludeConfig::default(),
        );
        let mut env = TypeEnv::new(&resolved, &mut interner);
        let err_tag = interner.intern("err");
        let int_ty = env.arena.int_ty;
        let err_ty = env.arena.atom(err_tag);
        let mixed = env.arena.union([int_ty, err_ty]);
        let refusal = TypeRefusal::compound_dnf_cross_product("test refusal");

        let (disallowed, policy) = bubble_on_refusal(&mut env, Span::synthetic(), mixed, &refusal);
        assert_eq!(disallowed, err_ty);
        assert_eq!(policy, AtomBubblePolicy::AllExcept(Vec::new()));
        assert_eq!(env.diags.len(), 1);

        let (none_dis, none_pol) = bubble_on_refusal(&mut env, Span::synthetic(), int_ty, &refusal);
        assert_eq!(none_dis, env.arena.never);
        assert_eq!(none_pol, AtomBubblePolicy::None);
        assert_eq!(env.diags.len(), 2);

        let cons = conservative_bubble_all_atoms(&mut env.arena, mixed);
        assert_eq!(
            cons,
            Some((int_ty, err_ty, AtomBubblePolicy::AllExcept(Vec::new())))
        );
        assert!(conservative_bubble_all_atoms(&mut env.arena, int_ty).is_none());

        // Real compound DNF cross-product refusal propagates out of `split_arg_atoms_checked`
        // and triggers the fail-closed conservative fallback in `split_arg_atoms`.
        let bool_ty = env.arena.bool_ty;
        let t_ib = env.arena.tuple([int_ty, bool_ty]);
        let t_bi = env.arena.tuple([bool_ty, int_ty]);
        let t_ii = env.arena.tuple([int_ty, int_ty]);
        let t_bb = env.arena.tuple([bool_ty, bool_ty]);
        let u1 = env.arena.union([t_ib, t_bi]);
        let u2 = env.arena.union([t_ii, t_bb]);
        let cross = env.arena.inter([u1, u2]);
        let pay_cross = env.arena.atom_payload(err_tag, cross);
        let arg_with_cross = env.arena.union([int_ty, pay_cross]);
        let exp_pay = env.arena.atom_payload(err_tag, int_ty);
        let exp_with_err = env.arena.union([int_ty, exp_pay]);
        let checked = crate::atom_bubble::split_arg_atoms_checked(
            &mut env.arena,
            arg_with_cross,
            exp_with_err,
        );
        assert!(checked.is_err());
        let fallback =
            crate::atom_bubble::split_arg_atoms(&mut env.arena, arg_with_cross, exp_with_err);
        assert_eq!(
            fallback,
            Some((int_ty, pay_cross, AtomBubblePolicy::AllExcept(Vec::new())))
        );

        // Also exercise `ufcs::compute_call_arg_bubbles` on both `is_subtype` and
        // `split_arg_atoms_checked` refusal paths.
        let fn_name = interner.intern("f");
        let p_name = interner.intern("x");
        let sig = crate::env::FnSig {
            def_id: zed_resolve::DefId(0),
            name: fn_name,
            params: vec![crate::env::ParamSig {
                name: p_name,
                positional: false,
                ty: exp_with_err,
                has_default: false,
                span: Span::synthetic(),
            }],
            ret_ty: int_ty,
            is_method: false,
            is_prelude: false,
            span: Span::synthetic(),
            ret_span: None,
        };
        let raw_arg = crate::calls::ResolvedCallArg {
            label: None,
            ty: arg_with_cross,
            span: Span::synthetic(),
        };
        let (bubbles, bubbled) =
            crate::ufcs::compute_call_arg_bubbles(&mut env, &interner, &sig, &[raw_arg]);
        assert_eq!(bubbles, vec![AtomBubblePolicy::AllExcept(Vec::new())]);
        assert_eq!(bubbled, pay_cross);
        assert_eq!(env.diags.len(), 3);

        // Also exercise `match_or::step_guarded_overlap` refusal path.
        let inputs = crate::infer::CheckInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            source: None,
        };
        let any_ty = env.arena.any;
        let mut idx = crate::match_or::GuardedOverlapIndex::default();
        assert!(!crate::match_or::step_guarded_overlap(
            &mut idx,
            &mut env,
            &inputs,
            (any_ty, u1),
            (Span::synthetic(), Span::synthetic()),
            None,
        ));
        assert!(crate::match_or::step_guarded_overlap(
            &mut idx,
            &mut env,
            &inputs,
            (cross, u2),
            (Span::synthetic(), Span::synthetic()),
            None,
        ));
        assert_eq!(env.diags.len(), 4);
        assert!(
            crate::match_or::unwrap_leaf_tracker(&mut env, Err(refusal), Span::synthetic())
                .is_none()
        );
        assert_eq!(env.diags.len(), 5);
        let (r0, a0) = crate::remap::extract_call_arg_exprs_aligned(
            &parsed.arena,
            zed_syntax::ast::ExprId(9999),
        );
        assert!(r0.is_none() && a0.is_empty());
        let (r1, a1) =
            crate::remap::extract_call_arg_exprs(&parsed.arena, zed_syntax::ast::ExprId(9999));
        assert!(r1.is_none() && a1.is_empty());
        let cert = crate::remap::build_widen_certificate(2);
        assert!(cert.catalog_version > 0);
    }
}
