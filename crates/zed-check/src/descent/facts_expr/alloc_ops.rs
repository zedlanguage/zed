//! Built-in combinator, collection-primitive, and method heap-allocation
//! classifiers backing [`super`] (`R4-02a/descent-table`).

use zed_syntax::ast::ExprId;
use zed_types::{TypeArena, TypeId, TypeNode, is_finite_type, is_fold_eligible};

use crate::coll_ops::CollectionOp;
use crate::descent::facts::{BodyWalker, WalkOp, push_non_tail};

pub(super) fn is_builtin_combinator_fn(name: &str) -> bool {
    matches!(
        name,
        "join3"
            | "joinN"
            | "zipN"
            | "intervalJoin"
            | "rangeUnion"
            | "rangeIntersect"
            | "rangeDiff"
            | "diff"
            | "classes"
            | "reindex"
            | "discard"
            | "discardTopDown"
    )
}

pub(super) fn is_fold_eligible_ty(arena: &TypeArena, ty: TypeId) -> bool {
    if is_fold_eligible(arena, ty) {
        return true;
    }
    matches!(
        arena.get(ty),
        Some(TypeNode::Union(items))
            if !items.is_empty()
                && items
                    .iter()
                    .all(|&m| is_fold_eligible(arena, m) || is_finite_type(arena, m))
    )
}

pub(super) fn is_heap_allocating_method_name(name: &str) -> bool {
    matches!(
        name,
        "map"
            | "filter"
            | "scan"
            | "join"
            | "push"
            | "pop"
            | "patch"
            | "splice"
            | "insert"
            | "set"
            | "put"
            | "remove"
            | "delete"
            | "concat"
            | "append"
            | "slice"
            | "union"
            | "intersect"
            | "diff"
            | "keys"
            | "values"
            | "entries"
            | "char_at"
            | "bytes"
            | "split"
            | "lower"
            | "upper"
            | "trim"
    )
}

pub(in crate::descent) fn is_heap_allocating_prelude_fn(name: &str) -> bool {
    matches!(name, "from_codepoint" | "str_from_bytes")
}

/// Returns `true` when prelude cast call `name(arg)` allocates on the heap
/// (`int(float)` may produce a `BigInt`; `Utf8String(non-str)` allocates a rope).
///
/// Fails closed (`true`) when `first_arg_ty` is unknown for `"int" | "Utf8String"`.
pub(in crate::descent) fn is_heap_allocating_prelude_call(
    arena: &TypeArena,
    name: &str,
    first_arg_ty: Option<TypeId>,
) -> bool {
    if is_heap_allocating_prelude_fn(name) {
        return true;
    }
    let Some(ty) = first_arg_ty else {
        return matches!(name, "int" | "Utf8String");
    };
    let non_atom = arena.carriers(ty).diff(zed_types::Carrier::Atom.mask());
    match name {
        "int" => !non_atom.diff(zed_types::Carrier::Int.mask()).is_empty(),
        "Utf8String" => !non_atom
            .diff(zed_types::Carrier::Utf8String.mask())
            .is_empty(),
        _ => false,
    }
}

pub(in crate::descent) fn check_prelude_call_heap_alloc(
    env: &crate::env::TypeEnv,
    resolved: &zed_resolve::ResolvedUnit,
    interner: &zed_intern::Interner,
    call_eid: ExprId,
    target_def: zed_resolve::DefId,
    receiver: Option<ExprId>,
    args: &[zed_syntax::ast::CallArg],
) -> bool {
    let Some(def) = resolved.def(target_def) else {
        return false;
    };
    if !matches!(def.kind, zed_resolve::DefKind::Prelude { .. }) {
        return false;
    }
    let Some(pname) = interner.resolve(def.name) else {
        return false;
    };
    let first_ty = if let Some(recv) = receiver {
        env.expr_types.get(recv.0).copied()
    } else if let Some(arg0) = args.first() {
        if let Some(val) = arg0.value {
            env.expr_types.get(val.0).copied()
        } else {
            let mut pun_def = env
                .selected_puns
                .get(&crate::infer_step::PunSite::CallArg(call_eid, 0))
                .copied()
                .flatten();
            if pun_def.is_none()
                && let Some(zed_resolve::Resolution::Single(d)) =
                    resolved.call_arg_pun_resolution(call_eid, 0)
            {
                pun_def = Some(*d);
            }
            if pun_def.is_none()
                && let Some(s) = arg0.label
            {
                pun_def = env.lookup_scope_sym(s);
            }
            pun_def.and_then(|d| env.effective_type(d))
        }
    } else {
        None
    };
    is_heap_allocating_prelude_call(&env.arena, pname, first_ty)
}

pub(in crate::descent) const fn is_heap_allocating_coll_op(op: CollectionOp) -> bool {
    matches!(
        op,
        CollectionOp::ArrayPush
            | CollectionOp::ArrayPop
            | CollectionOp::ArraySet
            | CollectionOp::ArraySlice
            | CollectionOp::ArrayConcat
            | CollectionOp::MapMake
            | CollectionOp::MapSet
            | CollectionOp::MapRemove
            | CollectionOp::MapKeys
            | CollectionOp::MapValues
            | CollectionOp::SetMake
            | CollectionOp::SetInsert
            | CollectionOp::SetRemove
            | CollectionOp::SetUnion
            | CollectionOp::SetInter
            | CollectionOp::SetDiff
            | CollectionOp::BytesMake
            | CollectionOp::BytesSlice
            | CollectionOp::BytesConcat
            | CollectionOp::StrCharAt
            | CollectionOp::StrSlice
            | CollectionOp::StrBytes
            | CollectionOp::StrCodepoints
            | CollectionOp::StrSplit
            | CollectionOp::StrLower
            | CollectionOp::StrUpper
            | CollectionOp::StrTrim
            | CollectionOp::StrNfc
            | CollectionOp::StrNfd
            | CollectionOp::StrNfkc
            | CollectionOp::StrNfkd
            | CollectionOp::RangeSlice
            | CollectionOp::SeqMake
            | CollectionOp::SeqConcat
            | CollectionOp::MapPatch { .. }
            | CollectionOp::ArrayPatch { .. }
            | CollectionOp::ArraySplice { .. }
            | CollectionOp::FnPatch { .. }
    )
}

pub(super) const fn is_patch_or_splice_coll_op(op: CollectionOp) -> bool {
    matches!(
        op,
        CollectionOp::MapPatch { .. }
            | CollectionOp::ArrayPatch { .. }
            | CollectionOp::ArraySplice { .. }
            | CollectionOp::FnPatch { .. }
    )
}

pub(super) fn collect_bind_names(
    targets: &[zed_syntax::ast::BindTarget],
) -> Vec<zed_intern::SymId> {
    targets
        .iter()
        .filter_map(|t| match t {
            zed_syntax::ast::BindTarget::Name(s) => Some(*s),
            zed_syntax::ast::BindTarget::Wild => None,
        })
        .collect()
}

impl BodyWalker<'_> {
    pub(in crate::descent) fn visit_field(
        &mut self,
        eid: ExprId,
        receiver: ExprId,
        in_tail: bool,
        stack: &mut Vec<WalkOp>,
    ) {
        if let Some(&target_def) = self.env.selected_calls.get(eid.0) {
            self.record_resolved_call(eid, target_def, Some(receiver), &[], in_tail);
        }
        if let Some(&op) = self.env.coll_ops.get(&eid) {
            self.out.has_heap_alloc |= is_heap_allocating_coll_op(op);
        }
        push_non_tail(receiver, stack);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_span::{FileId, Span};
    use zed_syntax::ast::CallArg;

    #[test]
    fn prelude_cast_alloc_fails_closed_and_resolves_punned_args() {
        let mut interner = zed_intern::Interner::new();
        let src = "id_i(x: int) -> int = x;\nmain(x: int) -> int = id_i(x:);\n";
        let parsed = zed_syntax::parse_module(FileId(0), src, &mut interner);
        let prelude = crate::standard_prelude_with_collections(&mut interner);
        let resolved =
            zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let mut env = crate::env::TypeEnv::new(&resolved, &mut interner);

        assert!(is_heap_allocating_prelude_call(&env.arena, "int", None));
        assert!(is_heap_allocating_prelude_call(
            &env.arena,
            "Utf8String",
            None
        ));
        assert!(!is_heap_allocating_prelude_call(&env.arena, "f64", None));
        assert!(!is_heap_allocating_prelude_call(&env.arena, "f32", None));

        let (str_sym, x_sym) = (interner.intern("Utf8String"), interner.intern("x"));
        let Some((str_def, _)) = resolved.defs.iter_enumerated().find(|(_, d)| {
            d.name == str_sym && matches!(d.kind, zed_resolve::DefKind::Prelude { .. })
        }) else {
            return;
        };
        let Some(call_eid) = (0..parsed.arena.expr_count())
            .map(|i| ExprId(i as u32))
            .find(|&eid| {
                matches!(
                    parsed.arena.expr(eid),
                    Some(zed_syntax::ast::Expr::Call { args, .. })
                        if args.first().is_some_and(|a| a.value.is_none())
                )
            })
        else {
            return;
        };
        if let Some(zed_resolve::Resolution::Single(x_def)) =
            resolved.call_arg_pun_resolution(call_eid, 0)
        {
            let pun = CallArg {
                label: Some(x_sym),
                value: None,
                span: Span::synthetic(),
            };
            let _ = env.def_types.insert(*x_def, env.arena.int_ty);
            let a = std::slice::from_ref(&pun);
            assert!(check_prelude_call_heap_alloc(
                &env, &resolved, &interner, call_eid, str_def, None, a
            ));
            assert!(check_prelude_call_heap_alloc(
                &env,
                &resolved,
                &interner,
                call_eid,
                str_def,
                None,
                &[]
            ));
            let _ = env.def_types.insert(*x_def, env.arena.str_ty);
            assert!(!check_prelude_call_heap_alloc(
                &env, &resolved, &interner, call_eid, str_def, None, a
            ));
            env.bind_scope_sym(x_sym, *x_def);
            assert!(!check_prelude_call_heap_alloc(
                &env,
                &resolved,
                &interner,
                ExprId(u32::MAX),
                str_def,
                None,
                a
            ));
        }
    }
}
