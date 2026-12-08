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
    )
}

pub(in crate::descent) fn is_heap_allocating_prelude_fn(name: &str) -> bool {
    matches!(name, "from_codepoint" | "str_from_bytes")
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
