//! Type definitions, opcodes, and checked per-expression plan storage for
//! surface DBSP / streaming operations (`R5-02a`, `R5-03`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_span::Span;

use crate::calls::ResolvedCallArg;
use crate::coll_seq::split_arg;
use crate::diag::invalid_op_diag;
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use zed_syntax::ast::ExprId;
use zed_types::{TypeArena, TypeId, TypeNode};

/// Canonical DBSP opcodes mirrored with `zed_rt::abi_dbsp_word::dbsp_op`.
pub(crate) mod op_code {
    pub(crate) const ZSET_NEW: i64 = 1;
    pub(crate) const ZSET_INSERT: i64 = 2;
    pub(crate) const ZSET_ADD: i64 = 3;
    pub(crate) const ZSET_NEGATE: i64 = 4;
    pub(crate) const ZSET_FILTER: i64 = 5;
    pub(crate) const ZSET_MAP: i64 = 6;
    pub(crate) const ZSET_JOIN: i64 = 7;
    pub(crate) const ZSET_DISTINCT: i64 = 8;
    pub(crate) const ZSET_COUNT: i64 = 9;
    pub(crate) const STREAM_DELAY: i64 = 10;
    pub(crate) const STREAM_INTEGRATE: i64 = 11;
    pub(crate) const STREAM_DIFFERENTIATE: i64 = 12;
    pub(crate) const STREAM_WINDOW: i64 = 13;
    pub(crate) const STREAM_SLIDING_WINDOW: i64 = 14;
    pub(crate) const STREAM_JOIN: i64 = 15;
    pub(crate) const STREAM_DISTINCT: i64 = 16;
    pub(crate) const STREAM_NESTED_FIX: i64 = 17;
    pub(crate) const WAVE_ADVANCE: i64 = 18;
    pub(crate) const WAVE_VALIDATE_GRAPH: i64 = 19;
}

/// Resolved DBSP / streaming operator classification stored per expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StreamOpKind {
    ZSetNew,
    ZSetInsert,
    ZSetAdd,
    ZSetNegate,
    ZSetFilter,
    ZSetMap,
    ZSetJoin,
    ZSetDistinct,
    ZSetCount,
    StreamDelay,
    StreamIntegrate,
    StreamDifferentiate,
    StreamWindow,
    StreamSlidingWindow,
    StreamJoin,
    StreamDistinct,
    StreamNestedFix,
    WaveAdvance,
    WaveValidateGraph,
}

impl StreamOpKind {
    /// Returns the runtime `zed_rt_dbsp_apply` opcode for this operation.
    #[inline]
    #[must_use]
    pub(crate) const fn code(self) -> i64 {
        match self {
            Self::ZSetNew => op_code::ZSET_NEW,
            Self::ZSetInsert => op_code::ZSET_INSERT,
            Self::ZSetAdd => op_code::ZSET_ADD,
            Self::ZSetNegate => op_code::ZSET_NEGATE,
            Self::ZSetFilter => op_code::ZSET_FILTER,
            Self::ZSetMap => op_code::ZSET_MAP,
            Self::ZSetJoin => op_code::ZSET_JOIN,
            Self::ZSetDistinct => op_code::ZSET_DISTINCT,
            Self::ZSetCount => op_code::ZSET_COUNT,
            Self::StreamDelay => op_code::STREAM_DELAY,
            Self::StreamIntegrate => op_code::STREAM_INTEGRATE,
            Self::StreamDifferentiate => op_code::STREAM_DIFFERENTIATE,
            Self::StreamWindow => op_code::STREAM_WINDOW,
            Self::StreamSlidingWindow => op_code::STREAM_SLIDING_WINDOW,
            Self::StreamJoin => op_code::STREAM_JOIN,
            Self::StreamDistinct => op_code::STREAM_DISTINCT,
            Self::StreamNestedFix => op_code::STREAM_NESTED_FIX,
            Self::WaveAdvance => op_code::WAVE_ADVANCE,
            Self::WaveValidateGraph => op_code::WAVE_VALIDATE_GRAPH,
        }
    }
}

/// Checked elaboration plan for one DBSP / streaming expression site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct StreamOpPlan {
    /// Logical operator kind.
    pub(crate) kind: StreamOpKind,
    /// `true` when invoked as a UFCS method call (`recv.op(...)`), `false` for free call.
    pub(crate) is_method: bool,
    /// Optional static first integer parameter (e.g., `pred_tag`, `map_tag`, `depth`, `width`).
    pub(crate) static_arg1: Option<i64>,
    /// Optional static second integer parameter (e.g., `param`, `allowed_lateness`, `slide`).
    pub(crate) static_arg2: Option<i64>,
}

/// Table recording checked DBSP / streaming operations and pre-interned failure atom types.
#[derive(Clone, Debug)]
pub(crate) struct StreamTable {
    pub(crate) plans: FastHashMap<ExprId, StreamOpPlan>,
    pub(crate) invalid_ty: TypeId,
    pub(crate) boundary_ty: TypeId,
}

impl StreamTable {
    /// Creates an empty stream-op table and pre-interns `#invalid` and `#boundary`.
    #[must_use]
    pub(crate) fn new(arena: &mut TypeArena, interner: &mut Interner) -> Self {
        let invalid_sym = interner.intern("invalid");
        let boundary_sym = interner.intern("boundary");
        Self {
            plans: FastHashMap::default(),
            invalid_ty: arena.atom(invalid_sym),
            boundary_ty: arena.atom(boundary_sym),
        }
    }

    /// Returns the checked [`StreamOpPlan`] for `eid`, if any.
    #[inline]
    #[must_use]
    pub(crate) fn get(&self, eid: ExprId) -> Option<StreamOpPlan> {
        self.plans.get(&eid).copied()
    }
}

/// Returns `true` iff every non-atom member of `pure_ty` is an `Array` or `Any`
/// (accepting array unions produced by `else #atom -> []` or conditional branches).
#[must_use]
pub(crate) fn is_stream_array_receiver(arena: &TypeArena, pure_ty: TypeId) -> bool {
    match arena.get(pure_ty) {
        Some(TypeNode::Array { .. } | TypeNode::Any) => true,
        Some(TypeNode::Union(_) | TypeNode::Diff(_, _)) => is_stream_array_compound(arena, pure_ty),
        _ => false,
    }
}

fn is_stream_array_compound(arena: &TypeArena, root: TypeId) -> bool {
    let mut stack = vec![root];
    let mut seen = FastHashSet::default();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        match arena.get(cur) {
            Some(TypeNode::Array { .. } | TypeNode::Any) => {}
            Some(TypeNode::Union(members)) if !members.is_empty() => {
                stack.extend(members.iter().copied());
            }
            Some(TypeNode::Diff(lhs, _)) => stack.push(*lhs),
            _ => return false,
        }
    }
    true
}

/// Built-in DBSP / streaming function names added to `standard_prelude_with_collections`.
pub(crate) const STREAM_PRELUDE_FUNCS: &[&str] = &[
    "zset",
    "zset_insert",
    "zset_add",
    "zset_negate",
    "zset_filter",
    "zset_map",
    "zset_join",
    "zset_distinct",
    "zset_count",
    "delay",
    "integrate",
    "differentiate",
    "window",
    "sliding_window",
    "stream_join",
    "stream_distinct",
    "nested_fix",
    "wave_advance",
    "wave_validate_graph",
];

pub(crate) fn zset_int_ty(arena: &mut TypeArena) -> TypeId {
    let i = arena.int_ty;
    let triple = arena.tuple([i, i, i]);
    arena.array(triple)
}

pub(crate) fn zset_pair_ty(arena: &mut TypeArena) -> TypeId {
    let i = arena.int_ty;
    let pair = arena.tuple([i, i]);
    let triple = arena.tuple([i, pair, i]);
    arena.array(triple)
}

pub(crate) fn window_out_ty(arena: &mut TypeArena) -> TypeId {
    let i = arena.int_ty;
    let z = zset_int_ty(arena);
    let win = arena.tuple([i, i, z]);
    arena.array(win)
}

pub(crate) const MAX_DELAY_DEPTH: i64 = 65_536;
pub(crate) const MAX_SLIDING_WINDOW_OVERLAP: i64 = 1_024;

pub(crate) fn is_zset_entry_tuple(arena: &TypeArena, ty: TypeId) -> bool {
    ty == arena.any
        || ty == arena.never
        || matches!(arena.get(ty), Some(TypeNode::Tuple(ts)) if ts.len() == 3)
}

pub(crate) fn const_i64_of(arena: &TypeArena, ty: TypeId) -> Option<i64> {
    if !zed_types::is_subtype(arena, ty, arena.int_ty).unwrap_or(false) {
        return None;
    }
    match arena.get(ty) {
        Some(TypeNode::Int(dom)) => dom.interval().as_singleton().and_then(|n| n.to_i64()),
        _ => None,
    }
}

pub(crate) fn const_int_sign(arena: &TypeArena, ty: TypeId) -> Option<i8> {
    if !zed_types::is_subtype(arena, ty, arena.int_ty).unwrap_or(false) {
        return None;
    }
    match arena.get(ty) {
        Some(TypeNode::Int(dom)) => dom.interval().as_singleton().map(|n| {
            if n.is_negative() {
                -1
            } else if n.is_zero() {
                0
            } else {
                1
            }
        }),
        _ => None,
    }
}

/// Lowers `Map(K, V)` or `ZSet(K, V)` type application into `env.arena`.
pub(crate) fn lower_zset_or_map(
    env: &mut TypeEnv,
    interner: &Interner,
    key: TypeId,
    val: TypeId,
    is_zset: bool,
    span: Span,
) -> TypeId {
    if is_zset {
        let t = env.arena.tuple([key, val, env.arena.int_ty]);
        env.arena.array(t)
    } else {
        crate::coll_ops::check_annotation_key_type(env, interner, key, span);
        env.arena.map(key, val)
    }
}

pub(crate) fn emit_stream_err(
    env: &mut TypeEnv,
    it: &Interner,
    sp: Span,
    op: &str,
    ty: TypeId,
    msg: &str,
) {
    let d = invalid_op_diag(&env.arena, it, sp, op, &[ty], msg);
    push_constrained_diag(env, it, d);
}

pub(crate) fn req_arr(
    env: &mut TypeEnv,
    it: &Interner,
    op: &str,
    arg: &ResolvedCallArg,
    msg: &str,
) {
    let (_, pure) = split_arg(env, arg.ty);
    if !is_stream_array_receiver(&env.arena, pure) {
        emit_stream_err(env, it, arg.span, op, pure, msg);
    }
}

pub(crate) fn req_zset_entry(env: &mut TypeEnv, it: &Interner, op: &str, arg: &ResolvedCallArg) {
    let (_, p) = split_arg(env, arg.ty);
    if !is_zset_entry_tuple(&env.arena, p) {
        emit_stream_err(
            env,
            it,
            arg.span,
            op,
            p,
            "expected `(key, value, weight)` 3-tuple entry",
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn is_stream_array_receiver_accepts_arrays_unions_diffs_and_rejects_non_arrays() {
        let mut arena = TypeArena::new();
        let arr_int = arena.array(arena.int_ty);
        let empty_arr = arena.array_exact_len(arena.never, 0);
        let arr_union = arena.union([arr_int, empty_arr]);
        let arr_diff = arena.diff(arr_int, empty_arr);
        let diamond_union = arena.union([arr_diff, arr_int]);
        let mixed_union = arena.union([arr_int, arena.int_ty]);

        assert!(is_stream_array_receiver(&arena, arr_int));
        assert!(is_stream_array_receiver(&arena, empty_arr));
        assert!(is_stream_array_receiver(&arena, arena.any));
        assert!(is_stream_array_receiver(&arena, arr_union));
        assert!(is_stream_array_receiver(&arena, arr_diff));
        assert!(is_stream_array_receiver(&arena, diamond_union));

        assert!(!is_stream_array_receiver(&arena, arena.int_ty));
        assert!(!is_stream_array_receiver(&arena, arena.never));
        assert!(!is_stream_array_receiver(&arena, mixed_union));
    }
}
