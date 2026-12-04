//! Surface type-checking, rank-level `#insert`/`#delete` guard, `(L, U)` domain
//! pruning, and sticky failure-atom synthesis for `m.patch(delta)`,
//! `xs.patch(delta)`, and `f.patch(delta)` (`design/03-04 §4.5`, `F-12`).

use zed_domains::IntDomain;
use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::{TypeId, TypeNode, extract_atoms, is_empty, is_subtype, without_atoms};

pub(crate) use super::splice::check_array_splice;
use super::splice::{check_rank_int_keys, prune_rank_oob};
use super::{CollectionOp, check_key_type};
use crate::calls::ResolvedCallArg;
use crate::coll_seq::{expect_arity, split_arg};
use crate::diag::{E_TYPE_MISMATCH, MismatchDiag, invalid_op_diag, type_mismatch_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;

/// Unpacked delta value shape for `.patch` / `.splice`.
#[derive(Clone, Copy, Debug)]
pub(super) struct DeltaShape {
    pub(super) key_ty: TypeId,
    pub(super) edit_ty: TypeId,
    pub(super) ranked: bool,
    pub(super) array_edits: bool,
}

/// Summary of `Edit(V)` variants present in a delta value type.
#[derive(Clone, Debug, Default)]
pub(super) struct EditSummary {
    pub(super) has_set: bool,
    pub(super) has_insert: bool,
    pub(super) has_delete: bool,
    pub(super) has_update: bool,
    pub(super) inserted_vals: Vec<TypeId>,
    pub(super) update_fns: Vec<TypeId>,
    pub(super) bad_members: Vec<TypeId>,
}

/// Checks `m.patch(delta)` on `Map` / `Morphism` (`design/03-04 §4.5`).
pub(crate) fn check_map_patch(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    recv_ty: TypeId,
    bounds: (TypeId, TypeId, TypeId),
    args: &[ResolvedCallArg],
    span: Span,
) -> (Vec<TypeId>, TypeId) {
    let (guarantee, perm, val) = bounds;
    if !expect_arity(env, "patch", 1, args.len(), span) {
        return (Vec::new(), recv_ty);
    }
    let (atoms, delta_ty) = split_arg(env, args[0].ty);
    let Some(shape) = unpack_delta_map(env, interner, "patch", delta_ty, false, args[0].span)
    else {
        return (atoms, recv_ty);
    };
    check_key_type(env, interner, shape.key_ty, args[0].span);
    let summary = analyze_edit_type(env, interner, shape.edit_ty, val, args[0].span, "patch");

    let mut out_vals = vec![val];
    out_vals.extend(summary.inserted_vals.iter().copied());
    for &fn_ty in &summary.update_fns {
        out_vals.push(check_update_fn(env, interner, fn_ty, val, args[0].span));
    }

    let key_disjoint_from_u = if shape.key_ty == env.arena.never || perm == env.arena.never {
        true
    } else {
        let overlap = env.arena.inter([shape.key_ty, perm]);
        is_empty(&env.arena, overlap).unwrap_or(false)
    };
    let key_guaranteed_present = shape.key_ty != env.arena.never
        && guarantee != env.arena.never
        && is_subtype(&env.arena, shape.key_ty, guarantee).unwrap_or(false);

    let can_fail_exists = summary.has_insert && (shape.ranked || !key_disjoint_from_u);
    if can_fail_exists && let Some(exists_sym) = interner.get("exists") {
        out_vals.push(env.arena.atom(exists_sym));
    }
    let can_fail_missing = if key_guaranteed_present {
        shape.ranked && summary.has_delete
    } else {
        summary.has_delete || summary.has_update
    };
    if can_fail_missing && let Some(missing_sym) = interner.get("missing") {
        out_vals.push(env.arena.atom(missing_sym));
    }

    let next_k = env.arena.union([perm, shape.key_ty]);
    let next_v = env.arena.union(out_vals);
    env.coll_ops.insert(
        call_id,
        CollectionOp::MapPatch {
            ranked: shape.ranked,
        },
    );
    (atoms, env.arena.map(next_k, next_v))
}

/// Checks `xs.patch(delta)` on rank-level arrays `[V]`, rejecting `#insert` and
/// `#delete` with a repair note pointing to `.splice(delta)` (`F-12`).
pub(crate) fn check_array_patch(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    elem: TypeId,
    len: Option<IntDomain>,
    args: &[ResolvedCallArg],
    span: Span,
) -> (Vec<TypeId>, TypeId) {
    let fallback = match len.clone() {
        Some(d) => env.arena.array_len(elem, d),
        None => env.arena.array(elem),
    };
    if !expect_arity(env, "patch", 1, args.len(), span) {
        return (Vec::new(), fallback);
    }
    let (atoms, delta_ty) = split_arg(env, args[0].ty);
    let Some(shape) = unpack_delta_map(env, interner, "patch", delta_ty, false, args[0].span)
    else {
        return (atoms, fallback);
    };
    check_rank_int_keys(env, interner, "patch", shape.key_ty, args[0].span);
    let summary = analyze_edit_type(env, interner, shape.edit_ty, elem, args[0].span, "patch");

    if summary.has_insert || summary.has_delete {
        let diag = invalid_op_diag(
            &env.arena,
            interner,
            span,
            "patch",
            &[fallback, delta_ty],
            "rank-level array `patch` forbids `#insert` and `#delete` because rank shifts renumber keys; use `xs.splice(delta)` instead",
        );
        push_constrained_diag(env, interner, diag);
    }

    let mut out_elems = vec![elem];
    out_elems.extend(summary.inserted_vals.iter().copied());
    for &fn_ty in &summary.update_fns {
        out_elems.push(check_update_fn(env, interner, fn_ty, elem, args[0].span));
    }
    let next_elem = env.arena.union(out_elems);
    let arr_ty = match len.clone() {
        Some(d) => env.arena.array_len(next_elem, d),
        None => env.arena.array(next_elem),
    };

    let (check_oob, res_ty) = prune_rank_oob(
        env,
        interner,
        "patch",
        shape.key_ty,
        len.as_ref(),
        (false, false),
        arr_ty,
        args[0].span,
    );
    env.coll_ops.insert(
        call_id,
        CollectionOp::ArrayPatch {
            ranked: shape.ranked,
            check_oob,
        },
    );
    (atoms, res_ty)
}

/// Checks `f.patch(delta)` on unary functions `K -> V` (`design/03-04 §4.5`).
pub(crate) fn check_fn_patch(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    param_ty: TypeId,
    ret_ty: TypeId,
    args: &[ResolvedCallArg],
    span: Span,
) -> (Vec<TypeId>, TypeId) {
    let fallback = env.arena.func([param_ty], ret_ty);
    if !expect_arity(env, "patch", 1, args.len(), span) {
        return (Vec::new(), fallback);
    }
    let (atoms, delta_ty) = split_arg(env, args[0].ty);
    let Some(shape) = unpack_delta_map(env, interner, "patch", delta_ty, false, args[0].span)
    else {
        return (atoms, fallback);
    };
    check_key_type(env, interner, shape.key_ty, args[0].span);
    if shape.key_ty != env.arena.never
        && !is_subtype(&env.arena, shape.key_ty, param_ty).unwrap_or(false)
    {
        let d = type_mismatch_diag(
            &env.arena,
            interner,
            MismatchDiag {
                code: E_TYPE_MISMATCH,
                span: args[0].span,
                expected: param_ty,
                found: shape.key_ty,
                context: "function `patch` delta keys must be a subtype of the function's parameter type",
                expected_span: None,
                repairs: Vec::new(),
            },
        );
        push_constrained_diag(env, interner, d);
    }
    let summary = analyze_edit_type(env, interner, shape.edit_ty, ret_ty, args[0].span, "patch");

    let mut out_rets = vec![ret_ty];
    out_rets.extend(summary.inserted_vals.iter().copied());
    for &fn_ty in &summary.update_fns {
        out_rets.push(check_update_fn(env, interner, fn_ty, ret_ty, args[0].span));
    }
    if summary.has_insert
        && let Some(exists_sym) = interner.get("exists")
    {
        out_rets.push(env.arena.atom(exists_sym));
    }
    if summary.has_delete
        && let Some(missing_sym) = interner.get("missing")
    {
        out_rets.push(env.arena.atom(missing_sym));
    }
    let next_ret = env.arena.union(out_rets);
    env.coll_ops.insert(
        call_id,
        CollectionOp::FnPatch {
            ranked: shape.ranked,
        },
    );
    (atoms, env.arena.func([param_ty], next_ret))
}

pub(super) fn unpack_delta_map(
    env: &mut TypeEnv,
    interner: &Interner,
    op_name: &str,
    delta_ty: TypeId,
    allow_array_edits: bool,
    span: Span,
) -> Option<DeltaShape> {
    if delta_ty == env.arena.never {
        return None;
    }
    if let Some(TypeNode::Union(members)) = env.arena.get(delta_ty).cloned() {
        return unpack_union_delta_map(
            env,
            interner,
            op_name,
            delta_ty,
            &members,
            allow_array_edits,
            span,
        );
    }
    match unpack_single_delta_map(env, interner, delta_ty, allow_array_edits, span) {
        Some(shape) => Some(shape),
        None => {
            let d = invalid_op_diag(
                &env.arena,
                interner,
                span,
                op_name,
                &[delta_ty],
                "`patch` / `splice` delta argument must be a map `K ->? Edit(V)`",
            );
            push_constrained_diag(env, interner, d);
            None
        }
    }
}

fn unpack_union_delta_map(
    env: &mut TypeEnv,
    interner: &Interner,
    op_name: &str,
    delta_ty: TypeId,
    members: &[TypeId],
    allow_array_edits: bool,
    span: Span,
) -> Option<DeltaShape> {
    let mut keys = Vec::new();
    let mut edits = Vec::new();
    let mut mode: Option<(bool, bool)> = None;
    for &m in members {
        if m == env.arena.never {
            continue;
        }
        let Some(sh) = unpack_single_delta_map(env, interner, m, allow_array_edits, span) else {
            let d = invalid_op_diag(
                &env.arena,
                interner,
                span,
                op_name,
                &[delta_ty],
                "`patch` / `splice` delta argument must be a map `K ->? Edit(V)`",
            );
            push_constrained_diag(env, interner, d);
            return None;
        };
        if sh.edit_ty != env.arena.never {
            match mode {
                None => mode = Some((sh.ranked, sh.array_edits)),
                Some(prev) if prev == (sh.ranked, sh.array_edits) => {}
                Some(_) => {
                    let d = invalid_op_diag(
                        &env.arena,
                        interner,
                        span,
                        op_name,
                        &[delta_ty],
                        "`patch` / `splice` union delta branches must share consistent edit shape",
                    );
                    push_constrained_diag(env, interner, d);
                    return None;
                }
            }
        }
        keys.push(sh.key_ty);
        edits.push(sh.edit_ty);
    }
    let (ranked, array_edits) = mode.unwrap_or((false, false));
    Some(DeltaShape {
        key_ty: env.arena.union(keys),
        edit_ty: env.arena.union(edits),
        ranked,
        array_edits,
    })
}

fn unpack_single_delta_map(
    env: &mut TypeEnv,
    interner: &Interner,
    delta_ty: TypeId,
    allow_array_edits: bool,
    span: Span,
) -> Option<DeltaShape> {
    let Some(TypeNode::Morphism {
        permission: key_ty,
        val: raw_val,
        ..
    }) = env.arena.get(delta_ty).cloned()
    else {
        return None;
    };
    if raw_val == env.arena.never {
        return Some(DeltaShape {
            key_ty,
            edit_ty: env.arena.never,
            ranked: false,
            array_edits: false,
        });
    }
    match env.arena.get(raw_val).cloned() {
        Some(TypeNode::Morphism {
            permission: rank_k,
            val: inner_v,
            ..
        }) => {
            check_key_type(env, interner, rank_k, span);
            Some(DeltaShape {
                key_ty,
                edit_ty: inner_v,
                ranked: true,
                array_edits: false,
            })
        }
        Some(TypeNode::Array { elem, .. }) if allow_array_edits => Some(DeltaShape {
            key_ty,
            edit_ty: elem,
            ranked: false,
            array_edits: true,
        }),
        _ => Some(DeltaShape {
            key_ty,
            edit_ty: raw_val,
            ranked: false,
            array_edits: false,
        }),
    }
}

pub(super) fn analyze_edit_type(
    env: &mut TypeEnv,
    interner: &Interner,
    edit_ty: TypeId,
    _val_ty: TypeId,
    span: Span,
    op_name: &str,
) -> EditSummary {
    let mut sum = EditSummary::default();
    if edit_ty == env.arena.never {
        return sum;
    }
    let mut work = vec![edit_ty];
    while let Some(cur) = work.pop() {
        match env.arena.get(cur).cloned() {
            Some(TypeNode::Never) => {}
            Some(TypeNode::Union(items)) => work.extend(items),
            Some(TypeNode::Atom(tag)) => match interner.resolve(tag) {
                Some("delete") => sum.has_delete = true,
                _ => sum.bad_members.push(cur),
            },
            Some(TypeNode::AtomPayload { tag, payload }) => match interner.resolve(tag) {
                Some("set") => {
                    sum.has_set = true;
                    sum.inserted_vals.push(payload);
                }
                Some("insert") => {
                    sum.has_insert = true;
                    sum.inserted_vals.push(payload);
                }
                Some("update") => {
                    sum.has_update = true;
                    sum.update_fns.push(payload);
                }
                _ => sum.bad_members.push(cur),
            },
            _ => sum.bad_members.push(cur),
        }
    }
    if !sum.bad_members.is_empty() {
        let bad = env.arena.union(sum.bad_members.clone());
        let d = invalid_op_diag(
            &env.arena,
            interner,
            span,
            op_name,
            &[bad],
            "delta entries must belong to `Edit(V) = #set(V) | #insert(V) | #delete | #update(V -> V)`",
        );
        push_constrained_diag(env, interner, d);
    }
    sum
}

pub(super) fn check_update_fn(
    env: &mut TypeEnv,
    interner: &Interner,
    fn_ty: TypeId,
    val_ty: TypeId,
    span: Span,
) -> TypeId {
    let pure_val = without_atoms(&mut env.arena, val_ty);
    let pure_fn = without_atoms(&mut env.arena, fn_ty);
    let fn_atoms = extract_atoms(&mut env.arena, fn_ty);
    let ret = match env.arena.get(pure_fn).cloned() {
        Some(TypeNode::Fn { params, ret }) if params.len() == 1 => {
            if pure_val != env.arena.never
                && !is_subtype(&env.arena, pure_val, params[0]).unwrap_or(false)
            {
                let d = type_mismatch_diag(
                    &env.arena,
                    interner,
                    MismatchDiag {
                        code: E_TYPE_MISMATCH,
                        span,
                        expected: params[0],
                        found: pure_val,
                        context: "`#update(f)` callback parameter does not accept collection element type",
                        expected_span: None,
                        repairs: Vec::new(),
                    },
                );
                push_constrained_diag(env, interner, d);
            }
            ret
        }
        _ => {
            let expected = env.arena.func([pure_val], env.arena.any);
            let d = type_mismatch_diag(
                &env.arena,
                interner,
                MismatchDiag {
                    code: E_TYPE_MISMATCH,
                    span,
                    expected,
                    found: pure_fn,
                    context: "`#update(f)` payload must be a unary function `V -> V'`",
                    expected_span: None,
                    repairs: Vec::new(),
                },
            );
            push_constrained_diag(env, interner, d);
            env.arena.never
        }
    };
    if fn_atoms == env.arena.never {
        ret
    } else {
        env.arena.union([ret, fn_atoms])
    }
}
