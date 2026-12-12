//! Iterative ZIR and shared lowering support for mutating method calls
//! (`x*.m(...)`, `p.field*.m(...)`, `grid[i]*.m(...)`, value-returning
//! `(new_state, ret)` methods, and injective `for`-wave mutations inside
//! enclosing `loop` bodies).

#![forbid(unsafe_code)]

pub(crate) mod gen_wire;
pub(crate) mod kernel;

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode, is_subtype, without_atoms};
use zed_zir::{EdgeFact, PrimOp, ValueId};

use crate::elab::lower_expr_call::enter_selected_call_with_recv;
use crate::elab::lower_expr_coll::{CollStep, args_to_sources};
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, pop_val};
use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::elab::{ArgSource, ElabError};
use crate::env::TypedUnit;

/// One projection hop from the root generation variable to the mutated leaf.
#[derive(Clone, Copy, Debug)]
pub(crate) enum PlaceStep {
    Field {
        field: SymId,
        container_eid: ExprId,
        elem_eid: ExprId,
    },
    Index {
        index_eid: ExprId,
        container_eid: ExprId,
        elem_eid: ExprId,
    },
}

/// Root expression and root-to-leaf projection path of a `MutMethodCall` receiver.
#[derive(Clone, Debug)]
pub(crate) struct MutPlacePath {
    pub(crate) root_eid: ExprId,
    pub(crate) steps: Vec<PlaceStep>,
}

/// Classifies a mutating method call's return type into `(new_state_ty, expr_val_ty, returns_pair)`.
///
/// When a method on carrier `S` returns a 2-tuple `(S', R)` whose first element
/// matches the receiver carrier (and the receiver itself is not that 2-tuple),
/// `x*.m(...)` commits `result.0` as the updated state and yields `result.1`.
#[must_use]
pub(crate) fn classify_mut_call_return(
    arena: &TypeArena,
    recv_ty: TypeId,
    param0_ty: Option<TypeId>,
    raw_ret_ty: TypeId,
) -> (TypeId, TypeId, bool) {
    let hint = param0_ty.unwrap_or(recv_ty);
    if let Some(TypeNode::Tuple(elems)) = arena.get(raw_ret_ty)
        && elems.len() == 2
        && hint != arena.any
        && !matches!(
            arena.get(hint),
            Some(TypeNode::Tuple(pe))
                if pe.len() == 2 && is_subtype(arena, raw_ret_ty, hint).unwrap_or(false)
        )
        && (elems[0] == hint
            || is_subtype(arena, elems[0], hint).unwrap_or(false)
            || is_subtype(arena, hint, elems[0]).unwrap_or(false))
    {
        return (elems[0], elems[1], true);
    }
    (raw_ret_ty, raw_ret_ty, false)
}

/// Computes `(raw_ret_ty, new_state_ty, expr_val_ty, returns_pair)` for `call_eid`.
#[must_use]
pub(crate) fn mut_call_return_info(
    typed: &TypedUnit,
    call_eid: ExprId,
    receiver: ExprId,
) -> (TypeId, TypeId, TypeId, bool) {
    let recv_ty = typed.expr_type(receiver).unwrap_or(typed.arena.any);
    if let Some(def_id) = typed.selected_call(call_eid)
        && let Some(fn_ty) = typed.def_type(def_id)
        && let Some(TypeNode::Fn { params, ret, .. }) = typed.arena.get(fn_ty)
    {
        let p0 = params.first().copied();
        let (st_ty, val_ty, pair) = classify_mut_call_return(&typed.arena, recv_ty, p0, *ret);
        return (*ret, st_ty, val_ty, pair);
    }
    let expr_ty = typed.expr_type(call_eid).unwrap_or(recv_ty);
    (expr_ty, expr_ty, expr_ty, false)
}

/// Resolves the widened root carrier type for a `MutMethodCall` (whole-variable,
/// nested field `p.a*.m(...)`, or nested index `grid[i]*.m(...)` / `m[k]*.m(...)`).
#[must_use]
pub(crate) fn widen_mut_call_state_ty(
    env: &mut crate::env::TypeEnv,
    ast: &AstArena,
    eid: ExprId,
) -> Option<TypeId> {
    let Expr::MutMethodCall { receiver, .. } = ast.expr(eid)? else {
        return None;
    };
    let leaf_ty = if let Some(def_id) = env.selected_calls.get(eid.0).copied()
        && let Some(sig) = env.fn_sigs.get(&def_id)
    {
        let recv_ty = env
            .expr_types
            .get(receiver.0)
            .copied()
            .unwrap_or(env.arena.any);
        let p0 = sig.params.first().map(|p| p.ty);
        classify_mut_call_return(&env.arena, recv_ty, p0, sig.ret_ty).0
    } else {
        env.expr_types.get(eid.0).copied()?
    };
    let path = extract_mut_place_path(ast, *receiver);
    if path.steps.is_empty() {
        return Some(leaf_ty);
    }
    let mut cur_ty = crate::gen_check::widen_carrier_type(&mut env.arena, leaf_ty);
    for step in path.steps.iter().rev() {
        match *step {
            PlaceStep::Field {
                field,
                container_eid,
                ..
            } => {
                let parent_ty = env.expr_types.get(container_eid.0).copied()?;
                cur_ty = zed_types::record_with_field(&mut env.arena, parent_ty, field, cur_ty)
                    .unwrap_or(parent_ty);
            }
            PlaceStep::Index { container_eid, .. } => {
                let parent_ty = env.expr_types.get(container_eid.0).copied()?;
                cur_ty = widen_indexed_container_ty(&mut env.arena, parent_ty, cur_ty);
            }
        }
    }
    Some(cur_ty)
}

fn widen_indexed_container_ty(arena: &mut TypeArena, parent_ty: TypeId, elem_ty: TypeId) -> TypeId {
    if let Some(TypeNode::Union(members)) = arena.get(parent_ty).cloned() {
        let rebuilt: Vec<TypeId> = members
            .into_iter()
            .map(|m| widen_indexed_container_leaf(arena, m, elem_ty))
            .collect();
        return arena.union(rebuilt);
    }
    widen_indexed_container_leaf(arena, parent_ty, elem_ty)
}

fn widen_indexed_container_leaf(arena: &mut TypeArena, ty: TypeId, elem_ty: TypeId) -> TypeId {
    match arena.get(ty).cloned() {
        Some(TypeNode::Array { elem, len }) => {
            let joined = arena.union([elem, elem_ty]);
            match len {
                Some(d) => arena.array_len(joined, d),
                None => arena.array(joined),
            }
        }
        Some(TypeNode::Morphism {
            guarantee,
            permission,
            val,
            finite,
        }) => {
            let joined = arena.union([val, elem_ty]);
            arena.bounded_morphism(guarantee, permission, joined, finite)
        }
        _ => ty,
    }
}

/// Iteratively peels field and index projections from `receiver` down to its root.
#[must_use]
pub(crate) fn extract_mut_place_path(ast: &AstArena, mut cur: ExprId) -> MutPlacePath {
    let mut rev = Vec::new();
    loop {
        while let Some(Expr::Annotated { expr, .. }) = ast.expr(cur) {
            cur = *expr;
        }
        match ast.expr(cur) {
            Some(Expr::Field { receiver, field } | Expr::SafeField { receiver, field }) => {
                rev.push(PlaceStep::Field {
                    field: *field,
                    container_eid: *receiver,
                    elem_eid: cur,
                });
                cur = *receiver;
            }
            Some(Expr::Index { receiver, index }) => {
                rev.push(PlaceStep::Index {
                    index_eid: *index,
                    container_eid: *receiver,
                    elem_eid: cur,
                });
                cur = *receiver;
            }
            _ => break,
        }
    }
    rev.reverse();
    MutPlacePath {
        root_eid: cur,
        steps: rev,
    }
}

/// Returns `true` when `container_eid` has a map/morphism carrier rather than an array.
#[must_use]
pub(crate) fn is_map_container(typed: &TypedUnit, container_eid: ExprId) -> bool {
    let Some(ty) = typed.expr_type(container_eid) else {
        return false;
    };
    let mut arena = typed.arena.clone();
    let pure = without_atoms(&mut arena, ty);
    matches!(arena.get(pure), Some(TypeNode::Morphism { .. }))
}

/// Output mode for [`enter_zir_mut_method`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ZirMutMode {
    /// Expression position: pushes only `ret_val` onto `vals`.
    ExprOnly,
    /// State-update position: pushes only rebuilt `new_root` onto `vals`.
    UpdateOnly,
    /// Shared bind+update position: pushes `ret_val`, then `new_root` on top of `vals`.
    UpdateAndRet,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ZirMutStage {
    Root,
    Index,
    Call,
}

/// Strictly iterative ZIR lowering state for `Expr::MutMethodCall`.
pub(crate) struct ZirMutStep {
    call_eid: ExprId,
    receiver: ExprId,
    args: Vec<CallArg>,
    path: MutPlacePath,
    mode: ZirMutMode,
    stage: ZirMutStage,
    step_idx: usize,
    cur_val: ValueId,
    containers: Vec<ValueId>,
    indices: Vec<Option<ValueId>>,
    returns_pair: bool,
    leaf_fact: EdgeFact,
    ret_fact: EdgeFact,
    raw_ret_fact: EdgeFact,
    span: Span,
}

/// Schedules strictly iterative ZIR lowering of `Expr::MutMethodCall`.
pub(crate) fn enter_zir_mut_method(
    ctx: &mut ZirLowerer<'_>,
    call_eid: ExprId,
    mode: ZirMutMode,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let span = ctx.ast.expr_span(call_eid).unwrap_or_else(Span::synthetic);
    let Some(Expr::MutMethodCall { receiver, args, .. }) = ctx.ast.expr(call_eid).cloned() else {
        return Err(ElabError::UnsupportedExpr {
            kind: "expected Expr::MutMethodCall",
            span,
        });
    };
    let (raw_ret_ty, leaf_ty, val_ty, returns_pair) =
        mut_call_return_info(ctx.typed, call_eid, receiver);
    let raw_ret_fact = lower_type_to_edge_fact(&ctx.typed.arena, raw_ret_ty);
    let leaf_fact = lower_type_to_edge_fact(&ctx.typed.arena, leaf_ty);
    let ret_fact = lower_type_to_edge_fact(&ctx.typed.arena, val_ty);
    let path = if mode == ZirMutMode::ExprOnly {
        MutPlacePath {
            root_eid: receiver,
            steps: Vec::new(),
        }
    } else {
        extract_mut_place_path(ctx.ast, receiver)
    };
    let root_eid = path.root_eid;
    let st = ZirMutStep {
        call_eid,
        receiver,
        args,
        path,
        mode,
        stage: ZirMutStage::Root,
        step_idx: 0,
        cur_val: ValueId(0),
        containers: Vec::new(),
        indices: Vec::new(),
        returns_pair,
        leaf_fact,
        ret_fact,
        raw_ret_fact,
        span,
    };
    work.push(LowerStep::MutMethod(Box::new(st)));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(root_eid));
    Ok(())
}

/// Advances a [`ZirMutStep`] through place walk, single callee invocation, and reverse rebuild.
pub(crate) fn step_zir_mut_method(
    ctx: &mut ZirLowerer<'_>,
    mut st: ZirMutStep,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match st.stage {
        ZirMutStage::Root => {
            st.cur_val = pop_val(vals);
            advance_zir_mut_place(ctx, st, work)
        }
        ZirMutStage::Index => {
            let idx_val = pop_val(vals);
            let step = st.path.steps[st.step_idx];
            st.step_idx += 1;
            if let PlaceStep::Index {
                container_eid,
                elem_eid,
                ..
            } = step
            {
                let op = if is_map_container(ctx.typed, container_eid) {
                    PrimOp::MapGet
                } else {
                    PrimOp::ArrayGet
                };
                st.containers.push(st.cur_val);
                st.indices.push(Some(idx_val));
                let ef = ctx.expr_fact(elem_eid);
                st.cur_val = ctx.emit_prim(ctx.cur_region, op, &[st.cur_val, idx_val], ef, st.span);
            }
            advance_zir_mut_place(ctx, st, work)
        }
        ZirMutStage::Call => {
            finish_zir_mut_rebuild(ctx, st, vals);
            Ok(())
        }
    }
}

fn advance_zir_mut_place(
    ctx: &mut ZirLowerer<'_>,
    mut st: ZirMutStep,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    while st.step_idx < st.path.steps.len() {
        match st.path.steps[st.step_idx] {
            PlaceStep::Field {
                field, elem_eid, ..
            } => {
                st.step_idx += 1;
                st.containers.push(st.cur_val);
                st.indices.push(None);
                let ef = ctx.expr_fact(elem_eid);
                st.cur_val = ctx.emit_prim(
                    ctx.cur_region,
                    PrimOp::RecordGet(field),
                    &[st.cur_val],
                    ef,
                    st.span,
                );
            }
            PlaceStep::Index { index_eid, .. } => {
                st.stage = ZirMutStage::Index;
                work.push(LowerStep::MutMethod(Box::new(st)));
                work.push(LowerStep::PopNonTail);
                ctx.non_tail_depth += 1;
                work.push(LowerStep::EnterExpr(index_eid));
                return Ok(());
            }
        }
    }
    invoke_zir_mut_callee(ctx, st, work)
}

fn invoke_zir_mut_callee(
    ctx: &mut ZirLowerer<'_>,
    mut st: ZirMutStep,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let call_eid = st.call_eid;
    let leaf_val = st.cur_val;
    let recv_ty = ctx.typed.expr_type(st.receiver);
    let recv_src = ArgSource::PreEvalZir(leaf_val, recv_ty);
    let args = std::mem::take(&mut st.args);
    let raw_ret_fact = st.raw_ret_fact.clone();
    let span = st.span;
    st.stage = ZirMutStage::Call;
    work.push(LowerStep::MutMethod(Box::new(st)));
    if let Some(cop) = ctx.typed.coll_op(call_eid) {
        let mut sources = vec![recv_src];
        sources.extend(args_to_sources(&args));
        let ct = ctx
            .typed
            .effects
            .dead_branches
            .requires_constant_time(call_eid);
        work.push(LowerStep::Coll(CollStep::Op {
            eid: call_eid,
            op: cop,
            count: sources.len(),
            ct,
            fact: raw_ret_fact,
            span,
        }));
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        for src in sources.into_iter().rev() {
            work.push(LowerStep::EvalArg(src));
        }
        return Ok(());
    }
    enter_selected_call_with_recv(
        ctx,
        call_eid,
        Some(recv_src),
        &args,
        raw_ret_fact,
        span,
        work,
    )
}

fn finish_zir_mut_rebuild(ctx: &mut ZirLowerer<'_>, st: ZirMutStep, vals: &mut Vec<ValueId>) {
    let raw_res = pop_val(vals);
    let (new_leaf, ret_val) = if st.returns_pair {
        let nl = ctx.emit_prim(
            ctx.cur_region,
            PrimOp::TupleGet(0),
            &[raw_res],
            st.leaf_fact.clone(),
            st.span,
        );
        let rv = ctx.emit_prim(
            ctx.cur_region,
            PrimOp::TupleGet(1),
            &[raw_res],
            st.ret_fact.clone(),
            st.span,
        );
        (nl, rv)
    } else {
        (raw_res, raw_res)
    };
    if st.mode == ZirMutMode::ExprOnly {
        vals.push(ret_val);
        return;
    }
    let mut cur = new_leaf;
    for k in (0..st.path.steps.len()).rev() {
        let parent = st.containers[k];
        match st.path.steps[k] {
            PlaceStep::Field {
                field,
                container_eid,
                ..
            } => {
                let cf = ctx.expr_fact(container_eid);
                cur = ctx.emit_prim(
                    ctx.cur_region,
                    PrimOp::RecordWith(field),
                    &[parent, cur],
                    cf,
                    st.span,
                );
            }
            PlaceStep::Index { container_eid, .. } => {
                let op = if is_map_container(ctx.typed, container_eid) {
                    PrimOp::MapSet
                } else {
                    PrimOp::ArraySet
                };
                let idx_val = st.indices[k].unwrap_or(ValueId(0));
                let cf = ctx.expr_fact(container_eid);
                cur = ctx.emit_prim(ctx.cur_region, op, &[parent, idx_val, cur], cf, st.span);
            }
        }
    }
    if st.mode == ZirMutMode::UpdateAndRet {
        vals.push(ret_val);
    }
    vals.push(cur);
}

#[cfg(test)]
mod tests;
