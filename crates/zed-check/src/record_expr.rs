//! Iterative record literal, field/safe-field projection (`.` / `?.`), and
//! functional `with`-update expression checking steps for
//! [`crate::infer::check_expr_iter`].

use zed_diag::DiagDoc;
use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId, FieldUpdate, RecordField as AstRecordField};
use zed_types::{
    TypeId, extract_atoms, format_type, record_field_type, record_fields, record_with_fields,
    without_atoms,
};

use crate::diag::{E_DUPLICATE_FIELD, E_UNKNOWN_FIELD};
use crate::env::TypeEnv;
use crate::infer::{CheckInputs, CheckMode, Step, record};
use crate::infer_step::PunSite;
use crate::record::WithNode;
use crate::record_ctor::{build_with_tree, field_ident_span, with_path_segment_span};
use crate::repairs::suggest_field_and_ufcs_typo_repairs;
use crate::ufcs::try_zero_arg_ufcs;

/// Enqueues record-literal, field/safe-field projection, or `with`-update
/// worklist frames from `infer.rs`, returning `true` when `expr` was handled.
pub(crate) fn try_enter_record_or_with(
    inputs: &CheckInputs<'_>,
    id: ExprId,
    expr: &Expr,
    mode: CheckMode,
    span: Span,
    work: &mut Vec<Step>,
) -> bool {
    match expr {
        Expr::Record(fields) => work.push(Step::EnterRecord {
            id,
            fields: fields.clone(),
            mode,
            span,
        }),
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            let recv_span = inputs.ast.expr_span(*receiver).unwrap_or(span);
            work.push(Step::FinishField {
                id,
                field: *field,
                safe: matches!(expr, Expr::SafeField { .. }),
                recv_span,
                span,
            });
            work.push(Step::EnterExpr {
                id: *receiver,
                mode: CheckMode::Synth,
            });
        }
        Expr::With { base, updates } => work.push(Step::EnterWith {
            id,
            base: *base,
            updates: updates.clone(),
            span,
        }),
        _ => return false,
    }
    true
}

/// Dispatches iterative record-literal, field-projection, safe-field, and `with`
/// worklist frames for [`crate::infer::check_expr_iter`].
pub(crate) fn step_record_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match step {
        Step::EnterRecord {
            id,
            fields,
            mode,
            span,
        } => enter_record_lit(env, id, &fields, mode, span, work),
        Step::FinishRecord {
            id,
            field_meta,
            span,
        } => finish_record_lit(env, inputs, id, &field_meta, span, vals),
        Step::FinishField {
            id,
            field,
            safe,
            recv_span,
            span,
        } => finish_field_access(env, inputs, id, field, safe, recv_span, span, vals),
        Step::EnterWith {
            id,
            base,
            updates,
            span,
        } => enter_with_expr(id, base, updates, span, work),
        Step::FinishWith { id, updates, span } => {
            finish_with_expr(env, inputs, id, &updates, span, vals)
        }
        _ => {}
    }
}

fn enter_record_lit(
    env: &mut TypeEnv,
    id: ExprId,
    fields: &[AstRecordField],
    mode: CheckMode,
    span: Span,
    work: &mut Vec<Step>,
) {
    let expected_pure = match mode {
        CheckMode::Check(exp) => Some(without_atoms(&mut env.arena, exp)),
        CheckMode::Synth => None,
    };
    crate::arrow_names::expr_shapes::enter_record_lit_shapes(env, id, fields);
    let field_meta: Vec<(SymId, Span)> = fields.iter().map(|f| (f.name, f.span)).collect();
    work.push(Step::FinishRecord {
        id,
        field_meta,
        span,
    });
    for (idx, f) in fields.iter().enumerate().rev() {
        let fmode = expected_pure
            .and_then(|exp| record_field_type(&mut env.arena, exp, f.name))
            .map_or(CheckMode::Synth, CheckMode::Check);
        if let Some(val_expr) = f.value {
            work.push(Step::EnterExpr {
                id: val_expr,
                mode: fmode,
            });
        } else {
            let fidx = u32::try_from(idx).unwrap_or(u32::MAX);
            work.push(Step::EvalPunArg {
                name: f.name,
                span: f.span,
                site: PunSite::RecordField(id, fidx),
                mode: fmode,
            });
        }
    }
}

fn finish_record_lit(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    field_meta: &[(SymId, Span)],
    _span: Span,
    vals: &mut Vec<TypeId>,
) {
    let start = vals.len().saturating_sub(field_meta.len());
    let val_tys: Vec<TypeId> = vals.drain(start..).collect();
    let mut seen: FastHashSet<SymId> = FastHashSet::default();
    let mut pairs: Vec<(SymId, TypeId)> = Vec::with_capacity(field_meta.len());

    for (&(name, fspan), fty) in field_meta.iter().zip(val_tys) {
        if !seen.insert(name) {
            let fname = inputs.interner.resolve(name).unwrap_or("?");
            env.push_diag(DiagDoc::error(
                E_DUPLICATE_FIELD,
                fspan,
                format!("duplicate field `{fname}` in record literal"),
            ));
            continue;
        }
        pairs.push((name, fty));
    }
    let res = env.arena.closed_record(pairs);
    crate::arrow_names::expr_shapes::finish_record_lit_shape(env, inputs, id);
    record(env, id, res, vals);
}

#[expect(
    clippy::too_many_arguments,
    reason = "field access completion threads expr id, field, safety flag, spans, and value stack"
)]
fn finish_field_access(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    field: SymId,
    safe: bool,
    recv_span: Span,
    span: Span,
    vals: &mut Vec<TypeId>,
) {
    let recv_ty = vals.pop().unwrap_or(env.arena.never);
    if let Some(r) =
        crate::keypath_check::try_check_origin_field(env, inputs, id, field, recv_ty, span)
    {
        return record(env, id, r, vals);
    }
    let atoms = extract_atoms(&mut env.arena, recv_ty);
    let pure = without_atoms(&mut env.arena, recv_ty);

    if let Some(fty) = record_field_type(&mut env.arena, pure, field) {
        let res = if atoms == env.arena.never {
            fty
        } else {
            env.arena.union([fty, atoms])
        };
        crate::member_res::record_field_projection(env, inputs, id, field, pure, fty);
        crate::arrow_names::expr_shapes::finish_field_shape(env, inputs, id, field);
        return record(env, id, res, vals);
    }

    if !safe
        && let Some(ret_ty) =
            try_field_coll_or_ufcs(env, inputs, id, field, recv_ty, recv_span, span)
    {
        record(env, id, ret_ty, vals);
        return;
    }

    let field_names: Vec<SymId> = record_fields(&mut env.arena, pure)
        .unwrap_or_default()
        .into_iter()
        .map(|f| f.name)
        .collect();
    let ufcs_names: Vec<SymId> = if safe {
        Vec::new()
    } else {
        env.ufcs_by_name
            .iter()
            .filter(|(_, defs)| {
                defs.iter().any(|d| {
                    Some(*d) != env.active_fn_def
                        && env.fn_sigs.get(d).is_some_and(|s| {
                            !s.params.is_empty() && s.params[1..].iter().all(|p| p.has_default)
                        })
                })
            })
            .map(|(&sym, _)| sym)
            .collect()
    };
    let fname = inputs.interner.resolve(field).unwrap_or("?");
    let ty_s = format_type(&env.arena, inputs.interner, pure);
    let replace_span = field_ident_span(inputs.source, span, fname);
    let repairs = suggest_field_and_ufcs_typo_repairs(
        inputs.interner,
        inputs.source,
        field,
        replace_span,
        &field_names,
        &ufcs_names,
    );
    let mut diag = DiagDoc::error(
        E_UNKNOWN_FIELD,
        span,
        format!("type `{ty_s}` has no guaranteed field `{fname}`"),
    );
    diag.repairs = repairs;
    env.push_diag(diag);
    let fallback = atoms;
    record(env, id, fallback, vals);
}
fn try_field_coll_or_ufcs(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    field: SymId,
    recv_ty: TypeId,
    recv_span: Span,
    span: Span,
) -> Option<TypeId> {
    let has_user_ufcs = env.ufcs_by_name.get(&field).is_some_and(|defs| {
        defs.iter()
            .any(|d| env.fn_sigs.get(d).is_some_and(|s| !s.is_prelude))
    });
    if !has_user_ufcs
        && let Some(ret_ty) =
            crate::user_grammar_wire::try_check_grammar_field(env, inputs, id, field, recv_ty, span)
                .or_else(|| {
                    crate::remap::try_check_remap_field(env, inputs, id, field, recv_ty, span)
                })
                .or_else(|| {
                    crate::order::try_check_order_field(env, inputs, id, field, recv_ty, span)
                })
    {
        return Some(ret_ty);
    }
    if !has_user_ufcs
        && let Some(ret_ty) = crate::coll_methods::try_check_coll_field(
            env,
            inputs.interner,
            id,
            field,
            recv_ty,
            span,
        )
    {
        return Some(ret_ty);
    }
    try_zero_arg_ufcs(env, inputs, id, field, recv_ty, recv_span, span)
}
fn enter_with_expr(
    id: ExprId,
    base: ExprId,
    updates: Vec<FieldUpdate>,
    span: Span,
    work: &mut Vec<Step>,
) {
    let val_exprs: Vec<ExprId> = updates.iter().map(|u| u.value).collect();
    work.push(Step::FinishWith { id, updates, span });
    for expr_id in val_exprs.into_iter().rev() {
        work.push(Step::EnterExpr {
            id: expr_id,
            mode: CheckMode::Synth,
        });
    }
    work.push(Step::EnterExpr {
        id: base,
        mode: CheckMode::Synth,
    });
}
fn finish_with_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    updates: &[FieldUpdate],
    span: Span,
    vals: &mut Vec<TypeId>,
) {
    let start = vals.len().saturating_sub(updates.len());
    let rhs_tys: Vec<TypeId> = vals.drain(start..).collect();
    let base_ty = vals.pop().unwrap_or(env.arena.never);

    let tree = match build_with_tree(updates, inputs.interner) {
        Ok(t) => t,
        Err(errs) => {
            for (esp, msg) in errs {
                env.push_diag(DiagDoc::error(E_DUPLICATE_FIELD, esp, msg));
            }
            record(env, id, base_ty, vals);
            return;
        }
    };

    let atoms = extract_atoms(&mut env.arena, base_ty);
    let pure_base = without_atoms(&mut env.arena, base_ty);
    let updated_pure = apply_with_tree_iter(env, inputs, pure_base, &tree, &rhs_tys, span);
    let res = if atoms == env.arena.never {
        updated_pure
    } else {
        env.arena.union([updated_pure, atoms])
    };
    crate::member_res::record_with_origin(env, inputs, id);
    crate::where_refine::propagate_with_expr_refinement(env, inputs, id, updates);
    crate::arrow_names::expr_shapes::finish_with_shape(env, inputs, id, updates);
    record(env, id, res, vals);
}

fn apply_with_tree_iter(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    root_ty: TypeId,
    root_nodes: &[(SymId, WithNode)],
    rhs_tys: &[TypeId],
    outer_span: Span,
) -> TypeId {
    struct Frame<'a> {
        cur_ty: TypeId,
        nodes: &'a [(SymId, WithNode)],
        next_idx: usize,
        pending: Vec<(SymId, TypeId, Span)>,
        parent_field: Option<(SymId, Span)>,
    }

    let mut frames = vec![Frame {
        cur_ty: root_ty,
        nodes: root_nodes,
        next_idx: 0,
        pending: Vec::with_capacity(root_nodes.len()),
        parent_field: None,
    }];

    loop {
        let Some(top) = frames.last_mut() else {
            return root_ty;
        };
        if top.next_idx < top.nodes.len() {
            let (fname, node) = &top.nodes[top.next_idx];
            top.next_idx += 1;
            let cur_ty = top.cur_ty;
            match node {
                WithNode::Leaf {
                    val_idx,
                    span: uspan,
                } => {
                    let new_ty = rhs_tys.get(*val_idx).copied().unwrap_or(env.arena.any);
                    top.pending.push((*fname, new_ty, *uspan));
                }
                WithNode::Branch {
                    children,
                    span: bspan,
                } => {
                    if let Some(sub_ty) = record_field_type(&mut env.arena, cur_ty, *fname) {
                        frames.push(Frame {
                            cur_ty: sub_ty,
                            nodes: children,
                            next_idx: 0,
                            pending: Vec::with_capacity(children.len()),
                            parent_field: Some((*fname, *bspan)),
                        });
                    } else {
                        emit_unknown_with_field(env, inputs, cur_ty, *fname, *bspan, outer_span);
                    }
                }
            }
            continue;
        }

        let Some(done) = frames.pop() else {
            return root_ty;
        };
        let next_ty = apply_with_batch(env, inputs, done.cur_ty, &done.pending, outer_span);
        let Some((pfield, pspan)) = done.parent_field else {
            return next_ty;
        };
        if let Some(parent) = frames.last_mut() {
            parent.pending.push((pfield, next_ty, pspan));
        }
    }
}

fn apply_with_batch(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    cur_ty: TypeId,
    pending: &[(SymId, TypeId, Span)],
    outer_span: Span,
) -> TypeId {
    if pending.is_empty() {
        return cur_ty;
    }
    let pairs: Vec<(SymId, TypeId)> = pending.iter().map(|&(f, t, _)| (f, t)).collect();
    if let Some(updated) = record_with_fields(&mut env.arena, cur_ty, &pairs) {
        return updated;
    }
    let known: FastHashSet<SymId> = record_fields(&mut env.arena, cur_ty)
        .unwrap_or_default()
        .into_iter()
        .map(|f| f.name)
        .collect();
    let mut valid: Vec<(SymId, TypeId)> = Vec::new();
    for &(fname, fty, fspan) in pending {
        if known.contains(&fname) {
            valid.push((fname, fty));
        } else {
            emit_unknown_with_field(env, inputs, cur_ty, fname, fspan, outer_span);
        }
    }
    if valid.is_empty() {
        cur_ty
    } else {
        record_with_fields(&mut env.arena, cur_ty, &valid).unwrap_or(cur_ty)
    }
}

fn emit_unknown_with_field(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    rec_ty: TypeId,
    field: SymId,
    update_span: Span,
    outer_span: Span,
) {
    let fname = inputs.interner.resolve(field).unwrap_or("?");
    let ty_s = format_type(&env.arena, inputs.interner, rec_ty);
    let candidates: Vec<SymId> = record_fields(&mut env.arena, rec_ty)
        .unwrap_or_default()
        .into_iter()
        .map(|f| f.name)
        .collect();
    let replace_span = with_path_segment_span(inputs.source, update_span, fname);
    let repairs = suggest_field_and_ufcs_typo_repairs(
        inputs.interner,
        inputs.source,
        field,
        replace_span,
        &candidates,
        &[],
    );
    let sp = if update_span.start < update_span.end {
        update_span
    } else {
        outer_span
    };
    let mut diag = DiagDoc::error(
        E_UNKNOWN_FIELD,
        sp,
        format!("cannot update field `{fname}`: type `{ty_s}` has no guaranteed field `{fname}`"),
    );
    diag.repairs = repairs;
    env.push_diag(diag);
}
