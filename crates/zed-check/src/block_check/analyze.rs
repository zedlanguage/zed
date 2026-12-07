//! Four-form block scanning and classification (`design/03-02 §2.1`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Decl, DeclId, Expr, ExprId, Stmt, StmtId, primed_base_name};
use zed_types::TypeId;

use crate::effects::{is_builtin_or_unresolved_callee, is_builtin_write_sink_name};
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::branches::{block_always_diverges, expr_has_loop_or_stream_effect};
use super::diags::{
    BareExprInfo, UnmaskedBindingInfo, emit_multiple_bare_expressions, emit_unmasked_block_binding,
};
use super::{BlockForm, EmptyBlockCheck};

pub(super) struct BlockScan {
    pub(super) exposed: Vec<(SymId, Span, TypeId, bool)>,
    pub(super) has_local_bind: bool,
    pub(super) bare_exprs: Vec<(Option<ExprId>, BareExprInfo, TypeId)>,
    pub(super) has_loop_or_stream_effect: bool,
}

/// Classifies a checked `Expr::Block` under Forms 0–3, emits `E_MULTIPLE_BARE_EXPRESSIONS`
/// / `E_UNMASKED_BLOCK_BINDING`, synthesizes Form 2 closed records BEFORE branch
/// narrowings roll back, and registers Form 0 blocks for post-effect verification.
pub(crate) fn finish_uniform_block(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    diverges: bool,
    raw_tail_ty: Option<TypeId>,
) -> TypeId {
    if env.blocks.loop_body_exprs.contains(&id) {
        let fallback = if diverges {
            env.arena.never
        } else {
            env.arena.unit
        };
        return raw_tail_ty
            .or_else(|| single_bare_value_type(env, inputs, id))
            .unwrap_or(fallback);
    }
    let block_diverges = block_always_diverges(env, inputs.ast, id, diverges);
    if block_diverges {
        env.blocks.diverging_exprs.insert(id);
    }
    let scan = scan_block_items(env, inputs, id, raw_tail_ty);
    if scan.bare_exprs.len() >= 2 {
        emit_multiple_bare_expressions(
            env,
            inputs.source,
            scan.bare_exprs[0].1,
            scan.bare_exprs[1].1,
        );
    }
    if !scan.exposed.is_empty() && !scan.bare_exprs.is_empty() {
        return report_unmasked_block(env, inputs, id, &scan);
    }
    if !scan.exposed.is_empty() {
        return synthesize_form2_record(env, inputs.interner, id, &scan.exposed);
    }
    if scan.bare_exprs.is_empty() {
        return record_form0_block(
            env,
            inputs,
            id,
            block_diverges,
            scan.has_loop_or_stream_effect,
        );
    }
    classify_bare_or_collapsed_block(env, inputs, id, &scan, block_diverges)
}

fn report_unmasked_block(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    scan: &BlockScan,
) -> TypeId {
    let unmasked: Vec<UnmaskedBindingInfo> = scan
        .exposed
        .iter()
        .map(
            |&(name, stmt_span, _, can_prepend_local)| UnmaskedBindingInfo {
                name,
                stmt_span,
                can_prepend_local,
            },
        )
        .collect();
    let last_bare = scan.bare_exprs[scan.bare_exprs.len() - 1];
    emit_unmasked_block_binding(env, inputs.interner, inputs.source, &unmasked, last_bare.1);
    env.blocks.block_forms.insert(id, BlockForm::BareExpr);
    last_bare.2
}

fn record_form0_block(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    diverges: bool,
    has_loop_or_stream_effect: bool,
) -> TypeId {
    let span = inputs.ast.expr_span(id).unwrap_or_else(Span::synthetic);
    env.blocks.block_forms.insert(id, BlockForm::Empty);
    env.blocks.deferred_empty_blocks.insert(
        id,
        EmptyBlockCheck {
            expr: id,
            span,
            has_loop_or_stream_effect,
            is_else_branch_with_if_end: None,
            is_main_body: false,
        },
    );
    if diverges {
        env.arena.never
    } else {
        env.arena.unit
    }
}

fn classify_bare_or_collapsed_block(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    scan: &BlockScan,
    diverges: bool,
) -> TypeId {
    let (bare_eid, _, bare_ty) = scan.bare_exprs[0];
    let ret_ty = if diverges { env.arena.never } else { bare_ty };
    if let Some(sub_id) = bare_eid
        && matches!(
            inputs.ast.expr(sub_id),
            Some(Expr::If { .. } | Expr::Match { .. } | Expr::Block { .. })
        )
        && let Some(BlockForm::ExposedRecord(fields)) = env.blocks.block_forms.get(&sub_id).cloned()
    {
        env.blocks
            .block_forms
            .insert(id, BlockForm::ExposedRecord(fields));
        return ret_ty;
    }
    let form = if scan.has_local_bind {
        BlockForm::MaskedBareExpr
    } else {
        BlockForm::BareExpr
    };
    env.blocks.block_forms.insert(id, form);
    ret_ty
}

fn synthesize_form2_record(
    env: &mut TypeEnv,
    interner: &Interner,
    block_id: ExprId,
    exposed: &[(SymId, Span, TypeId, bool)],
) -> TypeId {
    let mut fields: Vec<(SymId, TypeId)> = Vec::with_capacity(exposed.len());
    let mut seen: FastHashMap<SymId, usize> = FastHashMap::default();
    for &(sym, _, ty, _) in exposed {
        if let Some(&idx) = seen.get(&sym) {
            fields[idx].1 = ty;
        } else {
            seen.insert(sym, fields.len());
            fields.push((sym, ty));
        }
    }
    fields.sort_by(|(a, _), (b, _)| {
        let na = interner.resolve(*a).unwrap_or("");
        let nb = interner.resolve(*b).unwrap_or("");
        (na, a.0).cmp(&(nb, b.0))
    });
    let names: Vec<SymId> = fields.iter().map(|&(s, _)| s).collect();
    let rec_ty = env.arena.closed_record(fields);
    env.blocks
        .block_forms
        .insert(block_id, BlockForm::ExposedRecord(names));
    rec_ty
}

pub(super) fn scan_block_items(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    raw_tail_ty: Option<TypeId>,
) -> BlockScan {
    let mut scan = BlockScan {
        exposed: Vec::new(),
        has_local_bind: false,
        bare_exprs: Vec::new(),
        has_loop_or_stream_effect: false,
    };
    let Some(Expr::Block { stmts, tail }) = inputs.ast.expr(id) else {
        return scan;
    };
    for &sid in stmts {
        scan_stmt(env, inputs, sid, &mut scan);
    }
    if let Some(t) = *tail {
        if is_statement_only_expr(env, inputs, t) {
            scan.has_loop_or_stream_effect |= expr_has_loop_or_stream_effect(env, inputs, t);
        } else {
            let sp = inputs.ast.expr_span(t).unwrap_or_else(Span::synthetic);
            let ty = match raw_tail_ty {
                Some(ty) => ty,
                None => env.expr_types.get(t.0).copied().unwrap_or(env.arena.unit),
            };
            scan.bare_exprs.push((
                Some(t),
                BareExprInfo {
                    expr_span: sp,
                    remove_span: sp,
                    can_prefix_discard: false,
                },
                ty,
            ));
        }
    }
    scan
}

fn scan_stmt(env: &mut TypeEnv, inputs: &CheckInputs<'_>, sid: StmtId, scan: &mut BlockScan) {
    let Some(stmt) = inputs.ast.stmt(sid) else {
        return;
    };
    let sspan = inputs.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
    match stmt {
        Stmt::Bind {
            local,
            targets,
            value,
            ..
        } => {
            scan_bind_targets(env, inputs.interner, *local, targets, sspan, true, scan);
            if expr_has_loop_or_stream_effect(env, inputs, *value) {
                scan.has_loop_or_stream_effect = true;
            }
        }
        Stmt::IndexedDef { name, .. } => {
            let ty = lookup_local_binding_type(env, *name, sspan);
            scan.exposed.push((*name, sspan, ty, true));
        }
        Stmt::Return(vs) => {
            let (expr_id, expr_span, ty) = return_stmt_value(env, inputs, vs, sspan);
            scan.bare_exprs.push((
                expr_id,
                BareExprInfo {
                    expr_span,
                    remove_span: sspan,
                    can_prefix_discard: false,
                },
                ty,
            ));
        }
        Stmt::Expr(e) => scan_expr_stmt(env, inputs, *e, sspan, scan),
        Stmt::Push { target, .. } => {
            if target
                .path
                .first()
                .is_some_and(|&s| primed_base_name(inputs.interner, s).is_some())
            {
                scan.has_loop_or_stream_effect = true;
            }
        }
        Stmt::Break | Stmt::While(_) | Stmt::Until(_) | Stmt::Error => {
            scan.has_loop_or_stream_effect = true;
        }
        Stmt::Decl(did) => scan_decl_stmt(env, inputs, *did, sspan, scan),
        Stmt::Initial { .. } => {}
    }
}

fn scan_decl_stmt(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    mut did: DeclId,
    sspan: Span,
    scan: &mut BlockScan,
) {
    let mut is_log_stmt = false;
    while let Some(Decl::Annotated { annots, decl }) = inputs.ast.decl(did) {
        if annots
            .iter()
            .any(|a| inputs.interner.resolve(a.name) == Some("log"))
        {
            is_log_stmt = true;
        }
        did = *decl;
    }
    let dspan = inputs.ast.decl_span(did).unwrap_or(sspan);
    match inputs.ast.decl(did) {
        Some(Decl::Bind {
            local,
            targets,
            value,
            ..
        }) => {
            scan_bind_targets(env, inputs.interner, *local, targets, dspan, true, scan);
            if expr_has_loop_or_stream_effect(env, inputs, *value) {
                scan.has_loop_or_stream_effect = true;
            }
        }
        Some(Decl::Expr(e)) => {
            if is_log_stmt {
                scan.has_loop_or_stream_effect |= expr_has_loop_or_stream_effect(env, inputs, *e);
            } else {
                scan_expr_stmt(env, inputs, *e, sspan, scan);
            }
        }
        Some(Decl::IndexedDef { local, name, .. }) => {
            if *local {
                scan.has_local_bind = true;
            } else {
                let ty = lookup_local_binding_type(env, *name, dspan);
                scan.exposed.push((*name, dspan, ty, true));
            }
        }
        Some(Decl::Push { target, .. })
            if target
                .path
                .first()
                .is_some_and(|&s| primed_base_name(inputs.interner, s).is_some()) =>
        {
            scan.has_loop_or_stream_effect = true;
        }
        _ => {}
    }
}

fn scan_expr_stmt(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    e: ExprId,
    sspan: Span,
    scan: &mut BlockScan,
) {
    if is_statement_only_expr(env, inputs, e) {
        scan.has_loop_or_stream_effect |= expr_has_loop_or_stream_effect(env, inputs, e);
    } else {
        let esp = inputs.ast.expr_span(e).unwrap_or(sspan);
        let ty = env.expr_types.get(e.0).copied().unwrap_or(env.arena.unit);
        scan.bare_exprs.push((
            Some(e),
            BareExprInfo {
                expr_span: esp,
                remove_span: sspan,
                can_prefix_discard: true,
            },
            ty,
        ));
    }
}

fn scan_bind_targets(
    env: &TypeEnv,
    interner: &Interner,
    local: bool,
    targets: &[BindTarget],
    sspan: Span,
    can_prepend_local: bool,
    scan: &mut BlockScan,
) {
    for &t in targets {
        let BindTarget::Name(sym) = t else {
            continue;
        };
        if primed_base_name(interner, sym).is_some() {
            scan.has_loop_or_stream_effect = true;
            continue;
        }
        if local {
            scan.has_local_bind = true;
        } else {
            let ty = lookup_local_binding_type(env, sym, sspan);
            scan.exposed.push((sym, sspan, ty, can_prepend_local));
        }
    }
}

fn lookup_local_binding_type(env: &TypeEnv, sym: SymId, span: Span) -> TypeId {
    let def_id = match env.binder_def(sym, span) {
        Some(d) => Some(d),
        None => env.lookup_scope_sym(sym),
    };
    def_id
        .and_then(|d| env.effective_type(d))
        .unwrap_or(env.arena.any)
}

fn return_stmt_value(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    vs: &[ExprId],
    sspan: Span,
) -> (Option<ExprId>, Span, TypeId) {
    match vs {
        [] => (None, sspan, env.arena.unit),
        [only] => {
            let sp = inputs.ast.expr_span(*only).unwrap_or(sspan);
            let ty = env
                .expr_types
                .get(only.0)
                .copied()
                .unwrap_or(env.arena.unit);
            (Some(*only), sp, ty)
        }
        many => {
            let items: Vec<TypeId> = many
                .iter()
                .map(|e| env.expr_types.get(e.0).copied().unwrap_or(env.arena.any))
                .collect();
            (None, sspan, env.arena.tuple(items))
        }
    }
}

fn is_statement_only_expr(env: &TypeEnv, inputs: &CheckInputs<'_>, eid: ExprId) -> bool {
    if env.blocks.is_empty_form(eid) {
        return true;
    }
    let Some(expr) = inputs.ast.expr(eid) else {
        return false;
    };
    match expr {
        Expr::MutMethodCall { .. } => true,
        Expr::Call { callee, .. } => {
            if let Some(&def_id) = env.selected_calls.get(eid.0) {
                return env.blocks.empty_defs.contains(&def_id)
                    || (is_prelude_def(inputs.resolved, def_id)
                        && is_builtin_void_sink_call(inputs, *callee));
            }
            match inputs.resolved.expr_resolution(*callee) {
                Some(Resolution::Single(def_id)) => {
                    env.blocks.empty_defs.contains(def_id)
                        || (is_prelude_def(inputs.resolved, *def_id)
                            && is_builtin_void_sink_call(inputs, *callee))
                }
                Some(Resolution::Overload(set_id)) => {
                    let cands = inputs.resolved.overload_candidates(*set_id);
                    !cands.is_empty() && cands.iter().all(|d| env.blocks.empty_defs.contains(d))
                }
                None | Some(Resolution::Error) => is_builtin_void_sink_call(inputs, *callee),
                _ => false,
            }
        }
        Expr::MethodCall { method, .. } => {
            if let Some(&def_id) = env.selected_calls.get(eid.0) {
                return env.blocks.empty_defs.contains(&def_id)
                    || (is_prelude_def(inputs.resolved, def_id)
                        && is_builtin_void_sink_method(inputs.interner, *method));
            }
            is_builtin_void_sink_method(inputs.interner, *method)
        }
        _ => false,
    }
}

fn is_builtin_void_sink_method(interner: &Interner, method: SymId) -> bool {
    interner
        .resolve(method)
        .is_some_and(|m| is_builtin_write_sink_name(m) || matches!(m, "send" | "emit"))
}

fn is_prelude_def(resolved: &ResolvedUnit, def_id: DefId) -> bool {
    matches!(
        resolved.defs.get(def_id).map(|info| info.kind),
        Some(DefKind::Prelude { .. })
    )
}

fn is_builtin_void_sink_call(inputs: &CheckInputs<'_>, callee: ExprId) -> bool {
    let Some(Expr::Name(sym)) = inputs.ast.expr(callee) else {
        return false;
    };
    is_builtin_or_unresolved_callee(inputs.resolved, callee)
        && inputs
            .interner
            .resolve(*sym)
            .is_some_and(|n| is_builtin_write_sink_name(n) || n == "emit")
}

fn single_bare_value_type(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    block_id: ExprId,
) -> Option<TypeId> {
    let scan = scan_block_items(env, inputs, block_id, None);
    (scan.bare_exprs.len() == 1).then(|| scan.bare_exprs[0].2)
}
