//! Top-level declaration registration and body orchestration for [`ZirLowerer`].

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Decl, DeclId, ExprId, Param};
use zed_types::TypeNode;
use zed_zir::{EdgeFact, FuncId, ParamSpec, RegionKind, ZirType};

use crate::elab::block_elab::stdio_push::{
    collect_region_ports, extend_port_specs, seed_region_ports,
};
use crate::elab::block_elab::{is_implicit_exit0_main, wrap_zir_implicit_exit0_main};
use crate::elab::lower_expr::lower_expr_iter;
use crate::elab::lower_expr_step::{FuncMeta, TopBindInfo, ZirLowerer};
use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::elab::{ElabError, unwrap_annotated};

#[cfg(test)]
pub(crate) fn register_top_decls(
    ctx: &mut ZirLowerer<'_>,
    top_decls: &[DeclId],
) -> Result<(), ElabError> {
    register_top_decls_filtered(ctx, top_decls, None)
}

pub(crate) fn register_top_decls_filtered(
    ctx: &mut ZirLowerer<'_>,
    top_decls: &[DeclId],
    live_defs: Option<&FastHashSet<DefId>>,
) -> Result<(), ElabError> {
    crate::elab::lower_intrinsic::populate_helper_port_domains(ctx, top_decls, live_defs);
    let main_sym = ctx.interner.get("main");
    let mut entry_candidate: Option<FuncId> = None;

    for &raw_id in top_decls {
        let decl_id = unwrap_annotated(ctx.ast, raw_id);
        let Some(decl) = ctx.ast.decl(decl_id) else {
            continue;
        };
        let span = ctx.ast.decl_span(decl_id).unwrap_or_else(Span::synthetic);
        match decl {
            Decl::Function {
                local,
                name,
                params,
                ret_ty,
                body,
                ..
            } => {
                if let Some(fid) = register_top_fn_or_method(
                    ctx,
                    live_defs,
                    raw_id,
                    decl_id,
                    (*name, params, false, *body, span),
                    top_fn_flags(ctx, *local, *name, ret_ty.is_some(), *body),
                )? && (Some(*name) == main_sym || entry_candidate.is_none())
                {
                    entry_candidate = Some(fid);
                }
            }
            Decl::Method {
                local,
                name,
                params,
                body,
                ..
            } => {
                if let Some(fid) = register_top_fn_or_method(
                    ctx,
                    live_defs,
                    raw_id,
                    decl_id,
                    (*name, params, true, *body, span),
                    (!*local, false),
                )? && entry_candidate.is_none()
                {
                    entry_candidate = Some(fid);
                }
            }
            Decl::Bind { targets, value, .. } => {
                register_top_bind(ctx, decl_id, targets, *value, span);
            }
            _ => {}
        }
    }
    if let Some(fid) = entry_candidate {
        ctx.builder.set_entry(fid);
    }
    Ok(())
}

fn register_top_fn_or_method(
    ctx: &mut ZirLowerer<'_>,
    live_defs: Option<&FastHashSet<DefId>>,
    raw_id: DeclId,
    decl_id: DeclId,
    (name, params, has_self, body, span): (SymId, &[Param], bool, ExprId, Span),
    (exported, implicit_exit0): (bool, bool),
) -> Result<Option<FuncId>, ElabError> {
    let Some(def_id) = ctx.resolved.decl_def(decl_id) else {
        return Ok(None);
    };
    if live_defs.is_some_and(|live| !live.contains(&def_id)) {
        return Ok(None);
    }
    let fid = register_callable(
        ctx,
        def_id,
        name,
        params,
        has_self,
        exported,
        implicit_exit0,
        body,
        span,
    )?;
    crate::elab::lower_intrinsic::record_decl_intrinsic_and_cryptosafe(
        ctx,
        raw_id,
        fid,
        Some(body),
    );
    if crate::effects::decl_has_memoized_annot(ctx.ast, ctx.interner, raw_id).is_some() {
        ctx.builder.record_memoized(fid);
    }
    crate::elab::lower_linalg::record_decl_linalg_tag(ctx, def_id, name, fid, span);
    Ok(Some(fid))
}

fn top_fn_flags(
    ctx: &ZirLowerer<'_>,
    local: bool,
    name: SymId,
    has_ret_ty: bool,
    body: ExprId,
) -> (bool, bool) {
    let implicit_exit0 = is_implicit_exit0_main(ctx.typed, ctx.interner, name, has_ret_ty, body);
    let exported = !local
        && !ctx
            .interner
            .resolve_or_empty(name)
            .starts_with("__zed_prel_");
    (exported, implicit_exit0)
}

#[expect(
    clippy::too_many_arguments,
    reason = "callable registration bundles ctx, def_id, surface metadata, params, body, and span"
)]
fn register_callable(
    ctx: &mut ZirLowerer<'_>,
    def_id: DefId,
    name: SymId,
    params: &[Param],
    is_method: bool,
    exported: bool,
    implicit_exit0: bool,
    body_expr: ExprId,
    span: Span,
) -> Result<FuncId, ElabError> {
    let (fn_param_tys, ret_ty) = match ctx
        .typed
        .def_type(def_id)
        .and_then(|t| ctx.typed.arena.get(t).cloned())
    {
        Some(TypeNode::Fn { params: ps, ret }) => (ps.to_vec(), ret),
        _ => (Vec::new(), ctx.typed.arena.any),
    };
    let mut specs = Vec::with_capacity(params.len() + usize::from(is_method));
    let mut param_facts = Vec::with_capacity(specs.capacity());
    let param_offset = usize::from(is_method);
    if is_method {
        let recv_ty = fn_param_tys.first().copied().unwrap_or(ctx.typed.arena.any);
        let rf = lower_type_to_edge_fact(&ctx.typed.arena, recv_ty);
        specs.push(ParamSpec::new(rf.clone()));
        param_facts.push(rf);
    }
    for (i, p) in params.iter().enumerate() {
        let pty = fn_param_tys
            .get(i + param_offset)
            .copied()
            .unwrap_or(ctx.typed.arena.any);
        let pf = lower_type_to_edge_fact(&ctx.typed.arena, pty);
        specs.push(ParamSpec::named(p.name, pf.clone()));
        param_facts.push(pf);
    }
    let ret_fact = if implicit_exit0 {
        EdgeFact::typed(ZirType::Int)
    } else {
        lower_type_to_edge_fact(&ctx.typed.arena, ret_ty)
    };
    let port_syms = ctx.def_port_syms.get(&def_id).cloned().unwrap_or_default();
    extend_port_specs(&mut specs, &port_syms);
    let (body_rid, param_vids) = ctx.create_region(RegionKind::Function, &specs);
    let func_id = ctx.add_function(name, body_rid, exported, span);
    if !port_syms.is_empty() {
        ctx.func_port_syms.insert(func_id, port_syms);
    }
    let _ = ctx.func_ids.insert(def_id, func_id);
    if !is_method {
        ctx.top_syms.insert(name, def_id);
    }
    ctx.func_meta.insert(
        def_id,
        FuncMeta {
            func_id,
            body_rid,
            param_vids,
            param_facts,
            ret_fact,
            ast_params: params.to_vec(),
            is_method,
            body_expr,
        },
    );
    Ok(func_id)
}

fn register_top_bind(
    ctx: &mut ZirLowerer<'_>,
    decl_id: DeclId,
    targets: &[BindTarget],
    value_expr: ExprId,
    span: Span,
) {
    if targets.len() == 1 {
        if let BindTarget::Name(sym) = targets[0]
            && let Some(d) = ctx.resolved.decl_def(decl_id)
        {
            ctx.top_syms.insert(sym, d);
            ctx.top_binds.insert(
                d,
                TopBindInfo {
                    value_expr,
                    tuple_slot: None,
                    fact: ctx.def_fact(d),
                    span,
                },
            );
        }
        return;
    }
    for (i, target) in targets.iter().enumerate() {
        if let BindTarget::Name(sym) = *target
            && let Some(&d) = ctx.binder_defs.get(&(sym, span))
        {
            ctx.top_syms.insert(sym, d);
            ctx.top_binds.insert(
                d,
                TopBindInfo {
                    value_expr,
                    tuple_slot: Some(u32::try_from(i).unwrap_or(u32::MAX)),
                    fact: ctx.def_fact(d),
                    span,
                },
            );
        }
    }
}

#[cfg(test)]
pub(crate) fn lower_registered_decls(
    ctx: &mut ZirLowerer<'_>,
    top_decls: &[DeclId],
) -> Result<(), ElabError> {
    lower_registered_decls_filtered(ctx, top_decls, None)
}

pub(crate) fn lower_registered_decls_filtered(
    ctx: &mut ZirLowerer<'_>,
    top_decls: &[DeclId],
    live_defs: Option<&FastHashSet<DefId>>,
) -> Result<(), ElabError> {
    let mut top_exprs: Vec<ExprId> = Vec::new();
    let mut top_cs = false;
    for &raw_id in top_decls {
        let decl_id = unwrap_annotated(ctx.ast, raw_id);
        match ctx.ast.decl(decl_id) {
            Some(Decl::Function {
                name, ret_ty, body, ..
            }) => {
                if let Some(def_id) = ctx.resolved.decl_def(decl_id) {
                    if live_defs.is_some_and(|live| !live.contains(&def_id)) {
                        continue;
                    }
                    let exit0 = is_implicit_exit0_main(
                        ctx.typed,
                        ctx.interner,
                        *name,
                        ret_ty.is_some(),
                        *body,
                    );
                    let span = ctx.ast.decl_span(decl_id).unwrap_or_else(Span::synthetic);
                    lower_callable_body(ctx, def_id, exit0, span)?;
                }
            }
            Some(Decl::Method { .. }) => {
                if let Some(def_id) = ctx.resolved.decl_def(decl_id) {
                    if live_defs.is_some_and(|live| !live.contains(&def_id)) {
                        continue;
                    }
                    let span = ctx.ast.decl_span(decl_id).unwrap_or_else(Span::synthetic);
                    lower_callable_body(ctx, def_id, false, span)?;
                }
            }
            Some(Decl::Expr(e)) => {
                top_cs |=
                    crate::intrinsics::decl_has_cryptosafe_annot(ctx.ast, ctx.interner, raw_id);
                top_exprs.push(*e);
            }
            _ => {}
        }
    }
    if !top_exprs.is_empty() && ctx.builder.module().entry.is_none() {
        let (rid, _) = ctx.create_region(RegionKind::Function, &[]);
        ctx.cur_region = rid;
        ctx.this_val = None;
        let mut last = lower_expr_iter(ctx, top_exprs[0])?;
        for &eid in top_exprs.iter().skip(1) {
            last = lower_expr_iter(ctx, eid)?;
        }
        ctx.set_region_results(rid, &[last]);
        let entry_sym = ctx.interner.get("main").unwrap_or(SymId(0));
        let fid = ctx.add_function(entry_sym, rid, true, Span::synthetic());
        if top_cs
            || top_exprs.iter().any(|&e| {
                crate::elab::lower_intrinsic::expr_contains_cryptosafe(ctx.ast, ctx.interner, e)
            })
        {
            ctx.builder.record_cryptosafe(fid);
        }
        ctx.builder.set_entry(fid);
    }
    Ok(())
}

fn lower_callable_body(
    ctx: &mut ZirLowerer<'_>,
    def_id: DefId,
    implicit_exit0: bool,
    span: Span,
) -> Result<(), ElabError> {
    let (func_id, body_rid, param_vids, ast_params, is_method, body_expr) = {
        let Some(meta) = ctx.func_meta.get(&def_id) else {
            return Ok(());
        };
        (
            meta.func_id,
            meta.body_rid,
            meta.param_vids.clone(),
            meta.ast_params.clone(),
            meta.is_method,
            meta.body_expr,
        )
    };
    let port_syms = ctx
        .func_port_syms
        .get(&func_id)
        .cloned()
        .unwrap_or_default();
    let mark = ctx.mark_scope();
    ctx.cur_region = body_rid;
    ctx.this_val = if is_method {
        param_vids.first().copied()
    } else {
        None
    };
    let offset = usize::from(is_method);
    seed_region_ports(
        ctx,
        body_rid,
        &port_syms,
        &param_vids,
        ast_params.len() + offset,
    );
    for (i, p) in ast_params.iter().enumerate() {
        if let (Some(&p_def), Some(&p_vid)) = (
            ctx.binder_defs.get(&(p.name, p.span)),
            param_vids.get(i + offset),
        ) {
            ctx.bind_local(p_def, Some(p.name), p_vid);
        }
    }
    let prev_fuel = ctx.cur_fn_has_fuel;
    let prev_ports = std::mem::replace(&mut ctx.cur_fn_ports, port_syms.clone());
    ctx.cur_fn_has_fuel = ctx
        .typed
        .termination_verdict(def_id)
        .is_some_and(|v| v.fuel_limit.is_some());
    let raw_val = lower_expr_iter(ctx, body_expr);
    ctx.cur_fn_has_fuel = prev_fuel;
    ctx.cur_fn_ports = prev_ports;
    let raw_val = raw_val?;
    let result_val = if implicit_exit0 {
        wrap_zir_implicit_exit0_main(ctx, body_expr, raw_val, span)
    } else {
        raw_val
    };
    let mut results = Vec::with_capacity(1 + port_syms.len());
    results.push(result_val);
    collect_region_ports(ctx, body_rid, &port_syms, &mut results);
    ctx.set_region_results(body_rid, &results);
    ctx.this_val = None;
    ctx.rollback_scope(mark);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check_module_source;
    use zed_intern::Interner;
    use zed_span::FileId;

    #[test]
    fn decl_registration_skips_missing_ids_and_registers_top_destructures() {
        let mut interner = Interner::new();
        let src = "a, b = (1, 2);\nf() -> int = a + b;\n";
        let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
        let mut ctx = ZirLowerer::new(&p.arena, &r, &t, &interner);
        let mut decls = p.top_decls.clone();
        decls.push(DeclId(999_999));
        assert!(register_top_decls(&mut ctx, &decls).is_ok());
        assert!(lower_registered_decls(&mut ctx, &decls).is_ok());
        assert!(lower_callable_body(&mut ctx, DefId(999_999), false, Span::synthetic()).is_ok());
    }
}
