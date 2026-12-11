//! Two-pass unit declaration checking (`check_unit`):
//! 1. Collect all top-level type aliases, signatures, function/method headers,
//!    and typed bindings so forward references and overload sets resolve cleanly.
//! 2. Check function/method bodies against declared return types, validate
//!    `@checked`/`@ensure`/`@invariant` contracts, and verify inline `test` rows.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, BindTarget, Decl, DeclId, ExprId, Param, TestCase};
use zed_types::{TypeId, extract_atoms, without_atoms};

use crate::block_check::CheckConfig;
use crate::env::{FnSig, ParamSig, TypeEnv, TypedUnit};
use crate::failure::{CheckExpectation, check_subtype_with_repairs};
use crate::infer::{CheckInputs, CheckMode, FnContext, check_expr_iter};
use crate::infer_ctrl::bind_targets_to_type;
pub(crate) mod order;
pub(crate) mod spec_decls;

use self::order::invalidate_overload_cache;
use crate::lit::seed_const_bind_defs;
use crate::record::{
    check_struct_defaults, lower_all_structs, register_struct_decl, resolve_named_receiver_ty,
};
use crate::{ty_lower::lower_type, ufcs::index_ufcs_candidates};

/// Checks a complete parsed and resolved compilation unit using default config.
#[must_use]
pub fn check_unit(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &mut Interner,
    source: Option<&str>,
) -> TypedUnit {
    let cfg = CheckConfig::default();
    check_unit_with_config(ast, top_decls, resolved, interner, source, cfg)
}

/// Checks a complete parsed and resolved compilation unit with explicit [`CheckConfig`].
#[must_use]
pub fn check_unit_with_config(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &mut Interner,
    source: Option<&str>,
    config: CheckConfig,
) -> TypedUnit {
    let mut env = TypeEnv::new(resolved, interner);
    env.config = config;
    let fuel_exhaust_sym = interner.intern("fuelExhausted");
    for kw in [
        "set", "insert", "delete", "update", "exists", "missing", "end",
    ] {
        let _ = interner.intern(kw);
    }
    let inputs = CheckInputs {
        ast,
        resolved,
        interner,
        source,
    };
    seed_const_bind_defs(&mut env, ast, top_decls, resolved, interner);
    top_decls
        .iter()
        .for_each(|&d| register_struct_decl(&mut env, &inputs, d));
    lower_all_structs(&mut env, &inputs, top_decls);
    top_decls
        .iter()
        .for_each(|&d| collect_decl_signature(&mut env, &inputs, d));
    crate::contracts::refine_signatures(&mut env, &inputs, top_decls);
    index_ufcs_candidates(&mut env);
    crate::remap::collect_unit_remap_annots(&mut env, ast, top_decls, resolved, interner);
    if config.enforce_uniform_blocks {
        crate::block_check::precollect_empty_callables(
            &mut env, ast, top_decls, resolved, interner,
        );
    }
    crate::rec::check_ordered_decl_sccs(&mut env, &inputs, top_decls);
    crate::run_unit_post_checks(&mut env, &inputs, top_decls, fuel_exhaust_sym);
    crate::ports_consume::check_unit_ports(&mut env, ast, top_decls, resolved, interner);
    crate::effects::infer_unit_effects(&mut env, ast, top_decls, resolved, interner);
    crate::effects::check_unit_demand_cones(&mut env, ast, top_decls, resolved, interner, source);
    if config.enforce_uniform_blocks {
        crate::block_check::verify_unit_uniform_blocks(
            &mut env, ast, top_decls, resolved, interner, source,
        );
    }
    let mut typed = env.into_typed_unit();
    crate::facet_wire::check_typed_unit_facets(&mut typed, ast, top_decls, resolved, interner);
    crate::ffi::wire::wire_check_unit_ffi(&mut typed, ast, top_decls, interner);
    crate::theories_wire::check_unit_theories(&mut typed, ast, top_decls, resolved, interner);
    typed
}

fn collect_decl_signature(env: &mut TypeEnv, inputs: &CheckInputs<'_>, mut decl_id: DeclId) {
    let raw_id = decl_id;
    while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(decl_id) {
        decl_id = *decl;
    }
    let Some(decl) = inputs.ast.decl(decl_id) else {
        return;
    };
    let span = inputs
        .ast
        .decl_span(decl_id)
        .unwrap_or_else(Span::synthetic);
    match decl {
        Decl::Function {
            name,
            params,
            ret_ty,
            ..
        }
        | Decl::Method {
            name,
            params,
            ret_ty,
            ..
        } => {
            if let Some(def_id) = inputs.resolved.decl_def(decl_id) {
                let recv = match decl {
                    Decl::Method { receiver, .. } => Some(*receiver),
                    _ => None,
                };
                let mut param_sigs = Vec::with_capacity(params.len() + usize::from(recv.is_some()));
                if let Some(receiver) = recv {
                    let recv_ty = resolve_named_receiver_ty(env, inputs, receiver);
                    param_sigs.push(ParamSig {
                        name: receiver,
                        ty: recv_ty,
                        has_default: false,
                        span,
                    });
                }
                param_sigs.extend(spec_decls::lower_params(env, inputs, params));
                let spec = (def_id, *name, *ret_ty, recv.is_some(), span);
                insert_fn_sig(env, inputs, spec, param_sigs);
                crate::where_refine::record_callable_refinements(
                    env,
                    def_id,
                    params,
                    usize::from(recv.is_some()),
                    *ret_ty,
                );
                crate::arrow_names::sites::record_callable_shapes(
                    env,
                    def_id,
                    params,
                    usize::from(recv.is_some()),
                    *ret_ty,
                );
            }
        }
        Decl::Signature { ty, .. } | Decl::Bind { ty: Some(ty), .. } => {
            if let Some(def_id) = inputs.resolved.decl_def(decl_id)
                && !crate::ffi::wire::try_register_foreign_sig(env, inputs, raw_id, decl_id, def_id)
            {
                let lowered = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, *ty);
                env.set_def_type(def_id, lowered);
                crate::arrow_names::sites::record_def_ast_shape(env, def_id, *ty);
            }
            crate::facet_wire::register_user_facet_decl_type(env, inputs, decl_id);
        }
        _ => {}
    }
}

fn insert_fn_sig(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    spec: (DefId, SymId, Option<zed_syntax::ast::TypeId>, bool, Span),
    param_sigs: Vec<ParamSig>,
) {
    let (def_id, name, ret_ty_ast, is_method, span) = spec;
    let (ret, ret_span) = match ret_ty_ast {
        Some(tid) => (
            lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid),
            inputs.ast.type_span(tid),
        ),
        None => (env.arena.any, None),
    };
    let param_tys: Vec<TypeId> = param_sigs.iter().map(|p| p.ty).collect();
    let fn_ty = env.arena.func(param_tys, ret);
    env.set_def_type(def_id, fn_ty);
    env.fn_sigs.insert(
        def_id,
        FnSig {
            def_id,
            name,
            params: param_sigs,
            ret_ty: ret,
            is_method,
            is_prelude: false,
            span,
            ret_span,
        },
    );
    if !is_method {
        env.bind_scope_sym(name, def_id);
    }
}

struct CallableDecl<'a> {
    decl_id: DeclId,
    params: &'a [Param],
    ret_ty_ast: Option<zed_syntax::ast::TypeId>,
    body: ExprId,
    tests: &'a [TestCase],
    annots: &'a [Annot],
    this_ty: Option<TypeId>,
    span: Span,
}

pub(crate) fn check_top_decl(env: &mut TypeEnv, inputs: &CheckInputs<'_>, mut decl_id: DeclId) {
    let mut annots: Vec<Annot> = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = inputs.ast.decl(decl_id) {
        annots.extend(a.iter().cloned());
        decl_id = *decl;
    }
    let Some(decl) = inputs.ast.decl(decl_id) else {
        return;
    };
    let span = inputs
        .ast
        .decl_span(decl_id)
        .unwrap_or_else(Span::synthetic);
    match decl {
        Decl::Function {
            params,
            ret_ty,
            body,
            tests,
            ..
        }
        | Decl::Method {
            params,
            ret_ty,
            body,
            tests,
            ..
        } => {
            let this_ty = match decl {
                Decl::Method { receiver, .. } => {
                    Some(resolve_named_receiver_ty(env, inputs, *receiver))
                }
                _ => None,
            };
            let cd = CallableDecl {
                decl_id,
                params,
                ret_ty_ast: *ret_ty,
                body: *body,
                tests,
                annots: &annots,
                this_ty,
                span,
            };
            check_callable_body(env, inputs, cd);
        }
        Decl::Bind {
            targets, ty, value, ..
        } => check_top_bind(env, inputs, decl_id, targets, *ty, *value, span),
        Decl::Expr(e) | Decl::Push { value: e, .. } => {
            let _ = check_expr_iter(env, inputs, *e, CheckMode::Synth, FnContext::default());
        }
        Decl::Struct { .. } => check_struct_defaults(env, inputs, decl_id),
        Decl::UnitAnnot(annot) => {
            spec_decls::check_contract_annot(env, inputs, annot, FnContext::default());
        }
        _ => {}
    }
}

fn bind_callable_params(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl: &CallableDecl<'_>,
    sig: Option<&FnSig>,
) {
    let param_offset = usize::from(decl.this_ty.is_some());
    let def_ctx = FnContext {
        this_ty: decl.this_ty,
        ..FnContext::default()
    };
    for (i, p) in decl.params.iter().enumerate() {
        let pty = sig
            .and_then(|s| s.params.get(i + param_offset).map(|ps| ps.ty))
            .unwrap_or(env.arena.any);
        if let Some(def_expr) = p.default {
            let fn_def = sig.map(|s| s.def_id);
            let slot = i + param_offset;
            crate::arrow_names::sites::set_expected_param_default_shape(
                env, fn_def, slot, def_expr,
            );
            let dty = check_expr_iter(env, inputs, def_expr, CheckMode::Check(pty), def_ctx);
            let dspan = inputs.ast.expr_span(def_expr).unwrap_or(p.span);
            let ann_sp = p.ty.and_then(|t| inputs.ast.type_span(t));
            let _ = check_subtype_with_repairs(
                env,
                inputs.interner,
                inputs.source,
                dty,
                CheckExpectation {
                    expected: pty,
                    expr_id: Some(def_expr),
                    span: dspan,
                    annot_span: ann_sp,
                    context: "default parameter value mismatch",
                    is_return: false,
                },
            );
            crate::arrow_names::sites::check_param_default_shape(
                env, inputs, fn_def, slot, def_expr, dspan, ann_sp,
            );
        }
        crate::prelude_corpus::bind_decl_param_pat(env, inputs, decl.decl_id, i, pty);
        if let Some(pdef) = env.binder_def(p.name, p.span) {
            env.set_def_type(pdef, pty);
            env.bind_scope_sym(p.name, pdef);
            let fn_def = sig.map(|s| s.def_id);
            crate::where_refine::bind_param_refinement(env, fn_def, i + param_offset, pdef);
            crate::arrow_names::sites::bind_param_shape(env, fn_def, i + param_offset, pdef);
        }
    }
}

fn check_callable_body(env: &mut TypeEnv, inputs: &CheckInputs<'_>, decl: CallableDecl<'_>) {
    let def_id = inputs.resolved.decl_def(decl.decl_id);
    let sig = def_id.and_then(|d| env.fn_sigs.get(&d).cloned());
    let fn_mark = env.begin_tx();
    bind_callable_params(env, inputs, &decl, sig.as_ref());

    let declared_ret = decl.ret_ty_ast.map(|tid| {
        let t = match &sig {
            Some(s) => s.ret_ty,
            None => lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid),
        };
        (t, inputs.ast.type_span(tid).unwrap_or(decl.span))
    });
    let fn_ctx = FnContext {
        ret_ty: declared_ret.map(|(t, _)| t),
        ret_span: declared_ret.map(|(_, s)| s),
        this_ty: decl.this_ty,
    };
    let mode = declared_ret.map_or(CheckMode::Synth, |(t, _)| CheckMode::Check(t));
    crate::arrow_names::sites::set_expected_fn_ret_shape(env, def_id, decl.body);
    let prev_fn = std::mem::replace(&mut env.active_fn_def, def_id);
    let body_ty = check_expr_iter(env, inputs, decl.body, mode, fn_ctx);
    env.active_fn_def = prev_fn;

    let (body_span, exp_ret, ret_span) = (
        inputs.ast.expr_span(decl.body).unwrap_or(decl.span),
        declared_ret.map(|(t, _)| t),
        declared_ret.map(|(_, s)| s),
    );
    if let (Some(exp_ret), Some(ret_span)) = (exp_ret, ret_span) {
        let exp = CheckExpectation {
            expected: exp_ret,
            expr_id: Some(decl.body),
            span: body_span,
            annot_span: Some(ret_span),
            context: "return type mismatch",
            is_return: true,
        };
        let _ = check_subtype_with_repairs(env, inputs.interner, inputs.source, body_ty, exp);
        crate::where_refine::check_fn_ret_refinement(
            env, inputs, def_id, decl.body, body_ty, body_span, ret_span,
        );
        crate::arrow_names::sites::check_fn_ret_arrow_compat(
            env,
            inputs,
            def_id,
            decl.body,
            body_span,
            Some(ret_span),
        );
    } else if let Some(d_id) = def_id
        && let Some(fn_sig) = env.fn_sigs.get_mut(&d_id)
    {
        let prev_ret = fn_sig.ret_ty;
        fn_sig.ret_ty = body_ty;
        let ptys: Vec<TypeId> = fn_sig.params.iter().map(|p| p.ty).collect();
        let updated_fn_ty = env.arena.func(ptys, body_ty);
        env.set_def_type(d_id, updated_fn_ty);
        if body_ty != prev_ret {
            invalidate_overload_cache(env, inputs.resolved, d_id);
        }
        crate::arrow_names::sites::record_inferred_fn_ret_shape(env, inputs, def_id, decl.body);
    }

    crate::order::record_callable_return_order(env, inputs, def_id, decl.body);
    check_callable_contracts(env, inputs, &decl, fn_ctx, body_ty, declared_ret.is_some());
    for &proof_expr in inputs.ast.decl_proofs(decl.decl_id) {
        let _ = check_expr_iter(env, inputs, proof_expr, CheckMode::Synth, fn_ctx);
    }
    env.rollback_branch_narrowings(fn_mark);
    for tc in decl.tests {
        for expr in [tc.input, tc.expected] {
            let _ = check_expr_iter(env, inputs, expr, CheckMode::Synth, FnContext::default());
        }
    }
}

fn check_callable_contracts(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl: &CallableDecl<'_>,
    fn_ctx: FnContext,
    body_ty: TypeId,
    has_declared_ret: bool,
) {
    for annot in decl.annots {
        spec_decls::check_contract_annot(env, inputs, annot, fn_ctx);
        if inputs.interner.resolve(annot.name) == Some("checked") {
            let escaped = extract_atoms(&mut env.arena, body_ty);
            if escaped != env.arena.never && !has_declared_ret {
                let expected = without_atoms(&mut env.arena, body_ty);
                let exp = CheckExpectation {
                    expected,
                    expr_id: Some(decl.body),
                    span: inputs.ast.expr_span(decl.body).unwrap_or(decl.span),
                    annot_span: None,
                    context: "`@checked` function has unhandled failure",
                    is_return: true,
                };
                let _ =
                    check_subtype_with_repairs(env, inputs.interner, inputs.source, body_ty, exp);
            }
        }
    }
}

fn check_top_bind(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
    targets: &[BindTarget],
    ty_ast: Option<zed_syntax::ast::TypeId>,
    value: ExprId,
    span: Span,
) {
    let ann = ty_ast.map(|tid| {
        let t = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid);
        (t, inputs.ast.type_span(tid).unwrap_or(span))
    });
    // A user facet declaration is a compile-time value whose form
    // `facet_wire::check_user_facets` checks; its value is never typed or run.
    if let (Some(tid), Some((t, _))) = (ty_ast, ann)
        && crate::facet_wire::is_facet_type(inputs.ast, tid, inputs.interner)
    {
        bind_targets_to_type(env, inputs, targets, t, None, span);
        return;
    }
    let ann_shape = ty_ast
        .and_then(|tid| env.arrow_shapes.ast_type_shapes.get(&tid).cloned())
        .filter(|s| !s.is_none());
    if let Some(ref sh) = ann_shape {
        env.arrow_shapes.set_expected_expr_shape(value, sh.clone());
    }
    let mode = ann.map_or(CheckMode::Synth, |(t, _)| CheckMode::Check(t));
    let mut val_ty = check_expr_iter(env, inputs, value, mode, FnContext::default());
    if let Some((exp, ann_span)) = ann {
        let vspan = inputs.ast.expr_span(value).unwrap_or(span);
        let exp_ctx = CheckExpectation {
            expected: exp,
            expr_id: Some(value),
            span: vspan,
            annot_span: Some(ann_span),
            context: "binding type mismatch",
            is_return: false,
        };
        let _ = check_subtype_with_repairs(env, inputs.interner, inputs.source, val_ty, exp_ctx);
        val_ty = exp;
    }
    bind_targets_to_type(env, inputs, targets, val_ty, Some(value), span);
    crate::arrow_names::sites::finish_bind_arrow_shape(
        env,
        inputs,
        targets,
        ann_shape,
        value,
        span,
        ann.map(|(_, s)| s),
    );
    crate::where_refine::finish_bind_decl(
        env,
        inputs,
        decl_id,
        targets.len(),
        (ty_ast, value, val_ty, span, ann.map(|(_, s)| s)),
    );
}
