//! Pass-1 unit header seeding, callable/top-level binding, and
//! `PreSpecZir` -> `ResidualZir` elaboration helpers for `zed-stage`.

use zed_check::arrow_names as an;
use zed_check::cone::{KnownFacts, PendingPeBarrier, check_expr_frontier};
use zed_check::failure::{CheckExpectation, check_subtype_with_repairs};
use zed_check::lit::seed_const_bind_defs;
use zed_check::where_refine::{
    bind_param_refinement, check_bind_refinement, check_fn_ret_refinement,
    record_callable_refinements,
};
use zed_check::{
    CheckInputs, CheckMode, ElaboratedUnit, FnContext, FnSig, ParamSig, TypeEnv, TypedUnit,
    elaborate_unit_checked, index_ufcs_candidates, lower_all_structs, lower_type,
    register_struct_decl, resolve_named_receiver_ty,
};
use zed_diag::Severity;
use zed_hash::{Digest, FastHashMap};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ParseOutput;
use zed_syntax::ast::{BindTarget, Decl, DeclId, ExprId, Param};
use zed_types::{TypeId, project_tuple_elem, without_atoms};
use zed_zir::{ConstVal, FuncId};

use crate::ast_walk::unwrap_decl_id;
use crate::pipeline_pe::{reject_top_wildcard_atom, try_settle_user_facet_decl};
use crate::residual::{ResidualZir, build_residual_zir_with_limits_and_impure};
use crate::stage_guard::emit_blocked_check_diag;
use crate::unit_env_prune::build_pruned_ast_for_elab;
use crate::{StageError, StageLimits};

/// Registers top-level structs, type aliases, function/method headers, signatures,
/// annotated bindings, and UFCS candidates into `env` without checking bodies (Pass 1).
pub(crate) fn seed_unit_headers(env: &mut TypeEnv, inputs: &CheckInputs<'_>, top_decls: &[DeclId]) {
    seed_const_bind_defs(env, inputs.ast, top_decls, inputs.resolved, inputs.interner);
    for &raw_id in top_decls {
        register_struct_decl(env, inputs, raw_id);
    }
    lower_all_structs(env, inputs, top_decls);
    for &raw_id in top_decls {
        seed_single_decl_header(env, inputs, unwrap_decl_id(inputs.ast, raw_id));
    }
    index_ufcs_candidates(env);
    zed_check::block_check::seed_staged_empty_callables(env, inputs, top_decls);
}

/// Validates uniform four-form branch rules on a DAG-split `Expr::If` join node,
/// assigns `joined` onto `if_expr` + `wrapper_blocks`, and propagates [`zed_check::BlockForm`]
/// + diverging status to enclosing wrapper blocks.
pub(crate) fn finalize_staged_if_join_blocks(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    info: &crate::dag_build::IfJoinInfo,
    joined: TypeId,
    pruned_if_arms: &FastHashMap<ExprId, bool>,
) {
    env.set_expr_type(info.if_expr, joined);
    for &blk in &info.wrapper_blocks {
        env.set_expr_type(blk, joined);
    }
    let Some(zed_syntax::ast::Expr::If {
        then_branch,
        else_branch,
        ..
    }) = inputs.ast.expr(info.if_expr)
    else {
        return;
    };
    let pruned = pruned_if_arms.get(&info.if_expr).copied();
    zed_check::block_check::finalize_staged_if_uniform(
        env,
        inputs,
        info.if_expr,
        *then_branch,
        *else_branch,
        &info.wrapper_blocks,
        pruned,
    );
    an::propagate_staged_if_shape(
        env,
        inputs,
        info.if_expr,
        *then_branch,
        *else_branch,
        &info.wrapper_blocks,
        pruned,
    );
}

fn seed_single_decl_header(env: &mut TypeEnv, inputs: &CheckInputs<'_>, id: DeclId) {
    let Some(decl) = inputs.ast.decl(id) else {
        return;
    };
    let span = inputs.ast.decl_span(id).unwrap_or_else(Span::synthetic);
    let Some(def_id) = inputs.resolved.decl_def(id) else {
        return;
    };
    match decl {
        Decl::Function {
            name,
            params,
            ret_ty,
            ..
        } => {
            let psigs = lower_param_sigs(env, inputs, params);
            insert_callable_sig(env, inputs, def_id, *name, psigs, *ret_ty, false, span);
            record_callable_refinements(env, def_id, params, 0, *ret_ty);
        }
        Decl::Method {
            receiver,
            name,
            params,
            ret_ty,
            ..
        } => {
            let recv_ty = resolve_named_receiver_ty(env, inputs, *receiver);
            let mut psigs = Vec::with_capacity(params.len() + 1);
            psigs.push(ParamSig {
                name: *receiver,
                ty: recv_ty,
                has_default: false,
                span,
            });
            psigs.extend(lower_param_sigs(env, inputs, params));
            insert_callable_sig(env, inputs, def_id, *name, psigs, *ret_ty, true, span);
            record_callable_refinements(env, def_id, params, 1, *ret_ty);
        }
        Decl::Signature { ty, .. } | Decl::Bind { ty: Some(ty), .. } => {
            let lowered = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, *ty);
            env.set_def_type(def_id, lowered);
            zed_check::facet_wire::register_user_facet_decl_type(env, inputs, id);
        }
        Decl::TypeAlias { ty, .. } => {
            let lowered = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, *ty);
            env.lowered_aliases.insert(def_id, lowered);
        }
        _ => {}
    }
    an::seed_staged_decl_shapes(env, decl, def_id);
}

fn lower_param_sigs(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    params: &[Param],
) -> Vec<ParamSig> {
    params
        .iter()
        .map(|p| {
            let ty = p.ty.map_or(env.arena.any, |t| {
                lower_type(env, inputs.ast, inputs.resolved, inputs.interner, t)
            });
            ParamSig {
                name: p.name,
                ty,
                has_default: p.default.is_some(),
                span: p.span,
            }
        })
        .collect()
}

#[expect(
    clippy::too_many_arguments,
    reason = "callable header insertion threads env, inputs, def_id, name, params, ret_ty, flag, and span"
)]
fn insert_callable_sig(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: DefId,
    name: SymId,
    params: Vec<ParamSig>,
    ret_ty: Option<zed_syntax::ast::TypeId>,
    is_method: bool,
    span: Span,
) {
    let (ret, ret_span) = match ret_ty {
        Some(t) => (
            lower_type(env, inputs.ast, inputs.resolved, inputs.interner, t),
            inputs.ast.type_span(t),
        ),
        None => (env.arena.any, None),
    };
    let ptys: Vec<TypeId> = params.iter().map(|p| p.ty).collect();
    let fn_ty = env.arena.func(ptys, ret);
    env.set_def_type(def_id, fn_ty);
    env.fn_sigs.insert(
        def_id,
        FnSig {
            def_id,
            name,
            params,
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

/// Binds a function or method declaration's parameters into `env` and returns its [`FnContext`].
pub(crate) fn bind_fn_params(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
) -> FnContext {
    let id = unwrap_decl_id(inputs.ast, decl_id);
    let params = match inputs.ast.decl(id) {
        Some(Decl::Function { params, .. } | Decl::Method { params, .. }) => params.as_slice(),
        _ => return FnContext::default(),
    };
    let ctx = fn_return_ctx(env, inputs, decl_id);
    let fn_def = inputs.resolved.decl_def(id);
    env.set_active_fn_def(fn_def);
    let sig = fn_def.and_then(|d| env.fn_sigs.get(&d).cloned());
    let offset = usize::from(ctx.this_ty.is_some());
    for (i, p) in params.iter().enumerate() {
        let pty = sig
            .as_ref()
            .and_then(|s| s.params.get(i + offset).map(|ps| ps.ty))
            .unwrap_or(env.arena.any);
        if let Some(pdef) = env.binder_def(p.name, p.span) {
            env.set_def_type(pdef, pty);
            env.bind_scope_sym(p.name, pdef);
            bind_param_refinement(env, fn_def, i + offset, pdef);
            an::bind_param_shape(env, fn_def, i + offset, pdef);
        }
    }
    ctx
}

/// Returns [`FnContext`] (return expectation + `this_ty`) without binding params.
pub(crate) fn fn_return_ctx(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
) -> FnContext {
    let id = unwrap_decl_id(inputs.ast, decl_id);
    let (ret_ty, this_ty) = match inputs.ast.decl(id) {
        Some(Decl::Function { ret_ty, .. }) => (*ret_ty, None),
        Some(Decl::Method {
            receiver, ret_ty, ..
        }) => (
            *ret_ty,
            Some(resolve_named_receiver_ty(env, inputs, *receiver)),
        ),
        _ => return FnContext::default(),
    };
    let span = inputs.ast.decl_span(id).unwrap_or_else(Span::synthetic);
    let sig = inputs
        .resolved
        .decl_def(id)
        .and_then(|d| env.fn_sigs.get(&d));
    let declared_ret =
        ret_ty.and_then(|tid| sig.map(|s| (s.ret_ty, inputs.ast.type_span(tid).unwrap_or(span))));
    FnContext {
        ret_ty: declared_ret.map(|(t, _)| t),
        ret_span: declared_ret.map(|(_, s)| s),
        this_ty,
    }
}

/// Checks a top-level `Decl::Bind`, verifies any type annotation, binds single
/// or tuple targets, and returns the resulting [`crate::pe_barrier::CheckOutcome`].
#[expect(
    clippy::too_many_arguments,
    reason = "top-level bind check threads env, inputs, known, barrier, decl, def, targets, ty, value"
)]
pub(crate) fn check_top_bind_decl(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    known: &KnownFacts,
    barrier: &mut PendingPeBarrier,
    decl: DeclId,
    def: Option<DefId>,
    targets: &[BindTarget],
    ty_ast: Option<zed_syntax::ast::TypeId>,
    value: ExprId,
) -> crate::pe_barrier::CheckOutcome {
    let diag_before = env.diags.len();
    let span = inputs.ast.decl_span(decl).unwrap_or_else(Span::synthetic);
    let expected = ty_ast.map(|t| lower_type(env, inputs.ast, inputs.resolved, inputs.interner, t));
    let args = (targets, def, value, expected, span);
    if let Some(out) = try_settle_user_facet_decl(env, inputs, barrier, ty_ast, args) {
        return out;
    }
    an::set_expected_bind_ast_shape(env, ty_ast, value);
    let mode = expected.map_or(CheckMode::Synth, CheckMode::Check);
    let out = check_expr_frontier(
        env,
        inputs,
        known,
        barrier,
        value,
        mode,
        FnContext::default(),
    );
    let Some(mut val_ty) = out.expr_ty.filter(|_| !out.blocked) else {
        emit_blocked_check_diag(env, inputs, value);
        for d in bind_top_targets(env, inputs, targets, def, value, env.arena.any, span) {
            barrier.unblock_def(d);
        }
        return crate::pe_barrier::CheckOutcome::Poisoned;
    };
    let ann_span = ty_ast.and_then(|t| inputs.ast.type_span(t));
    if let Some(exp_ty) = expected {
        let vspan = inputs.ast.expr_span(value).unwrap_or(span);
        let exp = CheckExpectation {
            expected: exp_ty,
            expr_id: Some(value),
            span: vspan,
            annot_span: ann_span,
            context: "binding type mismatch",
            is_return: false,
        };
        let _ = check_subtype_with_repairs(env, inputs.interner, inputs.source, val_ty, exp);
        val_ty = exp_ty;
    }
    let bind_def = (targets.len() == 1).then_some(def).flatten();
    check_bind_refinement(
        env,
        inputs,
        bind_def,
        (ty_ast, value, val_ty, span, ann_span),
    );
    an::finish_staged_bind_arrow_shape(env, inputs, targets, def, ty_ast, value, span, ann_span);
    let target_defs = bind_top_targets(env, inputs, targets, def, value, val_ty, span);
    let has_err = env.diags[diag_before..]
        .iter()
        .any(|dg| dg.severity == Severity::Error);
    if has_err {
        for d in target_defs {
            barrier.unblock_def(d);
        }
        return crate::pe_barrier::CheckOutcome::Poisoned;
    }
    if targets.len() != 1 {
        for d in target_defs {
            barrier.unblock_def(d);
        }
        return crate::pe_barrier::CheckOutcome::SettledDynamic;
    }
    crate::pe_barrier::CheckOutcome::PromoteToPe
}

/// Binds single- or multi-target top-level `Decl::Bind` names into `env`,
/// validating tuple shape, arity, and failure atoms on destructuring binds.
pub(crate) fn bind_top_targets(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    targets: &[BindTarget],
    def: Option<DefId>,
    value: ExprId,
    val_ty: TypeId,
    span: Span,
) -> Vec<DefId> {
    let mut defs = Vec::new();
    if targets.len() == 1 {
        if matches!(targets[0], BindTarget::Wild) {
            reject_top_wildcard_atom(env, inputs, val_ty, value, span);
        }
        if let Some(def_id) = def {
            env.set_def_type(def_id, val_ty);
            if let BindTarget::Name(sym) = targets[0] {
                env.bind_scope_sym(sym, def_id);
            }
            defs.push(def_id);
        }
        return defs;
    }
    let expected = env.arena.tuple(vec![env.arena.any; targets.len()]);
    let exp = CheckExpectation {
        expected,
        expr_id: Some(value),
        span,
        annot_span: None,
        context: "tuple destructuring mismatch",
        is_return: false,
    };
    let _ = check_subtype_with_repairs(env, inputs.interner, inputs.source, val_ty, exp);
    let pure_val = without_atoms(&mut env.arena, val_ty);
    for (i, target) in targets.iter().enumerate() {
        let sub = project_tuple_elem(&mut env.arena, pure_val, targets.len(), i);
        match *target {
            BindTarget::Name(sym) => {
                if let Some(def_id) = env.binder_def(sym, span) {
                    env.set_def_type(def_id, sub);
                    env.bind_scope_sym(sym, def_id);
                    defs.push(def_id);
                }
            }
            BindTarget::Wild => reject_top_wildcard_atom(env, inputs, sub, value, span),
        }
    }
    defs
}

/// Checks a callable body's return type against its annotation (or updates
/// inferred return signature when unannotated).
pub(crate) fn verify_fn_return(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl: DeclId,
    expr: ExprId,
    body_ty: TypeId,
    fn_ctx: FnContext,
) {
    env.set_active_fn_def(None);
    let def_id = inputs.resolved.decl_def(unwrap_decl_id(inputs.ast, decl));
    if let Some(exp_ret) = fn_ctx.ret_ty {
        let span = inputs.ast.expr_span(expr).unwrap_or_else(Span::synthetic);
        let exp = CheckExpectation {
            expected: exp_ret,
            expr_id: Some(expr),
            span,
            annot_span: fn_ctx.ret_span,
            context: "return type mismatch",
            is_return: true,
        };
        let _ = check_subtype_with_repairs(env, inputs.interner, inputs.source, body_ty, exp);
        if let Some(ret_span) = fn_ctx.ret_span {
            check_fn_ret_refinement(env, inputs, def_id, expr, body_ty, span, ret_span);
        }
    } else if let Some(def_id) = def_id
        && let Some(sig) = env.fn_sigs.get_mut(&def_id)
    {
        sig.ret_ty = body_ty;
        let ptys: Vec<TypeId> = sig.params.iter().map(|p| p.ty).collect();
        let updated = env.arena.func(ptys, body_ty);
        env.set_def_type(def_id, updated);
    }
    an::verify_staged_fn_ret_shape(
        env,
        inputs,
        def_id,
        expr,
        fn_ctx.ret_ty.is_some(),
        fn_ctx.ret_span,
    );
}

#[derive(Default)]
pub(crate) struct ElabFoldOut {
    pub(crate) elaborated: Option<ElaboratedUnit>,
    pub(crate) residual: Option<ResidualZir>,
    pub(crate) pre_spec_hash: Option<Digest>,
}

/// Elaborates `PreSpecZir`, propagates any elaboration error as
/// [`StageError::Elab`], and folds settled compile-time constants into
/// [`ResidualZir`] under `limits`.
#[expect(
    clippy::too_many_arguments,
    reason = "elaboration threads parsed, resolved, typed, known, pruned arms, zero-arg consts, limits, and interner"
)]
pub(crate) fn elaborate_and_fold(
    parsed: &ParseOutput,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    known: &KnownFacts,
    pruned_if_arms: &FastHashMap<ExprId, bool>,
    settled_zero_arg: &FastHashMap<DefId, ConstVal>,
    limits: StageLimits,
    interner: &mut Interner,
) -> Result<ElabFoldOut, StageError> {
    let pruned_arena = build_pruned_ast_for_elab(&parsed.arena, pruned_if_arms, known, typed);
    let elab_ast = pruned_arena.as_ref().unwrap_or(&parsed.arena);
    let decls = crate::pipeline::queries::runtime_declarations(parsed, interner);
    let elab = elaborate_unit_checked(elab_ast, &decls, resolved, typed, interner)?;
    let settled_fn_consts: FastHashMap<FuncId, ConstVal> = known
        .const_defs
        .iter()
        .chain(settled_zero_arg.iter())
        .filter_map(|(&d, v)| elab.func_ids.get(d).map(|&fid| (fid, v.clone())))
        .collect();
    let fuel_impure: Vec<FuncId> = typed
        .termination_table()
        .verdicts
        .iter()
        .filter_map(|(&d, v)| v.fuel_limit.and_then(|_| elab.func_ids.get(d).copied()))
        .collect();
    let res = build_residual_zir_with_limits_and_impure(
        &elab.module,
        &settled_fn_consts,
        &fuel_impure,
        interner,
        limits,
    )?;
    Ok(ElabFoldOut {
        pre_spec_hash: Some(res.pre_spec_hash),
        elaborated: Some(elab),
        residual: Some(res),
    })
}
