//! Pass-1 unit header seeding, callable parameter/return binding, top-level
//! target binding, and `PreSpecZir` -> `ResidualZir` elaboration helpers for
//! `zed-stage`.

use zed_check::cone::{KnownFacts, PendingPeBarrier, check_expr_frontier};
use zed_check::failure::{CheckExpectation, check_subtype_with_repairs};
use zed_check::{
    CheckInputs, CheckMode, ElaboratedUnit, FnContext, FnSig, ParamSig, TypeEnv, TypedUnit,
    elaborate_unit_checked, index_ufcs_candidates, lower_all_structs, lower_type,
    register_struct_decl, resolve_named_receiver_ty,
};
use zed_diag::Severity;
use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolveError, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ParseOutput;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Param};
use zed_types::{TypeId, TypeNode};
use zed_zir::{ConstVal, FuncId};

use crate::StageError;
use crate::ast_walk::unwrap_decl_id;
use crate::residual::{ResidualZir, build_residual_zir};
use crate::stage_guard::emit_blocked_check_diag;

/// Registers top-level structs, type aliases, function/method headers, signatures,
/// annotated bindings, and UFCS candidates into `env` without checking bodies (Pass 1).
pub(crate) fn seed_unit_headers(env: &mut TypeEnv, inputs: &CheckInputs<'_>, top_decls: &[DeclId]) {
    for &raw_id in top_decls {
        register_struct_decl(env, inputs, raw_id);
    }
    lower_all_structs(env, inputs, top_decls);
    for &raw_id in top_decls {
        seed_single_decl_header(env, inputs, unwrap_decl_id(inputs.ast, raw_id));
    }
    index_ufcs_candidates(env);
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
        }
        Decl::Method {
            receiver,
            name,
            params,
            ret_ty,
            ..
        } => {
            let recv_ty = resolve_receiver_ty(env, inputs, *receiver);
            let mut psigs = Vec::with_capacity(params.len() + 1);
            psigs.push(ParamSig {
                name: *receiver,
                positional: true,
                ty: recv_ty,
                has_default: false,
                span,
            });
            psigs.extend(lower_param_sigs(env, inputs, params));
            insert_callable_sig(env, inputs, def_id, *name, psigs, *ret_ty, true, span);
        }
        Decl::Signature { ty, .. } | Decl::Bind { ty: Some(ty), .. } => {
            let lowered = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, *ty);
            env.set_def_type(def_id, lowered);
        }
        Decl::TypeAlias { ty, .. } => {
            let lowered = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, *ty);
            env.lowered_aliases.insert(def_id, lowered);
        }
        _ => {}
    }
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
                positional: p.positional,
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

fn resolve_receiver_ty(env: &mut TypeEnv, inputs: &CheckInputs<'_>, receiver: SymId) -> TypeId {
    resolve_named_receiver_ty(env, inputs, receiver)
}

/// Binds a function or method declaration's parameters into `env` and returns its [`FnContext`].
pub(crate) fn bind_fn_params(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
) -> FnContext {
    let id = unwrap_decl_id(inputs.ast, decl_id);
    let (params, ret_ty, this_ty) = match inputs.ast.decl(id) {
        Some(Decl::Function { params, ret_ty, .. }) => (params.as_slice(), *ret_ty, None),
        Some(Decl::Method {
            receiver,
            params,
            ret_ty,
            ..
        }) => (
            params.as_slice(),
            *ret_ty,
            Some(resolve_receiver_ty(env, inputs, *receiver)),
        ),
        _ => return FnContext::default(),
    };
    let span = inputs.ast.decl_span(id).unwrap_or_else(Span::synthetic);
    let sig = inputs
        .resolved
        .decl_def(id)
        .and_then(|d| env.fn_sigs.get(&d).cloned());
    let offset = usize::from(this_ty.is_some());
    for (i, p) in params.iter().enumerate() {
        let pty = sig
            .as_ref()
            .and_then(|s| s.params.get(i + offset).map(|ps| ps.ty))
            .unwrap_or(env.arena.any);
        if let Some(pdef) = env.binder_def(p.name, p.span) {
            env.set_def_type(pdef, pty);
            env.bind_scope_sym(p.name, pdef);
        }
    }
    let declared_ret = ret_ty.and_then(|tid| {
        sig.as_ref()
            .map(|s| (s.ret_ty, inputs.ast.type_span(tid).unwrap_or(span)))
    });
    FnContext {
        ret_ty: declared_ret.map(|(t, _)| t),
        ret_span: declared_ret.map(|(_, s)| s),
        this_ty,
    }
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
        }) => (*ret_ty, Some(resolve_receiver_ty(env, inputs, *receiver))),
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
        for d in bind_top_targets(env, targets, def, env.arena.any, span) {
            barrier.unblock_def(d);
        }
        return crate::pe_barrier::CheckOutcome::Poisoned;
    };
    if let Some(exp_ty) = expected {
        let vspan = inputs.ast.expr_span(value).unwrap_or(span);
        let exp = CheckExpectation {
            expected: exp_ty,
            expr_id: Some(value),
            span: vspan,
            annot_span: ty_ast.and_then(|t| inputs.ast.type_span(t)),
            context: "binding type mismatch",
            is_return: false,
        };
        let _ = check_subtype_with_repairs(env, inputs.interner, inputs.source, val_ty, exp);
        val_ty = exp_ty;
    }
    let target_defs = bind_top_targets(env, targets, def, val_ty, span);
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

/// Binds single- or multi-target top-level `Decl::Bind` names into `env`.
pub(crate) fn bind_top_targets(
    env: &mut TypeEnv,
    targets: &[BindTarget],
    def: Option<DefId>,
    val_ty: TypeId,
    span: Span,
) -> Vec<DefId> {
    let mut defs = Vec::new();
    if targets.len() == 1 {
        if let Some(def_id) = def {
            env.set_def_type(def_id, val_ty);
            if let BindTarget::Name(sym) = targets[0] {
                env.bind_scope_sym(sym, def_id);
            }
            defs.push(def_id);
        }
        return defs;
    }
    let elem_tys = match env.arena.get(val_ty) {
        Some(TypeNode::Tuple(items)) => Some(items.to_vec()),
        _ => None,
    };
    for (i, target) in targets.iter().enumerate() {
        if let BindTarget::Name(sym) = *target
            && let Some(def_id) = env.binder_def(sym, span)
        {
            let sub = elem_tys
                .as_ref()
                .and_then(|v| v.get(i).copied())
                .unwrap_or(env.arena.any);
            env.set_def_type(def_id, sub);
            env.bind_scope_sym(sym, def_id);
            defs.push(def_id);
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
    } else if let Some(def_id) = inputs.resolved.decl_def(decl)
        && let Some(sig) = env.fn_sigs.get_mut(&def_id)
    {
        sig.ret_ty = body_ty;
        let ptys: Vec<TypeId> = sig.params.iter().map(|p| p.ty).collect();
        let updated = env.arena.func(ptys, body_ty);
        env.set_def_type(def_id, updated);
    }
}

#[derive(Default)]
pub(crate) struct ElabFoldOut {
    pub(crate) elaborated: Option<ElaboratedUnit>,
    pub(crate) residual: Option<ResidualZir>,
    pub(crate) pre_spec_hash: Option<Digest>,
}

/// Elaborates `PreSpecZir`, propagates any elaboration error as
/// [`StageError::Elab`], and folds settled compile-time constants into
/// [`ResidualZir`].
pub(crate) fn elaborate_and_fold(
    parsed: &ParseOutput,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    known: &KnownFacts,
    settled_zero_arg: &FastHashMap<DefId, ConstVal>,
    interner: &mut Interner,
) -> Result<ElabFoldOut, StageError> {
    let elab = elaborate_unit_checked(&parsed.arena, &parsed.top_decls, resolved, typed, interner)
        .map_err(|e| StageError::Elab(e.to_string()))?;
    let mut settled_fn_consts: FastHashMap<FuncId, ConstVal> = FastHashMap::default();
    for (&def_id, val) in known.const_defs.iter().chain(settled_zero_arg.iter()) {
        if let Some(&fid) = elab.func_ids.get(def_id) {
            settled_fn_consts.insert(fid, val.clone());
        }
    }
    let res = build_residual_zir(&elab.module, &settled_fn_consts, interner)?;
    let hash = res.pre_spec_hash;
    Ok(ElabFoldOut {
        elaborated: Some(elab),
        residual: Some(res),
        pre_spec_hash: Some(hash),
    })
}

const BUILTIN_COLL_METHODS: &[&str] = &[
    "push", "pop", "set", "slice", "get", "remove", "contains", "insert", "union", "inter", "diff",
    "concat", "len", "count", "keys", "values",
];

/// Prunes `ResolveError::UnresolvedName` errors for built-in collection methods
/// and zero-arg collection properties (`push`, `set`, `slice`, `len`, etc.) that
/// `zed-check` resolved on a collection receiver.
pub(crate) fn prune_resolved_builtin_method_errors(
    ast: &AstArena,
    typed: &TypedUnit,
    interner: &Interner,
    resolved: &mut ResolvedUnit,
) {
    if resolved.errors.is_empty() {
        return;
    }
    let err_spans: FastHashSet<Span> = resolved
        .errors
        .iter()
        .filter_map(|e| match e {
            ResolveError::UnresolvedName { span, .. } => Some(*span),
            _ => None,
        })
        .collect();
    if err_spans.is_empty() {
        return;
    }
    let mut ok_spans: FastHashSet<Span> = FastHashSet::default();
    for (raw_id, _) in typed.expr_types.iter() {
        let eid = ExprId(raw_id);
        let Some(span) = ast.expr_span(eid).filter(|s| err_spans.contains(s)) else {
            continue;
        };
        let (recv, sym) = match ast.expr(eid) {
            Some(Expr::MethodCall {
                receiver, method, ..
            }) => (*receiver, *method),
            Some(Expr::Field {
                receiver, field, ..
            }) => (*receiver, *field),
            _ => continue,
        };
        if typed
            .expr_type(recv)
            .is_some_and(|rty| type_contains_collection(&typed.arena, rty))
            && interner
                .resolve(sym)
                .is_some_and(|n| BUILTIN_COLL_METHODS.contains(&n))
        {
            ok_spans.insert(span);
        }
    }
    if !ok_spans.is_empty() {
        resolved.errors.retain(|e| {
            !matches!(
                e,
                ResolveError::UnresolvedName { span, .. } if ok_spans.contains(span)
            )
        });
    }
}

pub(crate) fn type_contains_collection(arena: &zed_types::TypeArena, root: TypeId) -> bool {
    let mut visited: FastHashSet<TypeId> = FastHashSet::default();
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if !visited.insert(tid) {
            continue;
        }
        match arena.get(tid) {
            Some(
                TypeNode::Array { .. }
                | TypeNode::Morphism { .. }
                | TypeNode::Set(_)
                | TypeNode::Bytes
                | TypeNode::Range { .. },
            ) => return true,
            Some(TypeNode::Union(xs) | TypeNode::Inter(xs)) => stack.extend(xs.iter().copied()),
            Some(TypeNode::Diff(lhs, _)) => stack.push(*lhs),
            _ => {}
        }
    }
    false
}
