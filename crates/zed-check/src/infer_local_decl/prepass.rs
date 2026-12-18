//! One-pass `O(k)` per-block local-function signature pre-pass for
//! [`super::exec_local_decl`].

#![forbid(unsafe_code)]

use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Decl, DeclId, Param, Stmt, StmtId};
use zed_types::TypeId;

use crate::env::{FnSig, ParamSig, TypeEnv};
use crate::failure::{CheckExpectation, check_subtype_with_repairs};
use crate::infer::{CheckInputs, CheckMode, FnContext, check_expr_iter};
use crate::record::{register_struct_decl, resolve_named_receiver_ty};
use crate::ty_lower::{lower_struct_by_def, lower_type};

/// Checks block-local callable parameter defaults strictly left-to-right,
/// binding each parameter's `def_type`, `scope_sym`, and refinement ONLY AFTER
/// checking its own default expression (`R9-04c/A8`).
pub(super) fn check_local_callable_defaults(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: Option<DefId>,
    params: &[Param],
    param_tys: &[TypeId],
    this_ty: Option<TypeId>,
    param_offset: usize,
) {
    let mark = env.begin_tx();
    let def_ctx = FnContext {
        this_ty,
        ..FnContext::default()
    };
    for (i, (p, &pty)) in params.iter().zip(param_tys).enumerate() {
        let slot = i + param_offset;
        if let Some(def_expr) = p.default {
            crate::arrow_names::sites::set_expected_param_default_shape(
                env, def_id, slot, def_expr,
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
                env, inputs, def_id, slot, def_expr, dspan, ann_sp,
            );
        }
        if let Some(pdef) = env.binder_def(p.name, p.span) {
            env.set_def_type(pdef, pty);
            env.bind_scope_sym(p.name, pdef);
            crate::where_refine::bind_param_refinement(env, def_id, slot, pdef);
            crate::arrow_names::sites::bind_param_shape(env, def_id, slot, pdef);
        }
    }
    env.rollback_branch_narrowings(mark);
}

/// Lowers parameter signatures, parameter types, and optional declared return type
/// for a block-local callable declaration.
pub(super) fn lower_local_callable_sig(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    params: &[Param],
    ret_ty_ast: Option<zed_syntax::ast::TypeId>,
    decl_span: Span,
) -> (Vec<ParamSig>, Vec<TypeId>, Option<(TypeId, Span)>) {
    let mut sigs = Vec::with_capacity(params.len());
    let mut tys = Vec::with_capacity(params.len());
    for p in params {
        let ty = p.ty.map_or(env.arena.any, |tid| {
            lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid)
        });
        tys.push(ty);
        sigs.push(ParamSig {
            name: p.name,
            ty,
            has_default: p.default.is_some(),
            span: p.span,
        });
    }
    let ret = ret_ty_ast.map(|tid| {
        (
            lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid),
            inputs.ast.type_span(tid).unwrap_or(decl_span),
        )
    });
    (sigs, tys, ret)
}

/// Scans block statements at block entry when at least one local function is
/// present, registering every block-local `FnSig` before any earlier statement
/// (such as `y = g(2); local g(...)`) executes.
pub(crate) fn prepass_block_local_fns_at_entry(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    stmts: &[StmtId],
) {
    let has_fn = stmts.iter().any(|&sid| {
        let Some(&Stmt::Decl(mut did)) = inputs.ast.stmt(sid) else {
            return false;
        };
        while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(did) {
            did = *decl;
        }
        matches!(
            inputs.ast.decl(did),
            Some(Decl::Function { .. } | Decl::Method { .. })
        )
    });
    if has_fn {
        prepass_block_decls(env, inputs, stmts);
    }
}

fn prepass_block_decls(env: &mut TypeEnv, inputs: &CheckInputs<'_>, stmts: &[StmtId]) {
    let mut fn_decls = Vec::new();
    let mut struct_decls: Vec<DefId> = Vec::new();
    let mut scan = |root: DeclId| {
        let mut did = root;
        while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(did) {
            did = *decl;
        }
        match inputs.ast.decl(did) {
            Some(Decl::TypeAlias { ty, .. }) => {
                if let Some(d) = inputs.resolved.decl_def(did) {
                    env.type_aliases.insert(d, *ty);
                }
            }
            Some(Decl::Struct { .. }) => {
                register_struct_decl(env, inputs, did);
                if let Some(d) = inputs.resolved.decl_def(did) {
                    struct_decls.push(d);
                }
            }
            Some(Decl::Interface { name, members, .. }) => {
                crate::infer_decl::spec_decls::register_and_lower_interface(
                    env, inputs, did, *name, members,
                );
            }
            Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => {
                if let Some(d) = inputs.resolved.decl_def(did)
                    && !env.fn_sigs.contains_key(&d)
                {
                    fn_decls.push((root, did, d, *name));
                }
            }
            _ => {}
        }
    };
    for &sid in stmts {
        if let Some(Stmt::Decl(did)) = inputs.ast.stmt(sid) {
            scan(*did);
        }
    }
    for d in struct_decls {
        let _ = lower_struct_by_def(env, inputs.ast, inputs.resolved, inputs.interner, d);
    }
    for (root, did, d, name) in fn_decls {
        let dspan = inputs.ast.decl_span(did).unwrap_or_else(Span::synthetic);
        let (param_sigs, param_tys, declared_ret, ret_ty_ast, is_method) =
            match inputs.ast.decl(did) {
                Some(Decl::Function { params, ret_ty, .. }) => {
                    let (ps, pt, dr) =
                        lower_local_callable_sig(env, inputs, params, *ret_ty, dspan);
                    (ps, pt, dr, *ret_ty, false)
                }
                Some(Decl::Method {
                    receiver,
                    params,
                    ret_ty,
                    ..
                }) => {
                    let rt = resolve_named_receiver_ty(env, inputs, *receiver);
                    let (ps, _, dr) = lower_local_callable_sig(env, inputs, params, *ret_ty, dspan);
                    let mut full_sigs = Vec::with_capacity(ps.len() + 1);
                    full_sigs.push(ParamSig {
                        name,
                        ty: rt,
                        has_default: false,
                        span: dspan,
                    });
                    full_sigs.extend(ps);
                    let full_tys: Vec<TypeId> = full_sigs.iter().map(|p| p.ty).collect();
                    (full_sigs, full_tys, dr, *ret_ty, true)
                }
                _ => continue,
            };
        let ret = declared_ret.map_or(env.arena.any, |(t, _)| t);
        let fn_ty = env.arena.func(param_tys, ret);
        env.set_def_type(d, fn_ty);
        env.fn_sigs.insert(
            d,
            FnSig {
                def_id: d,
                name,
                params: param_sigs,
                ret_ty: ret,
                is_method,
                is_prelude: false,
                span: dspan,
                ret_span: ret_ty_ast.and_then(|t| inputs.ast.type_span(t)),
            },
        );
        crate::contracts::refine_signatures(env, inputs, &[root]);
    }
}

pub(super) fn push_contract_annot_steps(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    annots: &[zed_syntax::ast::Annot],
    work: &mut Vec<crate::infer_step::Step>,
) {
    for annot in annots.iter().rev() {
        let name = inputs.interner.resolve(annot.name).unwrap_or("");
        if !matches!(name, "checked" | "ensure" | "invariant") {
            continue;
        }
        if matches!(name, "ensure" | "invariant") && annot.args.is_empty() {
            crate::diag_constraints::push_constrained_diag(
                env,
                inputs.interner,
                zed_diag::DiagDoc::error(
                    crate::diag::E_TYPE_MISMATCH,
                    annot.span,
                    format!("`@{name}` requires a boolean predicate argument"),
                ),
            );
            continue;
        }
        for (expr_id, span) in annot
            .args
            .iter()
            .rev()
            .filter_map(|a| a.value.map(|e| (e, a.span)))
        {
            work.push(crate::infer_step::Step::FinishLocalContractPred {
                annot_name: annot.name,
                span,
            });
            work.push(crate::infer_step::Step::EnterExpr {
                id: expr_id,
                mode: CheckMode::Synth,
            });
        }
    }
}
