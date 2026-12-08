//! One-pass `O(k)` per-block local-function signature pre-pass for
//! [`super::exec_local_decl`].

use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Decl, DeclId, Param, Stmt, StmtId};
use zed_types::TypeId;

use crate::env::{FnSig, ParamSig, TypeEnv};
use crate::infer::CheckInputs;
use crate::record::register_struct_decl;
use crate::ty_lower::{lower_struct_by_def, lower_type};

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
            positional: p.positional,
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
        matches!(inputs.ast.decl(did), Some(Decl::Function { .. }))
    });
    if has_fn {
        prepass_block_decls(env, inputs, stmts);
    }
}

fn prepass_block_decls(env: &mut TypeEnv, inputs: &CheckInputs<'_>, stmts: &[StmtId]) {
    let mut fn_decls: Vec<(DeclId, DefId, SymId)> = Vec::new();
    let mut struct_decls: Vec<DefId> = Vec::new();
    let mut scan = |mut did: DeclId| {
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
            Some(Decl::Function { name, .. }) => {
                if let Some(d) = inputs.resolved.decl_def(did)
                    && !env.fn_sigs.contains_key(&d)
                {
                    fn_decls.push((did, d, *name));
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
    for (did, d, name) in fn_decls {
        let Some(Decl::Function { params, ret_ty, .. }) = inputs.ast.decl(did) else {
            continue;
        };
        let dspan = inputs.ast.decl_span(did).unwrap_or_else(Span::synthetic);
        let (param_sigs, param_tys, declared_ret) =
            lower_local_callable_sig(env, inputs, params, *ret_ty, dspan);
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
                is_method: false,
                is_prelude: false,
                span: dspan,
                ret_span: ret_ty.and_then(|t| inputs.ast.type_span(t)),
            },
        );
    }
}
