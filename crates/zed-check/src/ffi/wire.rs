//! End-to-end `check_unit` integration for `@foreign` / `@export("c")`
//! verification, builtin FFI surface types (`Ptr(T)`, `isize`, `usize`, `Fd`),
//! `@foreign` callable signature registration, and `@erased` field span
//! excusal (`R7-03a/c-layout`, `design/05-06 §§1-4, 9`).

#![forbid(unsafe_code)]

use zed_domains::{Bound, Interval};
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Decl, DeclId, Expr, StructField, Type as AstType};
use zed_types::{TypeArena, TypeId};

use crate::env::{FnSig, ParamSig, TypeEnv, TypedUnit};
use crate::infer::CheckInputs;
use crate::ty_lower::lower_type;

use super::model::FfiTargetAbi;
use super::unit::check_unit_ffi;
use super::wire_handles::audit_unit_ffi_handles;

/// Returns the compile-host [`FfiTargetAbi`].
#[must_use]
pub const fn host_target_abi() -> FfiTargetAbi {
    #[cfg(all(target_os = "windows", target_arch = "x86_64"))]
    {
        FfiTargetAbi::Win64
    }
    #[cfg(all(not(target_os = "windows"), target_arch = "aarch64"))]
    {
        FfiTargetAbi::Aarch64Aapcs64
    }
    #[cfg(target_arch = "wasm32")]
    {
        FfiTargetAbi::Wasm32
    }
    #[cfg(not(any(
        all(target_os = "windows", target_arch = "x86_64"),
        all(not(target_os = "windows"), target_arch = "aarch64"),
        target_arch = "wasm32"
    )))]
    {
        FfiTargetAbi::SysVAmd64
    }
}

/// Resolves a single-segment built-in, FFI, or prelude named type and marks
/// typechecker-excused builtin spans so `zed-resolve` does not reject them.
#[must_use]
pub(crate) fn lower_builtin_or_ffi_named_type(
    env: &mut TypeEnv,
    name: &str,
    user_def: bool,
    span: Span,
) -> Option<TypeId> {
    let prim = crate::lit::lower_builtin_type_name(&mut env.arena, name)
        .or_else(|| lower_ffi_builtin_type_name(&mut env.arena, name))
        .or_else(|| crate::prelude_seed::lower_prelude_named_type(env, name, user_def, span))?;
    if matches!(
        name,
        "NaN" | "String" | "Utf8String" | "isize" | "usize" | "Fd"
    ) {
        env.resolved_builtin_spans.insert(span);
    }
    Some(prim)
}

/// Lowers FFI built-in scalar surface names (`isize`, `usize`, `Fd`) into `arena`.
#[must_use]
pub(crate) fn lower_ffi_builtin_type_name(arena: &mut TypeArena, name: &str) -> Option<TypeId> {
    match name {
        "isize" => Some(arena.int_interval(Interval::from_i64(i64::MIN, i64::MAX))),
        "usize" => Some(arena.int_interval(Interval::closed(
            Bound::Finite(Int::zero()),
            Bound::Finite(Int::from(u64::MAX)),
        ))),
        "Fd" => Some(arena.int_interval(Interval::from_i64(0, i64::from(i32::MAX)))),
        _ => None,
    }
}

/// Canonical runtime representation of `Ptr(T)` as a 64-bit raw pointer address
/// fitting inline in an unboxed `i64` register (`live_objects() == 0`).
#[must_use]
pub(crate) fn lower_ffi_ptr_type(arena: &mut TypeArena) -> TypeId {
    arena.int_interval(Interval::from_i64(i64::MIN, i64::MAX))
}

/// Convenience wrapper used by `zed-stage::unit_env` to register an `@foreign`
/// `Decl::Signature` header when its `DefId` exists in `inputs.resolved`.
pub fn try_register_foreign_decl(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    raw_decl: DeclId,
    inner_decl: DeclId,
) -> bool {
    let Some(def_id) = inputs.resolved.decl_def(inner_decl) else {
        return false;
    };
    try_register_foreign_sig(env, inputs, raw_decl, inner_decl, def_id)
}

/// Registers an `@foreign(...)` `Decl::Signature` with an arrow type into
/// `env.fn_sigs` so direct calls, labeled/punned arguments, atom bubbling, and
/// reachability work identically to normal Zed functions.
pub(crate) fn try_register_foreign_sig(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    raw_decl: DeclId,
    inner_decl: DeclId,
    def_id: DefId,
) -> bool {
    if !decl_has_annot(inputs.ast, raw_decl, inputs.interner, "foreign") {
        return false;
    }
    let Some(Decl::Signature { name, ty, .. }) = inputs.ast.decl(inner_decl) else {
        return false;
    };
    let Some(AstType::Arrow { params, ret, .. }) = inputs.ast.ty(*ty) else {
        return false;
    };
    let span = inputs
        .ast
        .decl_span(inner_decl)
        .unwrap_or_else(Span::synthetic);
    let mut param_sigs = Vec::with_capacity(params.len());
    let mut param_tys = Vec::with_capacity(params.len());
    for (idx, p) in params.iter().enumerate() {
        let pty = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, p.ty);
        let pspan = inputs.ast.type_span(p.ty).unwrap_or(span);
        let pname = p.name.unwrap_or(SymId(0xF000_0000 | (idx as u32)));
        param_tys.push(pty);
        param_sigs.push(ParamSig {
            name: pname,
            ty: pty,
            has_default: false,
            span: pspan,
        });
    }
    let ret_ty = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, *ret);
    let ret_span = inputs.ast.type_span(*ret);
    let fn_ty = env.arena.func(param_tys, ret_ty);
    env.set_def_type(def_id, fn_ty);
    env.fn_sigs.insert(
        def_id,
        FnSig {
            def_id,
            name: *name,
            params: param_sigs,
            ret_ty,
            is_method: false,
            is_prelude: false,
            span,
            ret_span,
        },
    );
    env.bind_scope_sym(*name, def_id);
    true
}

/// Runs the full `@foreign` / `@export("c")` unit audit and linear handle
/// contract/flow audit directly inside [`crate::check_unit_with_config`],
/// pushing structured `E_FFI_*` diagnostics into `typed.diags` and excusing
/// validated `@erased(field)` argument spans.
pub fn wire_check_unit_ffi(
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) {
    let has_ffi = top_decls.iter().any(|&did| {
        decl_has_annot(ast, did, interner, "foreign")
            || decl_has_annot(ast, did, interner, "export")
    });
    if !has_ffi {
        return;
    }
    let report = check_unit_ffi(ast, top_decls, interner, host_target_abi());
    typed.diags.extend_docs(report.diagnostics());
    excuse_valid_erased_spans(typed, ast, top_decls, interner);
    let handle_violations = audit_unit_ffi_handles(ast, top_decls, interner);
    typed
        .diags
        .extend_docs(handle_violations.iter().map(super::FfiViolation::to_diag));
}

fn decl_has_annot(ast: &AstArena, mut did: DeclId, interner: &Interner, want: &str) -> bool {
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(did) {
        if annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some(want))
        {
            return true;
        }
        did = *decl;
    }
    false
}

fn excuse_valid_erased_spans(
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) {
    for &raw_id in top_decls {
        let mut cur = raw_id;
        let mut erased_args = Vec::new();
        while let Some(Decl::Annotated { annots, decl }) = ast.decl(cur) {
            for a in annots {
                if interner.resolve(a.name) == Some("erased") {
                    for arg in &a.args {
                        if let Some(eid) = arg.value {
                            erased_args.push(eid);
                        }
                    }
                }
            }
            cur = *decl;
        }
        if erased_args.is_empty() {
            continue;
        }
        let Some(Decl::Struct { fields, .. }) = ast.decl(cur) else {
            continue;
        };
        let field_names: FastHashSet<SymId> = fields
            .iter()
            .filter_map(|f| match f {
                StructField::Typed { name, .. } => Some(*name),
                _ => None,
            })
            .collect();
        for eid in erased_args {
            if let Some(Expr::Name(sym)) = ast.expr(eid)
                && field_names.contains(sym)
                && let Some(sp) = ast.expr_span(eid)
            {
                typed.resolved_builtin_spans.insert(sp);
            }
        }
    }
}

pub(super) fn extract_bool_named_arg(
    ast: &AstArena,
    args: &[CallArg],
    label: &str,
    interner: &Interner,
) -> Option<bool> {
    for arg in args {
        if arg.label.and_then(|s| interner.resolve(s)) == Some(label)
            && let Some(eid) = arg.value
            && let Some(Expr::Bool(b)) = ast.expr(eid)
        {
            return Some(*b);
        }
    }
    None
}
