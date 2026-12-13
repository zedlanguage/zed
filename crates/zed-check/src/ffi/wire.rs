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
use zed_syntax::ast::{
    AstArena, CallArg, Decl, DeclId, Expr, ExprId, RangeKind, StructField, Type as AstType,
    TypeId as AstTypeId, UnaryOp,
};
use zed_types::{TypeArena, TypeId};
use zed_zir::ZirFfiRetRefinement;

use crate::env::{FnSig, ParamSig, TypeEnv, TypedUnit};
use crate::infer::CheckInputs;
use crate::ty_lower::lower_type;

use super::model::{FfiTargetAbi, FfiViolation};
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

fn flatten_ret_union(ast: &AstArena, root: AstTypeId) -> (Vec<AstTypeId>, Vec<SymId>) {
    let (mut non_atoms, mut atoms) = (Vec::new(), Vec::new());
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        match ast.ty(tid) {
            Some(AstType::Or(arms)) => stack.extend(arms.iter().rev().copied()),
            Some(AstType::Atom(sym)) => atoms.push(*sym),
            _ => non_atoms.push(tid),
        }
    }
    (non_atoms, atoms)
}

fn has_non_empty_facet(ast: &AstArena, tid: AstTypeId, interner: &Interner) -> bool {
    ast.type_facets(tid).is_some_and(|fs| {
        fs.iter()
            .any(|f| matches!(interner.resolve(f.facet), Some("nonEmpty" | "nonNull")))
    })
}

pub(super) fn has_ret_refinement(ast: &AstArena, root: AstTypeId, interner: &Interner) -> bool {
    let (non_atoms, atoms) = flatten_ret_union(ast, root);
    let has_empty_atom = atoms.iter().any(|s| interner.resolve(*s) == Some("empty"));
    non_atoms.iter().any(|&t| {
        matches!(ast.ty(t), Some(AstType::Range { .. }))
            || has_non_empty_facet(ast, t, interner)
            || (has_empty_atom
                && matches!(ast.ty(t), Some(AstType::Apply { path, .. })
                    if path.last().and_then(|&s| interner.resolve(s)) == Some("Ptr")))
    })
}

fn eval_const_i64(ast: &AstArena, eid: ExprId, interner: &Interner) -> Option<i64> {
    match ast.expr(eid)? {
        Expr::Int(sym) => interner.resolve(*sym)?.replace('_', "").parse::<i64>().ok(),
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => {
            let Some(Expr::Int(sym)) = ast.expr(*operand) else {
                return None;
            };
            let raw = interner.resolve(*sym)?.replace('_', "");
            format!("-{raw}").parse::<i64>().ok()
        }
        _ => None,
    }
}

fn pick_refine_fail_atom(atoms: &[SymId], interner: &Interner) -> Option<SymId> {
    atoms
        .iter()
        .copied()
        .find(|s| {
            !matches!(
                interner.resolve(*s),
                Some("lost" | "signal" | "exit" | "none")
            )
        })
        .or_else(|| {
            atoms
                .iter()
                .copied()
                .find(|s| matches!(interner.resolve(*s), Some("lost" | "none")))
        })
}

fn parse_range_bounds(
    ast: &AstArena,
    low: Option<ExprId>,
    kind: RangeKind,
    high: Option<ExprId>,
    interner: &Interner,
) -> Option<(Option<i64>, Option<i64>)> {
    let min = match low {
        Some(e) => Some(eval_const_i64(ast, e, interner)?),
        None => None,
    };
    let max = match high {
        Some(e) => {
            let raw = eval_const_i64(ast, e, interner)?;
            Some(if kind == RangeKind::Below {
                raw.checked_sub(1)?
            } else {
                raw
            })
        }
        None => None,
    };
    Some((min, max))
}

fn is_refinable_ffi_base(ast: &AstArena, tid: AstTypeId, interner: &Interner) -> bool {
    matches!(
        ast.ty(tid),
        Some(AstType::Name(path)) if matches!(
            path.last().and_then(|&s| interner.resolve(s)),
            Some(
                "int"
                    | "i8"
                    | "u8"
                    | "i16"
                    | "u16"
                    | "i32"
                    | "u32"
                    | "i64"
                    | "u64"
                    | "isize"
                    | "usize"
            )
        )
    )
}

pub(super) fn audit_foreign_ret_refinement(
    ast: &AstArena,
    interner: &Interner,
    ret: AstTypeId,
    ctx: &str,
    span: Span,
    violations: &mut Vec<FfiViolation>,
) {
    let (non_atoms, atoms) = flatten_ret_union(ast, ret);
    if non_atoms.len() != 1 {
        violations.push(FfiViolation::UnrepresentableType {
            span,
            context: ctx.to_owned(),
            reason: "@foreign refined return must have exactly one non-atom payload type"
                .to_owned(),
            repair_snippet: None,
            repair_label: None,
        });
        return;
    }
    let payload = non_atoms[0];
    if pick_refine_fail_atom(&atoms, interner).is_none() {
        violations.push(FfiViolation::UnrepresentableType {
            span,
            context: ctx.to_owned(),
            reason: "@foreign post-condition return refinement requires a boundary failure atom (e.g. `| #ffiRangeError` or `| #lost`) so foreign code cannot smuggle out-of-domain values".to_owned(),
            repair_snippet: Some("| #ffiRangeError".to_owned()),
            repair_label: Some("add `| #ffiRangeError` boundary failure atom".to_owned()),
        });
        return;
    }
    if let Some(AstType::Range {
        base,
        low,
        kind,
        high,
    }) = ast.ty(payload)
    {
        if !is_refinable_ffi_base(ast, *base, interner) {
            violations.push(FfiViolation::UnrepresentableType {
                span,
                context: ctx.to_owned(),
                reason: "@foreign return range refinement requires an integer base type".to_owned(),
                repair_snippet: Some("int[0..=100] | #ffiRangeError".to_owned()),
                repair_label: None,
            });
            return;
        }
        match parse_range_bounds(ast, *low, *kind, *high, interner) {
            Some((Some(lo), Some(hi))) if lo > hi => violations.push(FfiViolation::InvalidAttr {
                span,
                detail: format!(
                    "@foreign return refinement in {ctx} has empty range `{lo}..={hi}`"
                ),
            }),
            None => violations.push(FfiViolation::InvalidAttr {
                span,
                detail: format!("@foreign return refinement in {ctx} requires constant i64 bounds"),
            }),
            Some(_) => {}
        }
    }
}

/// Extracts a post-condition return refinement descriptor from a `@foreign`
/// AST return type so the FFI return wrapper checks out-of-domain values at runtime.
pub(crate) fn extract_foreign_ret_refinement(
    ast: &AstArena,
    ret: AstTypeId,
    interner: &Interner,
) -> Option<ZirFfiRetRefinement> {
    if !has_ret_refinement(ast, ret, interner) {
        return None;
    }
    let (non_atoms, atoms) = flatten_ret_union(ast, ret);
    if non_atoms.len() != 1 {
        return None;
    }
    let payload = non_atoms[0];
    let fail_atom = pick_refine_fail_atom(&atoms, interner)?.0;
    let non_empty = has_non_empty_facet(ast, payload, interner)
        || atoms.iter().any(|s| interner.resolve(*s) == Some("empty"));
    if let Some(AstType::Range {
        low, kind, high, ..
    }) = ast.ty(payload)
    {
        let (min, max) = parse_range_bounds(ast, *low, *kind, *high, interner)?;
        return Some(ZirFfiRetRefinement {
            min,
            max,
            non_empty,
            fail_atom,
        });
    }
    Some(ZirFfiRetRefinement {
        min: None,
        max: None,
        non_empty: true,
        fail_atom,
    })
}
