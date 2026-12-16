//! `@foreign` signature and `@export("c")` declaration audit helpers for
//! [`super::unit`].

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, Decl, DeclId, Expr, Param, StructField, Type as AstType};

use super::model::FfiViolation;
use super::represent::align_up_checked;
use super::unit::UnitAuditState;
use super::unit_fields::collect_struct_deps;
use super::unit_helpers::{
    AstLayoutCtx, ParsedStructAnnots, ast_type_c_layout, ast_type_has_atom,
    ast_type_has_secret_iter, ast_type_is_ptr_or_handle, extract_string_arg,
};
use super::wire::{audit_foreign_ret_refinement, extract_bool_named_arg, has_ret_refinement};

pub(super) fn populate_export_plain_structs(st: &mut UnitAuditState<'_>, top_decls: &[DeclId]) {
    st.export_struct_metrics = st.struct_metrics.clone();
    let mut plain: Vec<(SymId, &[StructField], Span)> = Vec::new();
    for &raw_id in top_decls {
        let mut cur = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = st.ast.decl(cur) {
            cur = *decl;
        }
        if let Some(Decl::Struct { name, fields, .. }) = st.ast.decl(cur)
            && !st.export_struct_metrics.contains_key(name)
            && !st.opaque_structs.contains(name)
            && !fields.is_empty()
        {
            let sp = st.ast.decl_span(cur).unwrap_or_else(Span::synthetic);
            plain.push((*name, fields, sp));
        }
    }
    if plain.is_empty() {
        return;
    }
    let idx_of: FastHashMap<SymId, usize> = plain
        .iter()
        .enumerate()
        .map(|(i, (n, ..))| (*n, i))
        .collect();
    let empty_annots = ParsedStructAnnots {
        is_foreign: false,
        pack: None,
        min_align: None,
        erased_fields: FastHashSet::default(),
        has_layout_hint: false,
        has_wire_layout: false,
    };
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); plain.len()];
    let mut in_deg: Vec<usize> = vec![0; plain.len()];
    for (idx, (_, fields, _)) in plain.iter().enumerate() {
        let deps = collect_struct_deps(st.ast, fields, &empty_annots, &idx_of);
        in_deg[idx] = deps.len();
        for dep in deps {
            dependents[dep].push(idx);
        }
    }
    let mut ready: VecDeque<usize> = in_deg
        .iter()
        .enumerate()
        .filter(|&(_, &d)| d == 0)
        .map(|(i, _)| i)
        .collect();
    while let Some(idx) = ready.pop_front() {
        let (name, fields, sp) = plain[idx];
        if let Some(metrics) = try_solve_plain_c_struct(st, fields, sp) {
            st.export_struct_metrics.insert(name, metrics);
        }
        for &next in &dependents[idx] {
            in_deg[next] = in_deg[next].saturating_sub(1);
            if in_deg[next] == 0 {
                ready.push_back(next);
            }
        }
    }
}

fn try_solve_plain_c_struct(
    st: &UnitAuditState<'_>,
    fields: &[StructField],
    span: Span,
) -> Option<(u64, u64)> {
    let layout_ctx = AstLayoutCtx {
        ast: st.ast,
        target: st.target,
        struct_layouts: &st.export_struct_metrics,
        opaque_structs: &st.opaque_structs,
        interner: st.interner,
        allow_lost_atom: false,
        allow_isolate_atoms: false,
        allow_arena_mode: false,
    };
    let mut offset = 0u64;
    let mut max_align = 1u64;
    for f in fields {
        let StructField::Typed { ty, .. } = f else {
            return None;
        };
        let (fsz, falign) = ast_type_c_layout(&layout_ctx, *ty, "struct field", span).ok()?;
        let eff_align = falign.max(1);
        offset = align_up_checked(offset, eff_align)?.checked_add(fsz)?;
        max_align = max_align.max(eff_align);
    }
    let total = align_up_checked(offset, max_align)?;
    Some((total, max_align))
}

fn is_effect_only_foreign_annot(
    annot: &Annot,
    ast: &AstArena,
    interner: &zed_intern::Interner,
) -> bool {
    !annot.args.is_empty()
        && annot.args.iter().all(|arg| {
            matches!(
                arg.label.and_then(|s| interner.resolve(s)),
                Some(
                    "pure"
                        | "readOnly"
                        | "readsExternal"
                        | "writesExternal"
                        | "orderIndependent"
                        | "commutes"
                )
            ) && arg
                .value
                .is_none_or(|eid| matches!(ast.expr(eid), Some(Expr::Bool(_) | Expr::Atom(_))))
        })
}

fn is_valid_foreign_library_spec(library: &str) -> bool {
    if library.is_empty()
        || library == "."
        || library == ".."
        || library.bytes().any(|b| b < 0x20 || b == 0x7f || b == b'\\')
    {
        return false;
    }
    if library.contains('/') {
        return library.starts_with('/')
            && !library.ends_with('/')
            && library[1..]
                .split('/')
                .all(|seg| !seg.is_empty() && seg != "." && seg != "..");
    }
    !library.contains(':')
}

fn validate_foreign_attr_args(
    st: &mut UnitAuditState<'_>,
    annot: &Annot,
    fn_name: &str,
    is_cryptosafe: bool,
) {
    let lib = extract_string_arg(st.ast, &annot.args, 0, st.interner);
    let sym = extract_string_arg(st.ast, &annot.args, 1, st.interner);
    let lib_s = lib.as_deref().unwrap_or("");
    if lib_s.is_empty() || sym.as_deref().unwrap_or("").is_empty() {
        st.violations.push(FfiViolation::InvalidAttr {
            span: annot.span,
            detail: format!("`@foreign` on `{fn_name}` requires `(\"library\", \"symbol\")`"),
        });
    } else if !is_valid_foreign_library_spec(lib_s) {
        st.violations.push(FfiViolation::InvalidAttr {
            span: annot.span,
            detail: format!(
                "`@foreign` library `{lib_s}` on `{fn_name}` must be a bare library name or normalized absolute path without relative `/` or `..` traversal"
            ),
        });
    }
    if is_cryptosafe {
        st.violations.push(FfiViolation::SecretLeak {
            span: annot.span,
            detail: format!("`@foreign` import `{fn_name}` cannot be declared `@cryptosafe`"),
            repair_snippet: None,
        });
    }
}

pub(super) fn audit_foreign_decl(
    st: &mut UnitAuditState<'_>,
    annot: &Annot,
    inner_id: DeclId,
    is_cryptosafe: bool,
    is_declassified: bool,
) {
    let Some(Decl::Signature { name, ty, .. }) = st.ast.decl(inner_id) else {
        return;
    };
    if is_effect_only_foreign_annot(annot, st.ast, st.interner) {
        return;
    }
    let fn_name = st.interner.resolve(*name).unwrap_or("foreign_fn");
    let before = st.violations.len();
    validate_foreign_attr_args(st, annot, fn_name, is_cryptosafe);
    let Some(AstType::Arrow { params, ret, .. }) = st.ast.ty(*ty) else {
        st.violations.push(FfiViolation::InvalidAttr {
            span: st.ast.decl_span(inner_id).unwrap_or(annot.span),
            detail: format!(
                "`@foreign` declaration `{fn_name}` must have a function arrow signature"
            ),
        });
        return;
    };

    let is_isolated =
        extract_bool_named_arg(st.ast, &annot.args, "isolate", st.interner) == Some(true);
    let mut touches_handle =
        is_isolated || ast_type_is_ptr_or_handle(st.ast, *ret, st.interner, &st.opaque_structs);
    if audit_foreign_params(st, fn_name, params, annot.span, is_declassified) {
        touches_handle = true;
    }

    let layout_ctx = AstLayoutCtx {
        ast: st.ast,
        target: st.target,
        struct_layouts: &st.struct_metrics,
        opaque_structs: &st.opaque_structs,
        interner: st.interner,
        allow_lost_atom: true,
        allow_isolate_atoms: is_isolated,
        allow_arena_mode: false,
    };
    let rspan = st.ast.type_span(*ret).unwrap_or(annot.span);
    if touches_handle && !ast_type_has_atom(st.ast, *ret, st.interner, "lost") {
        st.violations.push(FfiViolation::MissingLostAtom {
            span: rspan,
            fn_name: fn_name.to_owned(),
            reason: "signature receives or returns a foreign pointer/handle".to_owned(),
        });
    }
    let rctx = format!("return type of `{fn_name}`");
    if has_ret_refinement(st.ast, *ret, st.interner) {
        audit_foreign_ret_refinement(st.ast, st.interner, *ret, &rctx, rspan, &mut st.violations);
    } else if let Err(v) = ast_type_c_layout(&layout_ctx, *ret, &rctx, rspan) {
        st.violations.push(v);
    }

    if st.violations.len() == before {
        st.verified_imports.push(*name);
    }
}

fn audit_foreign_params(
    st: &mut UnitAuditState<'_>,
    fn_name: &str,
    params: &[zed_syntax::ast::ArrowParam],
    fallback_span: zed_span::Span,
    is_declassified: bool,
) -> bool {
    let layout_ctx = AstLayoutCtx {
        ast: st.ast,
        target: st.target,
        struct_layouts: &st.struct_metrics,
        opaque_structs: &st.opaque_structs,
        interner: st.interner,
        allow_lost_atom: false,
        allow_isolate_atoms: false,
        allow_arena_mode: false,
    };
    let mut touches_handle = false;
    for (idx, p) in params.iter().enumerate() {
        let pspan = st.ast.type_span(p.ty).unwrap_or(fallback_span);
        let pname = p
            .name
            .and_then(|s| st.interner.resolve(s))
            .map_or_else(|| format!("arg{idx}"), ToOwned::to_owned);
        if ast_type_has_secret_iter(st.ast, p.ty, st.interner) && !is_declassified {
            st.violations.push(FfiViolation::SecretLeak {
                span: pspan,
                detail: format!(
                    "`#secret` parameter `{pname}` cannot cross `@foreign` boundary `{fn_name}` without `@declassify`"
                ),
                repair_snippet: Some(format!("@declassify({pname})")),
            });
        }
        if ast_type_is_ptr_or_handle(st.ast, p.ty, st.interner, &st.opaque_structs) {
            touches_handle = true;
        }
        let ctx = format!("parameter `{pname}` of `{fn_name}`");
        if let Err(v) = ast_type_c_layout(&layout_ctx, p.ty, &ctx, pspan) {
            st.violations.push(v);
        }
    }
    touches_handle
}

pub(super) fn audit_export_decl(
    st: &mut UnitAuditState<'_>,
    annot: &Annot,
    inner_id: DeclId,
    is_declassified: bool,
) {
    if extract_string_arg(st.ast, &annot.args, 0, st.interner).as_deref() != Some("c") {
        return;
    }
    let Some(Decl::Function {
        name,
        params,
        ret_ty,
        ..
    }) = st.ast.decl(inner_id)
    else {
        return;
    };
    let fn_name = st.interner.resolve(*name).unwrap_or("export_fn");
    let is_arena = extract_bool_named_arg(st.ast, &annot.args, "arena", st.interner) == Some(true);
    let before = st.violations.len();
    audit_export_params(st, fn_name, params, is_arena);

    if let Some(rt) = ret_ty {
        let rspan = st.ast.type_span(*rt).unwrap_or(annot.span);
        if ast_type_has_secret_iter(st.ast, *rt, st.interner) && !is_declassified {
            st.violations.push(FfiViolation::SecretLeak {
                span: rspan,
                detail: format!(
                    "`@export(\"c\")` function `{fn_name}` cannot return `#secret` data without `@declassify`"
                ),
                repair_snippet: Some("@declassify(result)".to_owned()),
            });
        }
        let layout_ctx = AstLayoutCtx {
            ast: st.ast,
            target: st.target,
            struct_layouts: &st.export_struct_metrics,
            opaque_structs: &st.opaque_structs,
            interner: st.interner,
            allow_lost_atom: false,
            allow_isolate_atoms: false,
            allow_arena_mode: is_arena,
        };
        let rctx = format!("return type of `@export(\"c\")` `{fn_name}`");
        if !is_arena && ast_has_mixed_failure_atom(st.ast, *rt) {
            st.violations.push(FfiViolation::UnrepresentableType {
                span: rspan,
                context: rctx,
                reason: concat!(
                    "unhandled failure atom(s) in raw `@export(\"c\")` return union; ",
                    "handle with `else` or export via `--c-library`"
                )
                .to_owned(),
                repair_snippet: None,
                repair_label: None,
            });
        } else if let Err(v) = ast_type_c_layout(&layout_ctx, *rt, &rctx, rspan) {
            st.violations.push(v);
        }
    } else {
        st.violations.push(FfiViolation::InvalidAttr {
            span: annot.span,
            detail: format!(
                "`@export(\"c\")` function `{fn_name}` requires an explicit return type annotation"
            ),
        });
    }

    if st.violations.len() == before {
        st.verified_exports.push(*name);
    }
}

fn ast_has_mixed_failure_atom(
    ast: &zed_syntax::ast::AstArena,
    root: zed_syntax::ast::TypeId,
) -> bool {
    let mut stack = vec![root];
    let mut has_atom = false;
    let mut has_non_atom = false;
    while let Some(tid) = stack.pop() {
        match ast.ty(tid) {
            Some(AstType::Or(arms)) => stack.extend(arms.iter().copied()),
            Some(AstType::Atom(_) | AstType::AtomApply { .. }) => has_atom = true,
            Some(_) => has_non_atom = true,
            None => {}
        }
    }
    has_atom && has_non_atom
}

fn audit_export_params(
    st: &mut UnitAuditState<'_>,
    fn_name: &str,
    params: &[Param],
    is_arena: bool,
) {
    let layout_ctx = AstLayoutCtx {
        ast: st.ast,
        target: st.target,
        struct_layouts: &st.export_struct_metrics,
        opaque_structs: &st.opaque_structs,
        interner: st.interner,
        allow_lost_atom: false,
        allow_isolate_atoms: false,
        allow_arena_mode: is_arena,
    };
    for p in params {
        let pname = st.interner.resolve(p.name).unwrap_or("param");
        let Some(tid) = p.ty else {
            st.violations.push(FfiViolation::InvalidAttr {
                span: p.span,
                detail: format!(
                    "parameter `{pname}` of `@export(\"c\")` `{fn_name}` requires an explicit C ABI type annotation"
                ),
            });
            continue;
        };
        let ctx = format!("parameter `{pname}` of `@export(\"c\")` `{fn_name}`");
        if let Err(v) = ast_type_c_layout(&layout_ctx, tid, &ctx, p.span) {
            st.violations.push(v);
        }
    }
}

#[cfg(test)]
#[path = "unit_decls_tests.rs"]
mod tests;
