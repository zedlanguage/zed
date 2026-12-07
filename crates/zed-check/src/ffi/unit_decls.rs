//! `@foreign` signature and `@export("c")` declaration audit helpers for
//! [`super::unit`].

#![forbid(unsafe_code)]

use zed_syntax::ast::{Annot, Decl, DeclId, Param, Type as AstType};

use super::model::FfiViolation;
use super::unit::UnitAuditState;
use super::unit_helpers::{
    AstLayoutCtx, ast_type_c_layout, ast_type_has_atom, ast_type_has_secret_iter,
    ast_type_is_ptr_or_handle, extract_bool_named_arg, extract_string_arg,
};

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
    let fn_name = st.interner.resolve(*name).unwrap_or("foreign_fn");
    let lib = extract_string_arg(st.ast, &annot.args, 0, st.interner);
    let sym = extract_string_arg(st.ast, &annot.args, 1, st.interner);
    let before = st.violations.len();
    if lib.as_deref().unwrap_or("").is_empty() || sym.as_deref().unwrap_or("").is_empty() {
        st.violations.push(FfiViolation::InvalidAttr {
            span: annot.span,
            detail: format!("`@foreign` on `{fn_name}` requires `(\"library\", \"symbol\")`"),
        });
    }
    if is_cryptosafe {
        st.violations.push(FfiViolation::SecretLeak {
            span: annot.span,
            detail: format!("`@foreign` import `{fn_name}` cannot be declared `@cryptosafe`"),
            repair_snippet: None,
        });
    }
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
    if let Err(v) = ast_type_c_layout(&layout_ctx, *ret, &rctx, rspan) {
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
    let before = st.violations.len();
    audit_export_params(st, fn_name, params);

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
            struct_layouts: &st.struct_metrics,
            opaque_structs: &st.opaque_structs,
            interner: st.interner,
            allow_lost_atom: false,
        };
        let rctx = format!("return type of `@export(\"c\")` `{fn_name}`");
        if ast_has_mixed_failure_atom(st.ast, *rt) {
            st.violations.push(FfiViolation::UnrepresentableType {
                span: rspan,
                context: rctx,
                reason: "unhandled failure atom(s) in raw `@export(\"c\")` return union; handle with `else` or export via `--c-library`".to_owned(),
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

fn audit_export_params(st: &mut UnitAuditState<'_>, fn_name: &str, params: &[Param]) {
    let layout_ctx = AstLayoutCtx {
        ast: st.ast,
        target: st.target,
        struct_layouts: &st.struct_metrics,
        opaque_structs: &st.opaque_structs,
        interner: st.interner,
        allow_lost_atom: false,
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
