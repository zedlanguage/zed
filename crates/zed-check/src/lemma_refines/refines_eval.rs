//! Relational `@refines(spec_fn, by: eps[, rel: rel_eps])` parsing, validation,
//! `@approx` budget consistency, and deterministic reference-oracle certification.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, CallArg, Decl, DeclId, Expr, ExprId, Param};

use crate::TypedUnit;
use crate::approx::{ApproxAnnotSpec, ToleranceValue, classify_tolerance, parse_approx_args};
use crate::intrinsics::decl_has_cryptosafe_annot;

use super::num_eval::{base_type_name, certify_relational_bound};
use super::{
    E_REFINES_BUDGET_CONFLICT, E_REFINES_IN_CRYPTOSAFE, E_REFINES_INVALID_ARGS,
    E_REFINES_INVALID_TOLERANCE, E_REFINES_PLACEMENT, E_REFINES_SELF_REF,
    E_REFINES_SIGNATURE_MISMATCH, E_REFINES_SPEC_NOT_STRICT, E_REFINES_UNKNOWN_SPEC,
    LemmaRefinesReport, RefinesSpec, collect_top_fn_map,
};

/// Checks all `@refines(...)` annotations across top-level declarations.
pub(super) fn check_unit_refines(
    ast: &AstArena,
    top_decls: &[DeclId],
    _typed: &TypedUnit,
    interner: &Interner,
    report: &mut LemmaRefinesReport,
) {
    let fn_map = collect_top_fn_map(ast, top_decls);
    for &did in top_decls {
        let Some(Decl::Annotated { annots, decl }) = ast.decl(did) else {
            continue;
        };
        let has_refines = annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some("refines"));
        if !has_refines {
            continue;
        }
        let Some((fast_name, fast_params, fast_body)) = unwrap_fn_decl(ast, *decl) else {
            for a in annots
                .iter()
                .filter(|a| interner.resolve(a.name) == Some("refines"))
            {
                err(
                    &mut report.diags,
                    E_REFINES_PLACEMENT,
                    a.span,
                    "`@refines` is only valid on function or method declarations",
                );
            }
            continue;
        };
        let is_crypto = decl_has_cryptosafe_annot(ast, interner, did);
        let approx_spec = extract_decl_approx(ast, interner, annots);
        for a in annots
            .iter()
            .filter(|a| interner.resolve(a.name) == Some("refines"))
        {
            check_single_refines(
                ast,
                interner,
                &fn_map,
                a,
                fast_name,
                fast_params,
                fast_body,
                is_crypto,
                approx_spec.as_ref(),
                report,
            );
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal AST check threads arena, interner, and report"
)]
fn check_single_refines(
    ast: &AstArena,
    interner: &Interner,
    fn_map: &FastHashMap<SymId, DeclId>,
    annot: &Annot,
    fast_name: SymId,
    fast_params: &[Param],
    fast_body: ExprId,
    is_crypto: bool,
    approx_spec: Option<&ApproxAnnotSpec>,
    report: &mut LemmaRefinesReport,
) {
    if is_crypto {
        err(
            &mut report.diags,
            E_REFINES_IN_CRYPTOSAFE,
            annot.span,
            "`@refines` is forbidden inside a `@cryptosafe` scope",
        );
        return;
    }
    let Some(spec) = parse_refines_args(ast, interner, annot, fast_name, &mut report.diags) else {
        return;
    };
    let Some((spec_params, spec_body)) = validate_refines_target(
        ast,
        interner,
        fn_map,
        &spec,
        fast_name,
        fast_params,
        approx_spec,
        &mut report.diags,
    ) else {
        return;
    };
    certify_relational_bound(
        ast,
        interner,
        spec,
        fast_params,
        fast_body,
        spec_params,
        spec_body,
        report,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal AST check threads arena, interner, and report"
)]
fn validate_refines_target<'a>(
    ast: &'a AstArena,
    interner: &Interner,
    fn_map: &FastHashMap<SymId, DeclId>,
    spec: &RefinesSpec,
    fast_name: SymId,
    fast_params: &[Param],
    approx_spec: Option<&ApproxAnnotSpec>,
    diags: &mut Vec<DiagDoc>,
) -> Option<(&'a [Param], ExprId)> {
    if spec.spec_fn == fast_name {
        err(
            diags,
            E_REFINES_SELF_REF,
            spec.span,
            "`@refines` target cannot refer to the function itself",
        );
        return None;
    }
    let Some(&spec_decl_id) = fn_map.get(&spec.spec_fn) else {
        let sname = interner.resolve_or_empty(spec.spec_fn);
        err(
            diags,
            E_REFINES_UNKNOWN_SPEC,
            spec.span,
            format!("`@refines` spec function `{sname}` not found in this unit"),
        );
        return None;
    };
    if decl_has_annot(ast, interner, spec_decl_id, "approx") {
        let sname = interner.resolve_or_empty(spec.spec_fn);
        err(
            diags,
            E_REFINES_SPEC_NOT_STRICT,
            spec.span,
            format!(
                "`@refines` reference spec `{sname}` must be strict IEEE (cannot be `@approx`)"
            ),
        );
        return None;
    }
    let (_, spec_params, spec_body) = unwrap_fn_decl(ast, spec_decl_id)?;
    if !signatures_compatible(ast, interner, fast_params, spec_params) {
        err(
            diags,
            E_REFINES_SIGNATURE_MISMATCH,
            spec.span,
            "`@refines` fast kernel and reference spec must have matching parameter arity and numeric types",
        );
        return None;
    }
    if let Some(ap) = approx_spec
        && let Some(ap_abs) = &ap.abs_err
        && *ap_abs > spec.abs_tol
    {
        err(
            diags,
            E_REFINES_BUDGET_CONFLICT,
            spec.span,
            "`@approx` absolute error budget exceeds `@refines(..., by: eps)` tolerance",
        );
        return None;
    }
    Some((spec_params, spec_body))
}

#[derive(Default)]
struct ParsedRefinesArgs {
    spec_fn: Option<SymId>,
    abs_tol: Option<Rat>,
    rel_tol: Option<Rat>,
}

/// Parses `@refines(spec_fn, by: eps[, rel: rel_eps])` or `@refines(spec: spec_fn, by: eps)`.
fn parse_refines_args(
    ast: &AstArena,
    interner: &Interner,
    annot: &Annot,
    fast_fn: SymId,
    diags: &mut Vec<DiagDoc>,
) -> Option<RefinesSpec> {
    let mut acc = ParsedRefinesArgs::default();
    let mut ok = true;
    for arg in &annot.args {
        if !apply_refines_arg(ast, interner, arg, &mut acc, diags) {
            ok = false;
        }
    }
    let (Some(spec_fn), Some(abs_tol)) = (acc.spec_fn, acc.abs_tol) else {
        if ok {
            err(
                diags,
                E_REFINES_INVALID_ARGS,
                annot.span,
                "`@refines` requires both a spec function and `by: <eps>` tolerance",
            );
        }
        return None;
    };
    ok.then_some(RefinesSpec {
        fast_fn,
        spec_fn,
        abs_tol,
        rel_tol: acc.rel_tol,
        span: annot.span,
    })
}

fn apply_refines_arg(
    ast: &AstArena,
    interner: &Interner,
    arg: &CallArg,
    acc: &mut ParsedRefinesArgs,
    diags: &mut Vec<DiagDoc>,
) -> bool {
    let label = arg.label.and_then(|s| interner.resolve(s));
    let Some(val) = arg.value else {
        err(
            diags,
            E_REFINES_INVALID_ARGS,
            arg.span,
            "`@refines` argument requires a value",
        );
        return false;
    };
    match label {
        None | Some("spec") => {
            if acc.spec_fn.is_some() {
                err(
                    diags,
                    E_REFINES_INVALID_ARGS,
                    arg.span,
                    "duplicate reference spec argument in `@refines`",
                );
                return false;
            }
            if let Some(Expr::Name(sym)) = ast.expr(val) {
                acc.spec_fn = Some(*sym);
                true
            } else {
                err(
                    diags,
                    E_REFINES_INVALID_ARGS,
                    arg.span,
                    "`@refines` spec target must be a function identifier",
                );
                false
            }
        }
        Some("by") => parse_tol_slot(ast, interner, val, arg.span, &mut acc.abs_tol, "by", diags),
        Some("rel") => parse_tol_slot(ast, interner, val, arg.span, &mut acc.rel_tol, "rel", diags),
        Some(other) => {
            err(
                diags,
                E_REFINES_INVALID_ARGS,
                arg.span,
                format!("unknown `@refines` parameter `{other}` (expected `spec`, `by`, `rel`)"),
            );
            false
        }
    }
}

fn parse_tol_slot(
    ast: &AstArena,
    interner: &Interner,
    val: ExprId,
    span: Span,
    slot: &mut Option<Rat>,
    label: &str,
    diags: &mut Vec<DiagDoc>,
) -> bool {
    if slot.is_some() {
        err(
            diags,
            E_REFINES_INVALID_ARGS,
            span,
            format!("duplicate `{label}:` tolerance in `@refines`"),
        );
        return false;
    }
    let Some(r) = parse_nonneg_tol(ast, interner, val, span, diags) else {
        return false;
    };
    *slot = Some(r);
    true
}

fn parse_nonneg_tol(
    ast: &AstArena,
    interner: &Interner,
    val: ExprId,
    span: Span,
    diags: &mut Vec<DiagDoc>,
) -> Option<Rat> {
    match classify_tolerance(ast, interner, val) {
        ToleranceValue::Finite(r) if !r.is_negative() => Some(r),
        ToleranceValue::Finite(_) | ToleranceValue::Underflow { negative: true } => {
            err(
                diags,
                E_REFINES_INVALID_TOLERANCE,
                span,
                "`@refines` tolerance must be non-negative",
            );
            None
        }
        ToleranceValue::Underflow { negative: false } => Some(Rat::from_int(Int::from(0))),
        ToleranceValue::Infinite { .. } | ToleranceValue::NaN => {
            err(
                diags,
                E_REFINES_INVALID_TOLERANCE,
                span,
                "`@refines` tolerance must be finite (not NaN or Inf)",
            );
            None
        }
        ToleranceValue::NonConst => {
            err(
                diags,
                E_REFINES_INVALID_TOLERANCE,
                span,
                "`@refines` tolerance must be a compile-time numeric constant",
            );
            None
        }
    }
}

fn unwrap_fn_decl(ast: &AstArena, mut did: DeclId) -> Option<(SymId, &[Param], ExprId)> {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
        did = *decl;
    }
    match ast.decl(did)? {
        Decl::Function {
            name, params, body, ..
        }
        | Decl::Method {
            name, params, body, ..
        } => Some((*name, params.as_slice(), *body)),
        _ => None,
    }
}

fn decl_has_annot(ast: &AstArena, interner: &Interner, did: DeclId, target: &str) -> bool {
    let mut cur = did;
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(cur) {
        if annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some(target))
        {
            return true;
        }
        cur = *decl;
    }
    false
}

fn extract_decl_approx(
    ast: &AstArena,
    interner: &Interner,
    annots: &[Annot],
) -> Option<ApproxAnnotSpec> {
    for a in annots {
        if interner.resolve(a.name) == Some("approx")
            && let (Some(spec), _) = parse_approx_args(ast, interner, a)
        {
            return Some(spec);
        }
    }
    None
}

fn signatures_compatible(
    ast: &AstArena,
    interner: &Interner,
    fast_params: &[Param],
    spec_params: &[Param],
) -> bool {
    if fast_params.len() != spec_params.len() {
        return false;
    }
    fast_params.iter().zip(spec_params).all(|(fp, sp)| {
        let fn_ty = fp.ty.and_then(|t| base_type_name(ast, t, interner));
        let sp_ty = sp.ty.and_then(|t| base_type_name(ast, t, interner));
        fn_ty == sp_ty
    })
}

fn err(diags: &mut Vec<DiagDoc>, code: &'static str, span: Span, msg: impl Into<String>) {
    diags.push(DiagDoc::error(code, span, msg));
}
