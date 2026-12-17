//! Fail-closed validation of `@intrinsic("<id>")` declarations and
//! `@equivalent`-gated `target::has_intrinsic("<id>")` / `target::intrinsics`
//! queries (`R9-04b/target-intrinsics-rust`, `design/05-04 §5b.1 & §5b.5`,
//! `design/04-06 §6.2`).

#![forbid(unsafe_code)]

mod query_walk;

use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_resolve::ResolvedUnit;
use zed_syntax::ast::{Annot, AstArena, BinOp, CallArg, Decl, DeclId, Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode};
use zed_zir::{IntrinsicId, IntrinsicTy};

use crate::env::{TypeEnv, TypedUnit};
use crate::infer::CheckInputs;

use self::query_walk::walk_decl_target_queries;

/// Diagnostic code: user module outside compiler-trusted prelude/`libzed` wrote `@intrinsic(...)`.
pub const E_INTRINSIC_RESTRICTED: &str = "E_INTRINSIC_RESTRICTED";
/// Diagnostic code: unknown `@intrinsic("<id>")` identifier, external declaration, or type signature mismatch.
pub const E_INTRINSIC_SIGNATURE_MISMATCH: &str = "E_INTRINSIC_SIGNATURE_MISMATCH";
/// Diagnostic code: `target::has_intrinsic(...)` / `target::intrinsics` queried outside `@equivalent`.
pub const E_TARGET_QUERY_REQUIRES_EQUIVALENT: &str = "E_TARGET_QUERY_REQUIRES_EQUIVALENT";

/// Authority configuration for [`check_unit_intrinsics`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IntrinsicCheckConfig {
    /// When `true`, all `@intrinsic(...)` declarations in the unit are trusted
    /// (used for compiler-embedded prelude and `libzed` units).
    pub allow_intrinsic_decls: bool,
    /// Optional byte offset at which compiler-linked embedded prelude text begins
    /// inside a prepared source buffer (`span.start >= offset` is trusted).
    pub trusted_prelude_start: Option<u32>,
}

/// Decodes a double-quoted Zed string literal token into its raw unquoted content.
#[must_use]
pub fn unquote_string_lit(raw: &str) -> Option<&str> {
    let inner = raw.strip_prefix('"')?.strip_suffix('"')?;
    (!inner.contains('\\')).then_some(inner)
}

/// Returns `true` iff `callee` is the `target::has_intrinsic` facet read.
#[must_use]
pub fn is_target_has_intrinsic_callee(ast: &AstArena, interner: &Interner, callee: ExprId) -> bool {
    matches!(
        ast.expr(callee),
        Some(Expr::ReadFacet { receiver, facet })
            if interner.resolve(*facet) == Some("has_intrinsic")
                && matches!(ast.expr(*receiver), Some(Expr::Name(sym)) if interner.resolve(*sym) == Some("target"))
    )
}

/// Returns `true` iff `expr_id` is the `target::intrinsics` facet read.
#[must_use]
pub fn is_target_intrinsics_expr(ast: &AstArena, interner: &Interner, expr_id: ExprId) -> bool {
    matches!(
        ast.expr(expr_id),
        Some(Expr::ReadFacet { receiver, facet })
            if interner.resolve(*facet) == Some("intrinsics")
                && matches!(ast.expr(*receiver), Some(Expr::Name(sym)) if interner.resolve(*sym) == Some("target"))
    )
}

fn parse_intrinsic_id_arg(
    ast: &AstArena,
    interner: &Interner,
    args: &[CallArg],
    label: &str,
) -> Result<IntrinsicId, String> {
    let [arg] = args else {
        return Err(format!(
            "`{label}` expects exactly 1 canonical string literal argument, found {}",
            args.len()
        ));
    };
    let Some(Expr::String(sym)) = arg.value.and_then(|eid| ast.expr(eid)) else {
        return Err(format!("`{label}` argument must be a string literal"));
    };
    let raw = interner.resolve_or_empty(*sym);
    let id_str = unquote_string_lit(raw).unwrap_or(raw);
    IntrinsicId::from_canonical(id_str)
        .ok_or_else(|| format!("unknown canonical `{label}` identifier `{id_str}`"))
}

/// Parses a `target::has_intrinsic("<id>")` call expression, returning `None` if
/// `callee` is not `target::has_intrinsic`.
#[must_use]
pub fn parse_target_has_intrinsic_call(
    ast: &AstArena,
    interner: &Interner,
    callee: ExprId,
    args: &[CallArg],
) -> Option<Result<IntrinsicId, String>> {
    if !is_target_has_intrinsic_callee(ast, interner, callee) {
        return None;
    }
    Some(parse_intrinsic_id_arg(
        ast,
        interner,
        args,
        "target::has_intrinsic",
    ))
}

/// Iteratively returns `true` iff `expr_id` is a boolean/scrutinee expression
/// querying `target::has_intrinsic(...)` or `target::intrinsics` (`design/04-06 §6.2`).
#[must_use]
pub fn is_target_intrinsic_cond_expr(ast: &AstArena, interner: &Interner, expr_id: ExprId) -> bool {
    let mut stack = vec![expr_id];
    let mut saw_query = false;
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            return false;
        };
        match expr {
            Expr::Call { callee, .. } if is_target_has_intrinsic_callee(ast, interner, *callee) => {
                saw_query = true;
            }
            Expr::ReadFacet { .. } if is_target_intrinsics_expr(ast, interner, eid) => {
                saw_query = true;
            }
            Expr::Unary {
                op: zed_syntax::ast::UnaryOp::Not,
                operand,
            } => stack.push(*operand),
            Expr::Binary {
                op: BinOp::And | BinOp::Or,
                lhs,
                rhs,
            } => {
                stack.push(*lhs);
                stack.push(*rhs);
            }
            Expr::Bool(_) => {}
            _ => return false,
        }
    }
    saw_query
}

/// Finds an `@intrinsic(...)` annotation wrapping `raw_decl`, if any.
#[must_use]
pub fn extract_decl_intrinsic_annot<'a>(
    ast: &'a AstArena,
    interner: &Interner,
    mut raw_decl: DeclId,
) -> Option<&'a Annot> {
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(raw_decl) {
        if let Some(a) = annots
            .iter()
            .find(|a| interner.resolve(a.name) == Some("intrinsic"))
        {
            return Some(a);
        }
        raw_decl = *decl;
    }
    None
}

/// Returns `true` iff `raw_decl` carries a `@cryptosafe` annotation.
#[must_use]
pub fn decl_has_cryptosafe_annot(
    ast: &AstArena,
    interner: &Interner,
    mut raw_decl: DeclId,
) -> bool {
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(raw_decl) {
        if annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some("cryptosafe"))
        {
            return true;
        }
        raw_decl = *decl;
    }
    false
}

/// Parses the canonical [`IntrinsicId`] argument from an `@intrinsic("<id>")` annotation.
pub fn parse_intrinsic_annot_id(
    ast: &AstArena,
    interner: &Interner,
    annot: &Annot,
) -> Result<IntrinsicId, String> {
    parse_intrinsic_id_arg(ast, interner, &annot.args, "@intrinsic")
}

fn type_matches_intrinsic_ty(arena: &TypeArena, tid: TypeId, want: IntrinsicTy) -> bool {
    matches!(
        (arena.get(tid), want),
        (Some(TypeNode::Int(_)), IntrinsicTy::Int)
            | (
                Some(TypeNode::Float(zed_types::FloatDomain::F64(_))),
                IntrinsicTy::F64
            )
            | (
                Some(TypeNode::Bool | TypeNode::BoolLit(_)),
                IntrinsicTy::Bool
            )
            | (Some(TypeNode::Bytes), IntrinsicTy::Bytes)
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "intrinsic declaration validator threads AST, resolution, type lookup, interner, config, and diagnostic sink"
)]
fn check_intrinsic_decl(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    arena: &TypeArena,
    fn_sig_lookup: &dyn Fn(zed_resolve::DefId) -> Option<(Vec<TypeId>, TypeId)>,
    interner: &Interner,
    raw_decl: DeclId,
    annot: &Annot,
    config: IntrinsicCheckConfig,
    diags: &mut Vec<DiagDoc>,
) {
    let decl_span = ast.decl_span(raw_decl).unwrap_or(annot.span);
    let trusted = config.allow_intrinsic_decls
        || config
            .trusted_prelude_start
            .is_some_and(|off| annot.span.start.0 >= off && decl_span.start.0 >= off);
    if !trusted {
        diags.push(DiagDoc::error(
            E_INTRINSIC_RESTRICTED,
            annot.span,
            "`@intrinsic(...)` is restricted to compiler-trusted prelude and `libzed` units",
        ));
        return;
    }
    let id = match parse_intrinsic_annot_id(ast, interner, annot) {
        Ok(id) => id,
        Err(msg) => {
            diags.push(DiagDoc::error(
                E_INTRINSIC_SIGNATURE_MISMATCH,
                annot.span,
                msg,
            ));
            return;
        }
    };
    let mut inner = raw_decl;
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(inner) {
        inner = *decl;
    }
    if !matches!(ast.decl(inner), Some(Decl::Function { .. })) {
        diags.push(DiagDoc::error(
            E_INTRINSIC_SIGNATURE_MISMATCH,
            decl_span,
            "`@intrinsic` requires a function declaration with a complete pure-Zed fallback body",
        ));
        return;
    }
    let Some(def_id) = resolved.decl_def(inner) else {
        return;
    };
    let Some((param_tys, ret_ty)) = fn_sig_lookup(def_id) else {
        return;
    };
    let sig = id.signature();
    let params_ok = param_tys.len() == sig.params.len()
        && param_tys
            .iter()
            .zip(sig.params.iter())
            .all(|(&pt, &want)| type_matches_intrinsic_ty(arena, pt, want));
    let ret_ok = type_matches_intrinsic_ty(arena, ret_ty, sig.ret);
    if !params_ok || !ret_ok {
        diags.push(DiagDoc::error(
            E_INTRINSIC_SIGNATURE_MISMATCH,
            decl_span,
            format!(
                "function signature does not match canonical `@intrinsic(\"{}\")` contract ({:?} -> {:?})",
                id.canonical_name(),
                sig.params,
                sig.ret
            ),
        ));
    }
}

fn collect_unit_intrinsic_diags(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    arena: &TypeArena,
    sig_lookup: &dyn Fn(zed_resolve::DefId) -> Option<(Vec<TypeId>, TypeId)>,
    interner: &Interner,
    config: IntrinsicCheckConfig,
) -> Vec<DiagDoc> {
    let mut diags = Vec::new();
    for &raw_decl in top_decls {
        if let Some(annot) = extract_decl_intrinsic_annot(ast, interner, raw_decl) {
            check_intrinsic_decl(
                ast, resolved, arena, sig_lookup, interner, raw_decl, annot, config, &mut diags,
            );
        }
        walk_decl_target_queries(ast, interner, raw_decl, &mut diags);
    }
    diags
}

/// Validates all `@intrinsic(...)` declarations and `target::has_intrinsic` /
/// `target::intrinsics` queries across `top_decls`, returning structured diagnostics.
#[must_use]
pub fn check_unit_intrinsics(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    config: IntrinsicCheckConfig,
) -> Vec<DiagDoc> {
    let sig_lookup = |def_id: zed_resolve::DefId| -> Option<(Vec<TypeId>, TypeId)> {
        let fty = typed.def_types.get(def_id).copied()?;
        match typed.arena.get(fty) {
            Some(TypeNode::Fn { params, ret }) => Some((params.to_vec(), *ret)),
            _ => None,
        }
    };
    collect_unit_intrinsic_diags(
        ast,
        top_decls,
        resolved,
        &typed.arena,
        &sig_lookup,
        interner,
        config,
    )
}

/// Runs [`check_unit_intrinsics`] directly against a live [`TypeEnv`], pushing
/// any `E_INTRINSIC_*` / `E_TARGET_QUERY_REQUIRES_EQUIVALENT` diagnostics into `env`.
pub fn check_unit_intrinsics_into_env(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
    config: IntrinsicCheckConfig,
) {
    let sig_lookup = |def_id: zed_resolve::DefId| -> Option<(Vec<TypeId>, TypeId)> {
        env.fn_sigs
            .get(&def_id)
            .map(|s| (s.params.iter().map(|p| p.ty).collect(), s.ret_ty))
    };
    let diags = collect_unit_intrinsic_diags(
        inputs.ast,
        top_decls,
        inputs.resolved,
        &env.arena,
        &sig_lookup,
        inputs.interner,
        config,
    );
    for diag in diags {
        env.push_diag(diag);
    }
}
