//! Top-level iterative `O(V + E)` surface obligation collector, contract
//! validator, `callLocation` purity checker, and `@deprecated(use:)` analyzer
//! (`design/04-06 §1–§3`, `design/04-07 §1.1 & §4.3`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, Decl, DeclId, ExprId, Param, TypeId};

use super::E_OBLIGATION_NON_BOOL;
use super::call_loc::check_call_locations;
use super::call_loc_hash::{peel_annots, sym_str};
use super::check_diag::Collector;
use super::deprecated::check_deprecated_uses;
use super::model::{
    AlgebraicClaimKind, CheckBuildPolicy, ObligationsReport, SurfaceObligationKind,
};
use super::surface_eval::{SurfaceEvalOutcome, check_algebraic_claim};
use super::surface_poly::{check_exhaustive_expr, type_name};

/// Runs the full surface obligation audit (`@ensure`, `@invariant`, `@exhaustive`,
/// `@law`, algebraic claims, diagnostic-only `callLocation`, and `@deprecated(use:)`)
/// under `policy` in strictly iterative `O(V + E)` time.
#[must_use]
pub fn check_unit_obligations(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
    source: Option<&str>,
    policy: CheckBuildPolicy,
) -> ObligationsReport {
    let mut col = Collector {
        ast,
        interner,
        policy,
        obligations: Vec::new(),
        diagnostics: Vec::new(),
    };

    for &decl_id in top_decls {
        collect_decl_obligations(&mut col, decl_id);
    }

    let call_loc = check_call_locations(ast, top_decls, interner);
    for v in &call_loc.violations {
        col.diagnostics.push(v.to_diag());
    }

    let deprecated_sites = check_deprecated_uses(ast, top_decls, interner, source);
    for site in &deprecated_sites {
        col.diagnostics.push(site.to_diag(interner));
    }

    ObligationsReport::new(
        col.obligations,
        call_loc.valid_uses,
        call_loc.violations,
        deprecated_sites,
        col.diagnostics,
    )
}

fn collect_decl_obligations(col: &mut Collector<'_>, decl_id: DeclId) {
    let (annots, inner_id) = peel_annots(col.ast, decl_id);
    let waiver_span = annots
        .iter()
        .find(|a| sym_str(col.interner, a.name) == "assume")
        .map(|a| a.span);

    let (decl_name, params, ret_ty, body_expr, is_struct) = match col.ast.decl(inner_id) {
        Some(Decl::Function {
            name,
            params,
            ret_ty,
            body,
            ..
        })
        | Some(Decl::Method {
            name,
            params,
            ret_ty,
            body,
            ..
        }) => (
            sym_str(col.interner, *name).to_owned(),
            params.as_slice(),
            *ret_ty,
            Some(*body),
            false,
        ),
        Some(Decl::Struct { name, .. }) => (
            sym_str(col.interner, *name).to_owned(),
            &[][..],
            None,
            None,
            true,
        ),
        Some(Decl::Expr(e)) => ("expr".to_owned(), &[][..], None, Some(*e), false),
        _ => return,
    };

    let dctx = DeclAnnotCtx {
        decl_name: &decl_name,
        params,
        ret_ty,
        body_expr,
        is_struct,
        waiver_span,
    };
    for (idx, annot) in annots.iter().enumerate() {
        dispatch_decl_annot(col, annot, idx, &dctx);
    }

    if let Some(body) = body_expr {
        col.collect_nested_expr(&decl_name, body, params);
    }
}

struct DeclAnnotCtx<'a> {
    decl_name: &'a str,
    params: &'a [Param],
    ret_ty: Option<TypeId>,
    body_expr: Option<ExprId>,
    is_struct: bool,
    waiver_span: Option<Span>,
}

fn dispatch_law_annot(col: &mut Collector<'_>, annot: &Annot, idx: usize, ctx: &DeclAnnotCtx<'_>) {
    if let Some(eid) = annot.args.first().and_then(|a| a.value) {
        col.process_prop(
            format!("{}::law#{idx}", ctx.decl_name),
            SurfaceObligationKind::Law,
            annot.span,
            eid,
            ctx.params,
            ctx.waiver_span,
        );
    } else if let Some(eid) = ctx.body_expr {
        if let Some(rt) = ctx.ret_ty
            && type_name(col.ast, rt, col.interner) != Some("bool")
        {
            col.diagnostics.push(DiagDoc::error(
                E_OBLIGATION_NON_BOOL,
                annot.span,
                format!(
                    "`@law` declaration `{}` must have exact `bool` return type.",
                    ctx.decl_name
                ),
            ));
            return;
        }
        col.process_prop(
            format!("{}::law#{idx}", ctx.decl_name),
            SurfaceObligationKind::Law,
            annot.span,
            eid,
            ctx.params,
            ctx.waiver_span,
        );
    }
}

fn dispatch_decl_annot(col: &mut Collector<'_>, annot: &Annot, idx: usize, ctx: &DeclAnnotCtx<'_>) {
    let aname = sym_str(col.interner, annot.name);
    match aname {
        "law" => dispatch_law_annot(col, annot, idx, ctx),
        "ensure" => {
            if let Some(eid) = annot.args.first().and_then(|a| a.value) {
                col.process_prop(
                    format!("{}::ensure#{idx}", ctx.decl_name),
                    SurfaceObligationKind::Ensure,
                    annot.span,
                    eid,
                    ctx.params,
                    ctx.waiver_span,
                );
            }
        }
        "invariant" => {
            if let Some(eid) = annot.args.first().and_then(|a| a.value) {
                let kind = if ctx.is_struct {
                    SurfaceObligationKind::StructInvariant
                } else {
                    SurfaceObligationKind::LoopInvariant
                };
                col.process_prop(
                    format!("{}::invariant#{idx}", ctx.decl_name),
                    kind,
                    annot.span,
                    eid,
                    ctx.params,
                    ctx.waiver_span,
                );
            }
        }
        "exhaustive" => {
            let outcome = ctx.body_expr.map_or(SurfaceEvalOutcome::Open, |b| {
                check_exhaustive_expr(col.ast, b)
            });
            col.record_outcome(
                format!("{}::exhaustive#{idx}", ctx.decl_name),
                SurfaceObligationKind::Exhaustive,
                annot.span,
                ctx.body_expr,
                ctx.waiver_span,
                outcome,
            );
        }
        "associative" | "commutative" | "idempotent" => {
            if let Some(body) = ctx.body_expr {
                dispatch_algebraic_annot(col, aname, annot.span, body, ctx);
            }
        }
        _ => {}
    }
}

fn dispatch_algebraic_annot(
    col: &mut Collector<'_>,
    aname: &str,
    span: Span,
    body: ExprId,
    ctx: &DeclAnnotCtx<'_>,
) {
    let claim = match aname {
        "associative" => AlgebraicClaimKind::Associative,
        "commutative" => AlgebraicClaimKind::Commutative,
        _ => AlgebraicClaimKind::Idempotent,
    };
    let outcome = check_algebraic_claim(claim, col.ast, ctx.params, ctx.ret_ty, body, col.interner);
    col.record_outcome(
        format!("{}::@{aname}", ctx.decl_name),
        SurfaceObligationKind::AlgebraicClaim(claim),
        span,
        Some(body),
        ctx.waiver_span,
        outcome,
    );
}
