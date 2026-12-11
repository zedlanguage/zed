//! Top-level iterative `O(V + E)` surface obligation collector, contract
//! validator, `callLocation` purity checker, and `@deprecated(use:)` analyzer
//! (`design/04-06 §1–§3`, `design/04-07 §1.1 & §4.3`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, Decl, DeclId, ExprId, Param, TypeId};

mod under_require;

use super::E_OBLIGATION_NON_BOOL;
use super::call_loc::check_call_locations;
use super::call_loc_hash::{peel_annots, sym_str};
use super::check_diag::Collector;
use super::deprecated::check_deprecated_uses;
use super::model::{
    AlgebraicClaimKind, CheckBuildPolicy, ObligationsReport, SurfaceObligationKind,
};
use super::nested_walk::{push_decl_expr_roots, waiver_for};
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
        inj_scratch: None,
    };

    let mut decl_work: Vec<DeclId> = top_decls.iter().rev().copied().collect();
    while let Some(decl_id) = decl_work.pop() {
        collect_decl_obligations(&mut col, decl_id, &mut decl_work);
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

fn collect_decl_obligations(col: &mut Collector<'_>, decl_id: DeclId, decl_work: &mut Vec<DeclId>) {
    let (annots, inner_id) = peel_annots(col.ast, decl_id);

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
        Some(Decl::Struct { name, .. }) => {
            let sname = sym_str(col.interner, *name).to_owned();
            collect_struct_law_obligations(col, inner_id, &sname, &annots);
            (sname, &[][..], None, None, true)
        }
        Some(Decl::UnitAnnot(annot)) if col.interner.resolve(annot.name) == Some("ensure") => {
            let ctx = DeclAnnotCtx {
                decl_name: "unit",
                params: &[],
                ret_ty: None,
                body_expr: None,
                is_struct: false,
                annots: std::slice::from_ref(annot),
            };
            dispatch_decl_annot(col, annot, 0, &ctx);
            return;
        }
        Some(Decl::Interface { .. } | Decl::Law { .. } | Decl::Proof { .. }) => {
            collect_spec_decl_obligations(col, inner_id, &annots, decl_work);
            return;
        }
        Some(Decl::Expr(e)) => ("expr".to_owned(), &[][..], None, Some(*e), false),
        Some(Decl::Bind { value, .. }) => ("bind".to_owned(), &[][..], None, Some(*value), false),
        Some(Decl::IndexedDef { name, value, .. }) => (
            sym_str(col.interner, *name).to_owned(),
            &[][..],
            None,
            Some(*value),
            false,
        ),
        Some(Decl::Push { value, .. }) => ("push".to_owned(), &[][..], None, Some(*value), false),
        _ => return,
    };

    let dctx = DeclAnnotCtx {
        decl_name: &decl_name,
        params,
        ret_ty,
        body_expr,
        is_struct,
        annots: &annots,
    };
    for (idx, annot) in annots.iter().enumerate() {
        dispatch_decl_annot(col, annot, idx, &dctx);
    }

    let mut roots = Vec::new();
    push_decl_expr_roots(col.ast, inner_id, &mut roots);
    roots.extend_from_slice(col.ast.decl_proofs(inner_id));
    let mut found_decls = Vec::new();
    for root in roots {
        col.collect_nested_expr(&decl_name, root, params, &mut found_decls);
    }
    decl_work.extend(found_decls.into_iter().rev());
}

struct DeclAnnotCtx<'a> {
    decl_name: &'a str,
    params: &'a [Param],
    ret_ty: Option<TypeId>,
    body_expr: Option<ExprId>,
    is_struct: bool,
    annots: &'a [Annot],
}

fn collect_struct_law_obligations(
    col: &mut Collector<'_>,
    inner_id: DeclId,
    sname: &str,
    annots: &[Annot],
) {
    let waiver = waiver_for(col.ast, col.interner, annots, "law");
    for law in col.ast.struct_laws(inner_id) {
        let lname = sym_str(col.interner, law.name);
        process_member(
            col,
            inner_id,
            &law.params,
            law.body,
            law.span,
            waiver,
            format!("{sname}::{lname}"),
        );
    }
}

fn process_member(
    col: &mut Collector<'_>,
    owner: DeclId,
    params: &[Param],
    body: ExprId,
    span: Span,
    waiver: Option<Span>,
    name: String,
) {
    use crate::contracts::members::{field_bound, law_params};
    if field_bound(col.ast, col.interner, owner, params, body).is_some() {
        // The record type carries this restriction at every construction and ascription.
        col.record_outcome(
            name,
            SurfaceObligationKind::Law,
            span,
            Some(body),
            waiver,
            SurfaceEvalOutcome::Proved(super::model::SurfaceGrade::Proved),
        );
    } else {
        col.process_prop(
            name,
            SurfaceObligationKind::Law,
            span,
            body,
            &law_params(col.ast, owner, params, body),
            waiver,
        );
    }
}

fn collect_spec_decl_obligations(
    col: &mut Collector<'_>,
    inner_id: DeclId,
    annots: &[Annot],
    decl_work: &mut Vec<DeclId>,
) {
    let waiver = waiver_for(col.ast, col.interner, annots, "law");
    match col.ast.decl(inner_id) {
        Some(Decl::Interface { name, members, .. }) => {
            let is_theory = annots
                .iter()
                .any(|a| col.interner.resolve(a.name) == Some("theory"));
            if is_theory {
                return;
            }
            let iname = sym_str(col.interner, *name).to_owned();
            for member in members {
                if let zed_syntax::ast::InterfaceMember::Law {
                    name: lname,
                    params,
                    body,
                    span,
                } = member
                {
                    let ln = sym_str(col.interner, *lname);
                    process_member(
                        col,
                        inner_id,
                        params,
                        *body,
                        *span,
                        waiver,
                        format!("{iname}::{ln}"),
                    );
                }
            }
        }
        Some(Decl::Law {
            name,
            params,
            body,
            proof,
            ..
        }) => {
            let lname = sym_str(col.interner, *name).to_owned();
            let span = col.ast.decl_span(inner_id).unwrap_or_else(Span::synthetic);
            let deferred_to_theories = proof.is_some_and(|p| {
                crate::theories_wire::expr_has_chain_or_reflect(col.ast, p, col.interner)
            });
            if !deferred_to_theories {
                col.process_prop(
                    format!("{lname}::law"),
                    SurfaceObligationKind::Law,
                    span,
                    *body,
                    params,
                    waiver,
                );
            }
            if let Some(p_expr) = proof {
                let mut found = Vec::new();
                col.collect_nested_expr(&lname, *p_expr, params, &mut found);
                decl_work.extend(found.into_iter().rev());
            }
        }
        Some(Decl::Proof {
            name, params, body, ..
        }) => {
            let pname = name
                .map_or("proof", |s| sym_str(col.interner, s))
                .to_owned();
            let mut found = Vec::new();
            col.collect_nested_expr(&pname, *body, params, &mut found);
            decl_work.extend(found.into_iter().rev());
        }
        _ => {}
    }
}

fn dispatch_law_annot(col: &mut Collector<'_>, annot: &Annot, idx: usize, ctx: &DeclAnnotCtx<'_>) {
    let waiver = waiver_for(col.ast, col.interner, ctx.annots, "law");
    if let Some(eid) = annot.args.first().and_then(|a| a.value) {
        col.process_prop(
            format!("{}::law#{idx}", ctx.decl_name),
            SurfaceObligationKind::Law,
            annot.span,
            eid,
            ctx.params,
            waiver,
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
            waiver,
        );
    }
}

fn dispatch_decl_annot(col: &mut Collector<'_>, annot: &Annot, idx: usize, ctx: &DeclAnnotCtx<'_>) {
    let aname = sym_str(col.interner, annot.name);
    match aname {
        "law" => dispatch_law_annot(col, annot, idx, ctx),
        "ensure" => {
            if let Some(eid) = crate::contracts::require::predicate(annot) {
                if under_require::proves(col.ast, col.interner, ctx.params, ctx.annots, eid) {
                    col.record_outcome(
                        format!("{}::ensure#{idx}", ctx.decl_name),
                        SurfaceObligationKind::Ensure,
                        annot.span,
                        Some(eid),
                        None,
                        SurfaceEvalOutcome::Proved(super::SurfaceGrade::Proved),
                    );
                    return;
                }
                let waiver = waiver_for(col.ast, col.interner, ctx.annots, "ensure");
                col.process_prop(
                    format!("{}::ensure#{idx}", ctx.decl_name),
                    SurfaceObligationKind::Ensure,
                    annot.span,
                    eid,
                    ctx.params,
                    waiver,
                );
            } else {
                col.diagnostics.push(DiagDoc::error(
                    E_OBLIGATION_NON_BOOL,
                    annot.span,
                    "an ensure clause requires one boolean predicate",
                ));
            }
        }
        "invariant" => {
            if let Some(eid) = annot.args.first().and_then(|a| a.value) {
                let kind = if ctx.is_struct {
                    SurfaceObligationKind::StructInvariant
                } else {
                    SurfaceObligationKind::LoopInvariant
                };
                let waiver = waiver_for(col.ast, col.interner, ctx.annots, "invariant");
                col.process_prop(
                    format!("{}::invariant#{idx}", ctx.decl_name),
                    kind,
                    annot.span,
                    eid,
                    ctx.params,
                    waiver,
                );
            }
        }
        "exhaustive" => {
            let outcome = ctx.body_expr.map_or(SurfaceEvalOutcome::Open, |b| {
                check_exhaustive_expr(col.ast, b)
            });
            let waiver = waiver_for(col.ast, col.interner, ctx.annots, "exhaustive");
            col.record_outcome(
                format!("{}::exhaustive#{idx}", ctx.decl_name),
                SurfaceObligationKind::Exhaustive,
                annot.span,
                ctx.body_expr,
                waiver,
                outcome,
            );
        }
        "associative" | "commutative" | "idempotent" => {
            if let Some(body) = ctx.body_expr {
                dispatch_algebraic_annot(col, aname, annot.span, body, ctx);
            }
        }
        "injective" | "bijective" => {
            if let Some(body) = ctx.body_expr {
                dispatch_injective_annot(col, aname, annot.span, body, ctx);
            }
        }
        _ => {}
    }
}

fn dispatch_injective_annot(
    col: &mut Collector<'_>,
    aname: &str,
    span: Span,
    body: ExprId,
    ctx: &DeclAnnotCtx<'_>,
) {
    let require_bijective = aname == "bijective";
    let claim = if require_bijective {
        AlgebraicClaimKind::Bijective
    } else {
        AlgebraicClaimKind::Injective
    };
    let (empty_resolved, arena) = &mut **col.inj_scratch.get_or_insert_with(|| {
        let empty_ast = AstArena::new();
        let resolved = zed_resolve::resolve_unit(
            &empty_ast,
            &[],
            col.interner,
            &zed_resolve::PreludeConfig::default(),
        );
        Box::new((resolved, zed_types::TypeArena::new()))
    });
    let outcome = match crate::witness::verify_ast_injective_claim_with(
        col.ast,
        ctx.params,
        body,
        col.interner,
        require_bijective,
        empty_resolved,
        arena,
    ) {
        crate::witness::BodyInjectiveVerdict::Proved => {
            SurfaceEvalOutcome::Proved(super::model::SurfaceGrade::Proved)
        }
        crate::witness::BodyInjectiveVerdict::Refuted { witness } => {
            SurfaceEvalOutcome::Refuted { witness }
        }
        crate::witness::BodyInjectiveVerdict::Unproved => SurfaceEvalOutcome::Open,
    };
    let waiver = waiver_for(col.ast, col.interner, ctx.annots, aname)
        .or_else(|| waiver_for(col.ast, col.interner, ctx.annots, "injective"));
    col.record_outcome(
        format!("{}::{}", ctx.decl_name, claim.as_str()),
        SurfaceObligationKind::AlgebraicClaim(claim),
        span,
        Some(body),
        waiver,
        outcome,
    );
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
    let waiver = waiver_for(col.ast, col.interner, ctx.annots, aname);
    col.record_outcome(
        format!("{}::@{aname}", ctx.decl_name),
        SurfaceObligationKind::AlgebraicClaim(claim),
        span,
        Some(body),
        waiver,
        outcome,
    );
}
