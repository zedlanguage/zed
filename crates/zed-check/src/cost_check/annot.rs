//! Parsing and validation of unit-level `@cost(#required);`, function `@cost(...)`,
//! `with cost(...)`, `@noalloc`, `@preallocated`, `@fused`, and `@stack(bytes: ...)`
//! annotations (`design/04-06 §6.1`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, CallArg, Decl, DeclId, Expr, ExprId, Stmt};

use super::annot_expr::eval_cost_expr;
use super::expr::{CostExpr, SizeVar};
use super::units::{detect_time_unit, extract_str_lit, parse_exact_byte_bound, render_expr_brief};
use super::{CostClaim, CostClaimKind, CostRefusal, MemoryContract};

/// All parsed cost & memory claims attached to one function declaration.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ParsedFnCostClaims {
    /// Declared work claim (`@cost(O/o/atMost(...))` or `with cost(...)`).
    pub work_claim: Option<CostClaim>,
    /// Declared critical-path depth claim (`@cost(depth: O/o/atMost(...))`).
    pub depth_claim: Option<CostClaim>,
    /// Optional explicit justification `reason: "..."` for super-linearithmic cost.
    pub super_linearithmic_reason: Option<String>,
    /// Declared memory/resource contract (`@noalloc`, `@preallocated`, `@fused`, `@stack`).
    pub memory_contract: MemoryContract,
    /// Span of the primary `@cost` annotation if present.
    pub cost_span: Option<Span>,
    /// `true` when an explicit work claim was attempted but failed to parse/validate.
    pub has_work_claim_error: bool,
}

/// Scans top-level declarations for unit-level `@cost(#required);` annotations.
pub(super) fn parse_unit_cost_required(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
    refusals: &mut Vec<CostRefusal>,
) -> bool {
    let mut required = false;
    for &did in top_decls {
        let Some(Decl::UnitAnnot(annot)) = ast.decl(did) else {
            continue;
        };
        if interner.resolve(annot.name) != Some("cost") {
            continue;
        }
        if annot.args.len() == 1
            && annot.args[0].label.is_none()
            && let Some(eid) = annot.args[0].value
            && let Some(Expr::Atom(sym)) = ast.expr(eid)
            && interner.resolve(*sym) == Some("required")
        {
            required = true;
        } else {
            refusals.push(CostRefusal::InvalidAnnot {
                span: annot.span,
                detail: "unit-level `@cost` only accepts `@cost(#required);`".to_owned(),
            });
        }
    }
    required
}

/// Maps parameter symbols and derived field paths into deterministic [`SizeVar`] slots.
#[derive(Default)]
pub(super) struct SizeScope {
    pub(super) param_names: Vec<SymId>,
    pub(super) param_idx: FastHashMap<SymId, u16>,
    pub(super) param_is_coll: FastHashMap<u16, bool>,
    pub(super) field_slots: FastHashMap<(u16, SymId), u16>,
    pub(super) local_aliases: FastHashMap<SymId, CostExpr>,
}

impl SizeScope {
    pub(super) fn intern_field_size(&mut self, param: u16, field: SymId) -> SizeVar {
        let next = u16::try_from(self.field_slots.len()).unwrap_or(u16::MAX);
        let slot = *self.field_slots.entry((param, field)).or_insert(next);
        SizeVar::FieldSize(param, slot)
    }
}

/// Parses all `@cost`, `@noalloc`, `@preallocated`, `@fused`, `@stack` annotations
/// plus any body-level `with cost(...)` modifier into [`ParsedFnCostClaims`].
pub(super) fn parse_fn_cost_claims(
    ast: &AstArena,
    interner: &Interner,
    annots: &[&Annot],
    body: ExprId,
    scope: &mut SizeScope,
    refusals: &mut Vec<CostRefusal>,
) -> ParsedFnCostClaims {
    let mut out = ParsedFnCostClaims::default();
    for annot in annots {
        match interner.resolve(annot.name).unwrap_or("") {
            "cost" => {
                out.cost_span.get_or_insert(annot.span);
                parse_cost_args(
                    ast,
                    interner,
                    &annot.args,
                    annot.span,
                    scope,
                    &mut out,
                    refusals,
                );
            }
            "noalloc" => out.memory_contract.noalloc = true,
            "fused" => out.memory_contract.fused = true,
            "preallocated" => parse_preallocated(ast, interner, annot, &mut out, refusals),
            "stack" => parse_stack(ast, interner, annot, &mut out, refusals),
            _ => {}
        }
    }
    if let Some(Expr::WithFacet { facet, args, .. }) = ast.expr(body)
        && interner.resolve(*facet) == Some("cost")
    {
        let sp = ast.expr_span(body).unwrap_or_else(Span::synthetic);
        out.cost_span.get_or_insert(sp);
        parse_cost_args(ast, interner, args, sp, scope, &mut out, refusals);
    }
    out
}

fn parse_preallocated(
    ast: &AstArena,
    interner: &Interner,
    annot: &Annot,
    out: &mut ParsedFnCostClaims,
    refusals: &mut Vec<CostRefusal>,
) {
    if annot.args.is_empty() {
        // Bare preallocation is enforced by the unit termination and memory analysis.
        return;
    }
    let Some(val_eid) = annot.args[0].value else {
        refusals.push(CostRefusal::InvalidAnnot {
            span: annot.span,
            detail: "`@preallocated` argument is missing a byte value".to_owned(),
        });
        return;
    };
    match parse_exact_byte_bound(ast, interner, val_eid, "preallocated", annot.span) {
        Ok(bytes) => out.memory_contract.preallocated_bytes = Some(bytes),
        Err(r) => refusals.push(r),
    }
}

fn parse_stack(
    ast: &AstArena,
    interner: &Interner,
    annot: &Annot,
    out: &mut ParsedFnCostClaims,
    refusals: &mut Vec<CostRefusal>,
) {
    let val_eid = annot.args.iter().find_map(|a| {
        let lbl = a.label.and_then(|s| interner.resolve(s));
        if matches!(lbl, None | Some("bytes")) {
            a.value
        } else {
            None
        }
    });
    let Some(eid) = val_eid else {
        refusals.push(CostRefusal::InvalidAnnot {
            span: annot.span,
            detail: "`@stack` requires `bytes: <expr>`".to_owned(),
        });
        return;
    };
    match parse_exact_byte_bound(ast, interner, eid, "stack", annot.span) {
        Ok(bytes) => out.memory_contract.stack_bytes_limit = Some(bytes),
        Err(r) => refusals.push(r),
    }
}

fn parse_cost_args(
    ast: &AstArena,
    interner: &Interner,
    args: &[CallArg],
    annot_span: Span,
    scope: &mut SizeScope,
    out: &mut ParsedFnCostClaims,
    refusals: &mut Vec<CostRefusal>,
) {
    if args.is_empty() {
        out.has_work_claim_error = true;
        refusals.push(CostRefusal::InvalidAnnot {
            span: annot_span,
            detail: "`@cost(...)` requires at least one bound claim".to_owned(),
        });
        return;
    }
    for arg in args {
        let label = arg.label.and_then(|s| interner.resolve(s));
        let Some(val_eid) = arg.value else {
            if matches!(label, None | Some("work")) {
                out.has_work_claim_error = true;
            }
            refusals.push(CostRefusal::InvalidAnnot {
                span: arg.span,
                detail: "`@cost` argument is missing a value".to_owned(),
            });
            continue;
        };
        match label {
            None | Some("work") => {
                if let Some(cl) =
                    parse_claim_expr(ast, interner, val_eid, arg.span, scope, refusals)
                {
                    out.work_claim = Some(cl);
                } else {
                    out.has_work_claim_error = true;
                }
            }
            Some("depth") => {
                if let Some(cl) =
                    parse_claim_expr(ast, interner, val_eid, arg.span, scope, refusals)
                {
                    out.depth_claim = Some(cl);
                }
            }
            Some("reason") => match extract_str_lit(ast, interner, val_eid) {
                Some(s) => out.super_linearithmic_reason = Some(s),
                None => refusals.push(CostRefusal::InvalidAnnot {
                    span: arg.span,
                    detail: "`@cost` `reason:` must be a string literal".to_owned(),
                }),
            },
            Some(other) => refusals.push(CostRefusal::InvalidAnnot {
                span: arg.span,
                detail: format!("unknown `@cost` parameter `{other}`"),
            }),
        }
    }
}

fn parse_claim_expr(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    span: Span,
    scope: &mut SizeScope,
    refusals: &mut Vec<CostRefusal>,
) -> Option<CostClaim> {
    if let Some((unit_str, u_span)) = detect_time_unit(ast, interner, eid) {
        let inner = extract_time_timeout_expr(ast, interner, eid);
        refusals.push(CostRefusal::TimeUnitInCost {
            span: u_span,
            unit: unit_str,
            repair_timeout: format!("@timeout({inner})"),
        });
        return None;
    }
    if let Some(Expr::Atom(sym)) = ast.expr(eid)
        && interner.resolve(*sym) == Some("unbounded")
    {
        refusals.push(CostRefusal::UnboundedClaim { span });
        return None;
    }
    if let Some(Expr::Block { stmts, tail }) = ast.expr(eid) {
        return parse_cost_block(ast, interner, stmts, *tail, span, scope, refusals);
    }
    parse_claim_call(ast, interner, eid, span, scope, refusals)
}

fn extract_time_timeout_expr(ast: &AstArena, interner: &Interner, eid: ExprId) -> String {
    if let Some(Expr::Call { callee, args }) = ast.expr(eid)
        && let Some(Expr::Name(sym)) = ast.expr(*callee)
        && matches!(
            interner.resolve(*sym),
            Some("O" | "o" | "atMost" | "Omega" | "Theta")
        )
        && let Some(inner) = args.first().and_then(|a| a.value)
    {
        return render_expr_brief(ast, interner, inner);
    }
    render_expr_brief(ast, interner, eid)
}

fn parse_cost_block(
    ast: &AstArena,
    interner: &Interner,
    stmts: &[zed_syntax::ast::StmtId],
    tail: Option<ExprId>,
    span: Span,
    scope: &mut SizeScope,
    refusals: &mut Vec<CostRefusal>,
) -> Option<CostClaim> {
    let mut saved: Vec<(SymId, Option<CostExpr>)> = Vec::new();
    for &sid in stmts {
        if let Some(Stmt::Bind { targets, value, .. }) = ast.stmt(sid)
            && let [zed_syntax::ast::BindTarget::Name(sym)] = targets.as_slice()
        {
            match eval_cost_expr(ast, interner, *value, scope, span) {
                Ok(ce) => {
                    let prev = scope.local_aliases.insert(*sym, ce);
                    saved.push((*sym, prev));
                }
                Err(r) => {
                    restore_aliases(scope, saved);
                    refusals.push(r);
                    return None;
                }
            }
        } else {
            restore_aliases(scope, saved);
            refusals.push(CostRefusal::InvalidAnnot {
                span,
                detail: "`@cost({ ... })` block only supports simple size bindings `n = expr;`"
                    .to_owned(),
            });
            return None;
        }
    }
    let res = match tail {
        Some(t) => parse_claim_expr(ast, interner, t, span, scope, refusals),
        None => {
            refusals.push(CostRefusal::InvalidAnnot {
                span,
                detail: "`@cost({ ... })` block must end with `O(...)`, `o(...)`, or `atMost(...)`"
                    .to_owned(),
            });
            None
        }
    };
    restore_aliases(scope, saved);
    res
}

fn restore_aliases(scope: &mut SizeScope, saved: Vec<(SymId, Option<CostExpr>)>) {
    for (sym, prev) in saved.into_iter().rev() {
        match prev {
            Some(old) => {
                scope.local_aliases.insert(sym, old);
            }
            None => {
                scope.local_aliases.remove(&sym);
            }
        }
    }
}

fn parse_claim_call(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    span: Span,
    scope: &mut SizeScope,
    refusals: &mut Vec<CostRefusal>,
) -> Option<CostClaim> {
    if let Some(Expr::Call { callee, args }) = ast.expr(eid)
        && let Some(Expr::Name(sym)) = ast.expr(*callee)
        && let Some(cname) = interner.resolve(*sym)
    {
        match cname {
            "O" | "o" | "atMost" => {
                if args.len() != 1 || args[0].value.is_none() {
                    refusals.push(CostRefusal::InvalidAnnot {
                        span,
                        detail: format!("`{cname}(...)` expects exactly one cost expression"),
                    });
                    return None;
                }
                let inner_eid = args[0].value.unwrap_or(eid);
                let kind = match cname {
                    "O" => CostClaimKind::BigO,
                    "o" => CostClaimKind::LittleO,
                    _ => CostClaimKind::AtMost,
                };
                return match eval_cost_expr(ast, interner, inner_eid, scope, span) {
                    Ok(bound) if bound.is_unbounded() => {
                        refusals.push(CostRefusal::UnboundedClaim { span });
                        None
                    }
                    Ok(bound) => Some(CostClaim { kind, bound }),
                    Err(r) => {
                        refusals.push(r);
                        None
                    }
                };
            }
            "Omega" | "Theta" => {
                let inner = match args.first().and_then(|a| a.value) {
                    Some(v) => render_expr_brief(ast, interner, v),
                    None => "_".to_owned(),
                };
                refusals.push(CostRefusal::LowerBoundRefused {
                    span,
                    found: cname.to_owned(),
                    repair_big_o: format!("O({inner})"),
                });
                return None;
            }
            _ => {}
        }
    }
    let rendered = render_expr_brief(ast, interner, eid);
    refusals.push(CostRefusal::BareCostExpr {
        span,
        rendered: rendered.clone(),
        repair_wrapped: format!("@cost(O({rendered}))"),
    });
    None
}
