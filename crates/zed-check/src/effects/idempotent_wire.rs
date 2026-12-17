//! End-to-end compile-time enforcement of `@idempotentWrite`, `retry`/`hedge`
//! idempotency contracts, and `@resource` (`ResourceSpec`) lifecycle declarations
//! (`R9-02c/perceus-resources-idemp`, `design/05-09 §§1–4`).
//!
//! Runs immediately after `idempotent_ast::analyze_unit_idempotent_writes` inside
//! `effects::infer_unit_effects` (covering both `check_unit` and
//! `compile_unit_interleaved` / `compile_source`), with an `O(1)` zero-allocation
//! fast path whenever a unit mentions none of `idempotentWrite`, `retry`, `hedge`,
//! or `resource`.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, CallArg, Decl, DeclId, Expr, ExprId, InterfaceMember, StructField,
};

use crate::env::TypeEnv;

use super::idempotent::IdempotentWriteSummary;
use super::idempotent_ops::{ResiliencePolicyKind, check_retry_or_hedge_idempotency};

/// Permanent diagnostic code: `@idempotentWrite` declaration or block performs a
/// non-idempotent external write (`design/05-09 §2.2`).
pub const E_IDEMPOTENT_WRITE_CONTRACT: &str = "E_IDEMPOTENT_WRITE_CONTRACT";

/// Permanent diagnostic code: `@resource` declaration omits required `close` hook
/// (`design/05-09 §1.1`).
pub const E_RESOURCE_MISSING_CLOSE: &str = "E_RESOURCE_MISSING_CLOSE";

/// Permanent diagnostic code: `@resource` `close` hook performs a non-idempotent
/// external write (`design/05-09 §1.1 Rule 1.3`).
pub const E_RESOURCE_NON_IDEMPOTENT_CLOSE: &str = "E_RESOURCE_NON_IDEMPOTENT_CLOSE";

/// Enforces `@idempotentWrite`, `retry`/`hedge`, and `@resource` contracts across
/// `top_decls` in strictly `O(|AST|)` iterative time (`O(1)` zero-alloc fast path
/// when none of those markers are interned).
pub(crate) fn check_unit_idempotent_contracts(
    env: &mut TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) {
    let idemp_sym = interner.get("idempotentWrite");
    let retry_sym = interner.get("retry");
    let hedge_sym = interner.get("hedge");
    let res_sym = interner.get("resource");
    if idemp_sym.is_none() && retry_sym.is_none() && hedge_sym.is_none() && res_sym.is_none() {
        return;
    }

    if let Some(id_sym) = idemp_sym {
        check_idempotent_write_decls(env, ast, top_decls, resolved, interner, id_sym);
    }
    if let Some(r_sym) = res_sym {
        check_resource_decls(env, ast, top_decls, resolved, interner, r_sym);
    }
    if idemp_sym.is_some() || retry_sym.is_some() || hedge_sym.is_some() {
        check_expr_idemp_and_resilience(
            env, ast, resolved, interner, idemp_sym, retry_sym, hedge_sym,
        );
    }
}

fn peel_annots(ast: &AstArena, mut id: DeclId) -> (Vec<&Annot>, DeclId) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(id) {
        annots.extend(a.iter());
        id = *decl;
    }
    (annots, id)
}

fn check_idempotent_write_decls(
    env: &mut TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    idemp_sym: SymId,
) {
    for &raw_id in top_decls {
        let (annots, inner_id) = peel_annots(ast, raw_id);
        let Some(annot) = annots.iter().copied().find(|a| a.name == idemp_sym) else {
            continue;
        };
        let is_foreign = annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some("foreign"));
        if is_foreign {
            continue;
        }
        let has_body = matches!(
            ast.decl(inner_id),
            Some(Decl::Function { .. } | Decl::Method { .. } | Decl::Bind { .. })
        );
        if !has_body {
            continue;
        }
        let Some(def_id) = (match resolved.decl_def(inner_id) {
            Some(id) => Some(id),
            None => resolved.decl_def(raw_id),
        }) else {
            continue;
        };
        let summary = env.effects.def_idempotency_summary(def_id).clone();
        if summary.writes_external && !summary.idempotent_write {
            let name = resolved
                .def(def_id)
                .and_then(|d| interner.resolve(d.name))
                .unwrap_or("_");
            env.push_diag(
                DiagDoc::error(
                    E_IDEMPOTENT_WRITE_CONTRACT,
                    annot.span,
                    format!(
                        "`@idempotentWrite` declaration `{name}` performs a non-idempotent external \
                            write ({:?})",
                        summary.reason
                    ),
                )
                .with_note(
                    "only pure operations or verified `idempotentWrite == true` writes without \
                        RMW/order conflicts are permitted inside `@idempotentWrite`",
                ),
            );
        }
    }
}

fn check_resource_decls(
    env: &mut TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    res_sym: SymId,
) {
    let (close_methods, close_method_defs) =
        collect_close_methods(ast, top_decls, resolved, interner);
    let mut resource_types: FastHashSet<SymId> = FastHashSet::default();
    for &raw_id in top_decls {
        let (annots, inner_id) = peel_annots(ast, raw_id);
        let Some(annot) = annots.iter().copied().find(|a| a.name == res_sym) else {
            continue;
        };
        check_single_resource_decl(
            env,
            ast,
            inner_id,
            annot.span,
            &close_methods,
            &mut resource_types,
            interner,
        );
    }
    for (recv, def_id, span) in close_method_defs {
        if !resource_types.contains(&recv) {
            continue;
        }
        let summary = env.effects.def_idempotency_summary(def_id).clone();
        if summary.writes_external && !summary.idempotent_write {
            let rname = interner.resolve(recv).unwrap_or("_");
            env.push_diag(DiagDoc::error(
                E_RESOURCE_NON_IDEMPOTENT_CLOSE,
                span,
                format!(
                    "`@resource` method `{rname}.close` must be idempotent ({:?})",
                    summary.reason
                ),
            ));
        }
    }
}

fn collect_close_methods(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) -> (FastHashSet<SymId>, Vec<(SymId, DefId, Span)>) {
    let mut close_methods = FastHashSet::default();
    let mut defs = Vec::new();
    for &raw_id in top_decls {
        let (_, inner_id) = peel_annots(ast, raw_id);
        if let Some(Decl::Method { receiver, name, .. }) = ast.decl(inner_id)
            && interner.resolve(*name) == Some("close")
        {
            close_methods.insert(*receiver);
            if let Some(def_id) = match resolved.decl_def(inner_id) {
                Some(id) => Some(id),
                None => resolved.decl_def(raw_id),
            } {
                let span = ast.decl_span(inner_id).unwrap_or_else(Span::synthetic);
                defs.push((*receiver, def_id, span));
            }
        }
    }
    (close_methods, defs)
}

fn check_single_resource_decl(
    env: &mut TypeEnv,
    ast: &AstArena,
    inner_id: DeclId,
    annot_span: Span,
    close_methods: &FastHashSet<SymId>,
    resource_types: &mut FastHashSet<SymId>,
    interner: &Interner,
) {
    match ast.decl(inner_id) {
        Some(Decl::Struct { name, fields, .. }) => {
            resource_types.insert(*name);
            let has_close = fields.iter().any(|f| {
                matches!(f, StructField::Typed { name: fnm, .. } if interner.resolve(*fnm) == Some("close"))
            });
            if !has_close && !close_methods.contains(name) {
                let sname = interner.resolve(*name).unwrap_or("_");
                env.push_diag(DiagDoc::error(
                    E_RESOURCE_MISSING_CLOSE,
                    annot_span,
                    format!(
                        "`@resource` struct `{sname}` must declare a `close` field or \
                            `{sname}.close()` method"
                    ),
                ));
            }
        }
        Some(Decl::Interface { name, members, .. }) => {
            resource_types.insert(*name);
            let has_close = members.iter().any(|m| {
                let InterfaceMember::Field { name: fnm, .. } = m else {
                    return false;
                };
                interner.resolve(*fnm) == Some("closed")
            });
            if !has_close && !close_methods.contains(name) {
                let iname = interner.resolve(*name).unwrap_or("_");
                env.push_diag(DiagDoc::error(
                    E_RESOURCE_MISSING_CLOSE,
                    annot_span,
                    format!("`@resource` interface `{iname}` must declare a `close` hook"),
                ));
            }
        }
        _ => {}
    }
}

fn check_expr_idemp_and_resilience(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    idemp_sym: Option<SymId>,
    retry_sym: Option<SymId>,
    hedge_sym: Option<SymId>,
) {
    for raw in 0..ast.expr_count() {
        let eid = ExprId(raw as u32);
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        let span = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        match expr {
            Expr::Annotated {
                annots,
                expr: inner,
            } => {
                if let Some(id_sym) = idemp_sym
                    && let Some(a) = annots.iter().find(|a| a.name == id_sym)
                {
                    let sum = expr_idempotency_summary(env, ast, *inner, resolved);
                    if sum.writes_external && !sum.idempotent_write {
                        env.push_diag(DiagDoc::error(
                            E_IDEMPOTENT_WRITE_CONTRACT,
                            a.span,
                            format!(
                                "`@idempotentWrite` expression performs a non-idempotent external \
                                    write ({:?})",
                                sum.reason
                            ),
                        ));
                    }
                }
            }
            Expr::Call { callee, args } => {
                let Some(Expr::Name(sym)) = ast.expr(*callee) else {
                    continue;
                };
                let policy = if Some(*sym) == retry_sym {
                    Some(ResiliencePolicyKind::Retry)
                } else if Some(*sym) == hedge_sym {
                    Some(ResiliencePolicyKind::Hedge)
                } else {
                    None
                };
                if let Some(kind) = policy {
                    check_resilience_call(env, ast, resolved, interner, kind, args, span);
                }
            }
            _ => {}
        }
    }
}

fn check_resilience_call(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    kind: ResiliencePolicyKind,
    args: &[CallArg],
    span: Span,
) {
    let has_key = args.iter().any(|a| {
        a.label
            .and_then(|s| interner.resolve(s))
            .is_some_and(|l| l == "key" || l == "idempotencyKey")
    });
    let Some(target) = args.first().and_then(|a| a.value) else {
        return;
    };
    let summary = expr_idempotency_summary(env, ast, target, resolved);
    let op_name = expr_op_label(ast, target, interner);
    if let Err(diag) = check_retry_or_hedge_idempotency(&summary, kind, has_key, op_name, span) {
        env.push_diag(*diag);
    }
}

fn expr_idempotency_summary(
    env: &TypeEnv,
    ast: &AstArena,
    mut eid: ExprId,
    resolved: &ResolvedUnit,
) -> IdempotentWriteSummary {
    loop {
        match ast.expr(eid) {
            Some(Expr::Annotated { expr, .. }) => eid = *expr,
            Some(Expr::Lambda { body, .. }) => eid = *body,
            Some(Expr::Block { stmts, tail }) if stmts.is_empty() => match tail {
                Some(t) => eid = *t,
                None => return IdempotentWriteSummary::pure(),
            },
            Some(Expr::Name(_)) => {
                if let Some(Resolution::Single(def_id)) = resolved.expr_resolution(eid) {
                    return env.effects.def_idempotency_summary(*def_id).clone();
                }
                return IdempotentWriteSummary::pure();
            }
            _ => {
                if !env.effects.expr_effects(eid).writes_external {
                    return IdempotentWriteSummary::pure();
                }
                if let Some(Expr::Call { callee, args }) = ast.expr(eid) {
                    let arg_impure = args.iter().any(|a| {
                        a.value.is_some_and(|v| {
                            let eff = env.effects.expr_effects(v);
                            eff.reads_external || eff.writes_external
                        })
                    });
                    if !arg_impure
                        && let Some(Resolution::Single(def_id)) = resolved.expr_resolution(*callee)
                    {
                        return env.effects.def_idempotency_summary(*def_id).clone();
                    }
                }
                return IdempotentWriteSummary::unknown_non_idempotent();
            }
        }
    }
}

fn expr_op_label<'a>(ast: &AstArena, eid: ExprId, interner: &'a Interner) -> &'a str {
    match ast.expr(eid) {
        Some(Expr::Call { callee, .. }) => match ast.expr(*callee) {
            Some(Expr::Name(s)) => interner.resolve(*s).unwrap_or("op"),
            _ => "op",
        },
        Some(Expr::Name(s)) => interner.resolve(*s).unwrap_or("op"),
        _ => "op",
    }
}
