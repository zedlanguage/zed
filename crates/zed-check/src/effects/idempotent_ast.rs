//! Iterative unit-level AST inference for `idempotentWrite` (`design/05-09 §2`).
//!
//! Verifies `@idempotent` and `@foreign(idempotentWrite: true)` declarations in
//! two linear passes, resolves calls and UFCS/overload sets fail-closed against
//! verified `DefId` sets, tracks loop-enclosed and indexed-family writes, and
//! detects read-modify-write dependencies and external-read argument
//! non-determinism in strictly `O(|AST| + V + E)` time.
//!
//! Note: `ResourceSpec::close` resolution requires receiver type information
//! unavailable in this untyped pass, so bare `close` calls fail closed unless
//! resolved exclusively to verified `@idempotent` / `@foreign(idempotentWrite: true)`
//! definitions.

#![forbid(unsafe_code)]

mod walk;

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, CallArg, Decl, DeclId, Expr, ExprId};

use self::walk::{WalkState, analyze_body_ops};
use super::EffectTable;
use super::idempotent::{EffectOpNode, IdempotencyReason, IdempotentWriteSummary};

/// Returns `true` iff `name` is a built-in idempotent write operation (`design/05-09 §2.1`).
#[must_use]
pub fn is_builtin_idempotent_write_name(name: &str) -> bool {
    matches!(
        name,
        "close"
            | "put"
            | "writeAtomic"
            | "mkdirAll"
            | "removeIfExists"
            | "upsert"
            | "patch"
            | "release"
    )
}

/// Returns `true` iff `name` is a known non-idempotent external write sink.
#[must_use]
pub fn is_known_non_idempotent_write_name(name: &str) -> bool {
    matches!(
        name,
        "append" | "send" | "debit" | "increment" | "print" | "println" | "eprint" | "eprintln"
    )
}

/// Parses `@idempotent` or `@foreign(idempotentWrite: true)` annotations on a declaration.
#[must_use]
pub fn has_idempotent_write_annot(ast: &AstArena, annots: &[Annot], interner: &Interner) -> bool {
    for annot in annots {
        match interner.resolve(annot.name) {
            Some("idempotent" | "idempotentWrite") => return true,
            Some("foreign") if foreign_args_mark_idempotent(ast, &annot.args, interner) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn foreign_args_mark_idempotent(ast: &AstArena, args: &[CallArg], interner: &Interner) -> bool {
    args.iter().any(|arg| {
        let is_lbl = arg
            .label
            .and_then(|s| interner.resolve(s))
            .is_some_and(|l| l == "idempotentWrite" || l == "idempotent");
        let is_true = arg
            .value
            .is_some_and(|v| matches!(ast.expr(v), Some(Expr::Bool(true))));
        is_lbl && is_true
    })
}

fn has_foreign_annot(annots: &[Annot], interner: &Interner) -> bool {
    annots
        .iter()
        .any(|a| interner.resolve(a.name) == Some("foreign"))
}

#[derive(Default)]
struct TopDeclSets {
    verified_idempotent: FastHashSet<DefId>,
    fn_entries: Vec<(DefId, Option<ExprId>, bool, bool)>,
}

/// Runs strictly iterative `O(|AST| + V + E)` unit-level `idempotentWrite`
/// inference over parsed and resolved top-level declarations, integrating with
/// [`EffectTable`].
#[must_use]
pub fn analyze_unit_idempotent_writes(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    effects: &EffectTable,
    interner: &Interner,
) -> DenseMap<DefId, IdempotentWriteSummary> {
    let mut sets = TopDeclSets::default();
    collect_top_decl_idempotency(ast, top_decls, resolved, interner, &mut sets);
    let failed_declared = verify_declared_bodies(ast, resolved, effects, interner, &mut sets);

    let ctx = IdempBodyCtx {
        ast,
        resolved,
        effects,
        sets: &sets,
        interner,
    };
    let mut out = DenseMap::new();
    for &(def_id, body_opt, is_decl_idemp, _is_foreign) in &sets.fn_entries {
        let eff = effects.def_effects(def_id);
        let summary = if !eff.writes_external {
            IdempotentWriteSummary::pure()
        } else if let Some(failed) = failed_declared.get(&def_id) {
            failed.clone()
        } else if is_decl_idemp && sets.verified_idempotent.contains(&def_id) {
            IdempotentWriteSummary {
                writes_external: true,
                idempotent_write: true,
                reason: IdempotencyReason::ExplicitIdempotentContract,
            }
        } else if let Some(body) = body_opt {
            infer_non_empty_write_body(&ctx, body)
        } else {
            IdempotentWriteSummary::non_idempotent("<extern>")
        };
        out.insert(def_id, summary);
    }
    out
}

fn infer_non_empty_write_body(ctx: &IdempBodyCtx<'_>, body: ExprId) -> IdempotentWriteSummary {
    let inferred = analyze_body_ops(ctx, body);
    if !inferred.writes_external {
        IdempotentWriteSummary::unknown_non_idempotent()
    } else {
        inferred
    }
}

fn verify_declared_bodies(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    effects: &EffectTable,
    interner: &Interner,
    sets: &mut TopDeclSets,
) -> FastHashMap<DefId, IdempotentWriteSummary> {
    let mut newly_verified = Vec::new();
    let mut failed_declared = FastHashMap::default();
    {
        let ctx = IdempBodyCtx {
            ast,
            resolved,
            effects,
            sets,
            interner,
        };
        for &(def_id, body_opt, is_decl_idemp, is_foreign) in &sets.fn_entries {
            if !is_decl_idemp || is_foreign {
                continue;
            }
            let Some(body) = body_opt else {
                continue;
            };
            if !effects.def_effects(def_id).writes_external {
                continue;
            }
            let inferred = infer_non_empty_write_body(&ctx, body);
            if inferred.idempotent_write {
                newly_verified.push(def_id);
            } else {
                failed_declared.insert(def_id, inferred);
            }
        }
    }
    sets.verified_idempotent.extend(newly_verified);
    failed_declared
}

fn collect_top_decl_idempotency(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    sets: &mut TopDeclSets,
) {
    for &raw_did in top_decls {
        let mut did = raw_did;
        let mut is_idemp = false;
        let mut is_foreign = false;
        while let Some(Decl::Annotated { annots, decl }) = ast.decl(did) {
            is_idemp |= has_idempotent_write_annot(ast, annots, interner);
            is_foreign |= has_foreign_annot(annots, interner);
            did = *decl;
        }
        let Some(def_id) = resolved
            .decl_def(did)
            .or_else(|| resolved.decl_def(raw_did))
        else {
            continue;
        };
        let body = match ast.decl(did) {
            Some(Decl::Function { body, .. } | Decl::Method { body, .. }) => Some(*body),
            Some(Decl::Bind { value, .. }) => Some(*value),
            _ => None,
        };
        if is_idemp && (is_foreign || body.is_none()) {
            sets.verified_idempotent.insert(def_id);
        }
        sets.fn_entries.push((def_id, body, is_idemp, is_foreign));
    }
}

struct IdempBodyCtx<'a> {
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    effects: &'a EffectTable,
    sets: &'a TopDeclSets,
    interner: &'a Interner,
}

struct MethodCallSite<'a> {
    call_eid: ExprId,
    receiver: ExprId,
    method: SymId,
    args: &'a [CallArg],
    is_mut: bool,
}

fn record_push_op(
    ctx: &IdempBodyCtx<'_>,
    port_sym: Option<SymId>,
    value: ExprId,
    span: Span,
    state: &WalkState,
    ops: &mut Vec<EffectOpNode>,
) {
    let name = port_sym
        .and_then(|s| ctx.interner.resolve(s))
        .unwrap_or("port")
        .to_owned();
    let port_id = port_sym.map_or(0, |s| u64::from(s.0));
    let mut node = EffectOpNode::write(name, port_id, None, false, span);
    node.args_depend_on_prior_read = state.tainted_exprs.contains(&value);
    ops.push(node);
}

fn resolution_all_verified(ctx: &IdempBodyCtx<'_>, eid: ExprId) -> bool {
    match ctx.resolved.expr_resolution(eid) {
        Some(Resolution::Single(d)) => ctx.sets.verified_idempotent.contains(d),
        Some(Resolution::Overload(os) | Resolution::Ufcs { candidates: os, .. }) => {
            ctx.resolved.overload_set(*os).is_some_and(|view| {
                !view.candidates.is_empty()
                    && view
                        .candidates
                        .iter()
                        .all(|d| ctx.sets.verified_idempotent.contains(d))
            })
        }
        _ => false,
    }
}

fn args_read_external(ctx: &IdempBodyCtx<'_>, args: &[CallArg]) -> bool {
    args.iter().any(|a| {
        a.value
            .is_some_and(|v| ctx.effects.expr_effects(v).reads_external)
    })
}

fn record_call_op(
    ctx: &IdempBodyCtx<'_>,
    call_eid: ExprId,
    callee: ExprId,
    args: &[CallArg],
    state: &WalkState,
    ops: &mut Vec<EffectOpNode>,
) {
    let span = ctx.ast.expr_span(call_eid).unwrap_or_else(Span::synthetic);
    let eff = ctx.effects.expr_effects(call_eid);
    if !eff.writes_external {
        if eff.reads_external {
            ops.push(EffectOpNode::read(
                "read",
                0,
                !ctx.effects.expr_reads_order_dependent_external(call_eid),
                span,
            ));
        }
        return;
    }
    let name = match ctx.ast.expr(callee) {
        Some(Expr::Name(s)) => ctx.interner.resolve(*s).unwrap_or("call"),
        _ => "call",
    };
    let is_idemp = state.loop_depth == 0 && resolution_all_verified(ctx, callee);
    let mut node = EffectOpNode::write(name, 0, None, is_idemp, span);
    node.args_deterministic = !args_read_external(ctx, args);
    node.args_depend_on_prior_read = args
        .iter()
        .any(|a| a.value.is_some_and(|v| state.tainted_exprs.contains(&v)));
    ops.push(node);
}

fn record_method_op(
    ctx: &IdempBodyCtx<'_>,
    site: MethodCallSite<'_>,
    state: &WalkState,
    ops: &mut Vec<EffectOpNode>,
) {
    let span = ctx
        .ast
        .expr_span(site.call_eid)
        .unwrap_or_else(Span::synthetic);
    let eff = ctx.effects.expr_effects(site.call_eid);
    let mname = ctx.interner.resolve(site.method).unwrap_or("method");
    // §2.4: receiver variable names never prove port disjointness.
    let port_id = 0;
    let dep_read = state.tainted_exprs.contains(&site.receiver)
        || site
            .args
            .iter()
            .any(|a| a.value.is_some_and(|v| state.tainted_exprs.contains(&v)));

    if !eff.writes_external
        && mname != "close"
        && !is_builtin_idempotent_write_name(mname)
        && !is_known_non_idempotent_write_name(mname)
    {
        if eff.reads_external {
            ops.push(EffectOpNode::read(
                mname,
                port_id,
                !ctx.effects
                    .expr_reads_order_dependent_external(site.call_eid),
                span,
            ));
        }
        return;
    }

    let can_be_idemp =
        state.loop_depth == 0 && !site.is_mut && resolution_all_verified(ctx, site.call_eid);
    let mut node = EffectOpNode::write(mname, port_id, None, can_be_idemp, span);
    node.args_deterministic = !(ctx.effects.expr_effects(site.receiver).reads_external
        || args_read_external(ctx, site.args));
    node.args_depend_on_prior_read = dep_read;
    ops.push(node);
}
