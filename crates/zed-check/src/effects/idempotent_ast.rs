//! Iterative unit-level AST inference for `idempotentWrite` (`design/05-09 §2`).
//!
//! Recognizes `@idempotent`, `@foreign(idempotentWrite: true)`,
//! `ResourceSpec::close`, built-in idempotent vs non-idempotent operations,
//! shadowed local functions/methods, loop-enclosed writes, and memoized
//! evaluation-order read-modify-write dependencies in strictly `O(|AST| + V + E)` time.

#![forbid(unsafe_code)]

mod walk;

use zed_ds::DenseMap;
use zed_hash::FastHashSet;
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
    declared_idempotent: FastHashSet<DefId>,
    defined_with_body: FastHashSet<DefId>,
    non_idemp_user_methods: FastHashSet<SymId>,
    idemp_user_methods: FastHashSet<SymId>,
    fn_entries: Vec<(DefId, Option<ExprId>, bool)>,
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

    let ctx = IdempBodyCtx {
        ast,
        resolved,
        effects,
        sets: &sets,
        interner,
    };
    let mut out = DenseMap::new();
    for &(def_id, body_opt, is_decl_idemp) in &sets.fn_entries {
        let eff = effects.def_effects(def_id);
        let summary = if !eff.writes_external {
            IdempotentWriteSummary::pure()
        } else if is_decl_idemp {
            IdempotentWriteSummary {
                writes_external: true,
                idempotent_write: true,
                reason: IdempotencyReason::ExplicitIdempotentContract,
            }
        } else if let Some(body) = body_opt {
            let inferred = analyze_body_ops(&ctx, body);
            if !inferred.writes_external {
                IdempotentWriteSummary::unknown_non_idempotent()
            } else {
                inferred
            }
        } else {
            IdempotentWriteSummary::non_idempotent("<extern>")
        };
        out.insert(def_id, summary);
    }
    out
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
        if is_idemp {
            sets.declared_idempotent.insert(def_id);
        }
        let body = match ast.decl(did) {
            Some(Decl::Function { body, .. }) => Some(*body),
            Some(Decl::Method { name, body, .. }) => {
                if !is_foreign {
                    if is_idemp {
                        sets.idemp_user_methods.insert(*name);
                    } else {
                        sets.non_idemp_user_methods.insert(*name);
                    }
                }
                Some(*body)
            }
            Some(Decl::Bind { value, .. }) => Some(*value),
            _ => None,
        };
        if !is_foreign && body.is_some() {
            sets.defined_with_body.insert(def_id);
        }
        sets.fn_entries.push((def_id, body, is_idemp));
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
    let (is_decl_idemp, is_local_body_fn) = match ctx.resolved.expr_resolution(callee) {
        Some(Resolution::Single(d)) => (
            ctx.sets.declared_idempotent.contains(d),
            ctx.sets.defined_with_body.contains(d),
        ),
        Some(Resolution::Overload(os) | Resolution::Ufcs { candidates: os, .. }) => {
            if let Some(view) = ctx.resolved.overload_set(*os) {
                (
                    !view.candidates.is_empty()
                        && view
                            .candidates
                            .iter()
                            .all(|d| ctx.sets.declared_idempotent.contains(d)),
                    view.candidates
                        .iter()
                        .any(|d| ctx.sets.defined_with_body.contains(d)),
                )
            } else {
                (false, false)
            }
        }
        _ => (false, false),
    };
    let is_idemp = state.loop_depth == 0
        && (is_decl_idemp
            || (!is_local_body_fn
                && is_builtin_idempotent_write_name(name)
                && !is_known_non_idempotent_write_name(name)));
    let mut node = if name == "close" && is_idemp {
        EffectOpNode::resource_close(0, None, span)
    } else {
        EffectOpNode::write(name, 0, None, is_idemp, span)
    };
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
    let port_id = match ctx.ast.expr(site.receiver) {
        Some(Expr::Name(s)) => u64::from(s.0),
        _ => 0,
    };
    let shadowed_non_idemp = ctx.sets.non_idemp_user_methods.contains(&site.method);
    let explicit_idemp = ctx.sets.idemp_user_methods.contains(&site.method) && !shadowed_non_idemp;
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

    let can_be_idemp = state.loop_depth == 0
        && !shadowed_non_idemp
        && (explicit_idemp || (!site.is_mut && is_builtin_idempotent_write_name(mname)));
    let mut node = if mname == "close" && can_be_idemp {
        EffectOpNode::resource_close(port_id, Some(port_id), span)
    } else {
        EffectOpNode::write(mname, port_id, None, can_be_idemp, span)
    };
    node.args_depend_on_prior_read = dep_read;
    ops.push(node);
}
