//! Direct live-path effect/fact extraction, `zed-check::effects` parity
//! fallbacks, and constant pattern matching helpers for [`super::eval`].

#![forbid(unsafe_code)]

use zed_check::effects::{ExternalEffects, FactSummary};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, Resolution};
use zed_syntax::ast::{
    AstArena, CallArg, Decl, DeclId, Expr, ExprId, Pat, PatId, PushTarget, UnaryOp,
};
use zed_zir::ConstVal;

use crate::ast_walk::push_expr_children;
use crate::eval_ops::{apply_unary, const_surface_eq, parse_int_const};
use crate::spec::crypto::annots_has;
use crate::spec::eval::{CbSummary, EvalBodyOut, EvalEnv};
use crate::spec::eval_call::type_may_contain_fn;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum PatMatch {
    Match,
    NoMatch,
    Unknown,
}

pub(super) fn insert_sorted(vec: &mut Vec<SymId>, sym: SymId) {
    if let Err(pos) = vec.binary_search(&sym) {
        vec.insert(pos, sym);
    }
}

/// Returns `true` when `target` is a primed loop-generation state push
/// (`x'[i] <- v;`) rather than an external output port push (matches
/// `zed-check::effects::direct::is_primed_loop_push`).
pub(super) fn is_primed_loop_push(target: &PushTarget, interner: &Interner) -> bool {
    target.port.is_none()
        && target.path.len() == 1
        && target
            .path
            .first()
            .and_then(|&s| interner.resolve(s))
            .is_some_and(|n| n.ends_with('\''))
}

/// Returns the capability-grant symbol for a non-primed external port push.
pub(super) fn push_target_grant(target: &PushTarget) -> Option<SymId> {
    target.port.or_else(|| target.path.last().copied())
}

/// Canonical prelude/built-in external effects matching
/// `zed-check::effects::direct::builtin_call_effects`.
pub(super) fn builtin_call_effects(name: &str) -> ExternalEffects {
    match name {
        "print" | "println" | "eprint" | "eprintln" | "write" | "flush" | "close" | "writeFile"
        | "writeBytes" | "writeFileBytes" | "deleteFile" | "removeFile" | "mkdir" | "rmdir"
        | "renameFile" | "storeWrite" | "storeDelete" | "storeCommit" | "storeRollback"
        | "commit" | "rollback" => ExternalEffects::WRITES,
        "now" | "wallTime" | "systemZone" | "rand" | "random" | "randomBytes" | "clock"
        | "readFile" | "readBytes" | "readFileBytes" | "readDir" | "envVar" | "getEnv"
        | "storeRead" | "storeGet" => ExternalEffects::READS,
        "spawn" | "run" | "connect" | "listen" => ExternalEffects::READ_WRITE,
        _ => ExternalEffects::PURE,
    }
}

/// Pure higher-order collection/combinator names matching
/// `zed-check::effects::direct::is_pure_hof_combinator`.
pub(super) fn is_pure_hof_combinator(name: &str) -> bool {
    matches!(
        name,
        "map"
            | "where"
            | "filter"
            | "fold"
            | "foldl"
            | "foldr"
            | "reduce"
            | "scan"
            | "flatMap"
            | "forEach"
            | "each"
            | "any"
            | "all"
            | "find"
            | "count"
            | "sortBy"
            | "groupBy"
            | "keyBy"
            | "rekey"
            | "remap"
            | "discard"
            | "discardTopDown"
            | "classes"
            | "zipWith"
    )
}

pub(super) fn seed_decl_direct_facts(
    env: &EvalEnv<'_>,
    mut raw_decl: DeclId,
    out: &mut EvalBodyOut,
) {
    let mut is_foreign = false;
    let mut is_pure = false;
    let mut foreign_sym = None;
    while let Some(Decl::Annotated { annots, decl }) = env.ast.decl(raw_decl) {
        if annots_has(annots, env.interner, "sanitizer") {
            out.is_sanitizer = true;
        }
        for a in annots {
            match env.interner.resolve(a.name) {
                Some("foreign") => {
                    is_foreign = true;
                    foreign_sym = Some(a.name);
                    if a.args.iter().any(|arg| {
                        arg.label.and_then(|s| env.interner.resolve(s)) == Some("pure")
                            && arg
                                .value
                                .is_some_and(|v| matches!(env.ast.expr(v), Some(Expr::Bool(true))))
                    }) {
                        is_pure = true;
                    }
                }
                Some("pure") => is_pure = true,
                Some("grants" | "capability" | "cap") => {
                    extract_tag_syms_or_fallback(
                        env.ast,
                        &a.args,
                        a.name,
                        &mut out.direct_facts.capability_grants,
                    );
                }
                Some("taint") => {
                    insert_sorted(&mut out.direct_facts.facets, a.name);
                    extract_tag_syms_or_fallback(
                        env.ast,
                        &a.args,
                        a.name,
                        &mut out.direct_facts.taints,
                    );
                }
                Some("secret") => {
                    insert_sorted(&mut out.direct_facts.facets, a.name);
                    insert_sorted(&mut out.direct_facts.taints, a.name);
                }
                _ => {}
            }
        }
        raw_decl = *decl;
    }
    if is_foreign && !is_pure {
        out.direct_effects |= ExternalEffects::READ_WRITE;
        out.direct_facts.effects |= ExternalEffects::READ_WRITE;
        if let Some(fsym) = foreign_sym {
            insert_sorted(&mut out.direct_facts.capability_grants, fsym);
        }
    }
}

/// Joins `zed-check`'s pre-inferred expression effects and fact summary for an
/// unpruned live expression (leaf `Expr::Name`, external/builtin/port/HOF call,
/// or port/store accessor whose children underwent zero branch pruning or
/// call-site specialization).
pub(super) fn record_typed_expr_facts(env: &EvalEnv<'_>, eid: ExprId, out: &mut EvalBodyOut) {
    let eff = env.typed.expr_effects(eid);
    out.direct_effects |= eff;
    out.direct_facts.effects |= eff;
    out.direct_facts
        .join_in_place(env.typed.expr_fact_summary(eid));
}

/// Fallback for external/builtin/port/HOF calls or port/store accessors whose
/// children contained a pruned branch or specialized unit call (so joining
/// `typed.expr_effects(eid)` directly could drag in pruned-arm effects).
pub(super) fn record_direct_expr_fallback(
    env: &EvalEnv<'_>,
    eid: ExprId,
    env_cb: &FastHashMap<DefId, CbSummary>,
    out: &mut EvalBodyOut,
) {
    let Some(expr) = env.ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Call { callee, args } => {
            if is_builtin_or_unresolved_callee(env.resolved, *callee)
                && let Some(Expr::Name(sym)) = env.ast.expr(*callee)
                && let Some(name) = env.interner.resolve(*sym)
            {
                let eff = builtin_call_effects(name);
                if !eff.is_pure() {
                    out.direct_effects |= eff;
                    out.direct_facts.effects |= eff;
                    insert_sorted(&mut out.direct_facts.capability_grants, *sym);
                } else if is_pure_hof_combinator(name) {
                    record_hof_fallback(env, eid, args, env_cb, out);
                } else {
                    record_typed_expr_facts(env, eid, out);
                }
            } else {
                record_typed_expr_facts(env, eid, out);
            }
        }
        Expr::MethodCall { method, args, .. } | Expr::MutMethodCall { method, args, .. } => {
            if env
                .interner
                .resolve(*method)
                .is_some_and(is_pure_hof_combinator)
            {
                record_hof_fallback(env, eid, args, env_cb, out);
            } else if env
                .typed
                .expr_fact_summary(eid)
                .has_capability_grant(*method)
            {
                let eff = env.typed.expr_effects(eid);
                out.direct_effects |= eff;
                out.direct_facts.effects |= eff;
                insert_sorted(&mut out.direct_facts.capability_grants, *method);
            }
        }
        Expr::Field { field: tag, .. }
        | Expr::SafeField { field: tag, .. }
        | Expr::ReadFacet { facet: tag, .. } => {
            if env.typed.expr_fact_summary(eid).has_capability_grant(*tag) {
                out.direct_effects.reads_external = true;
                out.direct_facts.effects.reads_external = true;
                insert_sorted(&mut out.direct_facts.capability_grants, *tag);
            }
        }
        Expr::Index { receiver, .. } => {
            let eff = env.typed.expr_effects(eid);
            if eff.reads_external {
                out.direct_effects.reads_external = true;
                out.direct_facts.effects.reads_external = true;
                if let Some(Expr::Name(sym)) = env.ast.expr(*receiver) {
                    insert_sorted(&mut out.direct_facts.capability_grants, *sym);
                }
            }
        }
        _ => {}
    }
}

fn is_builtin_or_unresolved_callee(resolved: &zed_resolve::ResolvedUnit, callee: ExprId) -> bool {
    match resolved.expr_resolution(callee) {
        None | Some(Resolution::Error) => true,
        Some(Resolution::Single(d)) => resolved
            .defs
            .get(*d)
            .is_some_and(|i| matches!(i.kind, zed_resolve::DefKind::Prelude { .. })),
        _ => false,
    }
}

/// Collects direct effects & facts of live lambda/callable arguments supplied
/// to a call site (used for pure HOF combinators and dynamic-callback calls).
fn record_hof_fallback(
    env: &EvalEnv<'_>,
    eid: ExprId,
    args: &[CallArg],
    env_cb: &FastHashMap<DefId, CbSummary>,
    out: &mut EvalBodyOut,
) {
    let mut has_opaque = false;
    for arg in args {
        let is_opaque = match arg.value {
            None => true,
            Some(val) => {
                !matches!(env.ast.expr(val), Some(Expr::Lambda { .. }))
                    && !matches!(env.resolved.expr_resolution(val), Some(Resolution::Single(d)) if env.fn_by_def.contains_key(d))
                    && env
                        .typed
                        .expr_type(val)
                        .is_some_and(|tid| type_may_contain_fn(&env.typed.arena, tid))
            }
        };
        if is_opaque {
            has_opaque = true;
            break;
        }
    }
    if has_opaque {
        record_typed_expr_facts(env, eid, out);
    }
    collect_live_callable_args(
        env,
        eid,
        args,
        env_cb,
        &mut out.direct_effects,
        &mut out.direct_facts,
    );
}

pub(super) fn collect_expr_callable_summary(
    env: &EvalEnv<'_>,
    root: ExprId,
    env_cb: &FastHashMap<DefId, CbSummary>,
    eff_out: &mut ExternalEffects,
    facts_out: &mut FactSummary,
) {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = env.ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Lambda { .. } => {
                let le = env.typed.lambda_effects(eid);
                *eff_out |= le;
                facts_out.effects |= le;
                facts_out.join_in_place(env.typed.lambda_fact_summary(eid));
            }
            Expr::Name(_) => {
                if let Some(Resolution::Single(d)) = env.resolved.expr_resolution(eid) {
                    if let Some((ce, cf)) = env_cb.get(d) {
                        *eff_out |= *ce;
                        facts_out.effects |= *ce;
                        facts_out.join_in_place(cf);
                    } else if env.fn_by_def.contains_key(d)
                        || env
                            .resolved
                            .defs
                            .get(*d)
                            .is_some_and(|i| !matches!(i.kind, DefKind::Param | DefKind::Local))
                    {
                        let de = env.typed.def_effects(*d);
                        *eff_out |= de;
                        facts_out.effects |= de;
                        facts_out.join_in_place(env.typed.def_fact_summary(*d));
                    }
                }
            }
            _ => push_expr_children(env.ast, eid, &mut stack),
        }
    }
}

pub(super) fn collect_live_callable_args(
    env: &EvalEnv<'_>,
    call_eid: ExprId,
    args: &[CallArg],
    env_cb: &FastHashMap<DefId, CbSummary>,
    eff_out: &mut ExternalEffects,
    facts_out: &mut FactSummary,
) {
    for (idx, arg) in args.iter().enumerate() {
        let Some(val) = arg.value else {
            if let Some(Resolution::Single(d)) = env.resolved.call_arg_pun_resolution(call_eid, idx)
            {
                if let Some((ce, cf)) = env_cb.get(d) {
                    *eff_out |= *ce;
                    facts_out.effects |= *ce;
                    facts_out.join_in_place(cf);
                } else if env.fn_by_def.contains_key(d) {
                    let de = env.typed.def_effects(*d);
                    *eff_out |= de;
                    facts_out.effects |= de;
                    facts_out.join_in_place(env.typed.def_fact_summary(*d));
                }
            }
            continue;
        };
        let is_callable = matches!(env.ast.expr(val), Some(Expr::Lambda { .. }))
            || env
                .typed
                .expr_type(val)
                .is_some_and(|tid| type_may_contain_fn(&env.typed.arena, tid))
            || matches!(env.resolved.expr_resolution(val), Some(Resolution::Single(d)) if env.fn_by_def.contains_key(d) || env_cb.contains_key(d));
        if is_callable {
            collect_expr_callable_summary(env, val, env_cb, eff_out, facts_out);
        }
    }
}

pub(super) fn record_with_facet(
    env: &EvalEnv<'_>,
    facet: SymId,
    args: &[CallArg],
    out: &mut EvalBodyOut,
) {
    insert_sorted(&mut out.direct_facts.facets, facet);
    match env.interner.resolve(facet) {
        Some("taint") => {
            extract_tag_syms_or_fallback(env.ast, args, facet, &mut out.direct_facts.taints);
        }
        Some("secret") => insert_sorted(&mut out.direct_facts.taints, facet),
        Some("capability" | "grants" | "cap") => {
            extract_tag_syms_or_fallback(
                env.ast,
                args,
                facet,
                &mut out.direct_facts.capability_grants,
            );
        }
        Some("store" | "port" | "foreign" | "inStream" | "outStream" | "pull") => {
            insert_sorted(&mut out.direct_facts.capability_grants, facet);
        }
        _ => {}
    }
}

fn extract_tag_syms_or_fallback(
    ast: &AstArena,
    args: &[CallArg],
    fallback: SymId,
    dst: &mut Vec<SymId>,
) {
    let mut found = false;
    for arg in args {
        if let Some(v) = arg.value
            && let Some(Expr::Atom(s) | Expr::Name(s) | Expr::String(s)) = ast.expr(v)
        {
            insert_sorted(dst, *s);
            found = true;
        }
    }
    if !found {
        insert_sorted(dst, fallback);
    }
}

pub(super) fn match_pat_const(
    ast: &AstArena,
    interner: &Interner,
    root_pat: PatId,
    val: Option<&ConstVal>,
) -> PatMatch {
    let mut stack = vec![root_pat];
    let mut saw_unknown = false;
    while let Some(pat) = stack.pop() {
        let hit = match ast.pat(pat) {
            Some(Pat::Wild | Pat::Name(_)) => PatMatch::Match,
            Some(Pat::Is { binder: None, ty })
                if matches!(ast.ty(*ty), Some(zed_syntax::ast::Type::AnyAtom)) =>
            {
                match val {
                    Some(ConstVal::Atom(_)) => PatMatch::Match,
                    Some(_) => PatMatch::NoMatch,
                    None => PatMatch::Unknown,
                }
            }
            Some(Pat::Or(alts)) => {
                stack.extend(alts.iter().copied());
                continue;
            }
            Some(Pat::Bool(b)) => match val {
                Some(ConstVal::Bool(vb)) if vb == b => PatMatch::Match,
                Some(_) => PatMatch::NoMatch,
                None => PatMatch::Unknown,
            },
            Some(Pat::Int { neg, text }) => match val {
                Some(v) => match parse_int_const(interner, *text).and_then(|pv| {
                    if *neg {
                        apply_unary(UnaryOp::Neg, pv)
                    } else {
                        Ok(pv)
                    }
                }) {
                    Ok(pv) if const_surface_eq(v, &pv) => PatMatch::Match,
                    Ok(_) => PatMatch::NoMatch,
                    Err(_) => PatMatch::Unknown,
                },
                None => PatMatch::Unknown,
            },
            Some(Pat::Atom {
                name,
                fields,
                positional,
            }) => match val {
                Some(ConstVal::Atom(tag))
                    if tag == name && fields.is_empty() && positional.is_empty() =>
                {
                    PatMatch::Match
                }
                Some(ConstVal::Atom(tag)) if tag == name => PatMatch::Unknown,
                Some(_) => PatMatch::NoMatch,
                None => PatMatch::Unknown,
            },
            _ => PatMatch::Unknown,
        };
        match hit {
            PatMatch::Match => return PatMatch::Match,
            PatMatch::Unknown => saw_unknown = true,
            PatMatch::NoMatch => {}
        }
    }
    if saw_unknown {
        PatMatch::Unknown
    } else {
        PatMatch::NoMatch
    }
}
