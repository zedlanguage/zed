//! Strictly iterative `O(V + E)` AST live-reachability analysis for checked
//! ZIR elaboration (`R9-04b/tree-shake-pipeline-cg`).
//!
//! Computes the exact set of top-level declarations reachable from the active
//! root policy ([`ElabReachRoots`]) while skipping statically dead branches
//! recorded in [`crate::effects::DeadBranchTable`] (preserving `@cryptosafe`
//! un-pruned branches), so unreachable helpers and dead-branch-only callees are
//! excluded prior to ZIR region/node generation.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, Param};

use crate::elab::reach_walk::{push_indexed_def_exprs, push_live_expr_children};
use crate::elab::{ArgSource, build_binder_index, match_call_args, unwrap_annotated};
use crate::env::TypedUnit;
use crate::infer_step::PunSite;

pub(crate) use crate::elab::reach_walk::{
    enter_if_expr, is_pruned_else_arm, is_pruned_match_arm, is_pruned_short_circuit_rhs,
};

/// Root-selection policy for AST-level live-reachability filtering during IR
/// generation (`design/05-01 §1.11`, `design/05-04 §1.6`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum ElabReachRoots {
    /// Retain `main`, top-level exprs/pushes, and non-`local` exported callables
    /// (falling back to all callables on pure `local`-only library units).
    #[default]
    EntryAndExported,
    /// Retain `main`/top-level exprs/pushes plus `@export(...)` callables (pruning
    /// unreachable non-`local` helpers); falls back to exported callables in libs.
    EntryAndExplicitExports,
    /// Retain strictly the caller-specified root [`DefId`]s and their callees.
    Explicit(Vec<DefId>),
}

/// Summary of AST live-reachability filtering computed prior to ZIR lowering.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ElabReachSummary {
    /// Live top-level callable and binding [`DefId`]s required by the root set.
    pub live_defs: FastHashSet<DefId>,
    /// Total top-level callables (`Decl::Function` / `Decl::Method`) in the unit.
    pub callables_total: usize,
    /// Number of reachable top-level callables kept for ZIR generation.
    pub callables_live: usize,
    /// Number of unreachable top-level callables skipped (`total - live`).
    pub callables_skipped: usize,
    /// Whether filtering was bypassed due to rootless library/unit-check fallback.
    pub kept_all_fallback: bool,
}

#[derive(Default)]
struct TopDeclIndex<'a> {
    callables: FastHashMap<DefId, (ExprId, &'a [Param], bool)>,
    def_exprs: FastHashMap<DefId, Vec<ExprId>>,
    all_callable_defs: Vec<DefId>,
    entry_defs: Vec<DefId>,
    exported_defs: Vec<DefId>,
    explicit_export_defs: Vec<DefId>,
    root_exprs: Vec<ExprId>,
}

/// Computes the exact transitive set of live top-level declarations reachable
/// from `roots` in strictly iterative `O(V + E)` time, skipping statically dead
/// branches in `typed.effects.dead_branches` (`R6-00b`, honoring `@cryptosafe`
/// un-pruning).
#[must_use]
pub fn compute_live_top_decls(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    roots: &ElabReachRoots,
) -> ElabReachSummary {
    let idx = index_top_decls(ast, top_decls, resolved, typed, interner);
    let callables_total = idx.all_callable_defs.len();
    let (mut seed_defs, seed_exprs, fallback) = select_seed_roots(&idx, roots);
    if fallback {
        let live_defs: FastHashSet<DefId> = idx.all_callable_defs.iter().copied().collect();
        return ElabReachSummary {
            live_defs,
            callables_total,
            callables_live: callables_total,
            callables_skipped: 0,
            kept_all_fallback: true,
        };
    }

    if !typed.linalg_ad.ad_calls.is_empty() {
        seed_defs.extend(crate::elab::lower_ad_fin::collect_ad_companion_math_defs(
            &idx.all_callable_defs,
            resolved,
            interner,
        ));
    }
    let live_defs = trace_live_defs(ast, resolved, typed, &idx, seed_defs, seed_exprs);
    let callables_live = idx
        .all_callable_defs
        .iter()
        .filter(|d| live_defs.contains(d))
        .count();
    ElabReachSummary {
        live_defs,
        callables_total,
        callables_live,
        callables_skipped: callables_total.saturating_sub(callables_live),
        kept_all_fallback: false,
    }
}

/// Returns `true` when `raw_id` carries an explicit `@export(...)` annotation.
#[must_use]
pub fn decl_has_export_annot(ast: &AstArena, mut decl_id: DeclId, interner: &Interner) -> bool {
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(decl_id) {
        if annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some("export"))
        {
            return true;
        }
        decl_id = *decl;
    }
    false
}

fn index_top_decls<'a>(
    ast: &'a AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> TopDeclIndex<'a> {
    let main_sym = interner.get("main");
    let binder_defs = build_binder_index(resolved);
    let mut idx = TopDeclIndex::default();
    for &raw_id in top_decls {
        let has_export = decl_has_export_annot(ast, raw_id, interner);
        let did = unwrap_annotated(ast, raw_id);
        let Some(decl) = ast.decl(did) else {
            continue;
        };
        let span = ast.decl_span(did).unwrap_or_else(Span::synthetic);
        index_single_decl(
            did,
            decl,
            span,
            has_export,
            main_sym,
            resolved,
            typed,
            &binder_defs,
            &mut idx,
        );
    }
    idx
}

impl<'a> TopDeclIndex<'a> {
    fn register_callable(
        &mut self,
        def_id: DefId,
        flags: (bool, bool, bool, bool),
        body: ExprId,
        params: &'a [Param],
    ) {
        let (local, is_entry, has_export, is_method) = flags;
        self.callables.insert(def_id, (body, params, is_method));
        self.all_callable_defs.push(def_id);
        if is_entry {
            self.entry_defs.push(def_id);
        }
        if !local {
            self.exported_defs.push(def_id);
        }
        if has_export {
            self.explicit_export_defs.push(def_id);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "top-level decl indexing registers callables, binds, indexed defs, structs, and roots into one table"
)]
fn index_single_decl<'a>(
    did: DeclId,
    decl: &'a Decl,
    span: Span,
    has_export: bool,
    main_sym: Option<SymId>,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    binder_defs: &FastHashMap<(SymId, Span), DefId>,
    idx: &mut TopDeclIndex<'a>,
) {
    match decl {
        Decl::Function {
            local,
            name,
            params,
            body,
            ..
        } => {
            if let Some(def_id) = resolved.decl_def(did) {
                idx.register_callable(
                    def_id,
                    (*local, Some(*name) == main_sym, has_export, false),
                    *body,
                    params,
                );
            }
        }
        Decl::Method {
            local,
            params,
            body,
            ..
        } => {
            if let Some(def_id) = resolved.decl_def(did) {
                idx.register_callable(def_id, (*local, false, has_export, true), *body, params);
            }
        }
        Decl::Bind { targets, value, .. } => {
            record_top_bind_refs(did, targets, *value, span, resolved, binder_defs, idx);
        }
        Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => {
            if let Some(def_id) = resolved.decl_def(did) {
                let mut es = Vec::new();
                push_indexed_def_exprs(keys, *value, boundaries, &mut es);
                idx.def_exprs.insert(def_id, es);
            }
        }
        Decl::Struct { .. } => record_struct_defaults(did, resolved, typed, idx),
        Decl::Expr(e) => idx.root_exprs.push(*e),
        Decl::Push { target, value } => {
            idx.root_exprs.push(*value);
            idx.root_exprs.extend_from_slice(&target.keys);
        }
        _ => {}
    }
}

fn record_struct_defaults(
    did: DeclId,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    idx: &mut TopDeclIndex<'_>,
) {
    if let Some(def_id) = resolved.decl_def(did)
        && let Some(info) = typed.struct_info(def_id)
    {
        let defaults: Vec<ExprId> = info.fields.iter().filter_map(|f| f.default).collect();
        if !defaults.is_empty() {
            idx.def_exprs.insert(def_id, defaults);
        }
    }
}

fn record_top_bind_refs(
    did: DeclId,
    targets: &[BindTarget],
    value: ExprId,
    span: Span,
    resolved: &ResolvedUnit,
    binder_defs: &FastHashMap<(SymId, Span), DefId>,
    idx: &mut TopDeclIndex<'_>,
) {
    if targets.len() == 1 {
        if let Some(def_id) = resolved.decl_def(did) {
            idx.def_exprs.entry(def_id).or_default().push(value);
        }
        return;
    }
    for target in targets {
        if let BindTarget::Name(sym) = *target
            && let Some(&def_id) = binder_defs.get(&(sym, span))
        {
            idx.def_exprs.entry(def_id).or_default().push(value);
        }
    }
}

fn select_seed_roots(
    idx: &TopDeclIndex<'_>,
    roots: &ElabReachRoots,
) -> (Vec<DefId>, Vec<ExprId>, bool) {
    match roots {
        ElabReachRoots::EntryAndExported => {
            let mut defs = idx.entry_defs.clone();
            defs.extend_from_slice(&idx.exported_defs);
            if defs.is_empty() && idx.root_exprs.is_empty() {
                return (Vec::new(), Vec::new(), true);
            }
            (defs, idx.root_exprs.clone(), false)
        }
        ElabReachRoots::EntryAndExplicitExports => {
            if !idx.entry_defs.is_empty() || !idx.root_exprs.is_empty() {
                let mut defs = idx.entry_defs.clone();
                defs.extend_from_slice(&idx.explicit_export_defs);
                return (defs, idx.root_exprs.clone(), false);
            }
            if idx.exported_defs.is_empty() {
                return (Vec::new(), Vec::new(), true);
            }
            (idx.exported_defs.clone(), Vec::new(), false)
        }
        ElabReachRoots::Explicit(explicit) => (explicit.clone(), Vec::new(), false),
    }
}

fn trace_live_defs(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    idx: &TopDeclIndex<'_>,
    seed_defs: Vec<DefId>,
    seed_exprs: Vec<ExprId>,
) -> FastHashSet<DefId> {
    let mut live_defs = FastHashSet::default();
    let mut def_work: Vec<DefId> = Vec::with_capacity(seed_defs.len());
    let mut expr_work: Vec<ExprId> = seed_exprs;
    let mut seen_expr = vec![false; ast.expr_count()];

    for d in seed_defs {
        if live_defs.insert(d) {
            def_work.push(d);
            if let Some((_, params, _)) = idx.callables.get(&d) {
                expr_work.extend(params.iter().filter_map(|p| p.default));
            }
        }
    }

    while !def_work.is_empty() || !expr_work.is_empty() {
        while let Some(def_id) = def_work.pop() {
            if let Some(&(body, _, _)) = idx.callables.get(&def_id) {
                expr_work.push(body);
            }
            if let Some(es) = idx.def_exprs.get(&def_id) {
                expr_work.extend_from_slice(es);
            }
        }
        while let Some(eid) = expr_work.pop() {
            let e_idx = eid.0 as usize;
            if e_idx >= seen_expr.len() || seen_expr[e_idx] {
                continue;
            }
            seen_expr[e_idx] = true;
            record_expr_defs(
                ast,
                resolved,
                typed,
                idx,
                eid,
                &mut live_defs,
                &mut def_work,
                &mut expr_work,
            );
            push_live_expr_children(ast, typed, eid, &mut expr_work);
        }
    }
    live_defs
}

#[expect(
    clippy::too_many_arguments,
    reason = "expression def-reference scan threads AST, resolved, typed, index, expr, and live worklists"
)]
fn record_expr_defs(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    idx: &TopDeclIndex<'_>,
    eid: ExprId,
    live_defs: &mut FastHashSet<DefId>,
    def_work: &mut Vec<DefId>,
    expr_work: &mut Vec<ExprId>,
) {
    let mut mark_def = |d: DefId| {
        if live_defs.insert(d) {
            def_work.push(d);
        }
    };
    if let Some(d) = typed.selected_call(eid) {
        mark_def(d);
        queue_omitted_defaults(ast, eid, d, idx, expr_work);
    } else if let Some(res) = resolved.expr_resolution(eid) {
        match res {
            Resolution::Single(d) => mark_def(*d),
            Resolution::Overload(s) | Resolution::Ufcs { candidates: s, .. } => {
                for &d in resolved.overload_candidates(*s) {
                    mark_def(d);
                }
            }
            _ => {}
        }
    }
    if let Some(hs) = typed.interp_holes(eid) {
        for h in hs {
            if let Some(d) = h.callee {
                mark_def(d);
                if let Some((_, params, _)) = idx.callables.get(&d) {
                    for p in params.iter().skip(1) {
                        if let Some(de) = p.default {
                            expr_work.push(de);
                        }
                    }
                }
            }
        }
    }
    record_pun_defs(ast, resolved, typed, eid, &mut mark_def);
}

fn record_pun_defs(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    eid: ExprId,
    mark_def: &mut dyn FnMut(DefId),
) {
    match ast.expr(eid) {
        Some(Expr::Call { args, .. } | Expr::MethodCall { args, .. }) => {
            for (i, a) in args.iter().enumerate() {
                if a.value.is_some() {
                    continue;
                }
                let site = PunSite::CallArg(eid, u32::try_from(i).unwrap_or(u32::MAX));
                if let Some(d) = typed.selected_pun_entry(site).flatten() {
                    mark_def(d);
                } else if let Some(Resolution::Single(d)) = resolved.call_arg_pun_resolution(eid, i)
                {
                    mark_def(*d);
                }
            }
        }
        Some(Expr::Record(fields)) => {
            for (i, f) in fields.iter().enumerate() {
                if f.value.is_some() {
                    continue;
                }
                let site = PunSite::RecordField(eid, u32::try_from(i).unwrap_or(u32::MAX));
                if let Some(d) = typed.selected_pun_entry(site).flatten() {
                    mark_def(d);
                } else if let Some(Resolution::Single(d)) =
                    resolved.record_field_pun_resolution(eid, i)
                {
                    mark_def(*d);
                }
            }
        }
        _ => {}
    }
}

fn queue_omitted_defaults(
    ast: &AstArena,
    eid: ExprId,
    callee: DefId,
    idx: &TopDeclIndex<'_>,
    expr_work: &mut Vec<ExprId>,
) {
    let Some(&(_, params, is_method)) = idx.callables.get(&callee) else {
        return;
    };
    if !params.iter().any(|p| p.default.is_some()) {
        return;
    }
    let (receiver, args): (Option<ExprId>, &[CallArg]) = match ast.expr(eid) {
        Some(Expr::Call { args, .. }) => (None, args.as_slice()),
        Some(Expr::MethodCall { receiver, args, .. }) => (Some(*receiver), args.as_slice()),
        Some(Expr::Field { receiver, .. }) => (Some(*receiver), &[]),
        Some(Expr::InfixCall { .. }) => {
            for p in params.iter().skip(2) {
                if let Some(de) = p.default {
                    expr_work.push(de);
                }
            }
            return;
        }
        _ => return,
    };
    for src in match_call_args(params, is_method, receiver, args) {
        if let ArgSource::Default(de) = src {
            expr_work.push(de);
        }
    }
}
