//! All-scope termination traversal for top-level `Decl::Bind`,
//! `Decl::IndexedDef`, `Decl::Expr`/`Decl::Push`, and annotated block-local
//! `Decl::Function`/`Decl::Method`/`Decl::Bind`/`Decl::IndexedDef`
//! (`R5-03/ddg-static-gen-b`, `F-10`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, IndexKey, Stmt};

use crate::descent::analyze_callable_sccs;
use crate::descent::annots::{DeclTermAnnots, UnitTermFlags, extract_decl_annots};
use crate::descent::catalog::{SccMemberData, classify_scc};
use crate::descent::facts::{FnBodyAnalysis, FnWalkSpec, analyze_fn_body};
use crate::env::{FnSig, TypeEnv};
use crate::infer::CheckInputs;
use crate::rec::{NonTotalCallSite, push_decl_exprs, push_expr_children_with_owner};

/// Iteratively collects all top-level and nested block-local callable
/// declarations (`Decl::Function` / `Decl::Method`) so every caller and callee
/// across the unit can be analyzed together in one callee-first Tarjan SCC pass.
pub(super) fn collect_all_callable_decls(ast: &AstArena, top_decls: &[DeclId]) -> Vec<DeclId> {
    let mut out = Vec::new();
    let mut seen: FastHashSet<DeclId> = FastHashSet::default();
    let mut decl_stack: Vec<DeclId> = top_decls.iter().rev().copied().collect();
    let mut expr_stack: Vec<(ExprId, Option<DefId>)> = Vec::new();
    while let Some(raw_did) = decl_stack.pop() {
        if !seen.insert(raw_did) {
            continue;
        }
        let mut inner = raw_did;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(inner) {
            inner = *decl;
        }
        if matches!(
            ast.decl(inner),
            Some(Decl::Function { .. } | Decl::Method { .. })
        ) {
            out.push(raw_did);
        }
        push_decl_exprs(ast, raw_did, None, &mut expr_stack);
        while let Some((eid, owner)) = expr_stack.pop() {
            if let Some(Expr::Block { stmts, tail }) = ast.expr(eid) {
                if let Some(t) = tail {
                    expr_stack.push((*t, owner));
                }
                for &sid in stmts.iter().rev() {
                    if let Some(Stmt::Decl(child_did)) = ast.stmt(sid) {
                        decl_stack.push(*child_did);
                    } else {
                        push_stmt_exprs_for_scan(ast, sid, owner, &mut expr_stack);
                    }
                }
            } else {
                push_expr_children_with_owner(ast, eid, owner, &mut expr_stack);
            }
        }
    }
    out
}

fn push_stmt_exprs_for_scan(
    ast: &AstArena,
    sid: zed_syntax::ast::StmtId,
    owner: Option<DefId>,
    out: &mut Vec<(ExprId, Option<DefId>)>,
) {
    match ast.stmt(sid) {
        Some(
            Stmt::Bind { value: e, .. }
            | Stmt::Expr(e)
            | Stmt::While(e)
            | Stmt::Until(e)
            | Stmt::Initial { value: e, .. }
            | Stmt::IndexedDef { value: e, .. },
        ) => out.push((*e, owner)),
        Some(Stmt::Push { target, value }) => {
            out.push((*value, owner));
            for &k in target.keys.iter().rev() {
                out.push((k, owner));
            }
        }
        Some(Stmt::Return(vs)) => {
            for &v in vs.iter().rev() {
                out.push((v, owner));
            }
        }
        _ => {}
    }
}

/// Analyzes non-function top-level executable scopes (`Decl::Bind`,
/// `Decl::IndexedDef`, `Decl::Expr`, `Decl::Push`) and collects any nested
/// annotated local declarations for follow-up verification.
pub(super) fn analyze_non_fn_top_decls(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
    unit_flags: UnitTermFlags,
    fuel_exhaust_sym: SymId,
    non_total_by_def: &mut FastHashMap<DefId, Vec<NonTotalCallSite>>,
    pending_locals: &mut Vec<DeclId>,
) {
    for &raw_decl in top_decls {
        let mut probe = raw_decl;
        while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(probe) {
            probe = *decl;
        }
        if !matches!(
            inputs.ast.decl(probe),
            Some(Decl::Bind { .. } | Decl::IndexedDef { .. } | Decl::Expr(_) | Decl::Push { .. })
        ) {
            continue;
        }
        let (inner_decl, annots) = extract_decl_annots(
            env,
            inputs.ast,
            inputs.interner,
            raw_decl,
            unit_flags,
            fuel_exhaust_sym,
        );
        analyze_non_fn_decl(
            env,
            inputs,
            inner_decl,
            annots,
            non_total_by_def,
            pending_locals,
        );
    }
}

/// Iteratively analyzes every block-local callable (in callee-first Tarjan SCC
/// order) and every annotated block-local `Decl::Bind` / `Decl::IndexedDef`
/// discovered across the unit (`F-10`).
pub(super) fn analyze_annotated_local_decls(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    mut queue: Vec<DeclId>,
    unit_flags: UnitTermFlags,
    fuel_exhaust_sym: SymId,
    non_total_by_def: &mut FastHashMap<DefId, Vec<NonTotalCallSite>>,
) {
    let mut seen: FastHashSet<DeclId> = FastHashSet::default();
    while !queue.is_empty() {
        let mut callables = Vec::new();
        let mut non_fns = Vec::new();
        for raw_did in queue.drain(..) {
            if !seen.insert(raw_did) {
                continue;
            }
            let mut inner = raw_did;
            while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(inner) {
                inner = *decl;
            }
            match inputs.ast.decl(inner) {
                Some(Decl::Function { .. } | Decl::Method { .. }) => callables.push(raw_did),
                Some(Decl::Bind { .. } | Decl::IndexedDef { .. }) => non_fns.push(raw_did),
                _ => {}
            }
        }
        if !callables.is_empty() {
            analyze_callable_sccs(
                env,
                inputs,
                &callables,
                unit_flags,
                fuel_exhaust_sym,
                non_total_by_def,
                &mut queue,
            );
        }
        for raw_did in non_fns {
            let (inner_decl, annots) = extract_decl_annots(
                env,
                inputs.ast,
                inputs.interner,
                raw_did,
                unit_flags,
                fuel_exhaust_sym,
            );
            analyze_non_fn_decl(
                env,
                inputs,
                inner_decl,
                annots,
                non_total_by_def,
                &mut queue,
            );
        }
    }
}

fn analyze_non_fn_decl(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    inner_decl: DeclId,
    annots: DeclTermAnnots,
    non_total_by_def: &mut FastHashMap<DefId, Vec<NonTotalCallSite>>,
    pending_locals: &mut Vec<DeclId>,
) {
    let Some(decl) = inputs.ast.decl(inner_decl) else {
        return;
    };
    let span = inputs
        .ast
        .decl_span(inner_decl)
        .unwrap_or_else(Span::synthetic);
    match decl {
        Decl::Bind { targets, value, .. } => {
            let name = first_bind_name(targets);
            analyze_expr_scope(
                env,
                inputs,
                inner_decl,
                name,
                span,
                &[*value],
                annots,
                non_total_by_def,
                pending_locals,
            );
        }
        Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        } => {
            let mut exprs = Vec::with_capacity(1 + keys.len() + boundaries.len());
            exprs.push(*value);
            push_index_keys(keys, &mut exprs);
            for b in boundaries {
                exprs.push(b.value);
                push_index_keys(&b.keys, &mut exprs);
            }
            analyze_expr_scope(
                env,
                inputs,
                inner_decl,
                *name,
                span,
                &exprs,
                annots,
                non_total_by_def,
                pending_locals,
            );
        }
        Decl::Expr(e) | Decl::Push { value: e, .. } if annots.is_total => {
            analyze_anon_expr_scope(env, inputs, *e, span, annots, pending_locals);
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "non-function scope analyzer threads env, inputs, decl, name, span, exprs, annots, non_total map, and queue"
)]
fn analyze_expr_scope(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    inner_decl: DeclId,
    name: SymId,
    span: Span,
    exprs: &[ExprId],
    annots: DeclTermAnnots,
    non_total_by_def: &mut FastHashMap<DefId, Vec<NonTotalCallSite>>,
    pending_locals: &mut Vec<DeclId>,
) {
    if exprs.is_empty() {
        return;
    }
    let Some(def_id) = inputs.resolved.decl_def(inner_decl) else {
        if annots.is_total {
            for &e in exprs {
                analyze_anon_expr_scope(env, inputs, e, span, annots.clone(), pending_locals);
            }
        }
        return;
    };
    if env.termination.verdicts.contains_key(&def_id) {
        return;
    }
    let sig = make_scope_sig(env, def_id, name, span);
    let combined = build_expr_scope_analysis(env, inputs, def_id, &sig, exprs, &annots);
    pending_locals.extend(combined.annotated_local_decls.iter().copied());
    let has_exec_interest = annots.is_total
        || annots.is_preallocated
        || annots.measure.is_some()
        || annots.fuel.is_some()
        || !combined.loop_exprs.is_empty()
        || !combined.for_exprs.is_empty()
        || combined.local_rec_cycle.is_some()
        || !combined.indirect_calls.is_empty();
    if !has_exec_interest {
        return;
    }
    let neg_rec_calls = non_total_by_def.remove(&def_id).unwrap_or_default();
    let member = SccMemberData {
        def_id,
        sig: &sig,
        annots,
        analysis: combined,
        neg_rec_calls,
    };
    classify_scc(env, inputs, false, vec![member]);
}

fn make_scope_sig(env: &TypeEnv, def_id: DefId, name: SymId, span: Span) -> FnSig {
    FnSig {
        def_id,
        name,
        params: Vec::new(),
        ret_ty: env.def_types.get(def_id).copied().unwrap_or(env.arena.any),
        is_method: false,
        is_prelude: false,
        span,
        ret_span: None,
    }
}

fn build_expr_scope_analysis(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: DefId,
    sig: &FnSig,
    exprs: &[ExprId],
    annots: &DeclTermAnnots,
) -> FnBodyAnalysis {
    let empty_set = FastHashSet::default();
    let empty_measures = FastHashMap::default();
    let mut combined = walk_expr_as_body(
        env,
        inputs,
        def_id,
        sig,
        exprs[0],
        &empty_set,
        &empty_measures,
    );
    for &extra in &exprs[1..] {
        let sub = walk_expr_as_body(env, inputs, def_id, sig, extra, &empty_set, &empty_measures);
        merge_analysis(&mut combined, sub);
    }
    if let Some((m_expr, _)) = annots.measure {
        let mut cur = exprs[0];
        while let Some(Expr::WithFacet { base, .. }) = inputs.ast.expr(cur) {
            cur = *base;
        }
        if matches!(inputs.ast.expr(cur), Some(Expr::Loop { .. })) {
            combined.loop_measures.entry(cur).or_insert(m_expr);
        }
    }
    combined
}

fn walk_expr_as_body(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: DefId,
    sig: &FnSig,
    body: ExprId,
    empty_set: &FastHashSet<DefId>,
    empty_measures: &FastHashMap<DefId, crate::descent::numeric_expr::AffineExpr>,
) -> FnBodyAnalysis {
    analyze_fn_body(
        env,
        inputs,
        &FnWalkSpec {
            def_id,
            sig,
            body,
            scc_members: empty_set,
            explicit_measure: None,
            scc_measures: empty_measures,
        },
    )
}

fn analyze_anon_expr_scope(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    expr: ExprId,
    span: Span,
    annots: DeclTermAnnots,
    pending_locals: &mut Vec<DeclId>,
) {
    let dummy_def = DefId(u32::MAX);
    let sig = make_scope_sig(env, dummy_def, SymId(0), span);
    let analysis = build_expr_scope_analysis(env, inputs, dummy_def, &sig, &[expr], &annots);
    pending_locals.extend(analysis.annotated_local_decls.iter().copied());
    let member = SccMemberData {
        def_id: dummy_def,
        sig: &sig,
        annots,
        analysis,
        neg_rec_calls: Vec::new(),
    };
    classify_scc(env, inputs, false, vec![member]);
    env.termination.verdicts.remove(&dummy_def);
}

fn merge_analysis(dst: &mut FnBodyAnalysis, src: FnBodyAnalysis) {
    dst.external_callees.extend(src.external_callees);
    dst.loop_exprs.extend(src.loop_exprs);
    dst.for_exprs.extend(src.for_exprs);
    dst.finite_combinators += src.finite_combinators;
    dst.has_non_finite_combinator |= src.has_non_finite_combinator;
    dst.has_heap_alloc |= src.has_heap_alloc;
    dst.indirect_calls.extend(src.indirect_calls);
    dst.local_rec_cycle = dst.local_rec_cycle.or(src.local_rec_cycle);
    dst.local_binding_count += src.local_binding_count;
    dst.max_loop_depth = dst.max_loop_depth.max(src.max_loop_depth);
    dst.loop_measures.extend(src.loop_measures);
    dst.annotated_local_decls.extend(src.annotated_local_decls);
}

fn push_index_keys(keys: &[IndexKey], out: &mut Vec<ExprId>) {
    for k in keys {
        match k {
            IndexKey::Bound { iter, .. } => out.push(*iter),
            IndexKey::Expr { expr, .. } => out.push(*expr),
        }
    }
}

fn first_bind_name(targets: &[BindTarget]) -> SymId {
    targets
        .iter()
        .find_map(|t| match t {
            BindTarget::Name(sym) => Some(*sym),
            BindTarget::Wild => None,
        })
        .unwrap_or(SymId(0))
}
