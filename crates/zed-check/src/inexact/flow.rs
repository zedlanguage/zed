//! Strictly iterative `O(|AST| + V + E)` precision-contamination flow orchestration
//! with dead-branch exclusion and Tarjan-SCC worklist-quiescent inter-procedural
//! propagation (`R6-01b/inexact-lat`, `design/04-05 §3`, `design/04-04 §2.5`).

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_ds::{DiGraph, DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Param, Stmt, TypeId as AstTypeId,
};
use zed_types::TypeNode;

use crate::effects::{push_non_block_children, push_stmt_body_exprs};
use crate::env::TypedUnit;

use super::ast_parse::{
    ast_type_is_float, collect_quant_type_aliases, extract_type_precision, type_float_kind,
};
use super::eval::eval_decl_body;
use super::flow_edges::{EdgeCtx, add_live_call_edges};
use super::transfer::TransferCtx;
use super::{DeadBranchOracle, PrecisionLevel, PrecisionSummary, PrecisionTable};

pub(super) struct DeclItem<'a> {
    pub(super) def_id: DefId,
    pub(super) sym: Option<SymId>,
    pub(super) name: &'a str,
    pub(super) receiver_sym: Option<SymId>,
    pub(super) params: &'a [Param],
    pub(super) ret_ty: Option<AstTypeId>,
    pub(super) annots: Vec<&'a Annot>,
    pub(super) body: ExprId,
    pub(super) is_fn: bool,
    pub(super) span: Span,
}

/// Runs `O(|AST| + V + E)` precision-contamination flow analysis over `top_decls`
/// using `typed.dead_branches()` for path-sensitive dead-branch exclusion.
#[must_use]
pub fn analyze_unit_precision(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> PrecisionTable {
    analyze_unit_precision_with_dead(
        ast,
        top_decls,
        resolved,
        typed,
        interner,
        typed.dead_branches(),
    )
}

/// Runs `O(|AST| + V + E)` precision-contamination flow analysis over `top_decls`
/// using an explicit [`DeadBranchOracle`] (e.g., `DeadBranchTable` or specialized
/// `CompileDag` pruned-branch set).
#[must_use]
pub fn analyze_unit_precision_with_dead<D: DeadBranchOracle>(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    dead: &D,
) -> PrecisionTable {
    let quant_aliases = collect_quant_type_aliases(ast, top_decls, interner);
    let items = collect_all_decls(ast, top_decls, resolved, interner);
    let mut table = PrecisionTable::default();
    let mut def_to_idx: FastHashMap<DefId, usize> = FastHashMap::default();
    let mut fn_by_name: FastHashMap<SymId, Vec<DefId>> = FastHashMap::default();
    let mut def_by_name: FastHashMap<SymId, DefId> = FastHashMap::default();

    for (idx, item) in items.iter().enumerate() {
        def_to_idx.insert(item.def_id, idx);
        if let Some(s) = item.sym {
            def_by_name.entry(s).or_insert(item.def_id);
            if item.is_fn {
                fn_by_name.entry(s).or_default().push(item.def_id);
            }
        }
        if item.is_fn {
            table
                .def_summaries
                .insert(item.def_id, seed_fn_summary(ast, typed, interner, item));
        }
    }

    let edge_ctx = EdgeCtx {
        ast,
        resolved,
        typed,
        def_to_idx: &def_to_idx,
        fn_by_name: &fn_by_name,
        def_by_name: &def_by_name,
    };
    let graph = build_unit_call_graph(&edge_ctx, dead, &items);
    let ctx_quiet = make_transfer_ctx(
        ast,
        resolved,
        typed,
        interner,
        &quant_aliases,
        &fn_by_name,
        &def_by_name,
        false,
    );
    let ctx_diag = make_transfer_ctx(
        ast,
        resolved,
        typed,
        interner,
        &quant_aliases,
        &fn_by_name,
        &def_by_name,
        true,
    );
    run_sccs(&ctx_quiet, &ctx_diag, dead, &graph, &items, &mut table);
    table
}

fn run_sccs<D: DeadBranchOracle>(
    ctx_quiet: &TransferCtx<'_>,
    ctx_diag: &TransferCtx<'_>,
    dead: &D,
    graph: &DiGraph,
    items: &[DeclItem<'_>],
    table: &mut PrecisionTable,
) {
    let sccs = tarjan_scc(graph);
    for comp in &sccs.components {
        let is_cyclic =
            comp.len() > 1 || (comp.len() == 1 && graph.successors(comp[0]).contains(&comp[0]));
        if is_cyclic {
            solve_cyclic_scc(ctx_quiet, dead, graph, comp, items, table);
        }
        let mut dummy_updates = 0u8;
        for &node in comp {
            let _ = eval_decl_body(
                ctx_diag,
                dead,
                &items[node.index()],
                table,
                &mut dummy_updates,
                false,
            );
        }
    }
}

fn build_unit_call_graph<D: DeadBranchOracle>(
    edge_ctx: &EdgeCtx<'_>,
    dead: &D,
    items: &[DeclItem<'_>],
) -> DiGraph {
    let mut builder = DiGraphBuilder::with_nodes(items.len());
    for (idx, item) in items.iter().enumerate() {
        let u = DsNodeId(u32::try_from(idx).unwrap_or(u32::MAX));
        add_live_call_edges(edge_ctx, dead, item.body, u, &mut builder);
    }
    builder.build()
}

#[expect(
    clippy::too_many_arguments,
    reason = "packs unit-wide read-only context tables for precision transfer"
)]
fn make_transfer_ctx<'a>(
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    typed: &'a TypedUnit,
    interner: &'a Interner,
    quant_aliases: &'a zed_hash::FastHashSet<SymId>,
    fn_by_name: &'a FastHashMap<SymId, Vec<DefId>>,
    def_by_name: &'a FastHashMap<SymId, DefId>,
    emit_diags: bool,
) -> TransferCtx<'a> {
    TransferCtx {
        ast,
        resolved,
        typed,
        interner,
        quant_aliases,
        fn_by_name,
        def_by_name,
        emit_diags,
    }
}

/// Converges a cyclic SCC to its exact least fixpoint using an intra-SCC reverse-edge
/// `VecDeque` worklist, waking callers whenever `def_precision`, `propagates_param`,
/// or `returns_float` monotonically increases (widening `ApproxBounds` after 2 updates).
fn solve_cyclic_scc<D: DeadBranchOracle>(
    ctx: &TransferCtx<'_>,
    dead: &D,
    graph: &DiGraph,
    comp: &[DsNodeId],
    items: &[DeclItem<'_>],
    table: &mut PrecisionTable,
) {
    let n = comp.len();
    let mut node_to_local: FastHashMap<DsNodeId, usize> = FastHashMap::default();
    for (local, &node) in comp.iter().enumerate() {
        node_to_local.insert(node, local);
    }
    let mut rev_adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u_local, &u) in comp.iter().enumerate() {
        for &v in graph.successors(u) {
            if let Some(&v_local) = node_to_local.get(&v) {
                rev_adj[v_local].push(u_local);
            }
        }
    }
    let mut worklist: VecDeque<usize> = (0..n).collect();
    let mut in_queue = vec![true; n];
    let mut approx_updates = vec![0u8; n];

    while let Some(local) = worklist.pop_front() {
        in_queue[local] = false;
        let node = comp[local];
        let changed = eval_decl_body(
            ctx,
            dead,
            &items[node.index()],
            table,
            &mut approx_updates[local],
            true,
        );
        if changed {
            for &caller_local in &rev_adj[local] {
                if !in_queue[caller_local] {
                    in_queue[caller_local] = true;
                    worklist.push_back(caller_local);
                }
            }
        }
    }
}

fn collect_all_decls<'a>(
    ast: &'a AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &'a Interner,
) -> Vec<DeclItem<'a>> {
    let mut out = Vec::new();
    let mut expr_work: Vec<ExprId> = Vec::new();
    for &raw_did in top_decls {
        if let Some(item) = unwrap_and_build_item(ast, raw_did, resolved, interner, true) {
            expr_work.push(item.body);
            out.push(item);
        }
    }
    let mut kids: Vec<ExprId> = Vec::new();
    while let Some(eid) = expr_work.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if let Expr::Block { stmts, tail } = expr {
            if let Some(t) = tail {
                expr_work.push(*t);
            }
            for &sid in stmts {
                if let Some(&Stmt::Decl(raw_did)) = ast.stmt(sid) {
                    if let Some(item) =
                        unwrap_and_build_item(ast, raw_did, resolved, interner, false)
                    {
                        expr_work.push(item.body);
                        out.push(item);
                    } else {
                        kids.clear();
                        push_stmt_body_exprs(ast, sid, &mut kids);
                        expr_work.extend(kids.iter().copied());
                    }
                } else {
                    kids.clear();
                    push_stmt_body_exprs(ast, sid, &mut kids);
                    expr_work.extend(kids.iter().copied());
                }
            }
        } else {
            kids.clear();
            push_non_block_children(expr, &mut kids);
            expr_work.extend(kids.iter().copied());
        }
    }
    out
}

fn unwrap_and_build_item<'a>(
    ast: &'a AstArena,
    raw_did: DeclId,
    resolved: &ResolvedUnit,
    interner: &'a Interner,
    include_binds: bool,
) -> Option<DeclItem<'a>> {
    let mut did = raw_did;
    let mut annots = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(did) {
        annots.extend(a.iter());
        did = *decl;
    }
    if !include_binds
        && !matches!(
            ast.decl(did),
            Some(Decl::Function { .. } | Decl::Method { .. })
        )
    {
        return None;
    }
    let span = ast.decl_span(did).unwrap_or_else(Span::synthetic);
    let def_id = resolved.decl_def(did)?;
    decl_to_item(ast, interner, did, def_id, annots, span)
}

fn decl_to_item<'a>(
    ast: &'a AstArena,
    interner: &'a Interner,
    did: DeclId,
    def_id: DefId,
    annots: Vec<&'a Annot>,
    span: Span,
) -> Option<DeclItem<'a>> {
    match ast.decl(did)? {
        Decl::Function {
            name,
            params,
            ret_ty,
            body,
            ..
        } => Some(DeclItem {
            def_id,
            sym: Some(*name),
            name: interner.resolve(*name).unwrap_or("fn"),
            receiver_sym: None,
            params,
            ret_ty: *ret_ty,
            annots,
            body: *body,
            is_fn: true,
            span,
        }),
        Decl::Method {
            receiver,
            name,
            params,
            ret_ty,
            body,
            ..
        } => Some(DeclItem {
            def_id,
            sym: Some(*name),
            name: interner.resolve(*name).unwrap_or("method"),
            receiver_sym: Some(*receiver),
            params,
            ret_ty: *ret_ty,
            annots,
            body: *body,
            is_fn: true,
            span,
        }),
        Decl::Bind {
            targets, ty, value, ..
        } => {
            let (sym, name) = match targets.first() {
                Some(BindTarget::Name(s)) => (Some(*s), interner.resolve(*s).unwrap_or("bind")),
                _ => (None, "bind"),
            };
            Some(DeclItem {
                def_id,
                sym,
                name,
                receiver_sym: None,
                params: &[],
                ret_ty: *ty,
                annots,
                body: *value,
                is_fn: false,
                span,
            })
        }
        _ => None,
    }
}

fn seed_fn_summary(
    ast: &AstArena,
    typed: &TypedUnit,
    interner: &Interner,
    item: &DeclItem<'_>,
) -> PrecisionSummary {
    let slot_count = item.params.len() + usize::from(item.receiver_sym.is_some());
    let mut param_names = Vec::with_capacity(slot_count);
    let mut param_constraints = Vec::with_capacity(slot_count);
    if item.receiver_sym.is_some() {
        param_names.push(None);
        param_constraints.push(None);
    }
    for p in item.params {
        param_names.push(Some(p.name));
        let bound =
            p.ty.and_then(|tid| extract_type_precision(ast, tid, interner).upper_bound);
        param_constraints.push(bound);
    }
    let return_constraint = item
        .ret_ty
        .and_then(|tid| extract_type_precision(ast, tid, interner).upper_bound);
    let returns_float = item
        .ret_ty
        .is_some_and(|tid| ast_type_is_float(ast, tid, interner))
        || typed
            .def_type(item.def_id)
            .and_then(|tid| match typed.arena.get(tid) {
                Some(TypeNode::Fn { ret, .. }) => type_float_kind(typed, *ret),
                _ => None,
            })
            .is_some();
    PrecisionSummary {
        return_level: PrecisionLevel::Exact,
        return_origin: None,
        returns_float,
        param_names,
        propagates_param: vec![false; slot_count],
        param_constraints,
        return_constraint,
    }
}
