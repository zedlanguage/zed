//! Iterative `O(V + E)` unused computed-value analysis (`R9-04`,
//! `design/03-05b §4.4`): emits `W_UNUSED_VALUE` for computed local bindings
//! and non-`Empty` expression statements with zero reachable consumers.

#![forbid(unsafe_code)]

mod collect;
mod decls;
mod diag;
mod exprs;
mod stmts;

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind};
use zed_span::Span;
use zed_syntax::ast::{DeclId, ExprId};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;

/// Sink node representing observable external consumers (returns, exposures,
/// external writes, guards, and explicit discards).
const ROOT_NODE: u32 = 0;

/// Record-destructuring field metadata copied from `RecDestructField` for
/// repair generation without borrowing the AST arena.
#[derive(Clone, Copy, Debug)]
struct RecordFieldMeta {
    field: SymId,
    renamed: bool,
    span: Span,
}

/// Surface syntactic category of a tracked block-local binding.
#[derive(Clone, Copy, Debug)]
enum BinderKind {
    /// Plain `x = e;`, `x: T = e;`, or comma multi-bind `a, b = e;`.
    PlainBind { target_idx: usize },
    /// Parenthesized tuple destructuring `(a, b) = e;`.
    TupleBind { target_idx: usize },
    /// Record destructuring `{ a, b } = e;` or `{ a: x, b: y } = e;`.
    RecordBind { field: RecordFieldMeta },
    /// Private loop state initializer `initial x = e;`.
    Initial { target_idx: usize },
    /// Local indexed family `dp[i in 0..<n] = e;`.
    IndexedDef,
    /// Nested local helper function `f(x: int) -> int = ...;`.
    LocalFn,
}

/// Tracked block-local binding candidate for `W_UNUSED_VALUE`.
#[derive(Debug)]
struct BinderRecord {
    def_id: DefId,
    node: u32,
    sym: SymId,
    stmt_span: Span,
    decl_span: Span,
    total_targets: usize,
    kind: BinderKind,
    block_has_bare_return: bool,
    writes_external: bool,
}

/// Semicolon-terminated non-`Empty` expression statement candidate.
#[derive(Clone, Copy, Debug)]
struct ExprStmtRecord {
    expr_id: ExprId,
    stmt_span: Span,
    expr_span: Span,
    writes_external: bool,
}

/// Flat `O(V + E)` directed dependency graph (`consumer -> dependency`).
struct UnusedGraph {
    edges: Vec<Vec<u32>>,
    decl_depth: Vec<u32>,
    scope_owners: Vec<(u32, u32)>,
    def_nodes: FastHashMap<DefId, u32>,
    binders: Vec<BinderRecord>,
    expr_stmts: Vec<ExprStmtRecord>,
    /// Single-target dead update spans (`x' = ...;`) grouped by loop-state `DefId`,
    /// plus a flag noting if any multi-target update also touched that variable.
    loop_updates: FastHashMap<DefId, (Vec<Span>, bool)>,
}

impl UnusedGraph {
    fn new() -> Self {
        Self {
            edges: vec![Vec::new()],
            decl_depth: vec![0],
            scope_owners: Vec::new(),
            def_nodes: FastHashMap::default(),
            binders: Vec::new(),
            expr_stmts: Vec::new(),
            loop_updates: FastHashMap::default(),
        }
    }

    fn alloc_node(&mut self, depth: u32) -> u32 {
        let id = u32::try_from(self.edges.len()).unwrap_or(u32::MAX);
        self.edges.push(Vec::new());
        self.decl_depth.push(depth);
        id
    }

    fn node_for_def(&mut self, def_id: DefId, depth: u32) -> u32 {
        if let Some(&existing) = self.def_nodes.get(&def_id) {
            return existing;
        }
        let id = self.alloc_node(depth);
        self.def_nodes.insert(def_id, id);
        id
    }

    fn set_def_depth(&mut self, def_id: DefId, depth: u32) -> u32 {
        let id = self.node_for_def(def_id, depth);
        if let Some(slot) = self.decl_depth.get_mut(id as usize) {
            *slot = depth;
        }
        id
    }

    fn add_edge(&mut self, consumer: u32, dependency: u32) {
        if consumer != dependency
            && let Some(adj) = self.edges.get_mut(consumer as usize)
        {
            adj.push(dependency);
        }
    }

    fn add_def_edge(&mut self, inputs: &CheckInputs<'_>, consumer: u32, def_id: DefId) {
        if let Some(info) = inputs.resolved.def(def_id)
            && !info.is_top
            && !matches!(info.kind, DefKind::Prelude { .. })
        {
            let dep = self.node_for_def(def_id, 0);
            self.add_edge(consumer, dep);
        }
    }

    fn register_scope_owner(&mut self, node: u32, body_depth: u32) {
        self.scope_owners.push((node, body_depth));
    }

    fn record_loop_update(&mut self, base_def: DefId, stmt_span: Span, single_target: bool) {
        let entry = self.loop_updates.entry(base_def).or_default();
        if single_target {
            entry.0.push(stmt_span);
        } else {
            entry.1 = true;
        }
    }
}

/// Returns `true` when `sym` starts with `_` (explicitly exempt from unused warnings).
fn is_underscore_name(interner: &Interner, sym: SymId) -> bool {
    interner.resolve(sym).is_some_and(|s| s.starts_with('_'))
}

/// Computes live nodes in strictly `O(V + E)` iterative passes:
/// 1. Global reachability from [`ROOT_NODE`].
/// 2. Ascending-`body_depth` local reachability inside dead scope owners so
///    internal helpers of an unused local function/closure/block stay silent
///    while leaving the owner itself and any outer captures dead.
fn compute_liveness(
    edges: &[Vec<u32>],
    decl_depth: &[u32],
    scope_owners: &mut [(u32, u32)],
) -> Vec<bool> {
    let mut live = vec![false; edges.len()];
    let mut stack = vec![ROOT_NODE];
    if let Some(root) = live.first_mut() {
        *root = true;
    }
    drain_reachable(edges, decl_depth, 0, &mut live, &mut stack);

    scope_owners.sort_by_key(|&(_, body_depth)| body_depth);
    for &(owner, body_depth) in scope_owners.iter() {
        if live.get(owner as usize).copied().unwrap_or(true) {
            continue;
        }
        push_neighbors(edges, decl_depth, owner, body_depth, &mut live, &mut stack);
        drain_reachable(edges, decl_depth, body_depth, &mut live, &mut stack);
    }
    live
}

fn push_neighbors(
    edges: &[Vec<u32>],
    decl_depth: &[u32],
    node: u32,
    min_depth: u32,
    live: &mut [bool],
    stack: &mut Vec<u32>,
) {
    if let Some(adj) = edges.get(node as usize) {
        for &v in adj {
            if decl_depth.get(v as usize).copied().unwrap_or(0) >= min_depth
                && let Some(slot) = live.get_mut(v as usize)
                && !*slot
            {
                *slot = true;
                stack.push(v);
            }
        }
    }
}

fn drain_reachable(
    edges: &[Vec<u32>],
    decl_depth: &[u32],
    min_depth: u32,
    live: &mut [bool],
    stack: &mut Vec<u32>,
) {
    while let Some(u) = stack.pop() {
        push_neighbors(edges, decl_depth, u, min_depth, live, stack);
    }
}

/// Runs the downstream-consumer analysis over every callable body in the unit.
pub(crate) fn check_unit_unused_values(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
) {
    let mut graph = UnusedGraph::new();
    collect::collect_unit_graph(env, inputs, top_decls, &mut graph);
    let live = compute_liveness(&graph.edges, &graph.decl_depth, &mut graph.scope_owners);

    let mut pending: Vec<(Span, u8, usize)> = Vec::new();
    for (idx, b) in graph.binders.iter().enumerate() {
        if !live.get(b.node as usize).copied().unwrap_or(false) {
            pending.push((b.stmt_span, 0, idx));
        }
    }
    for (idx, e) in graph.expr_stmts.iter().enumerate() {
        pending.push((e.stmt_span, 1, idx));
    }
    pending.sort_by_key(|&(sp, tag, idx)| (sp.start, sp.end, tag, idx));

    for (_, tag, idx) in pending {
        if tag == 0 {
            let binder = &graph.binders[idx];
            let updates = graph.loop_updates.get(&binder.def_id);
            diag::emit_unused_binder(env, inputs, binder, updates);
        } else {
            let stmt = graph.expr_stmts[idx];
            diag::emit_unused_expr_stmt(env, inputs, stmt);
        }
    }
}
