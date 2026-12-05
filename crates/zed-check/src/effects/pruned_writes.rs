//! Order-independent `O(|AST| + V + E)` propagation of syntactic external
//! writes across statically pruned branches (`design/05-02 §2.5(4)`).
//!
//! Ensures `GuardSelect`-pruned and doubly/transitively pruned Form 0
//! conditionals (in any declaration order) elide to `PURE` without falsely
//! triggering `E_DEAD_EFFECTLESS_BLOCK`, while unconditionally effectless Form 0
//! blocks remain rejected.

#![forbid(unsafe_code)]

use zed_ds::{DiGraph, NodeId as DsNodeId};
use zed_hash::FastHashSet;
use zed_syntax::ast::{Expr, ExprId};

use super::ExternalEffects;
use super::annotate::{direct_expr_effect, is_hof_call_expr};
use super::direct::is_pure_hof_combinator;
use super::graph::GraphBuild;
use super::walk::{stmt_is_non_primed_push, walk_all_body_items};

/// Computes for every node whether its body syntactically reaches an external
/// write through at least one statically pruned branch (directly or through any
/// chain of live/pruned calls in any declaration order).
pub(super) fn compute_pruned_writes(
    gb: &GraphBuild<'_>,
    graph: &DiGraph,
    effs: &[ExternalEffects],
    dead_roots: &[Vec<ExprId>],
    called_params: &FastHashSet<(u32, usize)>,
) -> Vec<bool> {
    let n = gb.nodes.len();
    let mut pruned_writes = vec![false; n];
    let mut rev_dep: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut targets = Vec::new();
    let mut arg_targets = Vec::new();
    let mut called_nodes = Vec::new();

    for (u_idx, roots) in dead_roots.iter().enumerate() {
        let u = DsNodeId(u32::try_from(u_idx).unwrap_or(u32::MAX));
        for &succ in graph.successors(u) {
            rev_dep[succ.index()].push(u_idx);
        }
        for &d in roots {
            called_nodes.clear();
            if scan_dead_subtree_writes(
                gb,
                d,
                effs,
                called_params,
                &mut targets,
                &mut arg_targets,
                &mut called_nodes,
            ) {
                pruned_writes[u_idx] = true;
            }
            for &callee in &called_nodes {
                rev_dep[callee as usize].push(u_idx);
            }
        }
    }

    let mut queue: Vec<usize> = (0..n).filter(|&i| pruned_writes[i]).collect();
    while let Some(v) = queue.pop() {
        for &caller in &rev_dep[v] {
            if !pruned_writes[caller] {
                pruned_writes[caller] = true;
                queue.push(caller);
            }
        }
    }
    pruned_writes
}

fn scan_dead_subtree_writes(
    gb: &GraphBuild<'_>,
    root: ExprId,
    solved_effs: &[ExternalEffects],
    called_params: &FastHashSet<(u32, usize)>,
    targets: &mut Vec<u32>,
    arg_targets: &mut Vec<u32>,
    called_nodes: &mut Vec<u32>,
) -> bool {
    let mut expr_found = false;
    let mut stmt_found = false;
    walk_all_body_items(
        gb.ast,
        root,
        |eid| {
            if direct_expr_effect(gb, eid).writes_external {
                expr_found = true;
            }
            if scan_call_write_targets(
                gb,
                eid,
                solved_effs,
                called_params,
                targets,
                arg_targets,
                called_nodes,
            ) {
                expr_found = true;
            }
        },
        |sid| {
            if !stmt_found && stmt_is_non_primed_push(gb.ast, sid, gb.interner) {
                stmt_found = true;
            }
        },
    );
    expr_found || stmt_found
}

fn scan_call_write_targets(
    gb: &GraphBuild<'_>,
    eid: ExprId,
    solved_effs: &[ExternalEffects],
    called_params: &FastHashSet<(u32, usize)>,
    targets: &mut Vec<u32>,
    arg_targets: &mut Vec<u32>,
    called_nodes: &mut Vec<u32>,
) -> bool {
    let Some(expr) = gb.ast.expr(eid) else {
        return false;
    };
    let (args, offset, is_hof) = match expr {
        Expr::Call { callee, args } => {
            targets.clear();
            gb.resolve_call_callees(eid, Some(*callee), targets);
            (args.as_slice(), 0, is_hof_call_expr(gb, *callee))
        }
        Expr::MethodCall { method, args, .. } | Expr::MutMethodCall { method, args, .. } => {
            targets.clear();
            gb.resolve_method_callees(eid, *method, targets);
            let hof = gb
                .interner
                .resolve(*method)
                .is_some_and(is_pure_hof_combinator);
            (args.as_slice(), 1, hof)
        }
        Expr::InfixCall { .. } => {
            targets.clear();
            gb.resolve_call_callees(eid, None, targets);
            called_nodes.extend(targets.iter().copied());
            return targets
                .iter()
                .any(|&t| solved_effs[t as usize].writes_external);
        }
        _ => return false,
    };
    called_nodes.extend(targets.iter().copied());
    let mut writes = targets
        .iter()
        .any(|&t| solved_effs[t as usize].writes_external);
    for (pos, arg) in args.iter().enumerate() {
        let Some(val) = arg.value else {
            continue;
        };
        let invokes = is_hof
            || targets.iter().any(|&cn| {
                let pidx = gb.match_arg_param_idx(cn, arg, pos + offset);
                called_params.contains(&(cn, pidx))
            });
        if !invokes {
            continue;
        }
        arg_targets.clear();
        gb.resolve_callable_targets(val, arg_targets);
        called_nodes.extend(arg_targets.iter().copied());
        if arg_targets
            .iter()
            .any(|&at| solved_effs[at as usize].writes_external)
        {
            writes = true;
        }
    }
    writes
}
