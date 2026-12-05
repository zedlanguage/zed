//! Phase A of external-effect inference: strictly `O(|AST| + V + E)` Horn-clause
//! propagation computing which callable parameters are invoked (directly, via
//! forwarding, through built-in pure HOFs, through callable aliases, or inside
//! invoked nested closures).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_syntax::ast::{CallArg, Expr, ExprId};

use super::annotate::is_hof_call_expr;
use super::direct::is_pure_hof_combinator;
use super::graph::{EffNodeKey, GraphBuild};
use super::walk::walk_live_body_exprs;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ParamVertex {
    Param(u32, usize),
    Node(u32),
}

#[derive(Default)]
struct ParamCallGraph {
    vertex_ids: FastHashMap<ParamVertex, u32>,
    vertices: Vec<ParamVertex>,
    direct_called: Vec<bool>,
    adj: Vec<Vec<usize>>,
    rule_head: Vec<u32>,
    rule_rem: Vec<u8>,
}

impl ParamCallGraph {
    fn intern(&mut self, key: ParamVertex) -> u32 {
        if let Some(&id) = self.vertex_ids.get(&key) {
            return id;
        }
        let id = u32::try_from(self.vertices.len()).unwrap_or(u32::MAX);
        self.vertices.push(key);
        self.direct_called.push(false);
        self.adj.push(Vec::new());
        self.vertex_ids.insert(key, id);
        id
    }

    fn mark_direct(&mut self, v: ParamVertex) {
        let id = self.intern(v);
        self.direct_called[id as usize] = true;
    }

    /// Adds Horn clause `premise => head`.
    fn add_imply(&mut self, premise: ParamVertex, head: ParamVertex) {
        let p = self.intern(premise);
        let h = self.intern(head);
        if p == h {
            return;
        }
        let r = self.rule_head.len();
        self.rule_head.push(h);
        self.rule_rem.push(1);
        self.adj[p as usize].push(r);
    }

    /// Adds guarded Horn clause `(gate AND premise) => head`.
    fn add_guarded_imply(&mut self, gate: ParamVertex, premise: ParamVertex, head: ParamVertex) {
        if gate == premise {
            self.add_imply(premise, head);
            return;
        }
        let g = self.intern(gate);
        let p = self.intern(premise);
        let h = self.intern(head);
        if g == h || p == h {
            return;
        }
        let r = self.rule_head.len();
        self.rule_head.push(h);
        self.rule_rem.push(2);
        self.adj[g as usize].push(r);
        self.adj[p as usize].push(r);
    }

    fn solve(mut self) -> FastHashSet<(u32, usize)> {
        let mut called = self.direct_called;
        let mut queue: Vec<u32> = called
            .iter()
            .enumerate()
            .filter(|&(_, &c)| c)
            .map(|(i, _)| u32::try_from(i).unwrap_or(u32::MAX))
            .collect();
        while let Some(v) = queue.pop() {
            for &r in &self.adj[v as usize] {
                if self.rule_rem[r] > 0 {
                    self.rule_rem[r] -= 1;
                    if self.rule_rem[r] == 0 {
                        let h = self.rule_head[r];
                        if !called[h as usize] {
                            called[h as usize] = true;
                            queue.push(h);
                        }
                    }
                }
            }
        }
        self.vertices
            .into_iter()
            .enumerate()
            .filter_map(|(i, v)| match v {
                ParamVertex::Param(owner, pidx) if called[i] => Some((owner, pidx)),
                _ => None,
            })
            .collect()
    }
}

/// Computes the exact set of invoked callable parameters `(node_id, param_idx)`
/// in strictly `O(|AST| + V + E)` time, including parameters captured and
/// invoked inside nested closures passed to pure or user HOFs.
pub(super) fn compute_called_params(gb: &GraphBuild<'_>) -> FastHashSet<(u32, usize)> {
    let mut pg = ParamCallGraph::default();
    let mut callees = Vec::new();
    let mut arg_targets = Vec::new();
    for (nid, meta) in gb.nodes.iter().enumerate() {
        let Some(body) = meta.body else {
            continue;
        };
        let nid_u32 = u32::try_from(nid).unwrap_or(u32::MAX);
        if meta.is_callable_alias {
            if let Some((owner, pidx)) = gb.resolve_expr_param_owner(body) {
                pg.add_imply(ParamVertex::Node(nid_u32), ParamVertex::Param(owner, pidx));
            } else {
                callees.clear();
                gb.resolve_callable_targets(body, &mut callees);
                for &t in &callees {
                    pg.add_imply(ParamVertex::Node(nid_u32), ParamVertex::Node(t));
                }
            }
            continue;
        }
        let is_lambda = matches!(meta.key, EffNodeKey::Lambda(_));
        scan_node_param_calls(
            gb,
            nid_u32,
            is_lambda,
            body,
            &mut pg,
            &mut callees,
            &mut arg_targets,
        );
    }
    if pg.vertices.is_empty() {
        return FastHashSet::default();
    }
    pg.solve()
}

fn scan_node_param_calls(
    gb: &GraphBuild<'_>,
    nid_u32: u32,
    is_lambda: bool,
    body: ExprId,
    pg: &mut ParamCallGraph,
    callees: &mut Vec<u32>,
    arg_targets: &mut Vec<u32>,
) {
    walk_live_body_exprs(gb.ast, gb.dead, body, |eid| {
        let Some(expr) = gb.ast.expr(eid) else {
            return;
        };
        match expr {
            Expr::Call { callee, args } => {
                if let Some((owner, pidx)) = gb.resolve_expr_param_owner(*callee) {
                    let pv = ParamVertex::Param(owner, pidx);
                    if owner == nid_u32 {
                        pg.mark_direct(pv);
                    } else {
                        pg.add_imply(ParamVertex::Node(nid_u32), pv);
                    }
                }
                let is_hof = is_hof_call_expr(gb, *callee);
                callees.clear();
                gb.resolve_call_callees(eid, Some(*callee), callees);
                mark_invoked_callees(nid_u32, is_lambda, callees, pg);
                record_forwarded_args(
                    gb,
                    nid_u32,
                    is_lambda,
                    args,
                    0,
                    is_hof,
                    callees,
                    pg,
                    arg_targets,
                );
            }
            Expr::MethodCall { method, args, .. } | Expr::MutMethodCall { method, args, .. } => {
                let is_hof = gb
                    .interner
                    .resolve(*method)
                    .is_some_and(is_pure_hof_combinator);
                callees.clear();
                gb.resolve_method_callees(eid, *method, callees);
                mark_invoked_callees(nid_u32, is_lambda, callees, pg);
                record_forwarded_args(
                    gb,
                    nid_u32,
                    is_lambda,
                    args,
                    1,
                    is_hof,
                    callees,
                    pg,
                    arg_targets,
                );
            }
            _ => {}
        }
    });
}

fn mark_invoked_callees(
    caller_nid: u32,
    caller_is_lambda: bool,
    callees: &[u32],
    pg: &mut ParamCallGraph,
) {
    for &t in callees {
        if caller_is_lambda {
            pg.add_imply(ParamVertex::Node(caller_nid), ParamVertex::Node(t));
        } else {
            pg.mark_direct(ParamVertex::Node(t));
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "argument forwarder threads graph context, caller id, lambda flag, args, offset, hof flag, callees, graph, and scratch buffer"
)]
fn record_forwarded_args(
    gb: &GraphBuild<'_>,
    nid_u32: u32,
    is_lambda: bool,
    args: &[CallArg],
    pos_offset: usize,
    is_hof: bool,
    callees: &[u32],
    pg: &mut ParamCallGraph,
    arg_targets: &mut Vec<u32>,
) {
    for (pos, arg) in args.iter().enumerate() {
        let Some(val) = arg.value else {
            continue;
        };
        if let Some((owner, pidx)) = gb.resolve_expr_param_owner(val) {
            let head = ParamVertex::Param(owner, pidx);
            let gated = is_lambda && owner != nid_u32;
            connect_forwarded_vertex(
                gb,
                nid_u32,
                gated,
                head,
                arg,
                pos + pos_offset,
                is_hof,
                callees,
                pg,
            );
            continue;
        }
        arg_targets.clear();
        gb.resolve_callable_targets(val, arg_targets);
        for &at in arg_targets.iter() {
            connect_forwarded_vertex(
                gb,
                nid_u32,
                is_lambda,
                ParamVertex::Node(at),
                arg,
                pos + pos_offset,
                is_hof,
                callees,
                pg,
            );
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "forwarding edge connector threads graph context, caller id, gate flag, target vertex, arg, index, hof flag, callees, and graph"
)]
fn connect_forwarded_vertex(
    gb: &GraphBuild<'_>,
    caller_nid: u32,
    gated: bool,
    head: ParamVertex,
    arg: &CallArg,
    arg_pos: usize,
    is_hof: bool,
    callees: &[u32],
    pg: &mut ParamCallGraph,
) {
    if is_hof {
        if gated {
            pg.add_imply(ParamVertex::Node(caller_nid), head);
        } else {
            pg.mark_direct(head);
        }
    }
    for &cn in callees {
        let cidx = gb.match_arg_param_idx(cn, arg, arg_pos);
        let dst = ParamVertex::Param(cn, cidx);
        if gated {
            pg.add_guarded_imply(ParamVertex::Node(caller_nid), dst, head);
        } else {
            pg.add_imply(dst, head);
        }
    }
}
