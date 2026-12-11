//! Iterative `if` / `else if` / trivial-block chain decomposition and
//! `GuardSelect` node emission for [`crate::dag_build`].

use zed_ds::SccResult;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId, Expr, ExprId};

use crate::dag::{CompileNodeId, CompileNodeKind, EdgeKind};
use crate::dag_build::{DagBuilderState, NodeRole};

pub(crate) struct IfJoinInfo {
    pub(crate) if_expr: ExprId,
    pub(crate) wrapper_blocks: Vec<ExprId>,
    pub(crate) is_root: bool,
}

pub(crate) struct IfChainLevel {
    pub(crate) if_expr: ExprId,
    pub(crate) wrapper_blocks: Vec<ExprId>,
    pub(crate) cond: ExprId,
    pub(crate) then_branch: ExprId,
    pub(crate) else_branch: Option<ExprId>,
    pub(crate) span: Span,
}

struct LevelNodes {
    guard_id: CompileNodeId,
    then_id: CompileNodeId,
    else_entry: Option<CompileNodeId>,
    else_join: Option<CompileNodeId>,
    join_id: CompileNodeId,
}

fn unwrap_trivial_if(ast: &AstArena, mut expr: ExprId) -> Option<(ExprId, Vec<ExprId>)> {
    let mut wrappers = Vec::new();
    loop {
        match ast.expr(expr) {
            Some(Expr::If { .. }) => return Some((expr, wrappers)),
            Some(Expr::Block {
                stmts,
                tail: Some(t),
            }) if stmts.is_empty() => {
                wrappers.push(expr);
                expr = *t;
            }
            _ => return None,
        }
    }
}

pub(crate) fn collect_if_chain(
    ast: &AstArena,
    root: ExprId,
    fallback_span: Span,
) -> Vec<IfChainLevel> {
    let mut levels = Vec::new();
    let mut cur = root;
    while let Some((if_expr, wrapper_blocks)) = unwrap_trivial_if(ast, cur) {
        let Some(Expr::If {
            cond,
            then_branch,
            else_branch,
        }) = ast.expr(if_expr)
        else {
            break;
        };
        let span = ast.expr_span(if_expr).unwrap_or(fallback_span);
        levels.push(IfChainLevel {
            if_expr,
            wrapper_blocks,
            cond: *cond,
            then_branch: *then_branch,
            else_branch: *else_branch,
            span,
        });
        if let Some(eb) = *else_branch {
            cur = eb;
        } else {
            break;
        }
    }
    levels
}

impl DagBuilderState<'_> {
    pub(crate) fn add_if_chain_nodes(
        &mut self,
        inner: DeclId,
        def_opt: Option<DefId>,
        sig_id: Option<CompileNodeId>,
        label: &str,
        param_defaults: &[ExprId],
        levels: Vec<IfChainLevel>,
    ) -> CompileNodeId {
        let body_role = def_opt.map_or(NodeRole::TopExpr, NodeRole::FnBody);
        let guard_role = def_opt.map_or(NodeRole::TopExpr, NodeRole::FnGuard);
        let mut nested_else: Option<(CompileNodeId, CompileNodeId, Vec<CompileNodeId>)> = None;
        let mut root_join = CompileNodeId(0);

        for (depth, level) in levels.into_iter().enumerate().rev() {
            let is_root = depth == 0;
            let suffix = if is_root {
                String::new()
            } else {
                format!("::elif{depth}")
            };
            let (else_entry, else_join, mut subtree) =
                self.add_if_else_arm(inner, label, &suffix, body_role, &level, nested_else.take());
            let nodes = self.add_if_level_nodes(
                inner,
                if is_root { def_opt } else { None },
                is_root,
                label,
                &suffix,
                else_entry,
                else_join,
                &level,
            );
            self.wire_if_level(&nodes, body_role, guard_role, &level);
            if is_root {
                if let Some(sid) = sig_id {
                    self.dag.add_edge(sid, nodes.guard_id, EdgeKind::HardDep);
                }
                for &def_expr in param_defaults {
                    self.expr_nodes.push((body_role, nodes.guard_id, def_expr));
                }
                root_join = nodes.join_id;
            } else {
                subtree.extend([nodes.guard_id, nodes.then_id, nodes.join_id]);
                nested_else = Some((nodes.guard_id, nodes.join_id, subtree));
            }
        }
        root_join
    }

    fn add_if_else_arm(
        &mut self,
        inner: DeclId,
        label: &str,
        suffix: &str,
        body_role: NodeRole,
        level: &IfChainLevel,
        nested_else: Option<(CompileNodeId, CompileNodeId, Vec<CompileNodeId>)>,
    ) -> (
        Option<CompileNodeId>,
        Option<CompileNodeId>,
        Vec<CompileNodeId>,
    ) {
        if let Some((cg, cj, cnodes)) = nested_else {
            self.guard_prune_subtrees.insert(cg, cnodes.clone());
            return (Some(cg), Some(cj), cnodes);
        }
        if let Some(eb) = level.else_branch {
            let eid = self.dag.add_node(
                CompileNodeKind::CheckExpr {
                    decl: inner,
                    expr: eb,
                },
                format!("{label}{suffix}::else"),
                self.ast.expr_span(eb).unwrap_or(level.span),
            );
            self.expr_nodes.push((body_role, eid, eb));
            return (Some(eid), Some(eid), vec![eid]);
        }
        (None, None, Vec::new())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "level node emission threads decl, def, root flag, labels, else links, and level metadata"
    )]
    fn add_if_level_nodes(
        &mut self,
        inner: DeclId,
        join_def: Option<DefId>,
        is_root: bool,
        label: &str,
        suffix: &str,
        else_entry: Option<CompileNodeId>,
        else_join: Option<CompileNodeId>,
        level: &IfChainLevel,
    ) -> LevelNodes {
        let then_id = self.dag.add_node(
            CompileNodeKind::CheckExpr {
                decl: inner,
                expr: level.then_branch,
            },
            format!("{label}{suffix}::then"),
            self.ast.expr_span(level.then_branch).unwrap_or(level.span),
        );
        let guard_id = self.dag.add_node(
            CompileNodeKind::GuardSelect {
                decl: inner,
                if_expr: level.if_expr,
                then_node: Some(then_id),
                else_node: else_entry,
            },
            format!("{label}{suffix}::guard"),
            level.span,
        );
        let join_id = self.dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: inner,
                def: join_def,
            },
            format!("{label}{suffix}::join"),
            level.span,
        );
        self.if_join_nodes.insert(
            join_id,
            IfJoinInfo {
                if_expr: level.if_expr,
                wrapper_blocks: level.wrapper_blocks.clone(),
                is_root,
            },
        );
        LevelNodes {
            guard_id,
            then_id,
            else_entry,
            else_join,
            join_id,
        }
    }

    fn wire_if_level(
        &mut self,
        nodes: &LevelNodes,
        body_role: NodeRole,
        guard_role: NodeRole,
        level: &IfChainLevel,
    ) {
        self.dag
            .add_edge(nodes.guard_id, nodes.then_id, EdgeKind::PeOutcome);
        self.dag
            .add_edge(nodes.then_id, nodes.join_id, EdgeKind::HardDep);
        self.dag
            .add_edge(nodes.guard_id, nodes.join_id, EdgeKind::HardDep);
        self.arm_parent_if.insert(nodes.then_id, level.if_expr);
        self.expr_nodes
            .push((body_role, nodes.then_id, level.then_branch));
        self.expr_nodes
            .push((guard_role, nodes.guard_id, level.cond));
        if let (Some(e_entry), Some(e_join)) = (nodes.else_entry, nodes.else_join) {
            self.dag
                .add_edge(nodes.guard_id, e_entry, EdgeKind::PeOutcome);
            self.dag.add_edge(e_join, nodes.join_id, EdgeKind::HardDep);
            self.arm_parent_if.insert(e_join, level.if_expr);
        }
    }

    /// For every cyclic call-graph SCC containing at least one unannotated
    /// callable, wires intra-SCC `callee_sig -> caller_sig` `HardDep` edges
    /// (forming a purely `Iterable` WTO SCC) plus external `HardDep` inputs
    /// into each member's `Sig` node so upstream constants and callees settle
    /// before Bourdoncle WTO return-type inference executes.
    pub(crate) fn wire_wto_sig_sccs(
        &mut self,
        scc: &SccResult,
        call_edges: &[(usize, usize)],
        collected: &[(NodeRole, CompileNodeId, Vec<DefId>)],
    ) {
        let mut self_loop_scc = vec![false; scc.components.len()];
        for &(ci, ti) in call_edges {
            if ci == ti {
                self_loop_scc[scc.component_of[ci] as usize] = true;
            }
        }
        let needs_wto: Vec<bool> = scc
            .components
            .iter()
            .enumerate()
            .map(|(cid, comp)| {
                (comp.len() > 1 || self_loop_scc[cid])
                    && comp.iter().any(|&u| !self.fn_has_ret_ann[u.index()])
            })
            .collect();
        if !needs_wto.iter().any(|&b| b) {
            return;
        }
        for &(ci, ti) in call_edges {
            let cc = scc.component_of[ci] as usize;
            let tc = scc.component_of[ti] as usize;
            if cc == tc
                && needs_wto[cc]
                && let (Some(&callee_sig), Some(&caller_sig)) = (
                    self.def_sig_node.get(&self.fn_defs[ti]),
                    self.def_sig_node.get(&self.fn_defs[ci]),
                )
            {
                self.dag.add_edge(callee_sig, caller_sig, EdgeKind::HardDep);
            }
        }
        for (role, _, refs) in collected {
            let (NodeRole::FnBody(caller_d) | NodeRole::FnGuard(caller_d)) = *role else {
                continue;
            };
            let Some(&ci) = self.fn_idx_by_def.get(&caller_d) else {
                continue;
            };
            let caller_scc = scc.component_of[ci] as usize;
            if !needs_wto[caller_scc] {
                continue;
            }
            let Some(&caller_sig) = self.def_sig_node.get(&caller_d) else {
                continue;
            };
            for &dep in refs {
                self.wire_sig_external_dep(caller_sig, caller_scc, dep, &scc.component_of);
            }
        }
    }

    fn wire_sig_external_dep(
        &mut self,
        caller_sig: CompileNodeId,
        caller_scc: usize,
        dep: DefId,
        fn_scc: &[u32],
    ) {
        if let Some(&bnode) = self.bind_def_node.get(&dep) {
            self.dag.add_edge(bnode, caller_sig, EdgeKind::HardDep);
            return;
        }
        if let Some(&callee_idx) = self.fn_idx_by_def.get(&dep) {
            if fn_scc[callee_idx] as usize != caller_scc {
                let src = if self.fn_has_ret_ann[callee_idx] {
                    self.def_sig_node.get(&dep).copied()
                } else {
                    self.fn_body_done.get(&dep).copied()
                };
                if let Some(s) = src
                    && s != caller_sig
                {
                    self.dag.add_edge(s, caller_sig, EdgeKind::HardDep);
                }
            }
            return;
        }
        if let Some(&anode) = self.alias_def_node.get(&dep)
            && anode != caller_sig
        {
            self.dag.add_edge(anode, caller_sig, EdgeKind::HardDep);
        }
    }
}
