//! Iterative `if` / `else if` / trivial-block chain decomposition and
//! `GuardSelect` node emission for [`crate::dag_build`].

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
}
