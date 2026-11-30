//! Construction of a fact-level [`CompileDag`] and [`PureFnTable`] from a
//! parsed & resolved compilation unit (`dag_build`).

use zed_ds::{DiGraphBuilder, NodeId, tarjan_scc};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId};

use crate::ast_walk::{collect_expr_def_refs, unwrap_decl_id};
use crate::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind};
use crate::eval_r1::PureFnTable;

pub(crate) struct BuiltUnitDag {
    pub(crate) dag: CompileDag,
    pub(crate) pure_fns: PureFnTable,
    pub(crate) bind_defs: Vec<(DefId, CompileNodeId)>,
    pub(crate) arm_parent_if: FastHashMap<CompileNodeId, ExprId>,
    pub(crate) if_join_nodes: FastHashMap<CompileNodeId, ExprId>,
}

#[derive(Clone, Copy)]
enum NodeRole {
    TopBind,
    TopExpr,
    FnGuard(DefId),
    FnBody(DefId),
}

struct DagBuilderState<'a> {
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    interner: &'a Interner,
    binder_index: FastHashMap<(SymId, Span), DefId>,
    dag: CompileDag,
    def_sig_node: FastHashMap<DefId, CompileNodeId>,
    fn_body_done: FastHashMap<DefId, CompileNodeId>,
    fn_idx_by_def: FastHashMap<DefId, usize>,
    fn_defs: Vec<DefId>,
    fn_has_ret_ann: Vec<bool>,
    bind_def_node: FastHashMap<DefId, CompileNodeId>,
    bind_defs: Vec<(DefId, CompileNodeId)>,
    alias_def_node: FastHashMap<DefId, CompileNodeId>,
    arm_parent_if: FastHashMap<CompileNodeId, ExprId>,
    if_join_nodes: FastHashMap<CompileNodeId, ExprId>,
    expr_nodes: Vec<(NodeRole, CompileNodeId, ExprId)>,
}

pub(crate) fn build_unit_compile_dag(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) -> BuiltUnitDag {
    let mut pure_fns = PureFnTable::default();
    let mut binder_index = FastHashMap::default();
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if matches!(info.kind, DefKind::Value | DefKind::Local | DefKind::Param) {
            binder_index.insert((info.name, info.span), def_id);
        }
    }
    let mut st = DagBuilderState {
        ast,
        resolved,
        interner,
        binder_index,
        dag: CompileDag::new(),
        def_sig_node: FastHashMap::default(),
        fn_body_done: FastHashMap::default(),
        fn_idx_by_def: FastHashMap::default(),
        fn_defs: Vec::new(),
        fn_has_ret_ann: Vec::new(),
        bind_def_node: FastHashMap::default(),
        bind_defs: Vec::new(),
        alias_def_node: FastHashMap::default(),
        arm_parent_if: FastHashMap::default(),
        if_join_nodes: FastHashMap::default(),
        expr_nodes: Vec::new(),
    };

    for &decl_id in top_decls {
        pure_fns.register_decl(ast, resolved, decl_id);
        st.add_decl(unwrap_decl_id(ast, decl_id));
    }
    pure_fns.finalize_transitive_purity(ast, resolved, interner);
    st.wire_dependencies();

    BuiltUnitDag {
        dag: st.dag,
        pure_fns,
        bind_defs: st.bind_defs,
        arm_parent_if: st.arm_parent_if,
        if_join_nodes: st.if_join_nodes,
    }
}

impl DagBuilderState<'_> {
    fn add_decl(&mut self, inner: DeclId) {
        let span = self.ast.decl_span(inner).unwrap_or_else(Span::synthetic);
        let def_opt = self.resolved.decl_def(inner);
        let Some(decl) = self.ast.decl(inner) else {
            return;
        };
        match decl {
            Decl::Function {
                name, ret_ty, body, ..
            }
            | Decl::Method {
                name, ret_ty, body, ..
            } => {
                let label = self.interner.resolve(*name).unwrap_or("fn").to_owned();
                self.add_callable_decl(inner, def_opt, label, ret_ty.is_some(), *body, span);
            }
            Decl::Bind { targets, value, .. } => {
                let nid = self.dag.add_node(
                    CompileNodeKind::CheckDecl {
                        decl: inner,
                        def: def_opt,
                    },
                    format!("bind#{}", inner.0),
                    span,
                );
                self.register_bind_defs(targets, def_opt, nid, span);
                self.expr_nodes.push((NodeRole::TopBind, nid, *value));
            }
            Decl::Expr(e) | Decl::Push { value: e, .. } => {
                let nid = self.dag.add_node(
                    CompileNodeKind::CheckDecl {
                        decl: inner,
                        def: None,
                    },
                    format!("expr#{}", inner.0),
                    span,
                );
                self.expr_nodes.push((NodeRole::TopExpr, nid, *e));
            }
            Decl::Struct { name, .. } => {
                let label = self.interner.resolve(*name).unwrap_or("struct");
                self.dag.add_node(
                    CompileNodeKind::CheckDecl {
                        decl: inner,
                        def: def_opt,
                    },
                    format!("struct:{label}"),
                    span,
                );
            }
            Decl::TypeAlias { .. } => {
                if let Some(d) = def_opt {
                    let nid =
                        self.dag
                            .add_node(CompileNodeKind::Sig(d), format!("type#{}", d.0), span);
                    self.alias_def_node.insert(d, nid);
                }
            }
            _ => {}
        }
    }

    fn register_bind_defs(
        &mut self,
        targets: &[BindTarget],
        def_opt: Option<DefId>,
        nid: CompileNodeId,
        span: Span,
    ) {
        if targets.len() == 1 {
            if let Some(d) = def_opt {
                self.bind_def_node.insert(d, nid);
                self.bind_defs.push((d, nid));
            }
            return;
        }
        for target in targets {
            if let BindTarget::Name(sym) = *target
                && let Some(&d) = self.binder_index.get(&(sym, span))
            {
                self.bind_def_node.insert(d, nid);
                self.bind_defs.push((d, nid));
            }
        }
    }

    fn add_callable_decl(
        &mut self,
        inner: DeclId,
        def_opt: Option<DefId>,
        label: String,
        has_ret_ann: bool,
        body: ExprId,
        span: Span,
    ) {
        let sig_id = def_opt.map(|d| {
            let sid = self
                .dag
                .add_node(CompileNodeKind::Sig(d), format!("{label}::sig"), span);
            self.def_sig_node.insert(d, sid);
            self.fn_idx_by_def.insert(d, self.fn_defs.len());
            self.fn_defs.push(d);
            self.fn_has_ret_ann.push(has_ret_ann);
            sid
        });
        let done_id = if let Some(Expr::If {
            cond,
            then_branch,
            else_branch,
        }) = self.ast.expr(body)
        {
            self.add_if_callable_nodes(
                inner,
                def_opt,
                sig_id,
                &label,
                body,
                *cond,
                *then_branch,
                *else_branch,
                span,
            )
        } else {
            let nid = self.dag.add_node(
                CompileNodeKind::CheckDecl {
                    decl: inner,
                    def: def_opt,
                },
                label,
                span,
            );
            if let Some(sid) = sig_id {
                self.dag.add_edge(sid, nid, EdgeKind::HardDep);
            }
            let role = def_opt.map_or(NodeRole::TopExpr, NodeRole::FnBody);
            self.expr_nodes.push((role, nid, body));
            nid
        };
        if let Some(d) = def_opt {
            self.fn_body_done.insert(d, done_id);
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "if-bodied callable lowering binds decl, def, sig, label, if_expr, cond, arms, and span"
    )]
    fn add_if_callable_nodes(
        &mut self,
        inner: DeclId,
        def_opt: Option<DefId>,
        sig_id: Option<CompileNodeId>,
        label: &str,
        body: ExprId,
        cond: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
        span: Span,
    ) -> CompileNodeId {
        let then_id = self.dag.add_node(
            CompileNodeKind::CheckExpr {
                decl: inner,
                expr: then_branch,
            },
            format!("{label}::then"),
            self.ast.expr_span(then_branch).unwrap_or(span),
        );
        let else_id = else_branch.map(|eb| {
            self.dag.add_node(
                CompileNodeKind::CheckExpr {
                    decl: inner,
                    expr: eb,
                },
                format!("{label}::else"),
                self.ast.expr_span(eb).unwrap_or(span),
            )
        });
        let guard_id = self.dag.add_node(
            CompileNodeKind::GuardSelect {
                decl: inner,
                if_expr: body,
                then_node: Some(then_id),
                else_node: else_id,
            },
            format!("{label}::guard"),
            span,
        );
        let join_id = self.dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: inner,
                def: def_opt,
            },
            format!("{label}::join"),
            span,
        );
        self.if_join_nodes.insert(join_id, body);
        if let Some(sid) = sig_id {
            self.dag.add_edge(sid, guard_id, EdgeKind::HardDep);
        }
        self.dag.add_edge(guard_id, then_id, EdgeKind::PeOutcome);
        self.dag.add_edge(then_id, join_id, EdgeKind::HardDep);
        self.dag.add_edge(guard_id, join_id, EdgeKind::HardDep);
        self.arm_parent_if.insert(then_id, body);
        let body_role = def_opt.map_or(NodeRole::TopExpr, NodeRole::FnBody);
        let guard_role = def_opt.map_or(NodeRole::TopExpr, NodeRole::FnGuard);
        self.expr_nodes.push((body_role, then_id, then_branch));
        if let (Some(eid), Some(eb)) = (else_id, else_branch) {
            self.dag.add_edge(guard_id, eid, EdgeKind::PeOutcome);
            self.dag.add_edge(eid, join_id, EdgeKind::HardDep);
            self.arm_parent_if.insert(eid, body);
            self.expr_nodes.push((body_role, eid, eb));
        }
        self.expr_nodes.push((guard_role, guard_id, cond));
        join_id
    }

    fn wire_dependencies(&mut self) {
        let mut collected: Vec<(NodeRole, CompileNodeId, Vec<DefId>)> =
            Vec::with_capacity(self.expr_nodes.len());
        let mut call_b = DiGraphBuilder::with_nodes(self.fn_defs.len());
        let mut call_edges: Vec<(usize, usize)> = Vec::new();

        for &(role, node_id, root_expr) in &self.expr_nodes {
            let mut refs = Vec::new();
            collect_expr_def_refs(self.ast, self.resolved, root_expr, &mut refs);
            refs.sort_unstable();
            refs.dedup();
            if let NodeRole::FnBody(caller_d) | NodeRole::FnGuard(caller_d) = role
                && let Some(&ci) = self.fn_idx_by_def.get(&caller_d)
            {
                for &dep in &refs {
                    if let Some(&ti) = self.fn_idx_by_def.get(&dep) {
                        call_b.add_edge(NodeId(ci as u32), NodeId(ti as u32));
                        call_edges.push((ci, ti));
                    }
                }
            }
            collected.push((role, node_id, refs));
        }

        let scc = tarjan_scc(&call_b.build());
        let pe_ready_scc: Vec<CompileNodeId> = (0..scc.components.len())
            .map(|c| {
                self.dag.add_node(
                    CompileNodeKind::Effects(c as u32),
                    format!("pe_ready#scc{c}"),
                    Span::synthetic(),
                )
            })
            .collect();
        for (fn_idx, &d) in self.fn_defs.iter().enumerate() {
            let cid = scc.component_of[fn_idx] as usize;
            if let Some(&done) = self.fn_body_done.get(&d) {
                self.dag
                    .add_edge(done, pe_ready_scc[cid], EdgeKind::PePrecondition);
            }
        }
        for (ci, ti) in call_edges {
            let cc = scc.component_of[ci] as usize;
            let tc = scc.component_of[ti] as usize;
            if cc != tc {
                self.dag
                    .add_edge(pe_ready_scc[tc], pe_ready_scc[cc], EdgeKind::PePrecondition);
            }
        }

        for (role, node_id, refs) in collected {
            for dep in refs {
                self.wire_single_dep(role, node_id, dep, &scc.component_of, &pe_ready_scc);
            }
        }
    }

    fn wire_single_dep(
        &mut self,
        role: NodeRole,
        node_id: CompileNodeId,
        dep: DefId,
        fn_scc: &[u32],
        pe_ready_scc: &[CompileNodeId],
    ) {
        if let Some(&bnode) = self.bind_def_node.get(&dep) {
            if bnode != node_id {
                let kind = if matches!(role, NodeRole::TopBind | NodeRole::FnGuard(_)) {
                    EdgeKind::PePrecondition
                } else {
                    EdgeKind::HardDep
                };
                self.dag.add_edge(bnode, node_id, kind);
            }
            return;
        }
        if let Some(&callee_idx) = self.fn_idx_by_def.get(&dep) {
            let callee_scc = fn_scc[callee_idx] as usize;
            match role {
                NodeRole::TopBind => {
                    self.dag
                        .add_edge(pe_ready_scc[callee_scc], node_id, EdgeKind::PePrecondition);
                }
                NodeRole::FnGuard(caller_d) => {
                    let same = self
                        .fn_idx_by_def
                        .get(&caller_d)
                        .is_some_and(|&ci| fn_scc[ci] as usize == callee_scc);
                    let (src, kind) = if same {
                        (self.def_sig_node.get(&dep).copied(), EdgeKind::HardDep)
                    } else {
                        (Some(pe_ready_scc[callee_scc]), EdgeKind::PePrecondition)
                    };
                    if let Some(s) = src {
                        self.dag.add_edge(s, node_id, kind);
                    }
                }
                NodeRole::FnBody(caller_d) => {
                    let same = self
                        .fn_idx_by_def
                        .get(&caller_d)
                        .is_some_and(|&ci| fn_scc[ci] as usize == callee_scc);
                    let src = if self.fn_has_ret_ann[callee_idx] || same {
                        self.def_sig_node.get(&dep).copied()
                    } else {
                        self.fn_body_done.get(&dep).copied()
                    };
                    if let Some(s) = src
                        && s != node_id
                    {
                        self.dag.add_edge(s, node_id, EdgeKind::HardDep);
                    }
                }
                NodeRole::TopExpr => {
                    let src = if self.fn_has_ret_ann[callee_idx] {
                        self.def_sig_node.get(&dep).copied()
                    } else {
                        self.fn_body_done.get(&dep).copied()
                    };
                    if let Some(s) = src
                        && s != node_id
                    {
                        self.dag.add_edge(s, node_id, EdgeKind::HardDep);
                    }
                }
            }
            return;
        }
        if let Some(&anode) = self.alias_def_node.get(&dep)
            && anode != node_id
        {
            self.dag.add_edge(anode, node_id, EdgeKind::HardDep);
        }
    }
}
