//! Construction of a fact-level [`CompileDag`] and [`PureFnTable`] from a
//! parsed & resolved compilation unit (`dag_build`).

use zed_ds::{DiGraphBuilder, NodeId, tarjan_scc};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId};

use crate::ast_walk::{collect_expr_def_refs, push_expr_children, unwrap_decl_id};
use crate::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind};
pub(crate) use crate::dag_build_if::IfJoinInfo;
use crate::dag_build_if::collect_if_chain;
use crate::eval_r1::PureFnTable;

pub(crate) struct BuiltUnitDag {
    pub(crate) dag: CompileDag,
    pub(crate) pure_fns: PureFnTable,
    pub(crate) bind_defs: Vec<(DefId, CompileNodeId)>,
    pub(crate) def_sig_nodes: FastHashMap<DefId, CompileNodeId>,
    pub(crate) def_to_decl: FastHashMap<DefId, DeclId>,
    pub(crate) arm_parent_if: FastHashMap<CompileNodeId, ExprId>,
    pub(crate) if_join_nodes: FastHashMap<CompileNodeId, IfJoinInfo>,
    pub(crate) guard_prune_subtrees: FastHashMap<CompileNodeId, Vec<CompileNodeId>>,
}

#[derive(Clone, Copy)]
pub(crate) enum NodeRole {
    TopBind,
    TopExpr,
    FnGuard(DefId),
    FnBody(DefId),
}

pub(crate) struct DagBuilderState<'a> {
    pub(crate) ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    interner: &'a Interner,
    binder_index: FastHashMap<(SymId, Span), DefId>,
    pub(crate) dag: CompileDag,
    pub(crate) def_sig_node: FastHashMap<DefId, CompileNodeId>,
    pub(crate) def_to_decl: FastHashMap<DefId, DeclId>,
    pub(crate) fn_body_done: FastHashMap<DefId, CompileNodeId>,
    pub(crate) fn_idx_by_def: FastHashMap<DefId, usize>,
    pub(crate) fn_defs: Vec<DefId>,
    pub(crate) fn_has_ret_ann: Vec<bool>,
    pub(crate) bind_def_node: FastHashMap<DefId, CompileNodeId>,
    bind_defs: Vec<(DefId, CompileNodeId)>,
    pub(crate) alias_def_node: FastHashMap<DefId, CompileNodeId>,
    pub(crate) arm_parent_if: FastHashMap<CompileNodeId, ExprId>,
    pub(crate) if_join_nodes: FastHashMap<CompileNodeId, IfJoinInfo>,
    pub(crate) guard_prune_subtrees: FastHashMap<CompileNodeId, Vec<CompileNodeId>>,
    pub(crate) expr_nodes: Vec<(NodeRole, CompileNodeId, ExprId)>,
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
        def_to_decl: FastHashMap::default(),
        fn_body_done: FastHashMap::default(),
        fn_idx_by_def: FastHashMap::default(),
        fn_defs: Vec::new(),
        fn_has_ret_ann: Vec::new(),
        bind_def_node: FastHashMap::default(),
        bind_defs: Vec::new(),
        alias_def_node: FastHashMap::default(),
        arm_parent_if: FastHashMap::default(),
        if_join_nodes: FastHashMap::default(),
        guard_prune_subtrees: FastHashMap::default(),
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
        def_sig_nodes: st.def_sig_node,
        def_to_decl: st.def_to_decl,
        arm_parent_if: st.arm_parent_if,
        if_join_nodes: st.if_join_nodes,
        guard_prune_subtrees: st.guard_prune_subtrees,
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
                name,
                params,
                ret_ty,
                body,
                ..
            }
            | Decl::Method {
                name,
                params,
                ret_ty,
                body,
                ..
            } => {
                let label = self.interner.resolve(*name).unwrap_or("fn").to_owned();
                let defaults: Vec<ExprId> = params.iter().filter_map(|p| p.default).collect();
                self.add_callable_decl(
                    inner,
                    def_opt,
                    label,
                    ret_ty.is_some(),
                    &defaults,
                    *body,
                    span,
                );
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

    #[expect(
        clippy::too_many_arguments,
        reason = "callable lowering takes decl, def, label, ret flag, param defaults, body, and span"
    )]
    fn add_callable_decl(
        &mut self,
        inner: DeclId,
        def_opt: Option<DefId>,
        label: String,
        has_ret_ann: bool,
        param_defaults: &[ExprId],
        body: ExprId,
        span: Span,
    ) {
        let sig_id = def_opt.map(|d| {
            let sid = self
                .dag
                .add_node(CompileNodeKind::Sig(d), format!("{label}::sig"), span);
            self.def_sig_node.insert(d, sid);
            self.def_to_decl.insert(d, inner);
            self.fn_idx_by_def.insert(d, self.fn_defs.len());
            self.fn_defs.push(d);
            self.fn_has_ret_ann.push(has_ret_ann);
            sid
        });
        let levels = collect_if_chain(self.ast, body, span);
        let done_id = if !levels.is_empty() {
            self.add_if_chain_nodes(inner, def_opt, sig_id, &label, param_defaults, levels)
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
            for &def_expr in param_defaults {
                self.expr_nodes.push((role, nid, def_expr));
            }
            self.expr_nodes.push((role, nid, body));
            nid
        };
        if let Some(d) = def_opt {
            self.fn_body_done.insert(d, done_id);
        }
    }

    fn wire_dependencies(&mut self) {
        let mut collected: Vec<(NodeRole, CompileNodeId, Vec<DefId>)> =
            Vec::with_capacity(self.expr_nodes.len());
        let mut call_b = DiGraphBuilder::with_nodes(self.fn_defs.len());
        let mut call_edges: Vec<(usize, usize)> = Vec::new();

        let mut fact_reads: Vec<Vec<DefId>> = Vec::with_capacity(self.expr_nodes.len());
        for &(role, node_id, root_expr) in &self.expr_nodes {
            let mut refs = Vec::new();
            collect_expr_def_refs(self.ast, self.resolved, root_expr, &mut refs);
            refs.sort_unstable();
            refs.dedup();
            let mut freads = Vec::new();
            collect_fact_read_targets(
                self.ast,
                self.resolved,
                self.interner,
                root_expr,
                &mut freads,
            );
            freads.sort_unstable();
            freads.dedup();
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
            fact_reads.push(freads);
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
        self.wire_wto_sig_sccs(&scc, &call_edges, &collected);
        for (ci, ti) in call_edges {
            let cc = scc.component_of[ci] as usize;
            let tc = scc.component_of[ti] as usize;
            if cc != tc {
                self.dag
                    .add_edge(pe_ready_scc[tc], pe_ready_scc[cc], EdgeKind::PePrecondition);
            }
        }

        for ((role, node_id, refs), freads) in collected.into_iter().zip(fact_reads) {
            self.wire_fact_read_edges(node_id, &freads, &scc.component_of, &pe_ready_scc);
            for dep in refs {
                self.wire_single_dep(role, node_id, dep, &scc.component_of, &pe_ready_scc);
            }
        }
    }

    fn wire_fact_read_edges(
        &mut self,
        node_id: CompileNodeId,
        freads: &[DefId],
        fn_scc: &[u32],
        pe_ready_scc: &[CompileNodeId],
    ) {
        for dep in freads {
            if let Some(&target_idx) = self.fn_idx_by_def.get(dep) {
                let target_scc = fn_scc[target_idx] as usize;
                self.dag
                    .add_edge(pe_ready_scc[target_scc], node_id, EdgeKind::PePrecondition);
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
            let kind = if matches!(role, NodeRole::TopBind | NodeRole::FnGuard(_)) {
                EdgeKind::PePrecondition
            } else {
                EdgeKind::HardDep
            };
            self.dag.add_edge(bnode, node_id, kind);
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

fn is_compile_time_fact_name(name: &str) -> bool {
    matches!(
        name,
        "writesExternal"
            | "readsExternal"
            | "taint"
            | "grants"
            | "capability"
            | "effects"
            | "pure"
            | "total"
            | "cost"
            | "depth"
            | "plan"
            | "zir"
            | "residual"
    )
}

fn collect_fact_read_targets(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    root: ExprId,
    out: &mut Vec<DefId>,
) {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        if let Some(Expr::ReadFacet { receiver, facet }) = ast.expr(eid)
            && interner
                .resolve(*facet)
                .is_some_and(is_compile_time_fact_name)
            && let Some(Resolution::Single(def_id)) = resolved.expr_resolution(*receiver)
        {
            out.push(*def_id);
        }
        push_expr_children(ast, eid, &mut stack);
    }
}
