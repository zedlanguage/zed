//! Callee-first Tarjan SCC top-level declaration ordering (with `O(V + E)` hub
//! nodes for overload sets) and overload-cache invalidation for
//! [`crate::infer_decl`].

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, OverloadSetId, Resolution, ResolvedUnit};
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Stmt, StructField};

use crate::env::TypeEnv;

/// Evicts any cached overload-set intersection types that contain `def_id`
/// after an unannotated callable's inferred return type updates.
pub(crate) fn invalidate_overload_cache(env: &mut TypeEnv, resolved: &ResolvedUnit, def_id: DefId) {
    env.overload_set_tys.retain(|&sid, _| {
        !resolved
            .overload_set(OverloadSetId(sid))
            .is_some_and(|s| s.candidates.contains(&def_id))
    });
}

/// Orders `top_decls` callee-first via `zed_ds::tarjan_scc` using hub nodes for
/// overload sets so checking unannotated forward references is strictly `O(V + E)`
/// and never observes stale `any` return types on acyclic dependencies.
pub(crate) fn order_top_decls(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
) -> Vec<DeclId> {
    let n = top_decls.len();
    if n < 2 {
        return top_decls.to_vec();
    }
    let (def_to_idx, by_name) = index_unannotated_decls(ast, top_decls, resolved);
    if def_to_idx.is_empty() {
        return top_decls.to_vec();
    }
    let mut collector = DepCollector {
        ast,
        resolved,
        def_to_idx: &def_to_idx,
        by_name: &by_name,
        set_hubs: FastHashMap::default(),
        name_hubs: FastHashMap::default(),
        next_node: n,
        edges: Vec::new(),
    };
    let mut roots = Vec::new();
    for (idx, &raw_id) in top_decls.iter().enumerate() {
        roots.clear();
        collect_decl_root_exprs(ast, raw_id, &mut roots);
        collector.collect_for_decl(idx, &roots);
    }
    let mut gb = DiGraphBuilder::with_nodes(collector.next_node);
    for (u, v) in collector.edges {
        gb.add_edge(DsNodeId(u as u32), DsNodeId(v as u32));
    }
    let graph = gb.build();
    let sccs = tarjan_scc(&graph);
    let mut out = Vec::with_capacity(n);
    for comp in &sccs.components {
        let mut decl_idxs: Vec<usize> = comp
            .iter()
            .map(|node| node.0 as usize)
            .filter(|&i| i < n)
            .collect();
        decl_idxs.sort_unstable();
        for idx in decl_idxs {
            out.push(top_decls[idx]);
        }
    }
    out
}

fn index_unannotated_decls(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
) -> (FastHashMap<DefId, usize>, FastHashMap<SymId, Vec<usize>>) {
    let mut def_to_idx: FastHashMap<DefId, usize> = FastHashMap::default();
    let mut by_name: FastHashMap<SymId, Vec<usize>> = FastHashMap::default();
    for (idx, &raw_id) in top_decls.iter().enumerate() {
        let mut decl_id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(decl_id) {
            decl_id = *decl;
        }
        match ast.decl(decl_id) {
            Some(
                Decl::Function {
                    name, ret_ty: None, ..
                }
                | Decl::Method {
                    name, ret_ty: None, ..
                },
            ) => {
                if let Some(def_id) = resolved.decl_def(decl_id) {
                    def_to_idx.insert(def_id, idx);
                    by_name.entry(*name).or_default().push(idx);
                }
            }
            Some(Decl::Bind { ty: None, .. }) => {
                if let Some(def_id) = resolved.decl_def(decl_id) {
                    def_to_idx.insert(def_id, idx);
                }
            }
            _ => {}
        }
    }
    (def_to_idx, by_name)
}

fn collect_decl_root_exprs(ast: &AstArena, mut id: DeclId, out: &mut Vec<ExprId>) {
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(id) {
        for a in annots {
            out.extend(a.args.iter().filter_map(|arg| arg.value));
        }
        id = *decl;
    }
    match ast.decl(id) {
        Some(
            Decl::Function {
                params,
                body,
                tests,
                ..
            }
            | Decl::Method {
                params,
                body,
                tests,
                ..
            },
        ) => {
            out.extend(params.iter().filter_map(|p| p.default));
            out.push(*body);
            for tc in tests {
                out.push(tc.input);
                out.push(tc.expected);
            }
        }
        Some(Decl::Bind { value, .. } | Decl::Push { value, .. }) => out.push(*value),
        Some(Decl::Expr(e)) => out.push(*e),
        Some(Decl::Struct { fields, .. }) => {
            for f in fields {
                if let StructField::Typed {
                    default: Some(e), ..
                } = f
                {
                    out.push(*e);
                }
            }
        }
        Some(Decl::UnitAnnot(a)) => out.extend(a.args.iter().filter_map(|arg| arg.value)),
        _ => {}
    }
}

struct DepCollector<'a> {
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    def_to_idx: &'a FastHashMap<DefId, usize>,
    by_name: &'a FastHashMap<SymId, Vec<usize>>,
    set_hubs: FastHashMap<OverloadSetId, usize>,
    name_hubs: FastHashMap<SymId, usize>,
    next_node: usize,
    edges: Vec<(usize, usize)>,
}

impl DepCollector<'_> {
    fn collect_for_decl(&mut self, src_idx: usize, roots: &[ExprId]) {
        let mut stack: Vec<ExprId> = roots.to_vec();
        while let Some(eid) = stack.pop() {
            match self.resolved.expr_resolution(eid) {
                Some(Resolution::Single(def_id)) => {
                    if let Some(&dst) = self.def_to_idx.get(def_id)
                        && dst != src_idx
                    {
                        self.edges.push((src_idx, dst));
                    }
                }
                Some(Resolution::Overload(set_id)) => self.link_overload_set(src_idx, *set_id),
                Some(Resolution::Ufcs { method_name, .. }) => {
                    self.link_ufcs_name(src_idx, *method_name);
                }
                _ => {}
            }
            push_expr_children(self.ast, eid, &mut stack);
        }
    }

    fn link_overload_set(&mut self, src_idx: usize, set_id: OverloadSetId) {
        if let Some(&hub) = self.set_hubs.get(&set_id) {
            self.edges.push((src_idx, hub));
            return;
        }
        let Some(set) = self.resolved.overload_set(set_id) else {
            return;
        };
        let targets: Vec<usize> = set
            .candidates
            .iter()
            .filter_map(|d| self.def_to_idx.get(d).copied())
            .collect();
        if targets.is_empty() {
            return;
        }
        let hub = self.next_node;
        self.next_node += 1;
        self.set_hubs.insert(set_id, hub);
        for dst in targets {
            self.edges.push((hub, dst));
        }
        self.edges.push((src_idx, hub));
    }

    fn link_ufcs_name(&mut self, src_idx: usize, name: SymId) {
        if let Some(&hub) = self.name_hubs.get(&name) {
            self.edges.push((src_idx, hub));
            return;
        }
        let Some(targets) = self.by_name.get(&name) else {
            return;
        };
        let hub = self.next_node;
        self.next_node += 1;
        self.name_hubs.insert(name, hub);
        for &dst in targets {
            self.edges.push((hub, dst));
        }
        self.edges.push((src_idx, hub));
    }
}

fn push_expr_children(ast: &AstArena, eid: ExprId, stack: &mut Vec<ExprId>) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Unary { operand, .. }
        | Expr::Is { expr: operand, .. }
        | Expr::Field {
            receiver: operand, ..
        }
        | Expr::SafeField {
            receiver: operand, ..
        }
        | Expr::ReadFacet {
            receiver: operand, ..
        } => stack.push(*operand),
        Expr::Binary { lhs, rhs, .. } | Expr::InfixCall { lhs, rhs, .. } => {
            stack.push(*lhs);
            stack.push(*rhs);
        }
        Expr::Index { receiver, index } => {
            stack.push(*receiver);
            stack.push(*index);
        }
        Expr::Range { start, end, .. } => {
            stack.push(*start);
            if let Some(e) = end {
                stack.push(*e);
            }
        }
        Expr::Tuple(xs) | Expr::Array(xs) => stack.extend(xs.iter().copied()),
        Expr::StringInterp { parts, .. } => {
            for p in parts {
                if let zed_syntax::ast::StringPart::Hole(h) = *p {
                    stack.push(h);
                }
            }
        }
        Expr::Display(zed_syntax::ast::DisplayExpr::Set(xs)) => stack.extend(xs.iter().copied()),
        Expr::Display(zed_syntax::ast::DisplayExpr::Map(es)) => {
            for &(k, v) in es {
                stack.push(k);
                stack.push(v);
            }
        }
        Expr::Display(zed_syntax::ast::DisplayExpr::Empty) => {}
        Expr::Record(fs) => stack.extend(fs.iter().filter_map(|f| f.value)),
        Expr::With { base, updates } => {
            stack.push(*base);
            stack.extend(updates.iter().map(|u| u.value));
        }
        Expr::Call { callee, args } => {
            stack.push(*callee);
            stack.extend(args.iter().filter_map(|a| a.value));
        }
        Expr::MethodCall { receiver, args, .. } => {
            stack.push(*receiver);
            stack.extend(args.iter().filter_map(|a| a.value));
        }
        other => push_compound_children(ast, other, stack),
    }
}

fn push_compound_children(ast: &AstArena, expr: &Expr, stack: &mut Vec<ExprId>) {
    match expr {
        Expr::Lambda { params, body } => {
            stack.extend(params.iter().filter_map(|p| p.default));
            stack.push(*body);
        }
        Expr::Block { stmts, tail } => {
            for &sid in stmts {
                match ast.stmt(sid) {
                    Some(
                        Stmt::Bind { value, .. } | Stmt::Expr(value) | Stmt::Push { value, .. },
                    ) => stack.push(*value),
                    Some(Stmt::Return(vals)) => stack.extend(vals.iter().copied()),
                    Some(Stmt::Decl(did)) => collect_decl_root_exprs(ast, *did, stack),
                    _ => {}
                }
            }
            if let Some(t) = tail {
                stack.push(*t);
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            stack.push(*cond);
            stack.push(*then_branch);
            if let Some(eb) = else_branch {
                stack.push(*eb);
            }
        }
        Expr::Else { expr, arms } => {
            stack.push(*expr);
            stack.extend(arms.iter().map(|a| a.body));
        }
        Expr::Match { scrutinee, arms } => {
            stack.push(*scrutinee);
            for a in arms {
                if let Some(g) = a.guard {
                    stack.push(g);
                }
                stack.push(a.body);
            }
        }
        Expr::For { gens, guard, body } => {
            stack.extend(gens.iter().map(|g| g.iter));
            if let Some(g) = guard {
                stack.push(*g);
            }
            stack.push(*body);
        }
        _ => {}
    }
}
