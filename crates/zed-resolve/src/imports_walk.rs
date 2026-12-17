//! Exhaustive iterative AST import extractor backing [`crate::imports`].

use zed_ds::DenseMap;
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, CallArg, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget, Stmt, StmtId,
    StructField,
};

use crate::imports::{extract_imports_from_ast, import_decl_to_spec};
use crate::lookup::WorkspaceUnitInput;
use crate::model::UnitId;
use crate::units::{ImportSpec, UnitGraph};

enum ImpWork {
    Decl(DeclId),
    Stmt(StmtId),
    Expr(ExprId),
}

/// Extracts ALL [`ImportSpec`] declarations in source order, including nested
/// `import` statements inside any block or sub-expression (iteratively, zero recursion).
#[must_use]
pub fn extract_all_imports_from_ast(arena: &AstArena, top_decls: &[DeclId]) -> Vec<ImportSpec> {
    let mut specs = Vec::new();
    let mut work: Vec<ImpWork> = top_decls.iter().rev().copied().map(ImpWork::Decl).collect();
    while let Some(item) = work.pop() {
        match item {
            ImpWork::Decl(id) => step_decl(arena, id, &mut specs, &mut work),
            ImpWork::Stmt(id) => step_stmt(arena, id, &mut work),
            ImpWork::Expr(id) => step_expr(arena, id, &mut work),
        }
    }
    specs
}

fn step_decl(arena: &AstArena, id: DeclId, specs: &mut Vec<ImportSpec>, work: &mut Vec<ImpWork>) {
    let Some(decl) = arena.decl(id) else {
        return;
    };
    match decl {
        Decl::Import { path, kind, pin } => {
            let span = arena.decl_span(id).unwrap_or_else(Span::synthetic);
            specs.push(import_decl_to_spec(path, kind, *pin, span));
        }
        Decl::Annotated { annots, decl } => {
            work.push(ImpWork::Decl(*decl));
            for a in annots.iter().rev() {
                push_annot_args(a, work);
            }
        }
        Decl::UnitAnnot(a) => push_annot_args(a, work),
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
        } => {
            for tc in tests.iter().rev() {
                work.push(ImpWork::Expr(tc.expected));
                work.push(ImpWork::Expr(tc.input));
            }
            work.push(ImpWork::Expr(*body));
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    work.push(ImpWork::Expr(d));
                }
            }
        }
        Decl::Struct { fields, .. } => {
            for f in fields.iter().rev() {
                if let StructField::Typed {
                    default: Some(d), ..
                } = f
                {
                    work.push(ImpWork::Expr(*d));
                }
            }
        }
        Decl::Bind { value, .. } | Decl::Expr(value) => {
            work.push(ImpWork::Expr(*value));
        }
        Decl::Push { target, value } => {
            work.push(ImpWork::Expr(*value));
            work.extend(target.keys.iter().rev().copied().map(ImpWork::Expr));
        }
        Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => {
            for b in boundaries.iter().rev() {
                work.push(ImpWork::Expr(b.value));
                push_index_keys(&b.keys, work);
            }
            work.push(ImpWork::Expr(*value));
            push_index_keys(keys, work);
        }
        Decl::Interface { .. } | Decl::Law { .. } | Decl::Proof { .. } => {
            push_spec_decl_exprs(decl, work);
        }
        Decl::TypeAlias { .. } | Decl::Signature { .. } | Decl::Error => {}
    }
}

fn push_spec_decl_exprs(decl: &Decl, work: &mut Vec<ImpWork>) {
    match decl {
        Decl::Interface { members, .. } => {
            for m in members.iter().rev() {
                if let zed_syntax::ast::InterfaceMember::Law { body, .. } = m {
                    work.push(ImpWork::Expr(*body));
                }
            }
        }
        Decl::Law { body, proof, .. } => {
            work.extend(proof.map(ImpWork::Expr));
            work.push(ImpWork::Expr(*body));
        }
        Decl::Proof { body, .. } => work.push(ImpWork::Expr(*body)),
        _ => {}
    }
}

fn push_index_keys(keys: &[IndexKey], work: &mut Vec<ImpWork>) {
    for key in keys.iter().rev() {
        match *key {
            IndexKey::Bound { iter, .. } => work.push(ImpWork::Expr(iter)),
            IndexKey::Expr { expr, .. } => work.push(ImpWork::Expr(expr)),
        }
    }
}

fn step_stmt(arena: &AstArena, id: StmtId, work: &mut Vec<ImpWork>) {
    let Some(stmt) = arena.stmt(id) else {
        return;
    };
    match stmt {
        Stmt::Decl(d) => work.push(ImpWork::Decl(*d)),
        Stmt::Bind { value, .. } | Stmt::While(value) | Stmt::Until(value) | Stmt::Expr(value) => {
            work.push(ImpWork::Expr(*value));
        }
        Stmt::Push { target, value } => {
            work.push(ImpWork::Expr(*value));
            work.extend(target.keys.iter().rev().copied().map(ImpWork::Expr));
        }
        Stmt::Emit { target, value } => {
            work.push(ImpWork::Expr(*value));
            if let Some(t) = target {
                work.extend(t.keys.iter().rev().copied().map(ImpWork::Expr));
            }
        }
        Stmt::Initial { target, value, .. } => {
            work.push(ImpWork::Expr(*value));
            if let InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } =
                target
            {
                push_index_keys(keys, work);
            }
        }
        Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => {
            for b in boundaries.iter().rev() {
                work.push(ImpWork::Expr(b.value));
                push_index_keys(&b.keys, work);
            }
            work.push(ImpWork::Expr(*value));
            push_index_keys(keys, work);
        }
        Stmt::Return(es) => {
            for &e in es.iter().rev() {
                work.push(ImpWork::Expr(e));
            }
        }
        Stmt::Break | Stmt::Error => {}
    }
}

fn step_expr(arena: &AstArena, id: ExprId, work: &mut Vec<ImpWork>) {
    let Some(expr) = arena.expr(id) else {
        return;
    };
    match expr {
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                work.push(ImpWork::Expr(*t));
            }
            for &s in stmts.iter().rev() {
                work.push(ImpWork::Stmt(s));
            }
        }
        Expr::Lambda { params, body } => {
            work.push(ImpWork::Expr(*body));
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    work.push(ImpWork::Expr(d));
                }
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(eb) = else_branch {
                work.push(ImpWork::Expr(*eb));
            }
            work.push(ImpWork::Expr(*then_branch));
            work.push(ImpWork::Expr(*cond));
        }
        Expr::Match { scrutinee, arms } => {
            for arm in arms.iter().rev() {
                work.push(ImpWork::Expr(arm.body));
                if let Some(g) = arm.guard {
                    work.push(ImpWork::Expr(g));
                }
            }
            work.push(ImpWork::Expr(*scrutinee));
        }
        Expr::Else { expr, arms } => {
            for arm in arms.iter().rev() {
                work.push(ImpWork::Expr(arm.body));
            }
            work.push(ImpWork::Expr(*expr));
        }
        Expr::For { gens, guard, body } => {
            work.push(ImpWork::Expr(*body));
            if let Some(g) = guard {
                work.push(ImpWork::Expr(*g));
            }
            for g in gens.iter().rev() {
                work.push(ImpWork::Expr(g.iter));
            }
        }
        Expr::Loop { body, .. } => work.push(ImpWork::Expr(*body)),
        other => step_expr_ops(other, work),
    }
}

fn step_expr_ops(expr: &Expr, work: &mut Vec<ImpWork>) {
    match expr {
        Expr::Call { callee, args } => {
            push_call_args(args, work);
            work.push(ImpWork::Expr(*callee));
        }
        Expr::MethodCall { receiver, args, .. }
        | Expr::MutMethodCall { receiver, args, .. }
        | Expr::WithFacet {
            base: receiver,
            args,
            ..
        } => {
            push_call_args(args, work);
            work.push(ImpWork::Expr(*receiver));
        }
        Expr::Without { base, args, .. } => {
            if let Some(a) = args {
                push_call_args(a, work);
            }
            work.push(ImpWork::Expr(*base));
        }
        Expr::Remap(r) => r.for_each_child_expr_rev(|e| work.push(ImpWork::Expr(e))),
        Expr::Binary { lhs, rhs, .. }
        | Expr::InfixCall { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            work.push(ImpWork::Expr(*rhs));
            work.push(ImpWork::Expr(*lhs));
        }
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
        } => work.push(ImpWork::Expr(*operand)),
        Expr::Range { start, end, .. } => {
            if let Some(e) = end {
                work.push(ImpWork::Expr(*e));
            }
            work.push(ImpWork::Expr(*start));
        }
        Expr::StringInterp { parts, .. } => {
            for part in parts.iter().rev() {
                if let zed_syntax::ast::StringPart::Hole(hole) = part {
                    work.push(ImpWork::Expr(*hole));
                }
            }
        }
        other => step_expr_colls(other, work),
    }
}

fn step_expr_colls(expr: &Expr, work: &mut Vec<ImpWork>) {
    match expr {
        Expr::Tuple(items)
        | Expr::Array(items)
        | Expr::ParBool {
            operands: items, ..
        }
        | Expr::Display(zed_syntax::ast::DisplayExpr::Set(items)) => {
            for &e in items.iter().rev() {
                work.push(ImpWork::Expr(e));
            }
        }
        Expr::Display(zed_syntax::ast::DisplayExpr::Map(entries)) => {
            for &(k, v) in entries.iter().rev() {
                work.push(ImpWork::Expr(v));
                work.push(ImpWork::Expr(k));
            }
        }
        Expr::Record(fields) => {
            for f in fields.iter().rev() {
                if let Some(v) = f.value {
                    work.push(ImpWork::Expr(v));
                }
            }
        }
        Expr::With { base, updates } => {
            for u in updates.iter().rev() {
                work.push(ImpWork::Expr(u.value));
            }
            work.push(ImpWork::Expr(*base));
        }
        Expr::Annotated { annots, expr } => {
            work.push(ImpWork::Expr(*expr));
            for a in annots.iter().rev() {
                push_annot_args(a, work);
            }
        }
        _ => {}
    }
}

fn push_annot_args(annot: &Annot, work: &mut Vec<ImpWork>) {
    push_call_args(&annot.args, work);
}

fn push_call_args(args: &[CallArg], work: &mut Vec<ImpWork>) {
    for arg in args.iter().rev() {
        if let Some(v) = arg.value {
            work.push(ImpWork::Expr(v));
        }
    }
}

pub(crate) fn register_workspace_inputs<'a>(
    graph: &mut UnitGraph,
    inputs: &[WorkspaceUnitInput<'a>],
) -> DenseMap<UnitId, WorkspaceUnitInput<'a>> {
    let mut input_map: DenseMap<UnitId, WorkspaceUnitInput<'a>> =
        DenseMap::with_capacity(inputs.len());
    for &inp in inputs {
        let _ = input_map.insert(inp.unit, inp);
        if graph
            .unit(inp.unit)
            .is_some_and(|info| info.imports.is_empty())
        {
            for spec in extract_imports_from_ast(inp.arena, inp.top_decls) {
                graph.add_import(inp.unit, spec);
            }
        }
    }
    input_map
}

pub(crate) fn build_workspace_topo_graph(
    graph: &UnitGraph,
    input_map: &DenseMap<UnitId, WorkspaceUnitInput<'_>>,
) -> UnitGraph {
    let mut topo = UnitGraph::new();
    for (uid, info) in graph.iter() {
        let tid = topo.add_unit(info.path.clone());
        for cap in info.granted_capabilities.iter() {
            topo.grant_capability(tid, cap);
        }
        for cap in info.required_capabilities.iter() {
            topo.require_capability(tid, cap);
        }
        let mut seen_spans = zed_hash::FastHashSet::default();
        let mut seen_synthetic = zed_hash::FastHashSet::default();
        for spec in &info.imports {
            let _ = record_topo_import(&mut seen_spans, &mut seen_synthetic, spec);
            topo.add_import(tid, spec.clone());
        }
        if let Some(&inp) = input_map.get(uid) {
            for spec in extract_all_imports_from_ast(inp.arena, inp.top_decls) {
                if record_topo_import(&mut seen_spans, &mut seen_synthetic, &spec) {
                    topo.add_import(tid, spec);
                }
            }
        }
    }
    topo
}

fn record_topo_import(
    seen_spans: &mut zed_hash::FastHashSet<zed_span::Span>,
    seen_synthetic: &mut zed_hash::FastHashSet<Vec<zed_intern::SymId>>,
    spec: &ImportSpec,
) -> bool {
    if spec.span.is_synthetic() {
        seen_synthetic.insert(spec.path.clone())
    } else {
        seen_spans.insert(spec.span)
    }
}
