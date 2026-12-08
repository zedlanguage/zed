//! Strictly iterative `O(V + E)` `@deprecated(use: ...)` reference detector and
//! verified `W_DEPRECATED` `BehaviorPreserving` repair synthesizer
//! (`design/04-07 §1.1 & §4.3`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, Decl, DeclId, DisplayExpr, Expr, ExprId, IndexKey, InitTarget,
    PatId, Stmt, StmtId, StringPart,
};

use super::call_loc_hash::peel_annots;
use super::deprecated_repair::{
    DeprecatedDeclInfo, build_site_candidate, collect_deprecated_decls, collect_pat_binders,
    verify_repairs_batch_once,
};
use super::model::DeprecatedSite;

struct DepWalk<'a> {
    ast: &'a AstArena,
    interner: &'a Interner,
    source: Option<&'a str>,
    deprecated: &'a FastHashMap<SymId, DeprecatedDeclInfo>,
    shadowed: FastHashSet<SymId>,
    shadowed_names: FastHashMap<&'a str, u32>,
    undo: Vec<(SymId, bool)>,
    marks: Vec<usize>,
    sites: Vec<DeprecatedSite>,
}

impl<'a> DepWalk<'a> {
    fn push_scope(&mut self) {
        self.marks.push(self.undo.len());
    }

    fn shadow_sym(&mut self, sym: SymId) {
        let prev = self.shadowed.contains(&sym);
        self.shadowed.insert(sym);
        if !prev && let Some(name) = self.interner.resolve(sym) {
            *self.shadowed_names.entry(name).or_insert(0) += 1;
        }
        self.undo.push((sym, prev));
    }

    fn pop_scope(&mut self) {
        let Some(mark) = self.marks.pop() else {
            return;
        };
        while self.undo.len() > mark {
            if let Some((sym, prev)) = self.undo.pop()
                && !prev
            {
                self.shadowed.remove(&sym);
                if let Some(name) = self.interner.resolve(sym)
                    && let Some(c) = self.shadowed_names.get_mut(name)
                {
                    *c -= 1;
                    if *c == 0 {
                        self.shadowed_names.remove(name);
                    }
                }
            }
        }
    }

    fn is_rep_shadowed(&self, info: &DeprecatedDeclInfo) -> bool {
        info.replacement
            .as_deref()
            .is_some_and(|r| self.shadowed_names.contains_key(r))
    }

    fn push_site(&mut self, sym: SymId, info: &DeprecatedDeclInfo, span: Span, is_punned: bool) {
        let cap = self.is_rep_shadowed(info);
        self.sites.push(build_site_candidate(
            sym,
            info,
            span,
            is_punned,
            cap,
            self.source,
            self.interner,
        ));
    }
}

enum WalkTask {
    Expr(ExprId),
    Stmt(StmtId),
    Shadow(SymId),
    ShadowPat(PatId),
    EnterScope,
    PopScope,
}

/// Scans `top_decls` for calls/references to `@deprecated` declarations in `O(V + E)`
/// time, verifying candidate `BehaviorPreserving` edits in at most ONE combined parse.
pub(super) fn check_deprecated_uses(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
    source: Option<&str>,
) -> Vec<DeprecatedSite> {
    let deprecated = collect_deprecated_decls(ast, top_decls, interner);
    if deprecated.is_empty() {
        return Vec::new();
    }

    let mut all_sites = Vec::new();
    for &decl_id in top_decls {
        let (_, inner_id) = peel_annots(ast, decl_id);
        let mut walk = DepWalk {
            ast,
            interner,
            source,
            deprecated: &deprecated,
            shadowed: FastHashSet::default(),
            shadowed_names: FastHashMap::default(),
            undo: Vec::new(),
            marks: Vec::new(),
            sites: Vec::new(),
        };
        let mut stack = Vec::new();
        match ast.decl(inner_id) {
            Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
                for p in params {
                    walk.shadow_sym(p.name);
                }
                stack.push(WalkTask::Expr(*body));
            }
            Some(Decl::Bind { value, .. } | Decl::Push { value, .. }) => {
                stack.push(WalkTask::Expr(*value));
            }
            Some(Decl::IndexedDef {
                value, boundaries, ..
            }) => {
                for b in boundaries {
                    stack.push(WalkTask::Expr(b.value));
                }
                stack.push(WalkTask::Expr(*value));
            }
            _ => {}
        }
        run_walk(&mut walk, &mut stack);
        all_sites.extend(walk.sites);
    }
    verify_repairs_batch_once(&mut all_sites, source);
    all_sites
}

fn run_walk(w: &mut DepWalk<'_>, stack: &mut Vec<WalkTask>) {
    while let Some(task) = stack.pop() {
        match task {
            WalkTask::Shadow(sym) => w.shadow_sym(sym),
            WalkTask::ShadowPat(pid) => {
                for sym in collect_pat_binders(w.ast, pid) {
                    w.shadow_sym(sym);
                }
            }
            WalkTask::EnterScope => w.push_scope(),
            WalkTask::PopScope => w.pop_scope(),
            WalkTask::Expr(id) => step_expr(w, stack, id),
            WalkTask::Stmt(id) => step_stmt(w, stack, id),
        }
    }
}

fn step_expr(w: &mut DepWalk<'_>, stack: &mut Vec<WalkTask>, id: ExprId) {
    let Some(expr) = w.ast.expr(id) else {
        return;
    };
    let span = w.ast.expr_span(id).unwrap_or_else(Span::synthetic);
    match expr {
        Expr::Name(sym) => {
            if !w.shadowed.contains(sym)
                && let Some(info) = w.deprecated.get(sym)
            {
                w.push_site(*sym, info, span, false);
            }
        }
        Expr::InfixCall { op, lhs, rhs } => {
            if !w.shadowed.contains(op)
                && let Some(info) = w.deprecated.get(op)
            {
                w.push_site(*op, info, span, false);
            }
            stack.push(WalkTask::Expr(*rhs));
            stack.push(WalkTask::Expr(*lhs));
        }
        Expr::Call { callee, args } => {
            for arg in args.iter().rev() {
                push_call_arg(w, stack, arg);
            }
            stack.push(WalkTask::Expr(*callee));
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        }
        | Expr::MutMethodCall {
            receiver,
            method,
            args,
        } => {
            if let Some(info) = w.deprecated.get(method) {
                w.push_site(*method, info, span, false);
            }
            for arg in args.iter().rev() {
                push_call_arg(w, stack, arg);
            }
            stack.push(WalkTask::Expr(*receiver));
        }
        _ => step_expr_compound(stack, expr),
    }
}

fn step_expr_compound(stack: &mut Vec<WalkTask>, expr: &Expr) {
    match expr {
        Expr::Block { stmts, tail } => {
            stack.push(WalkTask::PopScope);
            if let Some(t) = tail {
                stack.push(WalkTask::Expr(*t));
            }
            for &s in stmts.iter().rev() {
                stack.push(WalkTask::Stmt(s));
            }
            stack.push(WalkTask::EnterScope);
        }
        Expr::Lambda { params, body } => {
            stack.push(WalkTask::PopScope);
            stack.push(WalkTask::Expr(*body));
            for p in params {
                stack.push(WalkTask::Shadow(p.name));
            }
            for p in params {
                if let Some(d) = p.default {
                    stack.push(WalkTask::Expr(d));
                }
            }
            stack.push(WalkTask::EnterScope);
        }
        Expr::Binary { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            stack.push(WalkTask::Expr(*rhs));
            stack.push(WalkTask::Expr(*lhs));
        }
        Expr::Unary { operand, .. }
        | Expr::Field {
            receiver: operand, ..
        }
        | Expr::SafeField {
            receiver: operand, ..
        }
        | Expr::ReadFacet {
            receiver: operand, ..
        }
        | Expr::Is { expr: operand, .. }
        | Expr::Annotated { expr: operand, .. } => stack.push(WalkTask::Expr(*operand)),
        Expr::Tuple(items)
        | Expr::Array(items)
        | Expr::ParBool {
            operands: items, ..
        }
        | Expr::Display(DisplayExpr::Set(items)) => {
            for &e in items.iter().rev() {
                stack.push(WalkTask::Expr(e));
            }
        }
        Expr::Display(DisplayExpr::Map(pairs)) => {
            for &(k, v) in pairs.iter().rev() {
                stack.push(WalkTask::Expr(v));
                stack.push(WalkTask::Expr(k));
            }
        }
        Expr::Record(fields) => {
            for f in fields.iter().rev() {
                if let Some(v) = f.value {
                    stack.push(WalkTask::Expr(v));
                }
            }
        }
        _ => step_expr_ctrl(stack, expr),
    }
}

fn step_expr_ctrl(stack: &mut Vec<WalkTask>, expr: &Expr) {
    match expr {
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(el) = else_branch {
                stack.push(WalkTask::Expr(*el));
            }
            stack.push(WalkTask::Expr(*then_branch));
            stack.push(WalkTask::Expr(*cond));
        }
        Expr::Else { expr: inner, arms } => {
            for arm in arms.iter().rev() {
                stack.push(WalkTask::Expr(arm.body));
            }
            stack.push(WalkTask::Expr(*inner));
        }
        Expr::Range { start, end, .. } => {
            if let Some(e) = end {
                stack.push(WalkTask::Expr(*e));
            }
            stack.push(WalkTask::Expr(*start));
        }
        Expr::StringInterp { parts, .. } => {
            for p in parts.iter().rev() {
                if let StringPart::Hole(h) = p {
                    stack.push(WalkTask::Expr(*h));
                }
            }
        }
        Expr::With { base, updates } => {
            for u in updates.iter().rev() {
                stack.push(WalkTask::Expr(u.value));
            }
            stack.push(WalkTask::Expr(*base));
        }
        Expr::WithFacet { base, args, .. } => {
            for a in args.iter().rev() {
                if let Some(v) = a.value {
                    stack.push(WalkTask::Expr(v));
                }
            }
            stack.push(WalkTask::Expr(*base));
        }
        _ => step_expr_scoped(stack, expr),
    }
}

fn step_expr_scoped(stack: &mut Vec<WalkTask>, expr: &Expr) {
    match expr {
        Expr::Match { scrutinee, arms } => {
            for arm in arms.iter().rev() {
                stack.push(WalkTask::PopScope);
                stack.push(WalkTask::Expr(arm.body));
                if let Some(g) = arm.guard {
                    stack.push(WalkTask::Expr(g));
                }
                stack.push(WalkTask::ShadowPat(arm.pat));
                stack.push(WalkTask::EnterScope);
            }
            stack.push(WalkTask::Expr(*scrutinee));
        }
        Expr::Loop { step_var, body } => {
            stack.push(WalkTask::PopScope);
            stack.push(WalkTask::Expr(*body));
            if let Some(sv) = step_var {
                stack.push(WalkTask::Shadow(*sv));
            }
            stack.push(WalkTask::EnterScope);
        }
        Expr::For { gens, guard, body } => {
            stack.push(WalkTask::PopScope);
            stack.push(WalkTask::Expr(*body));
            if let Some(g) = guard {
                stack.push(WalkTask::Expr(*g));
            }
            for g in gens.iter().rev() {
                for b in &g.binders {
                    if let BindTarget::Name(sym) = b {
                        stack.push(WalkTask::Shadow(*sym));
                    }
                }
                stack.push(WalkTask::Expr(g.iter));
            }
            stack.push(WalkTask::EnterScope);
        }
        _ => {}
    }
}

fn push_call_arg(w: &mut DepWalk<'_>, stack: &mut Vec<WalkTask>, arg: &CallArg) {
    if let Some(v) = arg.value {
        stack.push(WalkTask::Expr(v));
    } else if let Some(label) = arg.label
        && !w.shadowed.contains(&label)
        && let Some(info) = w.deprecated.get(&label)
    {
        w.push_site(label, info, arg.span, true);
    }
}

fn step_stmt(w: &DepWalk<'_>, stack: &mut Vec<WalkTask>, id: StmtId) {
    let Some(stmt) = w.ast.stmt(id) else {
        return;
    };
    match stmt {
        Stmt::Bind { targets, value, .. } => {
            for t in targets {
                if let BindTarget::Name(sym) = t {
                    stack.push(WalkTask::Shadow(*sym));
                }
            }
            stack.push(WalkTask::Expr(*value));
        }
        Stmt::Initial { target, value, .. } => {
            match target {
                InitTarget::Typed { name, .. } => stack.push(WalkTask::Shadow(*name)),
                InitTarget::Names(names) => {
                    for &n in names {
                        stack.push(WalkTask::Shadow(n));
                    }
                }
                InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => {
                    push_index_keys(stack, keys);
                }
            }
            stack.push(WalkTask::Expr(*value));
        }
        Stmt::Expr(v) | Stmt::While(v) | Stmt::Until(v) => stack.push(WalkTask::Expr(*v)),
        Stmt::Push { target, value } => push_target_value(stack, Some(target), *value),
        Stmt::Emit { target, value } => push_target_value(stack, target.as_ref(), *value),
        Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => {
            for b in boundaries {
                stack.push(WalkTask::Expr(b.value));
                push_index_keys(stack, &b.keys);
            }
            stack.push(WalkTask::Expr(*value));
            push_index_keys(stack, keys);
        }
        Stmt::Return(vs) => {
            for &v in vs.iter().rev() {
                stack.push(WalkTask::Expr(v));
            }
        }
        Stmt::Decl(did) => {
            let (_, inner) = peel_annots(w.ast, *did);
            match w.ast.decl(inner) {
                Some(Decl::Bind { targets, value, .. }) => {
                    for t in targets {
                        if let BindTarget::Name(sym) = t {
                            stack.push(WalkTask::Shadow(*sym));
                        }
                    }
                    stack.push(WalkTask::Expr(*value));
                }
                Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
                    stack.push(WalkTask::PopScope);
                    stack.push(WalkTask::Expr(*body));
                    for p in params {
                        stack.push(WalkTask::Shadow(p.name));
                    }
                    stack.push(WalkTask::EnterScope);
                }
                _ => {}
            }
        }
        Stmt::Break | Stmt::Error => {}
    }
}

fn push_target_value(
    stack: &mut Vec<WalkTask>,
    target: Option<&zed_syntax::ast::PushTarget>,
    value: ExprId,
) {
    if let Some(t) = target {
        for &k in &t.keys {
            stack.push(WalkTask::Expr(k));
        }
    }
    stack.push(WalkTask::Expr(value));
}

fn push_index_keys(stack: &mut Vec<WalkTask>, keys: &[IndexKey]) {
    for k in keys {
        match k {
            IndexKey::Bound { iter, .. } => stack.push(WalkTask::Expr(*iter)),
            IndexKey::Expr { expr, .. } => stack.push(WalkTask::Expr(*expr)),
        }
    }
}
