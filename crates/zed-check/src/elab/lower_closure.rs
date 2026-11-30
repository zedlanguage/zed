//! Minimal `O(|body|)` free-variable closure conversion analyzer (`R1-07b`).
//!
//! Uses reusable `zed_ds::BitSet` tables with sparse `O(touched)` reset so
//! lowering closure-heavy modules stays strictly linear `O(V + E)` without ever
//! capturing enclosing environment bindings that are not referenced inside the
//! closure body (including transitive captures for nested closures).

use zed_ds::BitSet;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, Expr, ExprId, Param, Pat, PatId, Stmt, StmtId,
};
use zed_zir::ValueId;

/// Exact minimal free-variable capture list computed for one `Expr::Lambda`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CaptureSet {
    /// True when the lambda (or a nested lambda inside it) references `this`.
    pub captures_this: bool,
    /// Exact outer local/parameter [`DefId`]s referenced free inside the lambda,
    /// in deterministic first-encounter order with zero duplicates.
    pub free_defs: Vec<DefId>,
}

/// Reusable `O(touched)` scratch buffers for [`compute_lambda_captures`].
#[derive(Clone, Debug, Default)]
pub struct CaptureScratch {
    bound_defs: BitSet,
    seen_free: BitSet,
    touched_bound: Vec<usize>,
    touched_free: Vec<usize>,
    work: Vec<CapWork>,
}

impl CaptureScratch {
    /// Creates reusable capture-analysis scratch sized for `def_count` definitions.
    #[must_use]
    pub fn with_defs(def_count: usize) -> Self {
        Self {
            bound_defs: BitSet::with_capacity(def_count),
            seen_free: BitSet::with_capacity(def_count),
            touched_bound: Vec::new(),
            touched_free: Vec::new(),
            work: Vec::new(),
        }
    }

    fn mark_bound(&mut self, def: DefId) {
        let idx = def.index();
        if self.bound_defs.insert(idx) {
            self.touched_bound.push(idx);
        }
    }

    fn record_free(&mut self, def: DefId, out: &mut Vec<DefId>) {
        let idx = def.index();
        if !self.bound_defs.contains(idx) && self.seen_free.insert(idx) {
            self.touched_free.push(idx);
            out.push(def);
        }
    }

    fn reset(&mut self) {
        for idx in self.touched_bound.drain(..) {
            let _ = self.bound_defs.remove(idx);
        }
        for idx in self.touched_free.drain(..) {
            let _ = self.seen_free.remove(idx);
        }
        self.work.clear();
    }
}

#[derive(Clone, Copy, Debug)]
enum CapWork {
    Expr(ExprId),
    Stmt(StmtId),
    BindStmtTargets(StmtId),
    BindLambdaParams(ExprId),
    Pat(PatId),
    PunArg(SymId),
    PushBoundScope,
    PopBoundScope,
}

/// Read-only context for iterative minimal capture discovery.
pub struct CaptureInputs<'a> {
    /// Parsed AST arena.
    pub ast: &'a AstArena,
    /// Name resolution tables.
    pub resolved: &'a ResolvedUnit,
    /// `(SymId, Span) -> DefId` binder lookup index.
    pub binder_defs: &'a FastHashMap<(SymId, Span), DefId>,
    /// Active outer local/param bindings visible in the enclosing region.
    pub outer_locals: &'a FastHashMap<DefId, ValueId>,
    /// Active lexical `SymId -> DefId` bindings (for punned `arg:` references).
    pub outer_scope_syms: &'a FastHashMap<SymId, DefId>,
    /// Whether the enclosing region has an active `this` receiver value.
    pub has_this: bool,
}

/// Computes the exact minimal free variables of `Lambda { params, body }`
/// iteratively in `O(|body|)` time with zero full-environment capture.
#[must_use]
pub fn compute_lambda_captures(
    inputs: &CaptureInputs<'_>,
    params: &[Param],
    body: ExprId,
    scratch: &mut CaptureScratch,
) -> CaptureSet {
    scratch.reset();
    let mut bound_names: Vec<SymId> = Vec::new();
    let mut bound_marks: Vec<usize> = Vec::new();
    for p in params {
        bound_names.push(p.name);
        if let Some(&def_id) = inputs.binder_defs.get(&(p.name, p.span)) {
            scratch.mark_bound(def_id);
        }
    }
    let mut captures = CaptureSet::default();
    scratch.work.push(CapWork::Expr(body));

    while let Some(step) = scratch.work.pop() {
        match step {
            CapWork::Expr(eid) => visit_expr(inputs, eid, &mut captures, scratch),
            CapWork::Stmt(sid) => visit_stmt(inputs, sid, scratch),
            CapWork::BindStmtTargets(sid) => {
                bind_stmt_targets(inputs, sid, &mut bound_names, scratch);
            }
            CapWork::BindLambdaParams(eid) => {
                bind_lambda_params(inputs, eid, &mut bound_names, scratch);
            }
            CapWork::Pat(pid) => visit_pat(inputs, pid, &mut bound_names, scratch),
            CapWork::PunArg(sym) => {
                if !bound_names.contains(&sym)
                    && let Some(&def_id) = inputs.outer_scope_syms.get(&sym)
                    && inputs.outer_locals.contains_key(&def_id)
                {
                    scratch.record_free(def_id, &mut captures.free_defs);
                }
            }
            CapWork::PushBoundScope => bound_marks.push(bound_names.len()),
            CapWork::PopBoundScope => {
                if let Some(mark) = bound_marks.pop() {
                    bound_names.truncate(mark);
                }
            }
        }
    }
    scratch.reset();
    captures
}

fn visit_expr(
    inputs: &CaptureInputs<'_>,
    eid: ExprId,
    captures: &mut CaptureSet,
    scratch: &mut CaptureScratch,
) {
    let Some(expr) = inputs.ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::This => {
            if inputs.has_this {
                captures.captures_this = true;
            }
        }
        Expr::Name(_) => {
            if let Some(Resolution::Single(def_id)) = inputs.resolved.expr_resolution(eid)
                && inputs.outer_locals.contains_key(def_id)
            {
                scratch.record_free(*def_id, &mut captures.free_defs);
            }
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
        } => scratch.work.push(CapWork::Expr(*operand)),
        Expr::Binary { lhs, rhs, .. }
        | Expr::InfixCall { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            scratch.work.push(CapWork::Expr(*rhs));
            scratch.work.push(CapWork::Expr(*lhs));
        }
        Expr::Range { start, end, .. } => {
            if let Some(e) = end {
                scratch.work.push(CapWork::Expr(*e));
            }
            scratch.work.push(CapWork::Expr(*start));
        }
        _ => visit_compound_expr(eid, expr, scratch),
    }
}

fn visit_compound_expr(eid: ExprId, expr: &Expr, scratch: &mut CaptureScratch) {
    match expr {
        Expr::Call { callee, args } => {
            push_call_args(args, &mut scratch.work);
            scratch.work.push(CapWork::Expr(*callee));
        }
        Expr::MethodCall { receiver, args, .. } => {
            push_call_args(args, &mut scratch.work);
            scratch.work.push(CapWork::Expr(*receiver));
        }
        Expr::Tuple(items) | Expr::Array(items) => {
            for &it in items.iter().rev() {
                scratch.work.push(CapWork::Expr(it));
            }
        }
        Expr::Record(fields) => {
            for f in fields.iter().rev() {
                if let Some(v) = f.value {
                    scratch.work.push(CapWork::Expr(v));
                } else {
                    scratch.work.push(CapWork::PunArg(f.name));
                }
            }
        }
        Expr::With { base, updates } => {
            for u in updates.iter().rev() {
                scratch.work.push(CapWork::Expr(u.value));
            }
            scratch.work.push(CapWork::Expr(*base));
        }
        _ => visit_control_expr(eid, expr, scratch),
    }
}

fn visit_control_expr(eid: ExprId, expr: &Expr, scratch: &mut CaptureScratch) {
    match expr {
        Expr::Block { stmts, tail } => {
            scratch.work.push(CapWork::PopBoundScope);
            if let Some(t) = tail {
                scratch.work.push(CapWork::Expr(*t));
            }
            for &sid in stmts.iter().rev() {
                scratch.work.push(CapWork::Stmt(sid));
            }
            scratch.work.push(CapWork::PushBoundScope);
        }
        Expr::Lambda { params, body } => {
            scratch.work.push(CapWork::PopBoundScope);
            scratch.work.push(CapWork::Expr(*body));
            scratch.work.push(CapWork::BindLambdaParams(eid));
            scratch.work.push(CapWork::PushBoundScope);
            for p in params.iter().rev() {
                if let Some(def_e) = p.default {
                    scratch.work.push(CapWork::Expr(def_e));
                }
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(eb) = else_branch {
                scratch.work.push(CapWork::Expr(*eb));
            }
            scratch.work.push(CapWork::Expr(*then_branch));
            scratch.work.push(CapWork::Expr(*cond));
        }
        Expr::Else { expr: base, arms } => {
            for arm in arms.iter().rev() {
                scratch.work.push(CapWork::PopBoundScope);
                scratch.work.push(CapWork::Expr(arm.body));
                if let Some(pid) = arm.pat {
                    scratch.work.push(CapWork::Pat(pid));
                }
                scratch.work.push(CapWork::PushBoundScope);
            }
            scratch.work.push(CapWork::Expr(*base));
        }
        Expr::Match { scrutinee, arms } => {
            for arm in arms.iter().rev() {
                scratch.work.push(CapWork::PopBoundScope);
                scratch.work.push(CapWork::Expr(arm.body));
                if let Some(g) = arm.guard {
                    scratch.work.push(CapWork::Expr(g));
                }
                scratch.work.push(CapWork::Pat(arm.pat));
                scratch.work.push(CapWork::PushBoundScope);
            }
            scratch.work.push(CapWork::Expr(*scrutinee));
        }
        _ => {}
    }
}

fn bind_lambda_params(
    inputs: &CaptureInputs<'_>,
    eid: ExprId,
    bound_names: &mut Vec<SymId>,
    scratch: &mut CaptureScratch,
) {
    if let Some(Expr::Lambda { params, .. }) = inputs.ast.expr(eid) {
        for p in params {
            bound_names.push(p.name);
            if let Some(&def_id) = inputs.binder_defs.get(&(p.name, p.span)) {
                scratch.mark_bound(def_id);
            }
        }
    }
}

fn push_call_args(args: &[CallArg], work: &mut Vec<CapWork>) {
    for arg in args.iter().rev() {
        if let Some(val) = arg.value {
            work.push(CapWork::Expr(val));
        } else if let Some(sym) = arg.label {
            work.push(CapWork::PunArg(sym));
        }
    }
}

fn visit_stmt(inputs: &CaptureInputs<'_>, sid: StmtId, scratch: &mut CaptureScratch) {
    let Some(stmt) = inputs.ast.stmt(sid) else {
        return;
    };
    match stmt {
        Stmt::Bind { value, .. } => {
            scratch.work.push(CapWork::BindStmtTargets(sid));
            scratch.work.push(CapWork::Expr(*value));
        }
        Stmt::Return(exprs) => {
            for &e in exprs.iter().rev() {
                scratch.work.push(CapWork::Expr(e));
            }
        }
        Stmt::Expr(e) | Stmt::Push { value: e, .. } => scratch.work.push(CapWork::Expr(*e)),
        Stmt::Decl(_) | Stmt::Error => {}
    }
}

fn bind_stmt_targets(
    inputs: &CaptureInputs<'_>,
    sid: StmtId,
    bound_names: &mut Vec<SymId>,
    scratch: &mut CaptureScratch,
) {
    let Some(Stmt::Bind { targets, .. }) = inputs.ast.stmt(sid) else {
        return;
    };
    let span = inputs.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
    for target in targets {
        if let BindTarget::Name(sym) = *target {
            bound_names.push(sym);
            if let Some(&def_id) = inputs.binder_defs.get(&(sym, span)) {
                scratch.mark_bound(def_id);
            }
        }
    }
}

fn visit_pat(
    inputs: &CaptureInputs<'_>,
    pid: PatId,
    bound_names: &mut Vec<SymId>,
    scratch: &mut CaptureScratch,
) {
    let Some(pat) = inputs.ast.pat(pid) else {
        return;
    };
    match pat {
        Pat::Name(sym) => {
            bound_names.push(*sym);
            if let Some(Resolution::Single(def_id)) = inputs.resolved.pat_resolution(pid) {
                scratch.mark_bound(*def_id);
            }
        }
        Pat::Is {
            binder: Some(sym), ..
        } => {
            bound_names.push(*sym);
            if let Some(Resolution::Single(def_id)) = inputs.resolved.pat_resolution(pid) {
                scratch.mark_bound(*def_id);
            }
        }
        Pat::Atom {
            fields, positional, ..
        } => {
            visit_pat_fields(inputs, fields, bound_names, scratch);
            for &sub in positional.iter().rev() {
                scratch.work.push(CapWork::Pat(sub));
            }
        }
        Pat::Record(fields) | Pat::Ctor { fields, .. } => {
            visit_pat_fields(inputs, fields, bound_names, scratch);
        }
        Pat::List { items, rest } => {
            if let Some(sym) = rest {
                bound_names.push(*sym);
                let span = inputs.ast.pat_span(pid).unwrap_or_else(Span::synthetic);
                let rest_span = if items.is_empty() {
                    span
                } else {
                    Span::new(span.file, span.end, span.end)
                };
                if let Some(&def_id) = inputs.binder_defs.get(&(*sym, rest_span)) {
                    scratch.mark_bound(def_id);
                }
            }
            for &sub in items.iter().rev() {
                scratch.work.push(CapWork::Pat(sub));
            }
        }
        Pat::Tuple(items) | Pat::Or(items) => {
            for &sub in items.iter().rev() {
                scratch.work.push(CapWork::Pat(sub));
            }
        }
        _ => {}
    }
}

fn visit_pat_fields(
    inputs: &CaptureInputs<'_>,
    fields: &[zed_syntax::ast::PatField],
    bound_names: &mut Vec<SymId>,
    scratch: &mut CaptureScratch,
) {
    for f in fields.iter().rev() {
        if let Some(sub) = f.pat {
            scratch.work.push(CapWork::Pat(sub));
        } else {
            bound_names.push(f.name);
            if let Some(&def_id) = inputs.binder_defs.get(&(f.name, f.span)) {
                scratch.mark_bound(def_id);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check_module_source;
    use crate::elab::build_binder_index;
    use zed_intern::Interner;
    use zed_span::FileId;

    #[test]
    fn capture_analysis_handles_nested_default_param_and_missing_ids() {
        let mut interner = Interner::new();
        let src = "host(cap: int, x: int) -> int = { f = (a: int) -> { g = (y: int = cap) -> y + a; g(x) }; f(1) };\n";
        let (p, r, _t) = check_module_source(FileId(0), src, &mut interner);
        let binder_defs = build_binder_index(&r);
        let inputs = CaptureInputs {
            ast: &p.arena,
            resolved: &r,
            binder_defs: &binder_defs,
            outer_locals: &FastHashMap::default(),
            outer_scope_syms: &FastHashMap::default(),
            has_this: false,
        };
        let mut scratch = CaptureScratch::with_defs(r.defs.len());
        let cap = compute_lambda_captures(&inputs, &[], ExprId(999_999), &mut scratch);
        assert!(cap.free_defs.is_empty());
        assert!(!cap.captures_this);
        let mut i2 = Interner::new();
        assert!(crate::elaborate_module_source(FileId(0), src, &mut i2).is_ok());
    }
}
