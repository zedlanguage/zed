//! Minimal `O(|body|)` free-variable closure conversion analyzer (`R1-07b`).
//!
//! Uses reusable `zed_ds::BitSet` tables with sparse `O(touched)` reset so
//! lowering closure-heavy modules stays strictly linear `O(V + E)` without ever
//! capturing enclosing environment bindings that are not referenced inside the
//! closure body (including transitive captures for nested closures).

use zed_ds::BitSet;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Param, PatId, StmtId};
use zed_zir::ValueId;

use crate::elab::lower_closure_walk::{
    bind_decl_params, bind_decl_targets, bind_lambda_params, bind_stmt_targets,
    visit_compound_expr, visit_pat, visit_stmt,
};
use crate::elab::{ArgSource, match_call_args, unwrap_annotated};
use crate::env::TypedUnit;
use crate::infer_step::PunSite;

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
    local_fn_decls: Option<FastHashMap<DefId, DeclId>>,
    seen_defaults: FastHashSet<ExprId>,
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
            local_fn_decls: None,
            seen_defaults: FastHashSet::default(),
        }
    }

    fn local_fn_decl(
        &mut self,
        ast: &AstArena,
        resolved: &ResolvedUnit,
        def_id: DefId,
    ) -> Option<DeclId> {
        let map = self.local_fn_decls.get_or_insert_with(|| {
            let mut m = FastHashMap::default();
            for raw in 0..u32::try_from(ast.decl_count()).unwrap_or(0) {
                let did = unwrap_annotated(ast, DeclId(raw));
                if matches!(
                    ast.decl(did),
                    Some(Decl::Function { .. } | Decl::Method { .. })
                ) && let Some(d) = resolved.decl_def(did)
                    && resolved.def(d).is_some_and(|info| !info.is_top)
                {
                    m.insert(d, did);
                }
            }
            m
        });
        map.get(&def_id).copied()
    }

    pub(crate) fn mark_bound(&mut self, def: DefId) {
        let idx = def.index();
        if self.bound_defs.insert(idx) {
            self.touched_bound.push(idx);
        }
    }

    pub(crate) fn push_work(&mut self, step: CapWork) {
        self.work.push(step);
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
        self.seen_defaults.clear();
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum CapWork {
    Expr(ExprId),
    Stmt(StmtId),
    BindStmtTargets(StmtId),
    BindDeclTargets(DeclId),
    BindLambdaParams(ExprId),
    BindDeclParams(DeclId),
    BindName(SymId, Span),
    Pat(PatId),
    PunArg(SymId, Option<PunSite>),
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
    compute_lambda_captures_typed(inputs, None, params, body, scratch)
}

/// Computes exact minimal free variables including selected overloaded local
/// callees and per-hole interpolation converters from `typed`.
#[must_use]
pub(crate) fn compute_lambda_captures_typed(
    inputs: &CaptureInputs<'_>,
    typed: Option<&TypedUnit>,
    params: &[Param],
    body: ExprId,
    scratch: &mut CaptureScratch,
) -> CaptureSet {
    compute_exprs_captures_for_expr(inputs, typed, None, params, &[body], scratch)
}

/// Computes exact minimal free variables across multiple body expressions
/// sharing `params` (used by calculus-register `Expr::Remap` key/val lambdas).
#[must_use]
pub(crate) fn compute_exprs_captures_typed(
    inputs: &CaptureInputs<'_>,
    typed: Option<&TypedUnit>,
    params: &[Param],
    bodies: &[ExprId],
    scratch: &mut CaptureScratch,
) -> CaptureSet {
    compute_exprs_captures_for_expr(inputs, typed, None, params, bodies, scratch)
}

#[must_use]
pub(crate) fn compute_lambda_captures_for_expr(
    inputs: &CaptureInputs<'_>,
    typed: Option<&TypedUnit>,
    lambda_id: Option<ExprId>,
    params: &[Param],
    body: ExprId,
    scratch: &mut CaptureScratch,
) -> CaptureSet {
    compute_exprs_captures_for_expr(inputs, typed, lambda_id, params, &[body], scratch)
}

fn compute_exprs_captures_for_expr(
    inputs: &CaptureInputs<'_>,
    typed: Option<&TypedUnit>,
    lambda_id: Option<ExprId>,
    params: &[Param],
    bodies: &[ExprId],
    scratch: &mut CaptureScratch,
) -> CaptureSet {
    scratch.reset();
    let mut bound_names: Vec<SymId> = Vec::new();
    let mut bound_marks: Vec<usize> = Vec::new();
    let mut captures = CaptureSet::default();
    for &b in bodies.iter().rev() {
        scratch.work.push(CapWork::Expr(b));
    }
    for (i, p) in params.iter().enumerate() {
        bound_names.push(p.name);
        if let Some(&d) = inputs.binder_defs.get(&(p.name, p.span)) {
            scratch.mark_bound(d);
        }
        let pidx = u32::try_from(i).unwrap_or(u32::MAX);
        if let Some(pid) = lambda_id.and_then(|e| inputs.ast.expr_param_pat(e, pidx)) {
            scratch.work.push(CapWork::Pat(pid));
        }
    }

    while let Some(step) = scratch.work.pop() {
        match step {
            CapWork::Expr(eid) => visit_expr(inputs, typed, eid, &mut captures, scratch),
            CapWork::Stmt(sid) => visit_stmt(inputs, sid, &mut bound_names, scratch),
            CapWork::BindStmtTargets(sid) => {
                bind_stmt_targets(inputs, sid, &mut bound_names, scratch);
            }
            CapWork::BindDeclTargets(did) => {
                bind_decl_targets(inputs, did, &mut bound_names, scratch);
            }
            CapWork::BindLambdaParams(eid) => {
                bind_lambda_params(inputs, eid, &mut bound_names, scratch);
            }
            CapWork::BindDeclParams(did) => {
                bind_decl_params(inputs, did, &mut bound_names, scratch);
            }
            CapWork::BindName(sym, span) => {
                bound_names.push(sym);
                if let Some(&def_id) = inputs.binder_defs.get(&(sym, span)) {
                    scratch.mark_bound(def_id);
                }
            }
            CapWork::Pat(pid) => visit_pat(inputs, pid, &mut bound_names, scratch),
            CapWork::PunArg(sym, opt_site) => {
                if let Some(opt_d) =
                    opt_site.and_then(|st| typed.and_then(|t| t.selected_pun_entry(st)))
                {
                    if let Some(d) = opt_d
                        && inputs.outer_locals.contains_key(&d)
                    {
                        scratch.record_free(d, &mut captures.free_defs);
                    }
                } else if !bound_names.contains(&sym)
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

fn record_typed_call_captures(
    inputs: &CaptureInputs<'_>,
    typed: &TypedUnit,
    eid: ExprId,
    captures: &mut CaptureSet,
    scratch: &mut CaptureScratch,
) {
    if let Some(def_id) = typed.selected_call(eid) {
        if inputs.outer_locals.contains_key(&def_id) {
            scratch.record_free(def_id, &mut captures.free_defs);
        }
        queue_omitted_default_captures(inputs, eid, def_id, scratch);
    }
    if let Some(holes) = typed.interp_holes(eid) {
        for def_id in holes.iter().filter_map(|h| h.callee) {
            if inputs.outer_locals.contains_key(&def_id) {
                scratch.record_free(def_id, &mut captures.free_defs);
            }
            if let Some(did) = scratch.local_fn_decl(inputs.ast, inputs.resolved, def_id)
                && let Some(Decl::Function { params, .. }) = inputs.ast.decl(did)
            {
                for de in params.iter().skip(1).filter_map(|p| p.default) {
                    if scratch.seen_defaults.insert(de) {
                        scratch.work.push(CapWork::Expr(de));
                    }
                }
            }
        }
    }
}

fn queue_omitted_default_captures(
    inputs: &CaptureInputs<'_>,
    call_eid: ExprId,
    callee_def: DefId,
    scratch: &mut CaptureScratch,
) {
    let Some(decl_id) = scratch.local_fn_decl(inputs.ast, inputs.resolved, callee_def) else {
        return;
    };
    let (params, is_method) = match inputs.ast.decl(decl_id) {
        Some(Decl::Function { params, .. }) => (params, false),
        Some(Decl::Method { params, .. }) => (params, true),
        _ => return,
    };
    if !params.iter().any(|p| p.default.is_some()) {
        return;
    }
    if matches!(inputs.ast.expr(call_eid), Some(Expr::InfixCall { .. })) {
        for de in params.iter().skip(2).filter_map(|p| p.default) {
            if scratch.seen_defaults.insert(de) {
                scratch.work.push(CapWork::Expr(de));
            }
        }
        return;
    }
    let (receiver, args): (Option<ExprId>, &[zed_syntax::ast::CallArg]) =
        match inputs.ast.expr(call_eid) {
            Some(Expr::Call { args, .. }) => (None, args.as_slice()),
            Some(Expr::MethodCall { receiver, args, .. }) => (Some(*receiver), args.as_slice()),
            Some(Expr::Field { receiver, .. }) => (Some(*receiver), &[]),
            _ => return,
        };
    for src in match_call_args(params, is_method, receiver, args) {
        if let ArgSource::Default(def_expr) = src
            && scratch.seen_defaults.insert(def_expr)
        {
            scratch.work.push(CapWork::Expr(def_expr));
        }
    }
}

fn record_interp_res_captures(
    inputs: &CaptureInputs<'_>,
    eid: ExprId,
    captures: &mut CaptureSet,
    scratch: &mut CaptureScratch,
) {
    match inputs.resolved.expr_resolution(eid) {
        Some(Resolution::Single(def_id)) if inputs.outer_locals.contains_key(def_id) => {
            scratch.record_free(*def_id, &mut captures.free_defs);
        }
        Some(Resolution::Overload(set_id)) => {
            for &def_id in inputs.resolved.overload_candidates(*set_id) {
                if inputs.outer_locals.contains_key(&def_id) {
                    scratch.record_free(def_id, &mut captures.free_defs);
                }
            }
        }
        _ => {}
    }
}

fn visit_expr(
    inputs: &CaptureInputs<'_>,
    typed: Option<&TypedUnit>,
    eid: ExprId,
    captures: &mut CaptureSet,
    scratch: &mut CaptureScratch,
) {
    let Some(expr) = inputs.ast.expr(eid) else {
        return;
    };
    if let Some(t) = typed {
        record_typed_call_captures(inputs, t, eid, captures, scratch);
    }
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
        Expr::StringInterp { parts, .. } => {
            if typed.is_none_or(|t| t.interp_holes(eid).is_none()) {
                record_interp_res_captures(inputs, eid, captures, scratch);
            }
            for p in parts.iter().rev() {
                if let zed_syntax::ast::StringPart::Hole(h) = *p {
                    scratch.work.push(CapWork::Expr(h));
                }
            }
        }
        Expr::Unary { operand, .. }
        | Expr::Annotated { expr: operand, .. }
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
        _ => {
            let span = inputs.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
            visit_compound_expr(eid, span, expr, scratch);
        }
    }
}

#[cfg(test)]
#[path = "lower_closure_tests.rs"]
mod tests;

#[cfg(test)]
mod d1_cov_closure {
    use super::*;
    use crate::elaborate_module_source;
    use zed_intern::Interner;
    use zed_span::{FileId, Span};
    use zed_syntax::ast::Expr;

    #[test]
    fn d1_closure_default_field_and_overload_interp() {
        let src = "main(k: int) -> int = { ov(x: int) -> int = x + k; ov(x: f64) -> f64 = 1; f(a: int, b: int = k) -> int = a + b; ov(1) + f(2) };";
        let mut interner = Interner::new();
        let (mut parsed, resolved, _, _) =
            elaborate_module_source(FileId(0), src, &mut interner).expect("elab");
        let (sp, sym_f) = (Span::synthetic(), interner.intern("f"));
        let e_err = parsed.arena.alloc_expr(Expr::Error, sp);
        let e_field = parsed.arena.alloc_expr(
            Expr::Field {
                receiver: e_err,
                field: sym_f,
            },
            sp,
        );
        let mut outer_locals = FastHashMap::default();
        let mut f_def = None;
        for i in 0..resolved.defs.len() {
            let did = DefId(i as u32);
            outer_locals.insert(did, ValueId(0));
            if resolved.def(did).is_some_and(|d| d.name == sym_f) {
                f_def = Some(did);
            }
        }
        let binder_defs = FastHashMap::default();
        let outer_scope_syms = FastHashMap::default();
        let inputs = CaptureInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            binder_defs: &binder_defs,
            outer_locals: &outer_locals,
            outer_scope_syms: &outer_scope_syms,
            has_this: false,
        };
        let mut scratch = CaptureScratch::with_defs(resolved.defs.len());
        let mut caps = CaptureSet::default();
        if let Some(did) = f_def {
            queue_omitted_default_captures(&inputs, e_field, did, &mut scratch);
            queue_omitted_default_captures(&inputs, e_err, did, &mut scratch);
        }
        // Exercise record_interp_res_captures on None + Overload expr resolution
        record_interp_res_captures(&inputs, e_err, &mut caps, &mut scratch);
        for raw in 0..e_field.0 {
            let eid = ExprId(raw);
            if matches!(resolved.expr_resolution(eid), Some(Resolution::Overload(_))) {
                record_interp_res_captures(&inputs, eid, &mut caps, &mut scratch);
                break;
            }
        }
    }
}
