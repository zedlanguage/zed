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
                if matches!(ast.decl(did), Some(Decl::Function { .. }))
                    && let Some(d) = resolved.decl_def(did)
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
    let Some(Decl::Function { params, .. }) = inputs.ast.decl(decl_id) else {
        return;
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
    for src in match_call_args(params, false, receiver, args) {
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
mod tests {
    use super::*;
    use crate::check_module_source;
    use crate::elab::build_binder_index;
    use zed_intern::Interner;
    use zed_span::FileId;

    #[test]
    fn capture_analysis_handles_nested_default_param_and_missing_ids() {
        let mut interner = Interner::new();
        let src = "host(cap: int, x: int) -> int = { local f = (a: int) -> { local g = (y: int = cap) -> y + a; g(x) }; f(1) };\n";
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

    fn collect_param_env(
        r: &ResolvedUnit,
    ) -> (FastHashMap<DefId, ValueId>, FastHashMap<SymId, DefId>) {
        let (mut locals, mut syms) = (FastHashMap::default(), FastHashMap::default());
        for (did, def) in r.defs.iter_enumerated() {
            if matches!(def.kind, zed_resolve::DefKind::Param) {
                locals.insert(did, ValueId(0));
                syms.insert(def.name, did);
            }
        }
        (locals, syms)
    }

    #[test]
    fn closure_walk_handles_missing_ids_and_captures_generation_constructs() {
        let mut interner = Interner::new();
        let src = "type Unused = int;\n\
f(xs: [int], r: { a: int }, c1: int, c2: int, c3: int, c4: int, c5: int, c6: int) -> int = {\n\
    local g = () -> { ; @checked k_annot = c1; local k = 1; h(z: int) -> int = k + z;\n\
        _ = match r { { a } -> a }; _ = match xs { [x, y] -> x + y, [hd, ...tl] -> hd + tl.len(), _ -> 0 };\n\
        local w = loop t { initial x: int = c1; initial w::frames[c2].x = 0; initial a[c3] = 0;\n\
            x' = x + t; a[c4] <- x; x*.bump(c5);\n\
            local loc_arr[j in 0..<c6] = loc_arr[j - 1] + j with loc_arr[-1] = c1; until x' > 10; };\n\
        _ = w::frames with bound(c5); h(1) }; g() };\n";
        let (p, r, _t) = check_module_source(FileId(0), src, &mut interner);
        let binder_defs = build_binder_index(&r);
        let (outer_locals, outer_scope_syms) = collect_param_env(&r);
        let inputs = CaptureInputs {
            ast: &p.arena,
            resolved: &r,
            binder_defs: &binder_defs,
            outer_locals: &outer_locals,
            outer_scope_syms: &outer_scope_syms,
            has_this: false,
        };
        let mut scratch = CaptureScratch::with_defs(r.defs.len());
        let mut bound = Vec::new();
        bind_lambda_params(&inputs, ExprId(999_999), &mut bound, &mut scratch);
        bind_decl_params(&inputs, DeclId(999_999), &mut bound, &mut scratch);
        bind_stmt_targets(&inputs, StmtId(999_999), &mut bound, &mut scratch);
        bind_decl_targets(&inputs, DeclId(999_999), &mut bound, &mut scratch);
        visit_stmt(&inputs, StmtId(999_999), &mut bound, &mut scratch);
        visit_pat(&inputs, PatId(999_999), &mut bound, &mut scratch);
        assert!(bound.is_empty());
        let body = (0..p.arena.expr_count())
            .find_map(|i| match p.arena.expr(ExprId(i as u32)) {
                Some(Expr::Lambda { body, .. }) => Some(*body),
                _ => None,
            })
            .expect("lambda body");
        let cap = compute_lambda_captures(&inputs, &[], body, &mut scratch);
        let captured: Vec<&str> = cap
            .free_defs
            .iter()
            .filter_map(|d| r.def(*d).and_then(|info| interner.resolve(info.name)))
            .collect();
        for expected in ["c1", "c2", "c3", "c4", "c5", "c6"] {
            assert!(
                captured.contains(&expected),
                "missing `{expected}` in {captured:?}"
            );
        }
    }
}
