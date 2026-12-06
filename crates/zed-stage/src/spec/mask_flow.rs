//! Intra-procedural statement, binder, and pattern reverse def-use recording
//! for [`MaskBuilder`] (`design/05-02 §2.10(1)`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Expr, ExprId, InitTarget, Pat, PatField, PatId, Stmt, StmtId};

use crate::ast_walk::collect_expr_def_refs;
use crate::spec::mask::MaskBuilder;

impl MaskBuilder<'_> {
    fn add_local_rev_by_sym(&mut self, fi: usize, sym: SymId, span: Span, refs: &[DefId]) {
        if !refs.is_empty()
            && let Some(&dst) = self.binders.get(&(sym, span))
        {
            self.local_rev
                .entry((fi, dst))
                .or_default()
                .extend(refs.iter().copied());
        }
    }

    pub(super) fn record_stmt_flow(&mut self, fi: usize, sid: StmtId, refs: &mut Vec<DefId>) {
        let span = self.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        match self.ast.stmt(sid) {
            Some(Stmt::While(c) | Stmt::Until(c)) => self.seed_expr(fi, *c, refs),
            Some(Stmt::Bind { targets, value, .. }) => {
                self.record_targets_flow(fi, targets, span, *value, refs);
            }
            Some(Stmt::Initial { target, value, .. }) => {
                self.record_init_flow(fi, target, span, *value, refs);
            }
            _ => {}
        }
    }

    pub(super) fn record_targets_flow(
        &mut self,
        fi: usize,
        targets: &[BindTarget],
        span: Span,
        value: ExprId,
        refs: &mut Vec<DefId>,
    ) {
        let tuple_elems = (targets.len() > 1)
            .then(|| match self.ast.expr(value) {
                Some(Expr::Tuple(xs)) => Some(xs.as_slice()),
                _ => None,
            })
            .flatten();
        if tuple_elems.is_none() {
            refs.clear();
            collect_expr_def_refs(self.ast, self.resolved, value, refs);
            if refs.is_empty() {
                return;
            }
        }
        for (idx, target) in targets.iter().enumerate() {
            let BindTarget::Name(sym) = *target else {
                continue;
            };
            if let Some(elems) = tuple_elems {
                refs.clear();
                if let Some(&elem) = elems.get(idx) {
                    collect_expr_def_refs(self.ast, self.resolved, elem, refs);
                }
            }
            self.add_local_rev_by_sym(fi, sym, span, refs);
        }
    }

    pub(super) fn record_init_flow(
        &mut self,
        fi: usize,
        target: &InitTarget,
        span: Span,
        value: ExprId,
        refs: &mut Vec<DefId>,
    ) {
        let syms: &[SymId] = match target {
            InitTarget::Typed { name, .. } | InitTarget::Indexed { name, .. } => {
                std::slice::from_ref(name)
            }
            InitTarget::Names(syms) => syms,
            InitTarget::FrameBoundary { .. } => &[],
        };
        if syms.is_empty() {
            return;
        }
        refs.clear();
        collect_expr_def_refs(self.ast, self.resolved, value, refs);
        for &sym in syms {
            self.add_local_rev_by_sym(fi, sym, span, refs);
        }
    }

    pub(super) fn record_pat_flow(
        &mut self,
        fi: usize,
        root_pat: PatId,
        source: ExprId,
        refs: &mut Vec<DefId>,
    ) {
        refs.clear();
        collect_expr_def_refs(self.ast, self.resolved, source, refs);
        if refs.is_empty() {
            return;
        }
        let mut pstack = vec![root_pat];
        while let Some(pid) = pstack.pop() {
            let Some(pat) = self.ast.pat(pid) else {
                continue;
            };
            match pat {
                Pat::Name(_)
                | Pat::Is {
                    binder: Some(_), ..
                } => {
                    if let Some(Resolution::Single(dst)) = self.resolved.pat_resolution(pid) {
                        self.local_rev
                            .entry((fi, *dst))
                            .or_default()
                            .extend(refs.iter().copied());
                    }
                }
                Pat::Atom {
                    fields, positional, ..
                } => {
                    self.push_pat_fields(fi, fields, refs, &mut pstack);
                    pstack.extend(positional.iter().copied());
                }
                Pat::Record(fields) | Pat::Ctor { fields, .. } => {
                    self.push_pat_fields(fi, fields, refs, &mut pstack);
                }
                Pat::List { items, rest } => {
                    if let Some(sym) = rest {
                        let sp = self.ast.pat_span(pid).unwrap_or_else(Span::synthetic);
                        let rsp = if items.is_empty() {
                            sp
                        } else {
                            Span::new(sp.file, sp.end, sp.end)
                        };
                        self.add_local_rev_by_sym(fi, *sym, rsp, refs);
                    }
                    pstack.extend(items.iter().copied());
                }
                Pat::Tuple(items) | Pat::Or(items) => pstack.extend(items.iter().copied()),
                _ => {}
            }
        }
    }

    fn push_pat_fields(
        &mut self,
        fi: usize,
        fields: &[PatField],
        refs: &[DefId],
        pstack: &mut Vec<PatId>,
    ) {
        for f in fields {
            if let Some(sub) = f.pat {
                pstack.push(sub);
            } else {
                self.add_local_rev_by_sym(fi, f.name, f.span, refs);
            }
        }
    }
}
