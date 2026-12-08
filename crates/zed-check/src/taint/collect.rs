//! Phase 1 of taint analysis: strictly iterative `O(|AST|)` collection of
//! callables, lambdas, declared parameter/return taint facets, `@sanitizer`
//! boundaries, `@cryptosafe` scopes, and port bindings (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{Decl, DeclId, Expr, ExprId, Param, Stmt, StmtId, TypeId};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};
use crate::struct_import::UnitStructTable;

use super::analyze::{CallableMeta, TaintBuilder, TaintNodeKey};
use super::hof_carry::push_indexed_extra_exprs;
use super::lattice::TaintSet;
use super::sinks::SanitizerAuditEntry;
use super::transfer::{DeclTaintAnnots, extract_ast_type_taint, extract_decl_taint_annots};

impl TaintBuilder<'_> {
    pub(super) fn collect_unit(&mut self, top_decls: &[DeclId]) {
        let struct_table = UnitStructTable::from_unit(self.ast, top_decls);
        let mut decl_work: Vec<(DeclId, bool, bool, Option<u32>)> = top_decls
            .iter()
            .rev()
            .map(|&d| (d, false, true, None))
            .collect();
        let mut expr_work: Vec<(ExprId, bool, Option<u32>)> = Vec::new();
        let mut kids = Vec::new();
        while !decl_work.is_empty() || !expr_work.is_empty() {
            while let Some((did, in_cs, is_top, parent)) = decl_work.pop() {
                self.collect_decl(did, in_cs, is_top, parent, &struct_table, &mut expr_work);
            }
            while let Some((eid, in_cs, parent)) = expr_work.pop() {
                self.collect_expr(
                    eid,
                    in_cs,
                    parent,
                    &mut decl_work,
                    &mut expr_work,
                    &mut kids,
                );
            }
        }
    }

    fn collect_decl(
        &mut self,
        mut did: DeclId,
        mut in_cs: bool,
        is_top: bool,
        parent: Option<u32>,
        struct_table: &UnitStructTable<'_>,
        expr_work: &mut Vec<(ExprId, bool, Option<u32>)>,
    ) {
        let raw_did = did;
        let mut annots = Vec::new();
        while let Some(Decl::Annotated { annots: a, decl }) = self.ast.decl(did) {
            annots.extend(a.iter().cloned());
            did = *decl;
        }
        let meta = extract_decl_taint_annots(self.ast, &annots, self.interner, &mut self.lattice);
        in_cs |= meta.is_cryptosafe;
        let span = self.ast.decl_span(did).unwrap_or_else(Span::synthetic);
        let Some(decl) = self.ast.decl(did) else {
            return;
        };
        match decl {
            Decl::Function { .. } | Decl::Method { .. } | Decl::Signature { .. } => {
                self.collect_callable_decl(did, decl, span, in_cs, parent, meta, expr_work);
            }
            Decl::Bind {
                targets, ty, value, ..
            } => {
                self.collect_bind_decl(
                    did, targets, *ty, *value, span, in_cs, is_top, parent, meta, expr_work,
                );
            }
            Decl::IndexedDef {
                name,
                keys,
                value,
                boundaries,
                ..
            } => {
                self.collect_indexed_decl(
                    did, *name, keys, *value, boundaries, span, in_cs, is_top, parent, meta,
                    expr_work,
                );
            }
            Decl::Expr(value) => self.collect_expr_or_push(
                did,
                *value,
                &[],
                span,
                in_cs,
                is_top,
                parent,
                meta,
                expr_work,
            ),
            Decl::Push { target, value } => self.collect_expr_or_push(
                did,
                *value,
                &target.keys,
                span,
                in_cs,
                is_top,
                parent,
                meta,
                expr_work,
            ),
            Decl::Struct { name, fields, .. } => {
                self.collect_struct_decl(
                    did,
                    raw_did,
                    *name,
                    fields,
                    in_cs,
                    struct_table,
                    expr_work,
                );
            }
            _ => {}
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "top-level expression and push declaration collection registers optional root node and enqueues expressions"
    )]
    fn collect_expr_or_push(
        &mut self,
        did: DeclId,
        value: ExprId,
        keys: &[ExprId],
        span: Span,
        in_cs: bool,
        is_top: bool,
        parent: Option<u32>,
        meta: DeclTaintAnnots,
        expr_work: &mut Vec<(ExprId, bool, Option<u32>)>,
    ) {
        let owner = if is_top {
            Some(self.register_top_expr(did, value, keys.to_vec(), span, in_cs, parent, meta))
        } else {
            parent
        };
        expr_work.push((value, in_cs, owner));
        for &k in keys {
            expr_work.push((k, in_cs, owner));
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "callable decl collection registers function/method node and pushes defaults and body"
    )]
    fn collect_callable_decl(
        &mut self,
        did: DeclId,
        decl: &Decl,
        span: Span,
        in_cs: bool,
        parent: Option<u32>,
        meta: DeclTaintAnnots,
        expr_work: &mut Vec<(ExprId, bool, Option<u32>)>,
    ) {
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
                let is_method = matches!(decl, Decl::Method { .. });
                let fn_nid = self.register_fn(
                    did,
                    *name,
                    span,
                    params,
                    *ret_ty,
                    Some(*body),
                    is_method,
                    in_cs,
                    parent,
                    meta,
                );
                let child_parent = fn_nid.or(parent);
                for p in params {
                    if let Some(d) = p.default {
                        expr_work.push((d, in_cs, child_parent));
                    }
                }
                expr_work.push((*body, in_cs, child_parent));
            }
            Decl::Signature { name, ty, .. } => {
                let _ = self.register_fn(
                    did,
                    *name,
                    span,
                    &[],
                    Some(*ty),
                    None,
                    false,
                    in_cs,
                    parent,
                    meta,
                );
            }
            _ => {}
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "callable registration captures AST signature, span, method flag, cryptosafe flag, parent, and annotations"
    )]
    fn register_fn(
        &mut self,
        did: DeclId,
        name: SymId,
        span: Span,
        params: &[Param],
        ret_ty: Option<TypeId>,
        body: Option<ExprId>,
        is_method: bool,
        in_cs: bool,
        parent: Option<u32>,
        ann: DeclTaintAnnots,
    ) -> Option<u32> {
        let def_id = self.resolved.decl_def(did)?;
        let fn_name = self.interner.resolve(name).unwrap_or("fn").to_owned();
        let ret_taint = ret_ty
            .and_then(|rt| extract_ast_type_taint(self.ast, rt, self.interner, &mut self.lattice));
        let ret_span = ret_ty.and_then(|rt| self.ast.type_span(rt)).unwrap_or(span);
        let param_infos = self.build_param_infos(params, is_method, &fn_name, in_cs);
        let param_name_to_idx = build_param_name_index(&param_infos, usize::from(is_method));
        let default_links: Vec<(u32, usize)> = param_infos
            .iter()
            .enumerate()
            .filter_map(|(i, p)| p.default_nid.map(|d| (d, i)))
            .collect();
        let nid = self.intern_node_with_parent(
            CallableMeta {
                key: TaintNodeKey::Def(def_id),
                name: fn_name.clone(),
                span,
                body,
                extra_exprs: Vec::new(),
                params: param_infos,
                param_name_to_idx,
                is_value_bind: false,
                is_sanitizer: ann.is_sanitizer,
                in_cryptosafe: in_cs,
                is_foreign_source: ann.is_foreign_source,
                declared_annot_taint: ann.declared_taint,
                declared_ret_taint: ret_taint,
                ret_span,
            },
            parent,
        );
        for (dnid, pidx) in default_links {
            self.param_default_owner.insert(dnid, (nid, pidx));
        }
        if is_method {
            self.method_defs.entry(name).or_default().push(nid);
        } else {
            self.fn_defs.entry(name).or_default().push(nid);
        }
        if ann.is_sanitizer {
            let idx = self.sanitizers.len();
            self.sanitizer_by_def.insert(def_id, idx);
            self.sanitizers.push(SanitizerAuditEntry {
                def_id: Some(def_id),
                name: fn_name,
                span,
                observed_input_taint: TaintSet::CLEAN,
                output_taint: ret_taint.unwrap_or(TaintSet::CLEAN),
                call_count: 0,
                is_prelude: false,
            });
        }
        Some(nid)
    }

    fn collect_expr(
        &mut self,
        eid: ExprId,
        mut in_cs: bool,
        parent: Option<u32>,
        decl_work: &mut Vec<(DeclId, bool, bool, Option<u32>)>,
        expr_work: &mut Vec<(ExprId, bool, Option<u32>)>,
        kids: &mut Vec<ExprId>,
    ) {
        let Some(expr) = self.ast.expr(eid) else {
            return;
        };
        in_cs |= self.expr_enters_cryptosafe(expr);
        match expr {
            Expr::Lambda { params, body } => {
                let span = self.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
                let pinfos = self.build_param_infos(params, false, "<lambda>", in_cs);
                let default_links: Vec<(u32, usize)> = pinfos
                    .iter()
                    .enumerate()
                    .filter_map(|(i, p)| p.default_nid.map(|d| (d, i)))
                    .collect();
                let lnid = self.intern_node_with_parent(
                    CallableMeta {
                        key: TaintNodeKey::Lambda(eid),
                        name: "<lambda>".to_owned(),
                        span,
                        body: Some(*body),
                        extra_exprs: Vec::new(),
                        params: pinfos,
                        param_name_to_idx: FastHashMap::default(),
                        is_value_bind: false,
                        is_sanitizer: false,
                        in_cryptosafe: in_cs,
                        is_foreign_source: false,
                        declared_annot_taint: None,
                        declared_ret_taint: None,
                        ret_span: span,
                    },
                    parent,
                );
                for (dnid, pidx) in default_links {
                    self.param_default_owner.insert(dnid, (lnid, pidx));
                }
                for p in params {
                    if let Some(d) = p.default {
                        expr_work.push((d, in_cs, Some(lnid)));
                    }
                }
                expr_work.push((*body, in_cs, Some(lnid)));
            }
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    expr_work.push((*t, in_cs, parent));
                }
                for &sid in stmts {
                    self.collect_stmt(sid, in_cs, parent, decl_work, expr_work, kids);
                }
            }
            _ => {
                if matches!(
                    expr,
                    Expr::Match { .. } | Expr::Else { .. } | Expr::For { .. }
                ) {
                    self.collect_pat_flow_binds(expr, parent);
                }
                kids.clear();
                push_non_block_children(expr, kids);
                for &k in kids.iter() {
                    expr_work.push((k, in_cs, parent));
                }
            }
        }
    }

    fn expr_enters_cryptosafe(&self, expr: &Expr) -> bool {
        match expr {
            Expr::WithFacet { facet, .. } => self.interner.resolve(*facet) == Some("cryptosafe"),
            Expr::Annotated { annots, .. } => annots
                .iter()
                .any(|a| self.interner.resolve(a.name) == Some("cryptosafe")),
            _ => false,
        }
    }

    fn collect_stmt(
        &mut self,
        sid: StmtId,
        in_cs: bool,
        parent: Option<u32>,
        decl_work: &mut Vec<(DeclId, bool, bool, Option<u32>)>,
        expr_work: &mut Vec<(ExprId, bool, Option<u32>)>,
        kids: &mut Vec<ExprId>,
    ) {
        if let Some(Stmt::Decl(did)) = self.ast.stmt(sid) {
            decl_work.push((*did, in_cs, false, parent));
            return;
        }
        if let Some(Stmt::Bind {
            targets, ty, value, ..
        }) = self.ast.stmt(sid)
        {
            let sp = self.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
            self.record_bind_meta(targets, *ty, *value, None, None, sp, None, parent);
        }
        kids.clear();
        push_stmt_body_exprs(self.ast, sid, kids);
        if let Some(Stmt::IndexedDef {
            keys, boundaries, ..
        }) = self.ast.stmt(sid)
        {
            push_indexed_extra_exprs(keys, boundaries, kids);
        }
        for &k in kids.iter() {
            expr_work.push((k, in_cs, parent));
        }
    }

    pub(super) fn intern_node(&mut self, meta: CallableMeta) -> u32 {
        self.intern_node_with_parent(meta, None)
    }

    pub(super) fn intern_node_with_parent(
        &mut self,
        meta: CallableMeta,
        parent: Option<u32>,
    ) -> u32 {
        if let Some(&id) = self.node_idx.get(&meta.key) {
            return id;
        }
        let id = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        self.node_idx.insert(meta.key, id);
        self.nodes.push(meta);
        self.node_parent.push(parent);
        id
    }

    pub(super) fn resolve_call_nodes(
        &self,
        call_eid: ExprId,
        callee: Option<ExprId>,
        out: &mut Vec<u32>,
    ) {
        if let Some(sel) = self.selected_calls
            && let Some(&def_id) = sel.get(call_eid.0)
            && let Some(&nid) = self.node_idx.get(&TaintNodeKey::Def(def_id))
        {
            out.push(nid);
            return;
        }
        let target_eid = callee.unwrap_or(call_eid);
        if callee.is_some()
            && let Some(Expr::Lambda { .. }) = self.ast.expr(target_eid)
        {
            if let Some(&nid) = self.node_idx.get(&TaintNodeKey::Lambda(target_eid)) {
                out.push(nid);
            }
            return;
        }
        match self.resolved.expr_resolution(target_eid) {
            Some(Resolution::Single(def_id)) => {
                if let Some(&nid) = self.node_idx.get(&TaintNodeKey::Def(*def_id))
                    && !self.nodes[nid as usize].is_value_bind
                {
                    out.push(nid);
                } else if let Some(aliased) = self.local_fn_aliases.get(def_id) {
                    out.extend(aliased.iter().copied());
                }
            }
            Some(Resolution::Overload(set_id)) => {
                for &d in self.resolved.overload_candidates(*set_id) {
                    if let Some(&nid) = self.node_idx.get(&TaintNodeKey::Def(d)) {
                        out.push(nid);
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn resolve_method_nodes(&self, call_eid: ExprId, method: SymId, out: &mut Vec<u32>) {
        if let Some(sel) = self.selected_calls
            && let Some(&def_id) = sel.get(call_eid.0)
            && let Some(&nid) = self.node_idx.get(&TaintNodeKey::Def(def_id))
        {
            out.push(nid);
            return;
        }
        if let Some(cands) = self.method_defs.get(&method) {
            out.extend(cands.iter().copied());
        }
    }
}

fn build_param_name_index(
    params: &[super::analyze::ParamTaintInfo],
    skip: usize,
) -> FastHashMap<SymId, usize> {
    let mut map = FastHashMap::with_capacity_and_hasher(params.len(), Default::default());
    for (idx, p) in params.iter().enumerate().skip(skip) {
        map.entry(p.name).or_insert(idx);
    }
    map
}
