//! Phase 1 of taint analysis: strictly iterative `O(|AST|)` collection of
//! callables, lambdas, declared parameter/return taint facets, `@sanitizer`
//! boundaries, `@cryptosafe` scopes, and port bindings (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Decl, DeclId, Expr, ExprId, Param, Stmt, StmtId, TypeId};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};

use super::analyze::{CallableMeta, ParamTaintInfo, TaintBuilder, TaintNodeKey};
use super::lattice::TaintSet;
use super::sinks::SanitizerAuditEntry;
use super::transfer::{
    DeclTaintAnnots, TaintVal, extract_ast_type_taint, extract_decl_taint_annots,
    extract_secret_subset, is_domain_read_method, is_domain_taint_method, is_elem_transform_method,
    is_taint_label_builtin_port,
};

impl TaintBuilder<'_> {
    pub(super) fn collect_unit(&mut self, top_decls: &[DeclId]) {
        let mut decl_work: Vec<(DeclId, bool, bool)> =
            top_decls.iter().rev().map(|&d| (d, false, true)).collect();
        let mut expr_work: Vec<(ExprId, bool)> = Vec::new();
        let mut kids = Vec::new();
        while !decl_work.is_empty() || !expr_work.is_empty() {
            while let Some((did, in_cs, is_top)) = decl_work.pop() {
                self.collect_decl(did, in_cs, is_top, &mut expr_work);
            }
            while let Some((eid, in_cs)) = expr_work.pop() {
                self.collect_expr(eid, in_cs, &mut decl_work, &mut expr_work, &mut kids);
            }
        }
    }

    fn collect_decl(
        &mut self,
        mut did: DeclId,
        mut in_cs: bool,
        is_top: bool,
        expr_work: &mut Vec<(ExprId, bool)>,
    ) {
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
                self.collect_callable_decl(did, decl, span, in_cs, meta, expr_work);
            }
            Decl::Bind {
                targets, ty, value, ..
            } => {
                let decl_def = self.resolved.decl_def(did);
                self.record_bind_meta(targets, *ty, *value, decl_def, span, meta.declared_taint);
                if is_top {
                    self.register_top_bind(did, targets, *value, decl_def, span, in_cs, meta);
                }
                expr_work.push((*value, in_cs));
            }
            Decl::Expr(e) | Decl::IndexedDef { value: e, .. } => {
                if is_top {
                    self.register_top_expr(did, *e, Vec::new(), span, in_cs, meta);
                }
                expr_work.push((*e, in_cs));
            }
            Decl::Struct { name, fields, .. } => {
                self.collect_struct_decl(*name, fields, in_cs, expr_work);
            }
            Decl::Push { target, value } => {
                if is_top {
                    self.register_top_expr(did, *value, target.keys.clone(), span, in_cs, meta);
                }
                expr_work.push((*value, in_cs));
                for &k in &target.keys {
                    expr_work.push((k, in_cs));
                }
            }
            _ => {}
        }
    }

    fn collect_callable_decl(
        &mut self,
        did: DeclId,
        decl: &Decl,
        span: Span,
        in_cs: bool,
        meta: DeclTaintAnnots,
        expr_work: &mut Vec<(ExprId, bool)>,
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
                self.register_fn(
                    did,
                    *name,
                    span,
                    params,
                    *ret_ty,
                    Some(*body),
                    is_method,
                    in_cs,
                    meta,
                );
                for p in params {
                    if let Some(d) = p.default {
                        expr_work.push((d, in_cs));
                    }
                }
                expr_work.push((*body, in_cs));
            }
            Decl::Signature { name, ty, .. } => {
                self.register_fn(did, *name, span, &[], Some(*ty), None, false, in_cs, meta);
            }
            _ => {}
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "top-level bind registration captures AST target, def, span, cryptosafe flag, and annotations"
    )]
    fn register_top_bind(
        &mut self,
        did: DeclId,
        targets: &[BindTarget],
        value: ExprId,
        decl_def: Option<DefId>,
        span: Span,
        in_cs: bool,
        ann: DeclTaintAnnots,
    ) {
        let name = match targets.first() {
            Some(BindTarget::Name(s)) => self.interner.resolve(*s).unwrap_or("<bind>").to_owned(),
            _ => "<bind>".to_owned(),
        };
        let key = decl_def.map_or(TaintNodeKey::TopDecl(did), TaintNodeKey::Def);
        let nid = self.intern_node(CallableMeta {
            key,
            name,
            span,
            body: Some(value),
            extra_exprs: Vec::new(),
            params: Vec::new(),
            is_value_bind: true,
            is_sanitizer: false,
            in_cryptosafe: in_cs,
            is_foreign_source: false,
            declared_annot_taint: ann.declared_taint,
            declared_ret_taint: None,
            ret_span: span,
        });
        if let Some(d) = decl_def {
            self.value_bind_nodes.insert(d, nid);
        }
    }

    fn register_top_expr(
        &mut self,
        did: DeclId,
        value: ExprId,
        extra_exprs: Vec<ExprId>,
        span: Span,
        in_cs: bool,
        ann: DeclTaintAnnots,
    ) {
        let _ = self.intern_node(CallableMeta {
            key: TaintNodeKey::TopDecl(did),
            name: "<top>".to_owned(),
            span,
            body: Some(value),
            extra_exprs,
            params: Vec::new(),
            is_value_bind: false,
            is_sanitizer: false,
            in_cryptosafe: in_cs,
            is_foreign_source: false,
            declared_annot_taint: ann.declared_taint,
            declared_ret_taint: None,
            ret_span: span,
        });
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "callable registration captures AST signature, span, method flag, cryptosafe flag, and annotations"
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
        ann: DeclTaintAnnots,
    ) {
        let Some(def_id) = self.resolved.decl_def(did) else {
            return;
        };
        let fn_name = self.interner.resolve(name).unwrap_or("fn").to_owned();
        let ret_taint = ret_ty
            .and_then(|rt| extract_ast_type_taint(self.ast, rt, self.interner, &mut self.lattice));
        let ret_span = ret_ty.and_then(|rt| self.ast.type_span(rt)).unwrap_or(span);
        let param_infos = self.build_param_infos(params, is_method);
        let nid = self.intern_node(CallableMeta {
            key: TaintNodeKey::Def(def_id),
            name: fn_name.clone(),
            span,
            body,
            extra_exprs: Vec::new(),
            params: param_infos,
            is_value_bind: false,
            is_sanitizer: ann.is_sanitizer,
            in_cryptosafe: in_cs,
            is_foreign_source: ann.is_foreign_source,
            declared_annot_taint: ann.declared_taint,
            declared_ret_taint: ret_taint,
            ret_span,
        });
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
    }

    fn build_param_infos(&mut self, params: &[Param], is_method: bool) -> Vec<ParamTaintInfo> {
        let mut out = Vec::with_capacity(params.len() + usize::from(is_method));
        if is_method {
            out.push(ParamTaintInfo {
                name: SymId(u32::MAX),
                def_id: None,
                declared_taint: None,
                span: Span::synthetic(),
            });
        }
        for p in params {
            let def_id = self.binder_defs.get(&(p.name, p.span)).copied();
            let declared = p.ty.and_then(|tid| {
                extract_ast_type_taint(self.ast, tid, self.interner, &mut self.lattice)
            });
            if let (Some(d), Some(t)) = (def_id, declared) {
                let sec = extract_secret_subset(t, &self.lattice);
                self.def_var_taint.insert(d, TaintVal::from_set(t, sec));
            }
            out.push(ParamTaintInfo {
                name: p.name,
                def_id,
                declared_taint: declared,
                span: p.span,
            });
        }
        out
    }

    fn record_bind_meta(
        &mut self,
        targets: &[BindTarget],
        ty: Option<TypeId>,
        value: ExprId,
        decl_def: Option<DefId>,
        span: Span,
        annot_taint: Option<TaintSet>,
    ) {
        let Some(BindTarget::Name(sym)) = targets.first().copied() else {
            return;
        };
        let Some(d) = decl_def.or_else(|| self.binder_defs.get(&(sym, span)).copied()) else {
            return;
        };
        if targets.len() == 1 {
            self.raw_alias_binds.push((d, value));
        }
        if is_taint_label_builtin_port(self.ast, value, self.interner) {
            self.port_defs.insert(d);
            self.def_var_taint
                .insert(d, TaintVal::from_set(TaintSet::UNTRUSTED, TaintSet::CLEAN));
        }
        let mut t = annot_taint.unwrap_or(TaintSet::CLEAN);
        if let Some(tid) = ty
            && let Some(tt) =
                extract_ast_type_taint(self.ast, tid, self.interner, &mut self.lattice)
        {
            t = t.join(tt);
        }
        if !t.is_clean() {
            let sec = extract_secret_subset(t, &self.lattice);
            self.def_var_taint
                .entry(d)
                .and_modify(|v| *v = v.join(TaintVal::from_set(t, sec)))
                .or_insert_with(|| TaintVal::from_set(t, sec));
        }
    }

    fn collect_expr(
        &mut self,
        eid: ExprId,
        mut in_cs: bool,
        decl_work: &mut Vec<(DeclId, bool, bool)>,
        expr_work: &mut Vec<(ExprId, bool)>,
        kids: &mut Vec<ExprId>,
    ) {
        let Some(expr) = self.ast.expr(eid) else {
            return;
        };
        in_cs |= self.expr_enters_cryptosafe(expr);
        match expr {
            Expr::Lambda { params, body } => {
                let span = self.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
                let pinfos = self.build_param_infos(params, false);
                let _ = self.intern_node(CallableMeta {
                    key: TaintNodeKey::Lambda(eid),
                    name: "<lambda>".to_owned(),
                    span,
                    body: Some(*body),
                    extra_exprs: Vec::new(),
                    params: pinfos,
                    is_value_bind: false,
                    is_sanitizer: false,
                    in_cryptosafe: in_cs,
                    is_foreign_source: false,
                    declared_annot_taint: None,
                    declared_ret_taint: None,
                    ret_span: span,
                });
                for p in params {
                    if let Some(d) = p.default {
                        expr_work.push((d, in_cs));
                    }
                }
                expr_work.push((*body, in_cs));
            }
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    expr_work.push((*t, in_cs));
                }
                for &sid in stmts {
                    self.collect_stmt(sid, in_cs, decl_work, expr_work, kids);
                }
            }
            _ => {
                kids.clear();
                push_non_block_children(expr, kids);
                for &k in kids.iter() {
                    expr_work.push((k, in_cs));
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
        decl_work: &mut Vec<(DeclId, bool, bool)>,
        expr_work: &mut Vec<(ExprId, bool)>,
        kids: &mut Vec<ExprId>,
    ) {
        if let Some(Stmt::Decl(did)) = self.ast.stmt(sid) {
            decl_work.push((*did, in_cs, false));
            return;
        }
        if let Some(Stmt::Bind {
            targets, ty, value, ..
        }) = self.ast.stmt(sid)
        {
            let sp = self.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
            self.record_bind_meta(targets, *ty, *value, None, sp, None);
        }
        kids.clear();
        push_stmt_body_exprs(self.ast, sid, kids);
        for &k in kids.iter() {
            expr_work.push((k, in_cs));
        }
    }

    fn intern_node(&mut self, meta: CallableMeta) -> u32 {
        if let Some(&id) = self.node_idx.get(&meta.key) {
            return id;
        }
        let id = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        self.node_idx.insert(meta.key, id);
        self.nodes.push(meta);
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
        } else if self.interner.resolve(method).is_none_or(|m| {
            !is_domain_read_method(m) && !is_domain_taint_method(m) && !is_elem_transform_method(m)
        }) && let Some(cands) = self.fn_defs.get(&method)
        {
            out.extend(cands.iter().copied());
        }
    }
}
