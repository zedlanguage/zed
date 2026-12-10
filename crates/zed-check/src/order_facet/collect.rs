//! Phase 1 of ordering/nonblocking/capability analysis: strictly iterative
//! `O(|AST|)` collection of declarations, port parameters, `@nonblocking` /
//! `@stateless` / `@foreign` flags, and `order(...)` annotations.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_resolve::{Capability, DefId};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Decl, DeclId, Expr, ExprId, Param, Stmt, StmtId, TypeId};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};

use super::analyze::{CapNodeKey, CapNodeMeta, OrderCapBuilder};
use super::capability::{
    ast_type_is_port_param, collect_decl_annot_capabilities, push_target_ambient_capability,
};
use super::nonblocking::{
    BlockingReason, DeclNonblockingFlags, NonblockingStatus, expr_declares_nonblocking_port,
    extract_decl_nonblocking_flags,
};
use super::order_rules::{OrderLevelFacet, extract_ast_type_order};

type ParamMetaOut = (
    Vec<SymId>,
    FastHashSet<DefId>,
    FastHashSet<SymId>,
    Vec<(DefId, OrderLevelFacet)>,
);

impl OrderCapBuilder<'_> {
    pub(super) fn collect_unit(&mut self, top_decls: &[DeclId]) {
        let mut decl_work: Vec<(DeclId, bool)> =
            top_decls.iter().rev().map(|&d| (d, true)).collect();
        let mut expr_work: Vec<ExprId> = Vec::new();
        let mut kids = Vec::new();
        while !decl_work.is_empty() || !expr_work.is_empty() {
            while let Some((did, is_top)) = decl_work.pop() {
                self.collect_decl(did, is_top, &mut expr_work);
            }
            while let Some(eid) = expr_work.pop() {
                self.collect_expr(eid, &mut decl_work, &mut expr_work, &mut kids);
            }
        }
    }

    fn collect_decl(&mut self, mut did: DeclId, is_top: bool, expr_work: &mut Vec<ExprId>) {
        let mut annots = Vec::new();
        while let Some(Decl::Annotated { annots: a, decl }) = self.ast.decl(did) {
            annots.extend(a.iter().cloned());
            did = *decl;
        }
        let nb_flags = extract_decl_nonblocking_flags(&annots, self.interner);
        let mut direct_caps = Vec::new();
        collect_decl_annot_capabilities(self.ast, &annots, self.interner, &mut direct_caps);
        let span = self.ast.decl_span(did).unwrap_or_else(Span::synthetic);
        let Some(decl) = self.ast.decl(did) else {
            return;
        };
        match decl {
            Decl::Function { .. } | Decl::Method { .. } | Decl::Signature { .. } => {
                self.collect_callable_decl(did, decl, span, nb_flags, direct_caps, expr_work);
            }
            Decl::Bind {
                targets, ty, value, ..
            } => {
                let ddef = self.resolved.decl_def(did);
                self.record_bind_meta(targets, *ty, *value, ddef, span, is_top);
                if is_top {
                    self.register_top_bind(did, targets, *value, ddef, span, direct_caps);
                }
                expr_work.push(*value);
            }
            Decl::Expr(e) | Decl::IndexedDef { value: e, .. } => {
                if is_top {
                    self.register_top_item(
                        CapNodeKey::TopDecl(did),
                        "<top>".to_owned(),
                        span,
                        Some(*e),
                        Vec::new(),
                        false,
                        direct_caps,
                    );
                }
                expr_work.push(*e);
            }
            Decl::Push { target, value } => {
                if is_top {
                    self.register_top_push(did, target, *value, span, direct_caps);
                }
                expr_work.push(*value);
                expr_work.extend(target.keys.iter().copied());
            }
            _ => {}
        }
    }

    fn collect_callable_decl(
        &mut self,
        did: DeclId,
        decl: &Decl,
        span: Span,
        nb_flags: DeclNonblockingFlags,
        direct_caps: Vec<(Capability, Span)>,
        expr_work: &mut Vec<ExprId>,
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
                self.register_callable(
                    did,
                    *name,
                    span,
                    params,
                    *ret_ty,
                    Some(*body),
                    is_method,
                    nb_flags,
                    direct_caps,
                );
                for p in params {
                    if let Some(d) = p.default {
                        expr_work.push(d);
                    }
                }
                expr_work.push(*body);
            }
            Decl::Signature { name, ty, .. } => {
                self.register_callable(
                    did,
                    *name,
                    span,
                    &[],
                    Some(*ty),
                    None,
                    false,
                    nb_flags,
                    direct_caps,
                );
            }
            _ => {}
        }
    }

    fn register_top_bind(
        &mut self,
        did: DeclId,
        targets: &[BindTarget],
        value: ExprId,
        ddef: Option<DefId>,
        span: Span,
        direct_caps: Vec<(Capability, Span)>,
    ) {
        let bname = match targets.first() {
            Some(BindTarget::Name(s)) => self.interner.resolve(*s).unwrap_or("<bind>").to_owned(),
            _ => "<bind>".to_owned(),
        };
        let key = ddef.map_or(CapNodeKey::TopDecl(did), CapNodeKey::Def);
        self.register_top_item(key, bname, span, Some(value), Vec::new(), true, direct_caps);
    }

    fn register_top_push(
        &mut self,
        did: DeclId,
        target: &zed_syntax::ast::PushTarget,
        value: ExprId,
        span: Span,
        mut direct_caps: Vec<(Capability, Span)>,
    ) {
        if let Some(cap) =
            push_target_ambient_capability(target, &FastHashSet::default(), self.interner)
        {
            direct_caps.push((cap, span));
        }
        self.register_top_item(
            CapNodeKey::TopDecl(did),
            "<top-push>".to_owned(),
            span,
            Some(value),
            target.keys.clone(),
            false,
            direct_caps,
        );
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "top-level item registration captures key, name, span, body, push keys, bind flag, and direct capabilities"
    )]
    fn register_top_item(
        &mut self,
        key: CapNodeKey,
        name: String,
        span: Span,
        body: Option<ExprId>,
        extra_exprs: Vec<ExprId>,
        is_value_bind: bool,
        direct_caps: Vec<(Capability, Span)>,
    ) {
        let _ = self.intern_node(CapNodeMeta {
            key,
            name,
            span,
            body,
            extra_exprs,
            is_value_bind,
            declared_nonblocking: false,
            declared_pure: false,
            declared_cryptosafe: false,
            declared_ret_order: OrderLevelFacet::Unordered,
            direct_nb: NonblockingStatus::Nonblocking,
            direct_caps,
            passed_port_params: Vec::new(),
            passed_port_defs: FastHashSet::default(),
            passed_port_names: FastHashSet::default(),
            param_names: Vec::new(),
            param_orders: Vec::new(),
        });
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "callable registration captures AST signature, nonblocking flags, and direct capability annotations"
    )]
    fn register_callable(
        &mut self,
        did: DeclId,
        name: SymId,
        span: Span,
        params: &[Param],
        ret_ty: Option<TypeId>,
        body: Option<ExprId>,
        is_method: bool,
        nb: DeclNonblockingFlags,
        direct_caps: Vec<(Capability, Span)>,
    ) {
        let Some(def_id) = self.resolved.decl_def(did) else {
            return;
        };
        let fn_name = self.interner.resolve(name).unwrap_or("fn").to_owned();
        let direct_nb = if nb.is_foreign {
            if nb.declared_nonblocking {
                NonblockingStatus::AssumedNonblocking {
                    foreign_name: fn_name.clone(),
                    span,
                }
            } else {
                NonblockingStatus::Blocking {
                    reason: BlockingReason::UnannotatedForeign(fn_name.clone()),
                    span,
                }
            }
        } else {
            NonblockingStatus::Nonblocking
        };
        let declared_ret_order = ret_ty.map_or(OrderLevelFacet::Unordered, |rt| {
            extract_ast_type_order(self.ast, rt, self.interner)
        });
        let param_names: Vec<SymId> = params.iter().map(|p| p.name).collect();
        let (passed_params, passed_defs, passed_names, param_orders) =
            self.extract_param_meta(params);
        let nid = self.intern_node(CapNodeMeta {
            key: CapNodeKey::Def(def_id),
            name: fn_name,
            span,
            body,
            extra_exprs: Vec::new(),
            is_value_bind: false,
            declared_nonblocking: nb.declared_nonblocking,
            declared_pure: nb.declared_pure,
            declared_cryptosafe: nb.declared_cryptosafe,
            declared_ret_order,
            direct_nb,
            direct_caps,
            passed_port_params: passed_params,
            passed_port_defs: passed_defs,
            passed_port_names: passed_names,
            param_names,
            param_orders,
        });
        if is_method {
            self.method_defs.entry(name).or_default().push(nid);
        }
    }

    fn extract_param_meta(&mut self, params: &[Param]) -> ParamMetaOut {
        let mut passed_params = Vec::new();
        let mut passed_defs = FastHashSet::default();
        let mut passed_names = FastHashSet::default();
        let mut param_orders = Vec::new();
        for p in params {
            let pdef = self.binder_defs.get(&(p.name, p.span)).copied();
            if let Some(tid) = p.ty {
                if ast_type_is_port_param(self.ast, tid, self.interner) {
                    passed_params.push(p.name);
                    passed_names.insert(p.name);
                    if let Some(d) = pdef {
                        passed_defs.insert(d);
                    }
                }
                let ord = extract_ast_type_order(self.ast, tid, self.interner);
                if !ord.is_unordered()
                    && let Some(d) = pdef
                {
                    param_orders.push((d, ord.clone()));
                    self.def_orders.insert(d, ord);
                }
            }
        }
        passed_params.sort_unstable();
        passed_params.dedup();
        (passed_params, passed_defs, passed_names, param_orders)
    }

    fn record_bind_meta(
        &mut self,
        targets: &[BindTarget],
        ty: Option<TypeId>,
        value: ExprId,
        decl_def: Option<DefId>,
        span: Span,
        is_top: bool,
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
        if expr_declares_nonblocking_port(self.ast, value, self.interner) {
            self.nonblocking_ports.insert(d);
            if is_top {
                self.top_nb_port_names.insert(sym);
            }
        }
        if let Some(tid) = ty {
            let ord = extract_ast_type_order(self.ast, tid, self.interner);
            if !ord.is_unordered() {
                self.def_orders.insert(d, ord);
            }
        }
    }

    fn collect_expr(
        &mut self,
        eid: ExprId,
        decl_work: &mut Vec<(DeclId, bool)>,
        expr_work: &mut Vec<ExprId>,
        kids: &mut Vec<ExprId>,
    ) {
        let Some(expr) = self.ast.expr(eid) else {
            return;
        };
        match expr {
            Expr::Lambda { params, body } => {
                let span = self.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
                let param_names: Vec<SymId> = params.iter().map(|p| p.name).collect();
                let (pp, pd, pn, po) = self.extract_param_meta(params);
                let _ = self.intern_node(CapNodeMeta {
                    key: CapNodeKey::Lambda(eid),
                    name: "<lambda>".to_owned(),
                    span,
                    body: Some(*body),
                    extra_exprs: Vec::new(),
                    is_value_bind: false,
                    declared_nonblocking: false,
                    declared_pure: false,
                    declared_cryptosafe: false,
                    declared_ret_order: OrderLevelFacet::Unordered,
                    direct_nb: NonblockingStatus::Nonblocking,
                    direct_caps: Vec::new(),
                    passed_port_params: pp,
                    passed_port_defs: pd,
                    passed_port_names: pn,
                    param_names,
                    param_orders: po,
                });
                for p in params {
                    if let Some(d) = p.default {
                        expr_work.push(d);
                    }
                }
                expr_work.push(*body);
            }
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    expr_work.push(*t);
                }
                for &sid in stmts {
                    self.collect_stmt(sid, decl_work, expr_work, kids);
                }
            }
            _ => {
                kids.clear();
                push_non_block_children(expr, kids);
                expr_work.extend(kids.iter().copied());
            }
        }
    }

    fn collect_stmt(
        &mut self,
        sid: StmtId,
        decl_work: &mut Vec<(DeclId, bool)>,
        expr_work: &mut Vec<ExprId>,
        kids: &mut Vec<ExprId>,
    ) {
        if let Some(Stmt::Decl(did)) = self.ast.stmt(sid) {
            decl_work.push((*did, false));
            return;
        }
        if let Some(Stmt::Bind {
            targets, ty, value, ..
        }) = self.ast.stmt(sid)
        {
            let sp = self.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
            self.record_bind_meta(targets, *ty, *value, None, sp, false);
        }
        kids.clear();
        push_stmt_body_exprs(self.ast, sid, kids);
        expr_work.extend(kids.iter().copied());
    }
}
