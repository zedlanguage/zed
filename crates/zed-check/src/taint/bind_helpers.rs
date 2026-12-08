//! Top-level and local `Bind` / `IndexedDef` taint collection, alias tracking,
//! and statement-level local binding evaluation (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, BoundaryItem, Decl, DeclId, Expr, ExprId, IndexKey, Stmt, StmtId, TypeId,
};

use super::analyze::{CallableMeta, TaintBuilder, TaintNodeKey};
use super::closure_env::ClosureEnvMap;
use super::hof_carry::push_indexed_extra_exprs;
use super::lattice::TaintSet;
use super::param_flow::ParamPathBind;
use super::transfer::{
    DeclTaintAnnots, TaintVal, extract_ast_type_taint, extract_secret_subset,
    is_taint_label_builtin_port,
};

impl<'a> TaintBuilder<'a> {
    #[expect(
        clippy::too_many_arguments,
        reason = "collects top-level and local Bind/IndexedDef declarations with parent and cryptosafe tracking"
    )]
    pub(super) fn collect_bind_decl(
        &mut self,
        did: DeclId,
        targets: &[BindTarget],
        ty: Option<TypeId>,
        value: ExprId,
        span: Span,
        in_cs: bool,
        is_top: bool,
        parent: Option<u32>,
        meta: DeclTaintAnnots,
        expr_work: &mut Vec<(ExprId, bool, Option<u32>)>,
    ) {
        let decl_def = self
            .resolved
            .decl_def(did)
            .or_else(|| self.resolved.decl_all_defs(did).first().copied());
        self.record_bind_meta(
            targets,
            ty,
            value,
            Some(did),
            decl_def,
            span,
            meta.declared_taint,
            parent,
        );
        let owner = if is_top {
            let nid = self.register_top_bind(
                did,
                targets,
                value,
                Vec::new(),
                decl_def,
                span,
                in_cs,
                parent,
                meta,
            );
            self.register_bind_aliases(did, decl_def, nid);
            Some(nid)
        } else {
            parent
        };
        expr_work.push((value, in_cs, owner));
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "collects top-level and local IndexedDef declarations including key and boundary expressions"
    )]
    pub(super) fn collect_indexed_decl(
        &mut self,
        did: DeclId,
        name: SymId,
        keys: &[IndexKey],
        value: ExprId,
        boundaries: &[BoundaryItem],
        span: Span,
        in_cs: bool,
        is_top: bool,
        parent: Option<u32>,
        meta: DeclTaintAnnots,
        expr_work: &mut Vec<(ExprId, bool, Option<u32>)>,
    ) {
        let mut extras = Vec::new();
        push_indexed_extra_exprs(keys, boundaries, &mut extras);
        let owner = if is_top {
            let dd = self.resolved.decl_def(did);
            let nid = self.register_top_bind(
                did,
                &[BindTarget::Name(name)],
                value,
                extras.clone(),
                dd,
                span,
                in_cs,
                parent,
                meta,
            );
            Some(nid)
        } else {
            parent
        };
        expr_work.push((value, in_cs, owner));
        for ex in extras {
            expr_work.push((ex, in_cs, owner));
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "top-level bind registration captures AST target, def, span, cryptosafe flag, and annotations"
    )]
    pub(super) fn register_top_bind(
        &mut self,
        did: DeclId,
        targets: &[BindTarget],
        value: ExprId,
        extra_exprs: Vec<ExprId>,
        decl_def: Option<DefId>,
        span: Span,
        in_cs: bool,
        parent: Option<u32>,
        ann: DeclTaintAnnots,
    ) -> u32 {
        let name = match targets.first() {
            Some(BindTarget::Name(s)) => self.interner.resolve(*s).unwrap_or("<bind>").to_owned(),
            _ => "<bind>".to_owned(),
        };
        let key = decl_def.map_or(TaintNodeKey::TopDecl(did), TaintNodeKey::Def);
        let nid = self.intern_node_with_parent(
            CallableMeta {
                key,
                name,
                span,
                body: Some(value),
                extra_exprs,
                params: Vec::new(),
                is_value_bind: true,
                is_sanitizer: false,
                in_cryptosafe: in_cs,
                is_foreign_source: false,
                declared_annot_taint: ann.declared_taint,
                declared_ret_taint: None,
                ret_span: span,
            },
            parent,
        );
        if let Some(d) = decl_def {
            self.value_bind_nodes.insert(d, nid);
        }
        nid
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "top-level expression registration captures body, extras, span, parent, and annotations"
    )]
    pub(super) fn register_top_expr(
        &mut self,
        did: DeclId,
        value: ExprId,
        extra_exprs: Vec<ExprId>,
        span: Span,
        in_cs: bool,
        parent: Option<u32>,
        ann: DeclTaintAnnots,
    ) -> u32 {
        self.intern_node_with_parent(
            CallableMeta {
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
            },
            parent,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "bind metadata records alias, port, type, and annotation taint across all bind targets"
    )]
    pub(super) fn record_bind_meta(
        &mut self,
        targets: &[BindTarget],
        ty: Option<TypeId>,
        value: ExprId,
        decl_id: Option<DeclId>,
        decl_def: Option<DefId>,
        span: Span,
        annot_taint: Option<TaintSet>,
        owner_nid: Option<u32>,
    ) {
        let mut defs: Vec<DefId> = decl_id
            .map(|did| self.resolved.decl_all_defs(did).to_vec())
            .unwrap_or_default();
        if defs.is_empty() {
            for t in targets {
                if let BindTarget::Name(sym) = t {
                    let d = self
                        .binder_defs
                        .get(&(*sym, span))
                        .copied()
                        .or(if targets.len() == 1 { decl_def } else { None });
                    if let Some(d) = d {
                        defs.push(d);
                    }
                }
            }
        }
        if defs.is_empty() {
            return;
        }
        self.push_alias_binds(targets, &defs, value, owner_nid);
        let is_port = is_taint_label_builtin_port(self.ast, value, self.interner);
        let mut t = annot_taint.unwrap_or(TaintSet::CLEAN);
        if let Some(tid) = ty
            && let Some(tt) =
                extract_ast_type_taint(self.ast, tid, self.interner, &mut self.lattice)
        {
            t = t.join(tt);
        }
        let sec = (!t.is_clean()).then(|| extract_secret_subset(t, &self.lattice));
        for d in defs {
            if is_port {
                self.port_defs.insert(d);
                self.def_var_taint
                    .insert(d, TaintVal::from_set(TaintSet::UNTRUSTED, TaintSet::CLEAN));
            }
            if let Some(sec) = sec {
                self.def_var_taint
                    .entry(d)
                    .and_modify(|v| *v = v.join(TaintVal::from_set(t, sec)))
                    .or_insert_with(|| TaintVal::from_set(t, sec));
            }
        }
    }

    fn push_alias_binds(
        &mut self,
        targets: &[BindTarget],
        defs: &[DefId],
        value: ExprId,
        owner_nid: Option<u32>,
    ) {
        if let Some(Expr::Tuple(es)) = self.ast.expr(self.peel_tail_expr(value))
            && es.len() == targets.len()
        {
            let mut di = 0usize;
            for (ti, t) in targets.iter().enumerate() {
                if matches!(t, BindTarget::Name(_)) {
                    if let Some(&d) = defs.get(di) {
                        self.raw_alias_binds.push((d, es[ti], owner_nid));
                    }
                    di += 1;
                }
            }
            return;
        }
        for &d in defs {
            self.raw_alias_binds.push((d, value, owner_nid));
        }
    }

    pub(super) fn insert_local_taint(
        &self,
        d: DefId,
        tv: TaintVal,
        join_existing: bool,
        locals: &mut FastHashMap<DefId, TaintVal>,
        local_by_name: &mut FastHashMap<&'a str, Vec<DefId>>,
    ) {
        if let Some(cur) = locals.get_mut(&d) {
            *cur = if join_existing { cur.join(tv) } else { tv };
            return;
        }
        locals.insert(d, tv);
        if let Some(name) = self
            .resolved
            .def(d)
            .and_then(|info| self.interner.resolve(info.name))
        {
            local_by_name.entry(name).or_default().push(d);
        }
    }

    pub(super) fn bind_stmt_locals(
        &mut self,
        sid: StmtId,
        expr_vals: &DenseMap<u32, TaintVal>,
        locals: &mut FastHashMap<DefId, TaintVal>,
        local_by_name: &mut FastHashMap<&'a str, Vec<DefId>>,
        param_paths: &mut FastHashMap<DefId, ParamPathBind>,
        closure_envs: &mut ClosureEnvMap,
    ) {
        let sp = self.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        match self.ast.stmt(sid) {
            Some(Stmt::Bind { targets, value, .. }) => {
                let targets = targets.clone();
                let value = *value;
                self.bind_target_list(
                    &targets,
                    value,
                    sp,
                    &[],
                    expr_vals,
                    locals,
                    local_by_name,
                    param_paths,
                    closure_envs,
                );
            }
            Some(Stmt::Initial { target, value, .. }) => {
                let tv = expr_vals.get(value.0).copied().unwrap_or(TaintVal::CLEAN);
                self.bind_initial_target(
                    target,
                    *value,
                    sp,
                    tv,
                    locals,
                    local_by_name,
                    closure_envs,
                );
            }
            Some(Stmt::IndexedDef {
                name,
                keys,
                value,
                boundaries,
                ..
            }) => {
                let tv = self.eval_indexed_local_val(keys, *value, boundaries, expr_vals);
                if let Some(&d) = self.binder_defs.get(&(*name, sp)) {
                    self.insert_local_taint(d, tv, true, locals, local_by_name);
                    self.record_local_capture_flow(d, tv);
                    closure_envs.copy_expr_to_local(*value, d);
                }
            }
            Some(Stmt::Push { target, value }) => {
                let tv = expr_vals.get(value.0).copied().unwrap_or(TaintVal::CLEAN);
                if let Some(&sym) = target.path.first() {
                    self.propagate_primed_sym(sym, tv, locals, local_by_name);
                }
            }
            Some(&Stmt::Decl(did)) => {
                self.bind_stmt_decl_local(
                    did,
                    sp,
                    expr_vals,
                    locals,
                    local_by_name,
                    param_paths,
                    closure_envs,
                );
            }
            _ => {}
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "decl statement binder updates local taint, param paths, and closure environments"
    )]
    fn bind_stmt_decl_local(
        &mut self,
        mut did: DeclId,
        sp: Span,
        expr_vals: &DenseMap<u32, TaintVal>,
        locals: &mut FastHashMap<DefId, TaintVal>,
        local_by_name: &mut FastHashMap<&'a str, Vec<DefId>>,
        param_paths: &mut FastHashMap<DefId, ParamPathBind>,
        closure_envs: &mut ClosureEnvMap,
    ) {
        while let Some(Decl::Annotated { decl, .. }) = self.ast.decl(did) {
            did = *decl;
        }
        let dsp = self.ast.decl_span(did).unwrap_or(sp);
        match self.ast.decl(did) {
            Some(Decl::Bind { targets, value, .. }) => {
                let decl_defs = self.resolved.decl_all_defs(did).to_vec();
                let targets = targets.clone();
                let value = *value;
                self.bind_target_list(
                    &targets,
                    value,
                    dsp,
                    &decl_defs,
                    expr_vals,
                    locals,
                    local_by_name,
                    param_paths,
                    closure_envs,
                );
            }
            Some(Decl::IndexedDef {
                name,
                keys,
                value,
                boundaries,
                ..
            }) => {
                let tv = self.eval_indexed_local_val(keys, *value, boundaries, expr_vals);
                let d = self
                    .resolved
                    .decl_def(did)
                    .or_else(|| self.binder_defs.get(&(*name, dsp)).copied());
                if let Some(d) = d {
                    self.insert_local_taint(d, tv, true, locals, local_by_name);
                    self.record_local_capture_flow(d, tv);
                    closure_envs.copy_expr_to_local(*value, d);
                }
            }
            _ => {}
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "bind target handler updates local taint, capture flows, parameter field-path aliases, and closure envs"
    )]
    fn bind_target_list(
        &mut self,
        targets: &[BindTarget],
        value: ExprId,
        sp: Span,
        decl_defs: &[DefId],
        expr_vals: &DenseMap<u32, TaintVal>,
        locals: &mut FastHashMap<DefId, TaintVal>,
        local_by_name: &mut FastHashMap<&'a str, Vec<DefId>>,
        param_paths: &mut FastHashMap<DefId, ParamPathBind>,
        closure_envs: &mut ClosureEnvMap,
    ) {
        let tv = expr_vals.get(value.0).copied().unwrap_or(TaintVal::CLEAN);
        let tuple_elems: Option<Vec<ExprId>> = match self.ast.expr(self.peel_tail_expr(value)) {
            Some(Expr::Tuple(es)) if es.len() == targets.len() => Some(es.clone()),
            _ => None,
        };
        let mut named_idx = 0usize;
        for (ti, t) in targets.iter().enumerate() {
            if let BindTarget::Name(sym) = t {
                let def = decl_defs
                    .get(named_idx)
                    .copied()
                    .or_else(|| self.binder_defs.get(&(*sym, sp)).copied());
                named_idx += 1;
                let rhs_expr = tuple_elems.as_ref().map_or(value, |es| es[ti]);
                if let Some(d) = def {
                    if (targets.len() == 1 || tuple_elems.is_some())
                        && let Some(bind) =
                            self.extract_param_path_bind(rhs_expr, param_paths, expr_vals)
                    {
                        param_paths.insert(d, bind);
                    }
                    closure_envs.copy_expr_to_local(rhs_expr, d);
                    let declared = self.def_var_taint.get(&d).copied();
                    let tv = declared.map_or(tv, |v| tv.join(v.strip_param_masks()));
                    self.insert_local_taint(d, tv, true, locals, local_by_name);
                    self.record_local_capture_flow(d, tv);
                }
                self.propagate_primed_sym(*sym, tv, locals, local_by_name);
            }
        }
    }
}
