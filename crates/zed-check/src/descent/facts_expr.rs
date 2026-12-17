//! Compound expression traversal and call/method-call dispatch factored from
//! [`super::facts`] to keep every module cleanly under 500 LOC.

pub(super) mod alloc_ops;

use zed_intern::SymId;
use zed_resolve::{DefKind, Resolution};
use zed_syntax::ast::{
    BinOp, BindTarget, CallArg, Decl, DeclId, DisplayExpr, Expr, ExprId, ForGen, Stmt, StmtId,
    StringPart,
};

use self::alloc_ops::{
    collect_bind_names, is_builtin_combinator_fn, is_fold_eligible_ty, is_heap_allocating_coll_op,
    is_heap_allocating_method_name, is_patch_or_splice_coll_op,
};
use crate::descent::facts::{BodyWalker, WalkOp, push_args, push_non_tail};
use crate::descent::facts_pat::{collect_loop_shadow_names, is_finite_collection_ty};

impl BodyWalker<'_> {
    pub(crate) fn visit_call(
        &mut self,
        call_eid: ExprId,
        callee: ExprId,
        receiver: Option<ExprId>,
        args: &[CallArg],
        in_tail: bool,
        stack: &mut Vec<WalkOp>,
    ) {
        if let Some(&target_def) = self.env.selected_calls.get(call_eid.0) {
            self.record_resolved_call(call_eid, target_def, receiver, args, in_tail);
        } else if matches!(self.inputs.ast.expr(callee), Some(Expr::Atom(_))) {
            if !args.is_empty() {
                self.out.has_heap_alloc = true;
            }
        } else if let Some(Expr::Name(sym)) = self.inputs.ast.expr(callee) {
            self.classify_named_call(call_eid, callee, *sym, receiver, args, in_tail);
        } else {
            self.record_indirect_call(call_eid);
        }
        push_args(args, stack);
        if let Some(r) = receiver {
            push_non_tail(r, stack);
        }
        if !matches!(
            self.inputs.ast.expr(callee),
            Some(Expr::Name(_) | Expr::Atom(_))
        ) {
            push_non_tail(callee, stack);
        }
    }

    fn classify_named_call(
        &mut self,
        call_eid: ExprId,
        callee: ExprId,
        sym: SymId,
        receiver: Option<ExprId>,
        args: &[CallArg],
        in_tail: bool,
    ) {
        if let Some(Resolution::Single(def_id)) = self.inputs.resolved.expr_resolution(callee) {
            if self.local_fn_defs.contains(def_id) {
                if let Some(&caller_local) = self.local_fn_stack.last() {
                    self.local_fn_edges.push((caller_local, *def_id));
                }
                self.check_callback_args(call_eid, args);
                return;
            }
            if self.env.fn_sigs.contains_key(def_id) {
                self.record_resolved_call(call_eid, *def_id, receiver, args, in_tail);
                return;
            }
            let kind = self.inputs.resolved.def(*def_id).map(|info| info.kind);
            if matches!(kind, Some(DefKind::Struct | DefKind::Type)) {
                self.out.has_heap_alloc = true;
                return;
            }
            if matches!(kind, Some(DefKind::Prelude { .. })) {
                self.classify_builtin_callee_name(call_eid, sym, args);
                return;
            }
            self.record_indirect_call(call_eid);
            return;
        }
        if self.inputs.resolved.expr_resolution(callee).is_none()
            && !self.shadowed_syms.contains(&sym)
            && self.env.struct_by_name.contains_key(&sym)
        {
            self.out.has_heap_alloc = true;
            return;
        }
        if !self.classify_builtin_callee_name(call_eid, sym, args) {
            self.record_indirect_call(call_eid);
        }
    }

    fn classify_builtin_callee_name(
        &mut self,
        call_eid: ExprId,
        sym: SymId,
        args: &[CallArg],
    ) -> bool {
        let cname = self.inputs.interner.resolve(sym).unwrap_or("");
        if crate::coll_ops::is_builtin_coll_ctor_name(cname) {
            self.out.has_heap_alloc = true;
            true
        } else if is_builtin_combinator_fn(cname) {
            self.out.finite_combinators += 1;
            self.out.has_heap_alloc = true;
            self.check_callback_args(call_eid, args);
            true
        } else {
            self.check_callback_args(call_eid, args);
            false
        }
    }

    pub(crate) fn visit_method_call(
        &mut self,
        call_eid: ExprId,
        receiver: ExprId,
        method: SymId,
        args: &[CallArg],
        in_tail: bool,
        stack: &mut Vec<WalkOp>,
    ) {
        let selected = self.env.selected_calls.get(call_eid.0).copied();
        let is_user_method =
            selected.is_some_and(|d| self.env.fn_sigs.get(&d).is_some_and(|s| !s.is_prelude));
        if let Some(target_def) = selected {
            self.record_resolved_call(call_eid, target_def, Some(receiver), args, in_tail);
        }
        if !is_user_method {
            let mut is_ps = false;
            if let Some(mname) = self.inputs.interner.resolve(method) {
                if matches!(mname, "fold" | "map" | "filter" | "scan" | "join") {
                    let has_rec_plan = (mname == "fold"
                        && self.env.rec_fold.fold_plans.contains_key(&call_eid))
                        || (mname == "map" && self.env.rec_fold.map_plans.contains_key(&call_eid));
                    let recv_ty = self.env.expr_types.get(receiver.0).copied();
                    let is_finite = has_rec_plan
                        || recv_ty.is_some_and(|t| {
                            is_finite_collection_ty(&self.env.arena, t)
                                || (matches!(mname, "fold" | "map")
                                    && is_fold_eligible_ty(&self.env.arena, t))
                        });
                    if is_finite {
                        self.out.finite_combinators += 1;
                    } else {
                        self.out.has_non_finite_combinator = true;
                    }
                }
                is_ps |= matches!(mname, "patch" | "splice");
                if is_heap_allocating_method_name(mname) {
                    self.out.has_heap_alloc = true;
                }
            }
            if let Some(&op) = self.env.coll_ops.get(&call_eid) {
                self.out.has_heap_alloc |= is_heap_allocating_coll_op(op);
                is_ps |= is_patch_or_splice_coll_op(op);
            }
            if is_ps {
                self.out.has_patch_or_splice = true;
                self.out.has_fuel_op_in_closure |= self.lambda_depth > 0;
            }
            if selected.is_none() {
                self.check_callback_args(call_eid, args);
            }
        }
        push_args(args, stack);
        push_non_tail(receiver, stack);
    }

    pub(crate) fn visit_infix_call(
        &mut self,
        call_eid: ExprId,
        lhs: ExprId,
        rhs: ExprId,
        in_tail: bool,
        stack: &mut Vec<WalkOp>,
    ) {
        if let Some(&target_def) = self.env.selected_calls.get(call_eid.0) {
            let span = self
                .inputs
                .ast
                .expr_span(call_eid)
                .unwrap_or_else(zed_span::Span::synthetic);
            let arg = |v| CallArg {
                label: None,
                value: Some(v),
                span,
            };
            self.record_resolved_call(call_eid, target_def, None, &[arg(lhs), arg(rhs)], in_tail);
        }
        push_non_tail(rhs, stack);
        push_non_tail(lhs, stack);
    }

    pub(crate) fn visit_leaf_or_compound(&mut self, expr: &Expr, stack: &mut Vec<WalkOp>) {
        match expr {
            Expr::Array(xs) | Expr::Display(DisplayExpr::Set(xs)) => {
                self.out.has_heap_alloc = true;
                push_exprs_rev(xs, stack);
            }
            Expr::Record(fs) => {
                self.out.has_heap_alloc = true;
                for f in fs.iter().rev() {
                    if let Some(e) = f.value {
                        push_non_tail(e, stack);
                    }
                }
            }
            Expr::Display(DisplayExpr::Map(es) | DisplayExpr::BiMap(es)) => {
                self.out.has_heap_alloc = true;
                for &(k, v) in es.iter().rev() {
                    push_non_tail(v, stack);
                    push_non_tail(k, stack);
                }
            }
            Expr::With { base, updates } => {
                self.out.has_heap_alloc = true;
                for u in updates.iter().rev() {
                    push_non_tail(u.value, stack);
                }
                push_non_tail(*base, stack);
            }
            Expr::StringInterp { parts, .. } => {
                self.out.has_heap_alloc = true;
                for p in parts.iter().rev() {
                    if let StringPart::Hole(e) = p {
                        push_non_tail(*e, stack);
                    }
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                if *op == BinOp::Concat {
                    self.out.has_heap_alloc = true;
                }
                push_non_tail(*rhs, stack);
                push_non_tail(*lhs, stack);
            }
            other => self.visit_non_alloc_expr(other, stack),
        }
    }

    fn visit_non_alloc_expr(&mut self, expr: &Expr, stack: &mut Vec<WalkOp>) {
        match expr {
            Expr::Index { receiver, index } => {
                push_non_tail(*index, stack);
                push_non_tail(*receiver, stack);
            }
            Expr::Lambda { params, body } => {
                self.out.has_heap_alloc = true;
                self.push_scope_mark(stack);
                stack.push(WalkOp::ExitLambda);
                push_non_tail(*body, stack);
                stack.push(WalkOp::EnterLambda);
                let names: Vec<SymId> = params.iter().map(|p| p.name).collect();
                if !names.is_empty() {
                    stack.push(WalkOp::ShadowSyms(names));
                }
                for d in params.iter().rev().filter_map(|p| p.default) {
                    push_non_tail(d, stack);
                }
            }
            Expr::String(_) => self.out.has_heap_alloc = true,
            Expr::Unary { operand: op, .. }
            | Expr::Is { expr: op, .. }
            | Expr::SafeField { receiver: op, .. }
            | Expr::ReadFacet { receiver: op, .. }
            | Expr::Without { base: op, .. } => push_non_tail(*op, stack),
            Expr::Tuple(xs) => {
                self.out.has_heap_alloc |= !xs.is_empty();
                push_exprs_rev(xs, stack);
            }
            Expr::Range { start, end, .. } => {
                self.out.has_heap_alloc = true;
                if let Some(e) = end {
                    push_non_tail(*e, stack);
                }
                push_non_tail(*start, stack);
            }
            Expr::MutMethodCall {
                receiver,
                method,
                args,
            } => {
                let m = self.inputs.interner.resolve(*method);
                self.out.has_heap_alloc |= m.is_some_and(is_heap_allocating_method_name);
                push_args(args, stack);
                push_non_tail(*receiver, stack);
            }
            Expr::WithFacet { base, facet, args } => {
                if matches!(
                    self.inputs.interner.resolve(*facet),
                    Some("measure" | "decreases")
                ) && args.len() == 1
                    && let Some(m_expr) = args[0].value
                {
                    self.record_loop_measure(*base, m_expr);
                }
                push_args(args, stack);
                push_non_tail(*base, stack);
            }
            Expr::ParBool { operands, .. } => push_exprs_rev(operands, stack),
            Expr::Annotated { annots, expr } => {
                push_non_tail(*expr, stack);
                for a in annots.iter().rev() {
                    push_args(&a.args, stack);
                }
            }
            Expr::Int(_) | Expr::Array(_) | Expr::Record(_) | Expr::With { .. } => {}
            Expr::Name(_) | Expr::Binary { .. } | Expr::If { .. } | Expr::Match { .. } => {}
            Expr::Bool(_) | Expr::Block { .. } | Expr::Call { .. } | Expr::MethodCall { .. } => {}
            Expr::Atom(_) | Expr::InfixCall { .. } | Expr::Loop { .. } | Expr::For { .. } => {}
            Expr::This | Expr::Else { .. } | Expr::StringInterp { .. } | Expr::Field { .. } => {}
            Expr::Remap(r) => r.for_each_child_expr_rev(|c| push_non_tail(c, stack)),
            Expr::Rat(_)
            | Expr::Float(_)
            | Expr::OpFunc(_)
            | Expr::Hole
            | Expr::Error
            | Expr::Display(_) => {}
        }
    }

    pub(crate) fn pre_register_local_fns(&mut self, stmts: &[StmtId]) {
        for &sid in stmts {
            if let Some(Stmt::Decl(raw_did)) = self.inputs.ast.stmt(sid) {
                let mut did = *raw_did;
                while let Some(Decl::Annotated { decl, .. }) = self.inputs.ast.decl(did) {
                    did = *decl;
                }
                if matches!(
                    self.inputs.ast.decl(did),
                    Some(Decl::Function { .. } | Decl::Method { .. })
                ) && let Some(def_id) = self.inputs.resolved.decl_def(did)
                    && self.local_fn_defs.insert(def_id)
                {
                    self.local_fn_order.push(def_id);
                }
            }
        }
    }

    pub(crate) fn visit_local_decl(&mut self, raw_did: DeclId, stack: &mut Vec<WalkOp>) {
        let (did, has_term_annot, measure_expr) = self.unwrap_local_decl_annots(raw_did);
        if has_term_annot
            || matches!(
                self.inputs.ast.decl(did),
                Some(Decl::Function { .. } | Decl::Method { .. })
            )
        {
            self.out.annotated_local_decls.push(raw_did);
        }
        match self.inputs.ast.decl(did) {
            Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
                let local_def = self.inputs.resolved.decl_def(did);
                self.push_scope_mark(stack);
                if local_def.is_some() {
                    stack.push(WalkOp::ExitLocalFn);
                }
                stack.push(WalkOp::ExitLambda);
                push_non_tail(*body, stack);
                for p in params.iter().rev() {
                    if let Some(def_e) = p.default {
                        push_non_tail(def_e, stack);
                    }
                }
                stack.push(WalkOp::EnterLambda);
                let names: Vec<SymId> = params.iter().map(|p| p.name).collect();
                if !names.is_empty() {
                    stack.push(WalkOp::ShadowSyms(names));
                }
                if let Some(def_id) = local_def {
                    stack.push(WalkOp::EnterLocalFn(def_id));
                }
            }
            Some(Decl::Bind { targets, value, .. }) => {
                if let Some(m_expr) = measure_expr {
                    self.record_loop_measure(*value, m_expr);
                }
                self.push_bind_targets(targets, *value, stack);
            }
            Some(Decl::IndexedDef {
                name,
                keys,
                value,
                boundaries,
                ..
            }) => self.push_indexed_def(*name, keys, *value, boundaries, stack),
            Some(Decl::Expr(value) | Decl::Push { value, .. }) => push_non_tail(*value, stack),
            _ => {}
        }
    }

    fn unwrap_local_decl_annots(&self, mut did: DeclId) -> (DeclId, bool, Option<ExprId>) {
        let (mut has_term, mut measure) = (false, None);
        while let Some(Decl::Annotated { annots, decl }) = self.inputs.ast.decl(did) {
            for a in annots {
                match self.inputs.interner.resolve(a.name) {
                    Some("total" | "preallocated" | "fuel") => has_term = true,
                    Some("measure" | "decreases") => {
                        has_term = true;
                        if a.args.len() == 1 {
                            measure = a.args[0].value;
                        }
                    }
                    _ => {}
                }
            }
            did = *decl;
        }
        (did, has_term, measure)
    }

    fn record_loop_measure(&mut self, mut cur: ExprId, m_expr: ExprId) {
        while let Some(Expr::WithFacet { base, .. }) = self.inputs.ast.expr(cur) {
            cur = *base;
        }
        if matches!(self.inputs.ast.expr(cur), Some(Expr::Loop { .. })) {
            self.out.loop_measures.insert(cur, m_expr);
        }
    }

    pub(crate) fn visit_loop(
        &mut self,
        eid: ExprId,
        step_var: Option<SymId>,
        body: ExprId,
        stack: &mut Vec<WalkOp>,
    ) {
        self.out.loop_exprs.push(eid);
        self.out.has_fuel_op_in_closure |= self.lambda_depth > 0;
        self.push_scope_mark(stack);
        stack.push(WalkOp::ExitLoop);
        self.out.local_binding_count += usize::from(step_var.is_some());
        let loop_shadow = collect_loop_shadow_names(self.inputs.ast, body, step_var);
        push_non_tail(body, stack);
        if !loop_shadow.is_empty() {
            stack.push(WalkOp::ShadowSyms(loop_shadow));
        }
        stack.push(WalkOp::EnterLoop);
    }

    pub(crate) fn visit_for(
        &mut self,
        eid: ExprId,
        gens: &[ForGen],
        guard: Option<ExprId>,
        body: ExprId,
        stack: &mut Vec<WalkOp>,
    ) {
        self.out.for_exprs.push(eid);
        self.out.has_fuel_op_in_closure |= self.lambda_depth > 0;
        self.out.has_heap_alloc = true;
        self.push_scope_mark(stack);
        stack.push(WalkOp::ExitLoop);
        push_non_tail(body, stack);
        if let Some(g) = guard {
            push_non_tail(g, stack);
        }
        for g in gens.iter().rev() {
            let names = collect_bind_names(&g.binders);
            if !names.is_empty() {
                self.count_distinct_binders(&names);
                stack.push(WalkOp::ShadowSyms(names));
            }
            push_non_tail(g.iter, stack);
        }
        stack.push(WalkOp::EnterLoop);
    }

    pub(crate) fn push_bind_targets(
        &mut self,
        targets: &[BindTarget],
        value: ExprId,
        stack: &mut Vec<WalkOp>,
    ) {
        if let [BindTarget::Name(sym)] = targets {
            stack.push(WalkOp::BindLocal { sym: *sym, value });
        } else {
            let names = collect_bind_names(targets);
            if !names.is_empty() {
                self.count_distinct_binders(&names);
                stack.push(WalkOp::ShadowSyms(names));
            }
        }
        push_non_tail(value, stack);
    }
}

fn push_exprs_rev(xs: &[ExprId], stack: &mut Vec<WalkOp>) {
    for &e in xs.iter().rev() {
        push_non_tail(e, stack);
    }
}
