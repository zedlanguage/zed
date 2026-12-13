//! Call-site, UFCS/method, infix, and pure HOF combinator stepping for
//! [`super::eval::BodyWalker`] (`design/05-02 §2.10`).

#![forbid(unsafe_code)]

use zed_check::effects::{ExternalEffects, FactSummary};
use zed_resolve::{DefId, DefKind, Resolution};
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};

use crate::ast_walk::collect_expr_def_refs;
use crate::spec::SpecArg;
use crate::spec::eval::{BodyWalker, LiveCallSite, WalkStep};
use crate::spec::eval_facts::{
    collect_expr_callable_summary, collect_live_callable_args, is_pure_hof_combinator,
};
use crate::spec::mask::{match_arg_param_slot, resolve_direct_fn};

impl BodyWalker<'_, '_> {
    fn resolve_selected_callee(
        &self,
        call_eid: ExprId,
        callee_expr: Option<ExprId>,
    ) -> Option<DefId> {
        self.env
            .typed
            .selected_call(call_eid)
            .or_else(|| resolve_direct_fn(self.env.resolved, call_eid, callee_expr))
    }

    fn arg_list_refs_param(
        &self,
        call_eid: ExprId,
        receiver: Option<ExprId>,
        args: &[CallArg],
    ) -> bool {
        let mut refs = Vec::new();
        if let Some(r) = receiver {
            collect_expr_def_refs(self.env.ast, self.env.resolved, r, &mut refs);
        }
        for (idx, a) in args.iter().enumerate() {
            if let Some(v) = a.value {
                collect_expr_def_refs(self.env.ast, self.env.resolved, v, &mut refs);
            } else if let Some(Resolution::Single(d)) =
                self.env.resolved.call_arg_pun_resolution(call_eid, idx)
            {
                refs.push(*d);
            }
        }
        refs.iter().any(|d| {
            self.env
                .resolved
                .defs
                .get(*d)
                .is_some_and(|i| matches!(i.kind, DefKind::Param | DefKind::Local))
        })
    }

    fn has_opaque_callable_arg(
        &self,
        call_eid: ExprId,
        fi: usize,
        args: &[CallArg],
        raw_args: &[SpecArg],
        pos_offset: usize,
    ) -> bool {
        let info = &self.env.fns[fi];
        for (idx, arg) in args.iter().enumerate() {
            let slot = match_arg_param_slot(info, arg, idx + pos_offset);
            if slot.is_some_and(|s| !matches!(raw_args.get(s), None | Some(SpecArg::Dynamic))) {
                continue;
            }
            let Some(val) = arg.value else {
                if let Some(Resolution::Single(d)) =
                    self.env.resolved.call_arg_pun_resolution(call_eid, idx)
                    && !self.env.fn_by_def.contains_key(d)
                    && self
                        .env
                        .typed
                        .def_type(*d)
                        .is_some_and(|tid| type_may_contain_fn(&self.env.typed.arena, tid))
                {
                    return true;
                }
                continue;
            };
            if matches!(self.env.ast.expr(val), Some(Expr::Lambda { .. })) {
                continue;
            }
            if let Some(Resolution::Single(d)) = self.env.resolved.expr_resolution(val)
                && self.env.fn_by_def.contains_key(d)
            {
                continue;
            }
            if let Some(tid) = self.env.typed.expr_type(val)
                && type_may_contain_fn(&self.env.typed.arena, tid)
            {
                return true;
            }
        }
        false
    }

    fn push_unit_call_site(
        &mut self,
        call_eid: ExprId,
        fi: usize,
        raw_args: Vec<SpecArg>,
        receiver: Option<ExprId>,
        args: &[CallArg],
        stack: &mut Vec<WalkStep>,
    ) {
        let callee_def = self.env.fns[fi].def;
        let pos_offset = usize::from(receiver.is_some());
        let mut live_cb_effects = ExternalEffects::PURE;
        let mut live_cb_facts = FactSummary::empty();
        collect_live_callable_args(
            self.env,
            call_eid,
            args,
            &self.env_cb_effects,
            &mut live_cb_effects,
            &mut live_cb_facts,
        );
        let has_param_arg = self.arg_list_refs_param(call_eid, receiver, args);
        let has_opaque_cb_arg =
            self.has_opaque_callable_arg(call_eid, fi, args, &raw_args, pos_offset);
        let call_idx = self.out.live_calls.len();
        self.out.live_calls.push(LiveCallSite {
            call_expr: call_eid,
            callee_def,
            args: raw_args,
            unpruned: true,
            has_param_arg,
            has_opaque_cb_arg,
            live_cb_effects,
            live_cb_facts,
        });
        stack.push(WalkStep::FinishUnitCall {
            call_idx,
            dead_before: self.out.dead_branches.len(),
            calls_before: self.out.live_calls.len(),
        });
    }

    fn handle_hof_combinator_args(
        &mut self,
        call_eid: ExprId,
        args: &[CallArg],
        stack: &mut Vec<WalkStep>,
    ) {
        let mut refs = Vec::new();
        for (idx, arg) in args.iter().enumerate() {
            let single_def = match arg.value {
                Some(val) => match self.env.resolved.expr_resolution(val) {
                    Some(Resolution::Single(d)) => Some(*d),
                    _ => None,
                },
                None => match self.env.resolved.call_arg_pun_resolution(call_eid, idx) {
                    Some(Resolution::Single(d)) => Some(*d),
                    _ => None,
                },
            };
            if let Some(d) = single_def
                && let Some(&target_fn) = self.env_closures.get(&d)
                && let Some(&tfi) = self.env.fn_by_def.get(&target_fn)
            {
                let dyn_args = vec![SpecArg::Dynamic; self.env.fns[tfi].param_names.len()];
                self.push_unit_call_site(call_eid, tfi, dyn_args, None, &[], stack);
                continue;
            }
            refs.clear();
            if let Some(val) = arg.value {
                collect_expr_def_refs(self.env.ast, self.env.resolved, val, &mut refs);
            } else if let Some(d) = single_def {
                refs.push(d);
            } else {
                continue;
            }
            if refs.iter().any(|d| {
                !self.env_closures.contains_key(d)
                    && self
                        .env
                        .resolved
                        .defs
                        .get(*d)
                        .is_some_and(|i| matches!(i.kind, DefKind::Param | DefKind::Local))
                    && self
                        .env
                        .typed
                        .def_type(*d)
                        .is_some_and(|tid| type_may_contain_fn(&self.env.typed.arena, tid))
            }) {
                self.out.has_dynamic_indirect_call = true;
            }
        }
    }

    fn mark_external_call_step(
        &mut self,
        call_eid: ExprId,
        callee_expr: Option<ExprId>,
        cdef: Option<DefId>,
        is_hof: bool,
        args: &[CallArg],
        stack: &mut Vec<WalkStep>,
    ) {
        if let Some(d) = cdef {
            if self
                .env
                .resolved
                .defs
                .get(d)
                .is_some_and(|i| matches!(i.kind, DefKind::Param | DefKind::Local))
            {
                self.out.has_dynamic_indirect_call = true;
            } else {
                let eff = self.env.typed.def_effects(d);
                self.out.direct_effects |= eff;
                self.out.direct_facts.effects |= eff;
                self.out
                    .direct_facts
                    .join_in_place(self.env.typed.def_fact_summary(d));
            }
        }
        if let Some(ce) = callee_expr {
            collect_expr_callable_summary(
                self.env,
                ce,
                &self.env_cb_effects,
                &mut self.out.direct_effects,
                &mut self.out.direct_facts,
            );
        }
        if is_hof {
            self.handle_hof_combinator_args(call_eid, args, stack);
            collect_live_callable_args(
                self.env,
                call_eid,
                args,
                &self.env_cb_effects,
                &mut self.out.direct_effects,
                &mut self.out.direct_facts,
            );
        }
        stack.push(WalkStep::FinishDirectExpr {
            eid: call_eid,
            dead_before: self.out.dead_branches.len(),
            calls_before: self.out.live_calls.len(),
        });
    }

    pub(super) fn step_call(
        &mut self,
        call_eid: ExprId,
        callee: ExprId,
        args: &[CallArg],
        in_cs: bool,
        stack: &mut Vec<WalkStep>,
    ) {
        let resolved_callee = self
            .resolve_selected_callee(call_eid, Some(callee))
            .map(|d| self.env_closures.get(&d).copied().unwrap_or(d));
        let mut is_direct_unit_name = false;
        if let Some(cdef) = resolved_callee
            && let Some(&fi) = self.env.fn_by_def.get(&cdef)
        {
            let raw_args = self.build_call_spec_args(call_eid, fi, None, args, 0);
            self.push_unit_call_site(call_eid, fi, raw_args, None, args, stack);
            is_direct_unit_name = matches!(self.env.ast.expr(callee), Some(Expr::Name(_)));
        } else {
            let is_hof = matches!(self.env.ast.expr(callee), Some(Expr::Name(s)) if self
                .env
                .interner
                .resolve(*s)
                .is_some_and(is_pure_hof_combinator));
            self.mark_external_call_step(
                call_eid,
                Some(callee),
                resolved_callee,
                is_hof,
                args,
                stack,
            );
        }
        for a in args.iter().rev() {
            if let Some(v) = a.value {
                stack.push(WalkStep::Expr { eid: v, in_cs });
            }
        }
        if !is_direct_unit_name {
            stack.push(WalkStep::Expr { eid: callee, in_cs });
        }
    }

    pub(super) fn step_method_call(
        &mut self,
        call_eid: ExprId,
        receiver: ExprId,
        method: zed_intern::SymId,
        args: &[CallArg],
        in_cs: bool,
        stack: &mut Vec<WalkStep>,
    ) {
        let cdef = self.resolve_selected_callee(call_eid, None);
        if let Some(d) = cdef
            && let Some(&fi) = self.env.fn_by_def.get(&d)
        {
            let raw_args = self.build_call_spec_args(call_eid, fi, Some(receiver), args, 1);
            self.push_unit_call_site(call_eid, fi, raw_args, Some(receiver), args, stack);
        } else {
            let is_hof = self
                .env
                .interner
                .resolve(method)
                .is_some_and(is_pure_hof_combinator);
            self.mark_external_call_step(call_eid, None, cdef, is_hof, args, stack);
        }
        for a in args.iter().rev() {
            if let Some(v) = a.value {
                stack.push(WalkStep::Expr { eid: v, in_cs });
            }
        }
        stack.push(WalkStep::Expr {
            eid: receiver,
            in_cs,
        });
    }

    pub(super) fn step_infix_call(
        &mut self,
        call_eid: ExprId,
        lhs: ExprId,
        rhs: ExprId,
        in_cs: bool,
        stack: &mut Vec<WalkStep>,
    ) {
        let cdef = self.resolve_selected_callee(call_eid, None);
        if let Some(d) = cdef
            && let Some(&fi) = self.env.fn_by_def.get(&d)
        {
            let mut raw = vec![SpecArg::Dynamic; self.env.fns[fi].param_names.len()];
            for (slot, expr) in raw.iter_mut().zip([lhs, rhs]) {
                *slot = self.eval_spec_arg(expr);
            }
            let sp = Span::synthetic();
            let fake_args = [
                CallArg {
                    label: None,
                    value: Some(lhs),
                    span: sp,
                },
                CallArg {
                    label: None,
                    value: Some(rhs),
                    span: sp,
                },
            ];
            self.push_unit_call_site(call_eid, fi, raw, None, &fake_args, stack);
        } else {
            self.mark_external_call_step(call_eid, None, cdef, false, &[], stack);
        }
        stack.push(WalkStep::Expr { eid: rhs, in_cs });
        stack.push(WalkStep::Expr { eid: lhs, in_cs });
    }

    fn build_call_spec_args(
        &mut self,
        call_eid: ExprId,
        fi: usize,
        receiver: Option<ExprId>,
        args: &[CallArg],
        pos_offset: usize,
    ) -> Vec<SpecArg> {
        let info = &self.env.fns[fi];
        let mut raw = vec![SpecArg::Dynamic; info.param_names.len()];
        if let Some(recv) = receiver
            && !raw.is_empty()
        {
            raw[0] = self.eval_spec_arg(recv);
        }
        for (idx, arg) in args.iter().enumerate() {
            let Some(slot) = match_arg_param_slot(info, arg, idx + pos_offset) else {
                continue;
            };
            raw[slot] = if let Some(val) = arg.value {
                self.eval_spec_arg(val)
            } else if let Some(Resolution::Single(d)) =
                self.env.resolved.call_arg_pun_resolution(call_eid, idx)
            {
                if !self.env.crypto.secret_defs.contains(d)
                    && let Some(v) = self.env_consts.get(d)
                {
                    SpecArg::Const(v.clone())
                } else if let Some(&g) = self.env_closures.get(d) {
                    SpecArg::Closure(g)
                } else if self.env.fn_by_def.contains_key(d) {
                    SpecArg::Closure(*d)
                } else {
                    SpecArg::Dynamic
                }
            } else {
                SpecArg::Dynamic
            };
        }
        for (slot, pdef) in info.param_defs.iter().enumerate() {
            if pdef.is_some_and(|d| self.env.crypto.secret_defs.contains(&d)) {
                raw[slot] = SpecArg::Dynamic;
            }
        }
        raw
    }
}

const CONTAINER_CARRIERS: u32 = zed_types::Carrier::Tuple.mask().bits()
    | zed_types::Carrier::Struct.mask().bits()
    | zed_types::Carrier::Array.mask().bits()
    | zed_types::Carrier::Map.mask().bits()
    | zed_types::Carrier::Set.mask().bits()
    | zed_types::Carrier::Atom.mask().bits();

pub(super) fn type_may_contain_fn(arena: &zed_types::TypeArena, root: zed_types::TypeId) -> bool {
    let root_mask = arena.carriers(root);
    if root_mask.contains(zed_types::Carrier::Fn) {
        return true;
    }
    if (root_mask.bits() & CONTAINER_CARRIERS) == 0 {
        return false;
    }
    let mut stack = vec![root];
    let mut seen = zed_hash::FastHashSet::default();
    while let Some(tid) = stack.pop() {
        if !seen.insert(tid) {
            continue;
        }
        let mask = arena.carriers(tid);
        if mask.contains(zed_types::Carrier::Fn) {
            return true;
        }
        if (mask.bits() & CONTAINER_CARRIERS) == 0 {
            continue;
        }
        match arena.get(tid) {
            Some(
                zed_types::TypeNode::Union(xs)
                | zed_types::TypeNode::Inter(xs)
                | zed_types::TypeNode::Tuple(xs),
            ) => stack.extend(xs.iter().copied()),
            Some(zed_types::TypeNode::Record(r)) => {
                stack.extend(r.fields.iter().map(|f| f.ty));
            }
            Some(
                zed_types::TypeNode::Diff(lhs, _)
                | zed_types::TypeNode::Array { elem: lhs, .. }
                | zed_types::TypeNode::Set(lhs)
                | zed_types::TypeNode::AtomPayload { payload: lhs, .. }
                | zed_types::TypeNode::Mu { body: lhs, .. }
                | zed_types::TypeNode::Morphism { val: lhs, .. },
            ) => stack.push(*lhs),
            _ => {}
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_types::{RecordField, RecordType, TypeArena, TypeNode};

    #[test]
    fn type_may_contain_fn_covers_containers() {
        let mut a = TypeArena::new();
        let fn_t = a.func([a.int_ty], a.int_ty);
        let tup_fn = a.tuple([a.int_ty, fn_t]);
        let tup_int = a.tuple([a.int_ty, a.bool_ty]);
        let rec_fn = a.intern(TypeNode::Record(RecordType {
            fields: vec![RecordField {
                name: zed_intern::SymId(0),
                ty: fn_t,
            }]
            .into_boxed_slice(),
            open: false,
        }));
        let arr_fn = a.intern(TypeNode::Array {
            elem: tup_fn,
            len: None,
        });
        let ok = type_may_contain_fn(&a, fn_t)
            && type_may_contain_fn(&a, tup_fn)
            && !type_may_contain_fn(&a, tup_int)
            && type_may_contain_fn(&a, rec_fn)
            && type_may_contain_fn(&a, arr_fn)
            && !type_may_contain_fn(&a, a.int_ty);
        assert!(ok);
    }
}
