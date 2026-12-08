//! Intra-SCC call-site edge extraction, explicit `@measure` validation,
//! indirect-call/callback soundness checks, and local-function cycle detection
//! factored from [`super::facts_expr`] to keep every module under 500 LOC.

use zed_domains::Bound;
use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};
use zed_types::Carrier;

use crate::descent::facts::BodyWalker;
use crate::descent::facts_pat::{
    SlotArg, SubtermFact, extract_param_interval, is_structural_descent_type,
    map_call_args_to_slots,
};
use crate::descent::numeric::{
    NumericSiteCtx, NumericSolveOutcome, SolvedNumericSite, solve_numeric_site,
};
use crate::descent::numeric_expr::{
    AffineExpr, NumericGuard, extract_affine_expr, substitute_affine,
};
use crate::descent::{DescentOrigin, SizeChangeEdge, SizeChangeGraph, SizeRel};

impl BodyWalker<'_> {
    /// Records local-function refs from value names and punned record/call args (`R4-R7-U3`).
    /// Zero-arg field UFCS (`index_ufcs_candidates`) indexes top-level signatures only,
    /// so `Expr::Field` never resolves to a block-local function.
    pub(crate) fn record_local_fn_expr_refs(&mut self, eid: ExprId, expr: &Expr) {
        let Some(&caller) = self.local_fn_stack.last() else {
            return;
        };
        match expr {
            Expr::Name(_) => {
                self.record_local_res(caller, self.inputs.resolved.expr_resolution(eid))
            }
            Expr::Record(fs) => {
                for (i, f) in fs.iter().enumerate() {
                    if f.value.is_none() {
                        self.record_local_res(
                            caller,
                            self.inputs.resolved.record_field_pun_resolution(eid, i),
                        );
                    }
                }
            }
            Expr::Call { args, .. }
            | Expr::MethodCall { args, .. }
            | Expr::MutMethodCall { args, .. }
            | Expr::WithFacet { args, .. } => {
                for (i, a) in args.iter().enumerate() {
                    if a.value.is_none() {
                        self.record_local_res(
                            caller,
                            self.inputs.resolved.call_arg_pun_resolution(eid, i),
                        );
                    }
                }
            }
            _ => {}
        }
    }

    fn record_local_res(&mut self, caller: DefId, res: Option<&Resolution>) {
        match res {
            Some(Resolution::Single(d)) if self.local_fn_defs.contains(d) => {
                self.local_fn_edges.push((caller, *d));
            }
            Some(Resolution::Overload(sid)) => {
                if let Some(set) = self.inputs.resolved.overload_set(*sid) {
                    for &d in &set.candidates {
                        if self.local_fn_defs.contains(&d) {
                            self.local_fn_edges.push((caller, d));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn record_resolved_call(
        &mut self,
        call_eid: ExprId,
        target_def: DefId,
        receiver: Option<ExprId>,
        args: &[CallArg],
        in_tail: bool,
    ) {
        if self.local_fn_defs.contains(&target_def) {
            if let Some(&caller_local) = self.local_fn_stack.last() {
                self.local_fn_edges.push((caller_local, target_def));
            }
            self.check_callback_args(call_eid, args);
            return;
        }
        if self.spec.scc_members.contains(&target_def) {
            if let Some(cur) = self.branch_rec_stack.last_mut() {
                *cur += 1;
            }
            self.record_intra_scc_call(call_eid, target_def, receiver, args, in_tail);
        } else {
            if let Some(def) = self.inputs.resolved.def(target_def)
                && matches!(def.kind, zed_resolve::DefKind::Prelude { .. })
                && self
                    .inputs
                    .interner
                    .resolve(def.name)
                    .is_some_and(super::facts_expr::alloc_ops::is_heap_allocating_prelude_fn)
            {
                self.out.has_heap_alloc = true;
            }
            self.out.external_callees.push(target_def);
        }
        if let Some(recv_eid) = receiver {
            self.check_callback_expr(recv_eid);
        }
        self.check_callback_args(call_eid, args);
    }

    pub(crate) fn record_indirect_call(&mut self, call_eid: ExprId) {
        let span = self
            .inputs
            .ast
            .expr_span(call_eid)
            .unwrap_or_else(Span::synthetic);
        if !self.out.indirect_calls.iter().any(|&(e, _)| e == call_eid) {
            self.out.indirect_calls.push((call_eid, span));
        }
        self.out.has_heap_alloc = true;
    }

    pub(crate) fn check_callback_args(&mut self, call_eid: ExprId, args: &[CallArg]) {
        for (idx, arg) in args.iter().enumerate() {
            if let Some(arg_eid) = arg.value {
                self.check_callback_expr(arg_eid);
            } else if let Some(label) = arg.label
                && let Some(res) = self.inputs.resolved.call_arg_pun_resolution(call_eid, idx)
            {
                self.record_callback_res(call_eid, Some(label), res, None);
            }
        }
    }

    fn check_callback_expr(&mut self, arg_eid: ExprId) {
        let Some(expr) = self.inputs.ast.expr(arg_eid) else {
            return;
        };
        if matches!(expr, Expr::Lambda { .. }) {
            return;
        }
        let may_be_fn = self.expr_may_be_fn(arg_eid);
        let name_sym = match expr {
            Expr::Name(sym) => Some(*sym),
            Expr::Field { .. } => None,
            _ => {
                if may_be_fn {
                    self.record_indirect_call(arg_eid);
                }
                return;
            }
        };
        if let Some(res) = self.inputs.resolved.expr_resolution(arg_eid) {
            self.record_callback_res(arg_eid, name_sym, res, Some(may_be_fn));
        } else if may_be_fn {
            self.record_indirect_call(arg_eid);
        }
    }

    fn record_callback_res(
        &mut self,
        site: ExprId,
        sym: Option<SymId>,
        res: &Resolution,
        may: Option<bool>,
    ) {
        match res {
            Resolution::Single(d) => self.record_callback_def(site, sym, *d, may),
            Resolution::Overload(sid) => {
                if let Some(set) = self.inputs.resolved.overload_set(*sid) {
                    for &d in &set.candidates {
                        self.record_callback_def(site, sym, d, may);
                    }
                }
            }
            _ if may.unwrap_or(false) => self.record_indirect_call(site),
            _ => {}
        }
    }

    fn record_callback_def(
        &mut self,
        site: ExprId,
        sym: Option<SymId>,
        def_id: DefId,
        may: Option<bool>,
    ) {
        if self.spec.scc_members.contains(&def_id) {
            self.record_indirect_call(site);
        } else if self.local_fn_defs.contains(&def_id) {
            if let Some(&caller) = self.local_fn_stack.last() {
                self.local_fn_edges.push((caller, def_id));
            }
        } else if let Some(sig) = self.env.fn_sigs.get(&def_id) {
            if !sig.is_prelude {
                self.out.external_callees.push(def_id);
            }
        } else if !sym.is_some_and(|s| self.lambda_syms.contains(&s)) {
            let is_fn = may.unwrap_or_else(|| {
                self.env
                    .def_types
                    .get(def_id)
                    .is_some_and(|&ty| self.env.arena.carriers(ty).contains(Carrier::Fn))
            });
            if is_fn {
                self.record_indirect_call(site);
            }
        }
    }

    fn expr_may_be_fn(&self, eid: ExprId) -> bool {
        self.env
            .expr_types
            .get(eid.0)
            .is_some_and(|&ty| self.env.arena.carriers(ty).contains(Carrier::Fn))
    }

    pub(crate) fn record_intra_scc_call(
        &mut self,
        call_eid: ExprId,
        callee_def: DefId,
        receiver: Option<ExprId>,
        args: &[CallArg],
        in_tail: bool,
    ) {
        let Some(callee_sig) = self.env.fn_sigs.get(&callee_def) else {
            return;
        };
        let mapped = map_call_args_to_slots(callee_sig, receiver, args);
        let solved = match self.solve_current_numeric_site() {
            NumericSolveOutcome::Sat(s) => Some(s),
            NumericSolveOutcome::Unsat => return,
            NumericSolveOutcome::Refused => None,
        };
        let mut edges = Vec::new();
        let mut arg_affines: FastHashMap<SymId, AffineExpr> = FastHashMap::default();
        for (dst_slot, arg_val) in mapped
            .iter()
            .enumerate()
            .filter_map(|(i, s)| s.map(|v| (i, v)))
        {
            if let Some(sub) = self.arg_subterm_fact(arg_val) {
                let rel = if sub.strict {
                    SizeRel::Strict
                } else {
                    SizeRel::Weak
                };
                edges.push(SizeChangeEdge {
                    src_param: sub.param_index,
                    dst_param: dst_slot,
                    rel,
                    origin: DescentOrigin::StructuralSubterm,
                });
            }
            if let Some(ref s) = solved
                && let Some(aff) = self.arg_affine(arg_val)
                && !affine_mentions_any(&aff, &self.shadowed_syms)
            {
                let dst_lo = callee_sig.params.get(dst_slot).and_then(|p| {
                    arg_affines.insert(p.name, aff.clone());
                    extract_param_interval(&self.env.arena, p.ty).and_then(|iv| match iv.lo() {
                        Some(Bound::Finite(lo)) => Some(lo.clone()),
                        _ => None,
                    })
                });
                self.collect_numeric_edges(s, &aff, dst_slot, dst_lo.as_ref(), &mut edges);
            }
        }
        if let Some(ref s) = solved {
            self.check_call_measure(callee_def, s, &arg_affines);
        } else if self.spec.explicit_measure.is_some() {
            self.out.measure_verified = Some(false);
        }
        let span = self
            .inputs
            .ast
            .expr_span(call_eid)
            .unwrap_or_else(Span::synthetic);
        self.out.intra_scc_calls.push(SizeChangeGraph {
            call_expr: call_eid,
            caller: self.spec.def_id,
            callee: callee_def,
            span,
            edges,
            is_tail_call: in_tail,
        });
    }

    fn solve_current_numeric_site(&self) -> NumericSolveOutcome {
        let active_guards: Vec<NumericGuard> = self
            .guards
            .iter()
            .filter(|g| !guard_mentions_any(g, &self.shadowed_syms))
            .cloned()
            .collect();
        let active_locals: Vec<(SymId, AffineExpr)> = self
            .local_defs
            .iter()
            .filter(|(s, a)| {
                !self.shadowed_syms.contains(s) && !affine_mentions_any(a, &self.shadowed_syms)
            })
            .cloned()
            .collect();
        solve_numeric_site(&NumericSiteCtx {
            param_names: &self.param_names,
            param_intervals: &self.param_intervals,
            local_defs: &active_locals,
            guards: &active_guards,
        })
    }

    fn check_call_measure(
        &mut self,
        callee_def: DefId,
        solved: &SolvedNumericSite,
        arg_affines: &FastHashMap<SymId, AffineExpr>,
    ) {
        let Some(measure_before) = self.spec.explicit_measure else {
            return;
        };
        let Some(callee_measure) = self.spec.scc_measures.get(&callee_def) else {
            self.out.measure_verified = Some(false);
            return;
        };
        let ok_orig = (!affine_mentions_any(measure_before, &self.shadowed_syms))
            .then(|| substitute_affine(callee_measure, arg_affines))
            .flatten()
            .and_then(|after| solved.verify_measure(measure_before, &after));
        match ok_orig {
            Some(orig) => self.out.measure_origins.push(orig),
            None => self.out.measure_verified = Some(false),
        }
    }

    fn collect_numeric_edges(
        &mut self,
        solved: &SolvedNumericSite,
        aff: &AffineExpr,
        dst_slot: usize,
        dst_lo: Option<&Int>,
        edges: &mut Vec<SizeChangeEdge>,
    ) {
        for (src_idx, &src_sym) in self.param_names.iter().enumerate() {
            if self.shadowed_syms.contains(&src_sym) {
                continue;
            }
            if let Some((rel, origin)) = solved.prove_param_relation(src_sym, aff, dst_lo) {
                edges.push(SizeChangeEdge {
                    src_param: src_idx,
                    dst_param: dst_slot,
                    rel,
                    origin,
                });
                if let Some(lo) = solved.finite_lower_bound(src_sym) {
                    self.out
                        .param_lower_bounds
                        .entry(src_idx)
                        .and_modify(|prev| {
                            if lo < *prev {
                                *prev = lo.clone();
                            }
                        })
                        .or_insert(lo);
                }
            }
        }
    }

    fn arg_subterm_fact(&self, arg: SlotArg) -> Option<SubtermFact> {
        match arg {
            SlotArg::Expr(e) => self.expr_subterm_fact(e),
            SlotArg::Punned(sym) => self.subterms.get(&sym).copied(),
        }
    }

    fn arg_affine(&self, arg: SlotArg) -> Option<AffineExpr> {
        match arg {
            SlotArg::Expr(e) => extract_affine_expr(self.inputs.ast, self.inputs.interner, e),
            SlotArg::Punned(sym) => Some(AffineExpr::VarOffset {
                var: sym,
                offset: Int::zero(),
            }),
        }
    }

    /// Strictly iterative field-chain provenance lookup.
    pub(crate) fn expr_subterm_fact(&self, eid: ExprId) -> Option<SubtermFact> {
        let mut cur = eid;
        let mut stepped = false;
        loop {
            match self.inputs.ast.expr(cur)? {
                Expr::Name(sym) => {
                    let base = self.subterms.get(sym).copied()?;
                    return Some(SubtermFact {
                        param_index: base.param_index,
                        strict: base.strict || stepped,
                    });
                }
                Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. } => {
                    if let Some(ty) = self.env.expr_types.get(receiver.0).copied()
                        && !is_structural_descent_type(&self.env.arena, ty)
                    {
                        return None;
                    }
                    stepped = true;
                    cur = *receiver;
                }
                _ => return None,
            }
        }
    }
}

/// Detects any direct or mutual recursion cycle among block-local functions
/// via `O(V + E)` iterative Tarjan SCC (`zed_ds::tarjan_scc`).
pub(crate) fn detect_local_fn_cycle(defs: &[DefId], edges: &[(DefId, DefId)]) -> Option<DefId> {
    if edges.is_empty() {
        return None;
    }
    if let Some(&(u, _)) = edges.iter().find(|&&(u, v)| u == v) {
        return Some(u);
    }
    let idx_of: FastHashMap<DefId, usize> = defs.iter().enumerate().map(|(i, &d)| (d, i)).collect();
    let mut gb = DiGraphBuilder::with_nodes(defs.len());
    for &(u, v) in edges {
        if let (Some(&ui), Some(&vi)) = (idx_of.get(&u), idx_of.get(&v)) {
            gb.add_edge(DsNodeId(ui as u32), DsNodeId(vi as u32));
        }
    }
    let sccs = tarjan_scc(&gb.build());
    sccs.components
        .iter()
        .find(|c| c.len() > 1)
        .and_then(|c| defs.get(c[0].0 as usize).copied())
}

fn guard_mentions_any(g: &NumericGuard, syms: &[SymId]) -> bool {
    !syms.is_empty()
        && match g {
            NumericGuard::Lower { var, .. }
            | NumericGuard::Upper { var, .. }
            | NumericGuard::NeConst { var, .. } => syms.contains(var),
            NumericGuard::Diff { lhs, rhs, .. }
            | NumericGuard::SumUpper { lhs, rhs, .. }
            | NumericGuard::SumLower { lhs, rhs, .. } => syms.contains(lhs) || syms.contains(rhs),
        }
}

fn affine_mentions_any(a: &AffineExpr, syms: &[SymId]) -> bool {
    !syms.is_empty()
        && match a {
            AffineExpr::Const(_) => false,
            AffineExpr::VarOffset { var, .. }
            | AffineExpr::NegVarOffset { var, .. }
            | AffineExpr::IntDiv { var, .. } => syms.contains(var),
            AffineExpr::DiffVars { lhs, rhs, .. } | AffineExpr::SumVars { lhs, rhs, .. } => {
                syms.contains(lhs) || syms.contains(rhs)
            }
        }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn detect_local_fn_cycle_and_affine_mentions_cover_all_forms() {
        let (d0, d1, s0, s1, z) = (DefId(10), DefId(11), SymId(1), SymId(2), Int::zero());
        assert_eq!(detect_local_fn_cycle(&[d0, d1], &[]), None);
        assert_eq!(detect_local_fn_cycle(&[d0, d1], &[(d0, d0)]), Some(d0));
        assert_eq!(detect_local_fn_cycle(&[d0, d1], &[(d0, d1)]), None);
        assert!(detect_local_fn_cycle(&[d0, d1], &[(d0, d1), (d1, d0)]).is_some());
        assert!(!affine_mentions_any(&AffineExpr::Const(z.clone()), &[s0]));
        let diff = AffineExpr::DiffVars {
            lhs: s0,
            rhs: s1,
            offset: z.clone(),
        };
        let sum = AffineExpr::SumVars {
            lhs: s0,
            rhs: s1,
            offset: z,
        };
        assert!(affine_mentions_any(&diff, &[s1]) && affine_mentions_any(&sum, &[s0]));
    }
}
