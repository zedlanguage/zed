//! Unordered-operand conflict detection, cancellable `&&&`/`|||` verification,
//! sequential branch joining, and local-binding dependency collection for
//! [`super::demand_cone::RegionChecker`].

#![forbid(unsafe_code)]

use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{DisplayExpr, Expr, ExprId, StringPart};

use super::demand_cone::{DStep, RegionChecker};
use super::demand_cone_keys::{DistinctKeyChecker, DistinctKeyHit};
use super::demand_cone_own::OwnEffectSpec;
use super::demand_cone_state::{ChainState, ExprCone, FinishUnorderedStep, SiteId};
use super::par_bool_diag::emit_concurrent_external_effect;

impl RegionChecker<'_> {
    pub(super) fn step_work(
        &mut self,
        step: DStep,
        work: &mut Vec<DStep>,
        vals: &mut Vec<ExprCone>,
    ) {
        match step {
            DStep::EnterExpr { eid, pred } => {
                self.enter_expr(eid, pred, Vec::new(), work, vals);
            }
            DStep::EnterExprForced(data) => {
                let (eid, pred, forced_targets) = *data;
                self.enter_expr(eid, pred, forced_targets, work, vals);
            }
            DStep::FinishAnnotated(data) => {
                let (span, after_cone) = *data;
                self.finish_annotated(span, after_cone, vals);
            }
            DStep::FinishUnordered(data) => {
                self.finish_unordered(data.parent_eid, &data.operands, data.own, data.pred, vals);
            }
            DStep::AfterSeqFirst(data) => {
                self.after_seq_first(&data.0, data.1, work, vals);
            }
            DStep::FinishBranches { count } => self.finish_branches(count, vals),
            DStep::FinishParBool(data) => {
                self.finish_par_bool(
                    data.par_eid,
                    data.op,
                    &data.live_operands,
                    &data.forced_targets,
                    data.pred_conflicted,
                    vals,
                );
            }
            other => self.step_block_work(other, work, vals),
        }
    }

    pub(super) fn enter_name_expr(
        &mut self,
        eid: ExprId,
        pred: ChainState,
        vals: &mut Vec<ExprCone>,
    ) {
        let base = if let Some(Resolution::Single(def_id)) = self.resolved.expr_resolution(eid)
            && let Some(&lidx) = self.state.local_by_def.get(def_id)
        {
            self.state.locals[lidx as usize].cone
        } else {
            ExprCone::EMPTY
        };
        let out = if let Some(spec) = self.direct_own_effect(eid) {
            let eff_pred = self.chain_pred_with_cone(pred, base);
            self.materialize_own_effect(eid, spec, base, eff_pred)
        } else {
            base
        };
        vals.push(out);
    }

    fn finish_annotated(&mut self, span: Span, after_cone: ExprCone, vals: &mut Vec<ExprCone>) {
        let inner = vals.pop().unwrap_or(ExprCone::EMPTY);
        let mut out = ExprCone {
            chain: ChainState::Empty,
            chain_via_local: None,
            par_write: inner.par_write.or(after_cone.par_write),
            par_order_dep_read: inner.par_order_dep_read.or(after_cone.par_order_dep_read),
            dk_span: self.state.merge_dk_spans(after_cone.dk_span, inner.dk_span),
        };
        if !after_cone.dk_span.is_empty() && !inner.dk_span.is_empty() {
            let mut dk = DistinctKeyChecker::default();
            let a_hits: Vec<DistinctKeyHit> = self.state.dk_slice(after_cone.dk_span).to_vec();
            let b_hits: Vec<DistinctKeyHit> = self.state.dk_slice(inner.dk_span).to_vec();
            let _ = dk.check_and_insert_slice(0, ExprId(0), &a_hits, &self.state);
            if let Some((first, second)) =
                dk.check_and_insert_slice(1, ExprId(0), &b_hits, &self.state)
            {
                self.emit_span_conflict(
                    span,
                    (0, span, first.2.site, first.2.via_local),
                    (1, span, second.2.site, second.2.via_local),
                );
            }
        }
        match (after_cone.chain, inner.chain) {
            (ChainState::Empty, s) => {
                out.chain = s;
                out.chain_via_local = inner.chain_via_local;
            }
            (s, ChainState::Empty) => {
                out.chain = s;
                out.chain_via_local = after_cone.chain_via_local;
            }
            (ChainState::Conflicted, _) | (_, ChainState::Conflicted) => {
                out.chain = ChainState::Conflicted;
            }
            (ChainState::Ordered(s1), ChainState::Ordered(s2)) => {
                if self.state.is_ancestor(s1, s2) {
                    out.chain = ChainState::Ordered(s2);
                    out.chain_via_local = inner.chain_via_local;
                } else if self.state.is_ancestor(s2, s1) {
                    out.chain = ChainState::Ordered(s1);
                    out.chain_via_local = after_cone.chain_via_local;
                } else {
                    self.emit_span_conflict(
                        span,
                        (0, span, s1, after_cone.chain_via_local),
                        (1, span, s2, inner.chain_via_local),
                    );
                    out.chain = ChainState::Conflicted;
                }
            }
        }
        vals.push(out);
    }

    pub(super) fn enter_unordered_expr(
        &mut self,
        eid: ExprId,
        expr: &Expr,
        pred: ChainState,
        work: &mut Vec<DStep>,
        vals: &mut Vec<ExprCone>,
    ) {
        let mut operands = Vec::new();
        collect_unordered_operands(expr, &mut operands);
        let own = self.direct_own_effect(eid);
        if own.is_some()
            && let Some(recv) = receiver_of_member_or_index(expr)
            && matches!(self.ast.expr(recv), Some(Expr::Name(_)))
            && self.direct_own_effect(recv).is_some()
            && operands.first() == Some(&recv)
        {
            operands.remove(0);
        }
        if operands.is_empty() {
            if let Some(spec) = own {
                vals.push(self.materialize_own_effect(eid, spec, ExprCone::EMPTY, pred));
            } else {
                vals.push(ExprCone::EMPTY);
            }
            return;
        }
        work.reserve(operands.len() + 1);
        vals.reserve(operands.len());
        let finish_idx = work.len();
        work.push(DStep::FinishBranches { count: 0 });
        for &opnd in operands.iter().rev() {
            work.push(DStep::EnterExpr { eid: opnd, pred });
        }
        work[finish_idx] = DStep::FinishUnordered(Box::new(FinishUnorderedStep {
            parent_eid: eid,
            operands,
            own,
            pred,
        }));
    }

    pub(super) fn finish_unordered(
        &mut self,
        parent_eid: ExprId,
        operands: &[ExprId],
        own: Option<OwnEffectSpec>,
        pred: ChainState,
        vals: &mut Vec<ExprCone>,
    ) {
        let start = vals.len().saturating_sub(operands.len());
        let parent_span = self
            .ast
            .expr_span(parent_eid)
            .unwrap_or_else(Span::synthetic);
        let combined = self.combine_unordered_cones(parent_span, operands, &vals[start..]);
        vals.truncate(start);
        let eff_pred = self.chain_pred_with_cone(pred, combined);
        let out = if let Some(spec) = own {
            self.materialize_own_effect(parent_eid, spec, combined, eff_pred)
        } else {
            combined
        };
        vals.push(out);
    }

    pub(super) fn combine_unordered_cones(
        &mut self,
        parent_span: Span,
        operands: &[ExprId],
        cones: &[ExprCone],
    ) -> ExprCone {
        let mut out = ExprCone::EMPTY;
        let mut acc_idx: usize = 0;
        let mut acc_via: Option<u32> = None;
        let mut dk_checker = DistinctKeyChecker::default();
        let mut dk_spans = Vec::with_capacity(operands.len());
        let mut emitted_dk = false;

        for (i, (&op_eid, &c)) in operands.iter().zip(cones).enumerate() {
            out.par_write = out.par_write.or(c.par_write);
            out.par_order_dep_read = out.par_order_dep_read.or(c.par_order_dep_read);
            if !c.dk_span.is_empty() {
                let hits: Vec<DistinctKeyHit> = self.state.dk_slice(c.dk_span).to_vec();
                if !emitted_dk
                    && let Some((first, second)) =
                        dk_checker.check_and_insert_slice(i, op_eid, &hits, &self.state)
                {
                    self.emit_pair_conflict(
                        parent_span,
                        (first.0, first.1, first.2.site, first.2.via_local),
                        (second.0, second.1, second.2.site, second.2.via_local),
                    );
                    emitted_dk = true;
                }
                dk_spans.push(c.dk_span);
            }
            self.merge_unordered_chain(
                parent_span,
                operands,
                i,
                op_eid,
                c,
                &mut out,
                &mut acc_idx,
                &mut acc_via,
            );
        }
        out.dk_span = self.state.merge_dk_spans_many(&dk_spans);
        out
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "chain merger updates accumulator state and emits conflict on incomparable causal sites"
    )]
    fn merge_unordered_chain(
        &mut self,
        parent_span: Span,
        operands: &[ExprId],
        i: usize,
        op_eid: ExprId,
        c: ExprCone,
        out: &mut ExprCone,
        acc_idx: &mut usize,
        acc_via: &mut Option<u32>,
    ) {
        match (out.chain, c.chain) {
            (ChainState::Empty, s) => {
                out.chain = s;
                *acc_idx = i;
                *acc_via = c.chain_via_local;
                out.chain_via_local = c.chain_via_local;
            }
            (_, ChainState::Empty) => {}
            (ChainState::Conflicted, _) | (_, ChainState::Conflicted) => {
                out.chain = ChainState::Conflicted;
            }
            (ChainState::Ordered(s1), ChainState::Ordered(s2)) => {
                if self.state.is_ancestor(s1, s2) {
                    out.chain = ChainState::Ordered(s2);
                    *acc_idx = i;
                    *acc_via = c.chain_via_local;
                    out.chain_via_local = c.chain_via_local;
                } else if !self.state.is_ancestor(s2, s1) {
                    self.emit_pair_conflict(
                        parent_span,
                        (*acc_idx, operands[*acc_idx], s1, *acc_via),
                        (i, op_eid, s2, c.chain_via_local),
                    );
                    out.chain = ChainState::Conflicted;
                }
            }
        }
    }

    fn emit_pair_conflict(
        &mut self,
        parent_span: Span,
        first: (usize, ExprId, SiteId, Option<u32>),
        second: (usize, ExprId, SiteId, Option<u32>),
    ) {
        let s1 = self.ast.expr_span(first.1).unwrap_or(parent_span);
        let s2 = self.ast.expr_span(second.1).unwrap_or(parent_span);
        self.emit_span_conflict(
            parent_span,
            (first.0, s1, first.2, first.3),
            (second.0, s2, second.2, second.3),
        );
    }

    fn emit_span_conflict(
        &mut self,
        parent_span: Span,
        first: (usize, Span, SiteId, Option<u32>),
        second: (usize, Span, SiteId, Option<u32>),
    ) {
        let t1 = self
            .state
            .build_trace(first.0, first.1, first.2, first.3, self.interner);
        let t2 = self
            .state
            .build_trace(second.0, second.1, second.2, second.3, self.interner);
        emit_concurrent_external_effect(self.env, self.source, parent_span, &t1, &t2);
    }

    pub(super) fn finish_branches(&mut self, count: usize, vals: &mut Vec<ExprCone>) {
        let start = vals.len().saturating_sub(count);
        let items: Vec<ExprCone> = vals.drain(start..).collect();
        let mut out = ExprCone::EMPTY;
        let mut dk_spans = Vec::with_capacity(items.len());
        for c in items {
            out.par_write = out.par_write.or(c.par_write);
            out.par_order_dep_read = out.par_order_dep_read.or(c.par_order_dep_read);
            if !c.dk_span.is_empty() {
                dk_spans.push(c.dk_span);
            }
            match (out.chain, c.chain) {
                (ChainState::Empty, s) => {
                    out.chain = s;
                    out.chain_via_local = c.chain_via_local;
                }
                (_, ChainState::Empty) => {}
                (ChainState::Conflicted, _) | (_, ChainState::Conflicted) => {
                    out.chain = ChainState::Conflicted;
                }
                (ChainState::Ordered(s1), ChainState::Ordered(s2)) => {
                    if self.state.is_ancestor(s1, s2) {
                        out.chain = ChainState::Ordered(s2);
                        out.chain_via_local = c.chain_via_local;
                    } else if !self.state.is_ancestor(s2, s1) {
                        let lca = self
                            .state
                            .lca_site(s1, s2)
                            .map_or(ChainState::Empty, ChainState::Ordered);
                        let s2_info = &self.state.sites[s2.0 as usize];
                        let (span, kind, label) =
                            (s2_info.span, s2_info.kind, s2_info.label.clone());
                        let join = self.state.alloc_site(span, kind, label, lca);
                        out.chain = ChainState::Ordered(join);
                        out.chain_via_local = c.chain_via_local;
                    }
                }
            }
        }
        out.dk_span = self.state.merge_dk_spans_many(&dk_spans);
        vals.push(out);
    }
}

/// Returns the receiver expression for port member/method/index operations.
fn receiver_of_member_or_index(expr: &Expr) -> Option<ExprId> {
    match expr {
        Expr::MethodCall { receiver, .. }
        | Expr::MutMethodCall { receiver, .. }
        | Expr::Field { receiver, .. }
        | Expr::SafeField { receiver, .. }
        | Expr::ReadFacet { receiver, .. }
        | Expr::Index { receiver, .. } => Some(*receiver),
        _ => None,
    }
}

/// Pushes all unordered operand child expressions of `expr` onto `out`.
fn collect_unordered_operands(expr: &Expr, out: &mut Vec<ExprId>) {
    match expr {
        Expr::Unary { operand, .. }
        | Expr::Is { expr: operand, .. }
        | Expr::Field {
            receiver: operand, ..
        }
        | Expr::SafeField {
            receiver: operand, ..
        }
        | Expr::ReadFacet {
            receiver: operand, ..
        }
        | Expr::Loop { body: operand, .. } => out.push(*operand),
        Expr::Binary { lhs, rhs, .. }
        | Expr::InfixCall { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            out.push(*lhs);
            out.push(*rhs);
        }
        Expr::Range { start, end, .. } => {
            out.push(*start);
            if let Some(e) = end {
                out.push(*e);
            }
        }
        Expr::Call { callee, args } => {
            out.push(*callee);
            out.extend(args.iter().filter_map(|a| a.value));
        }
        Expr::MethodCall { receiver, args, .. }
        | Expr::MutMethodCall { receiver, args, .. }
        | Expr::WithFacet {
            base: receiver,
            args,
            ..
        } => {
            out.push(*receiver);
            out.extend(args.iter().filter_map(|a| a.value));
        }
        Expr::Tuple(xs) | Expr::Array(xs) | Expr::Display(DisplayExpr::Set(xs)) => {
            out.extend(xs.iter().copied());
        }
        Expr::Display(DisplayExpr::Map(es) | DisplayExpr::BiMap(es)) => {
            for &(k, v) in es {
                out.push(k);
                out.push(v);
            }
        }
        Expr::Record(fs) => out.extend(fs.iter().filter_map(|f| f.value)),
        Expr::With { base, updates } => {
            out.push(*base);
            out.extend(updates.iter().map(|u| u.value));
        }
        Expr::StringInterp { parts, .. } => {
            for p in parts {
                if let StringPart::Hole(h) = *p {
                    out.push(h);
                }
            }
        }
        Expr::For { gens, guard, body } => {
            out.extend(gens.iter().map(|g| g.iter));
            if let Some(g) = guard {
                out.push(*g);
            }
            out.push(*body);
        }
        Expr::Remap(r) => r.for_each_child_expr(|c| out.push(c)),
        _ => {}
    }
}
