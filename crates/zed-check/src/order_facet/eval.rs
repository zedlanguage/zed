//! Strictly iterative bottom-up `order(...)` facet preservation, join-conflict
//! checking, `==`/`!=` order-agnostic equality, and live `main` misuse checking
//! (`design/04-04 §5`, `design/03-06 §6.4`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_ds::{DenseMap, SccResult};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, DefKind, Resolution};
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId, PatId, Stmt, StmtId};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};
use crate::order::{OrderKeyId, OrderRelation, SeqOrderFact};

use super::analyze::{CapNodeKey, OrderCapBuilder};
use super::capability::{CapabilitySummary, MainMisuseKind, make_main_misuse_diag};
use super::nonblocking::NonblockingStatus;
use super::order_rules::{OrderLevelFacet, parse_order_facet_args};
use super::{OrderCapSummary, compute_order_cap_digest};

enum OrderWork {
    Enter(ExprId),
    Finish(ExprId),
    BindStmt(StmtId),
    BindMatchArm { pat: PatId, src: ExprId },
}

impl OrderCapBuilder<'_> {
    pub(super) fn evaluate_all_orders_and_main(
        &mut self,
        sccs: &SccResult,
        summaries: &mut [OrderCapSummary],
        expr_orders: &mut DenseMap<u32, OrderLevelFacet>,
        expr_summaries: &mut DenseMap<u32, OrderCapSummary>,
        diags: &mut Vec<DiagDoc>,
    ) {
        let mut scratch_diags = Vec::new();
        let has_val_binds = self.nodes.iter().any(|m| m.is_value_bind);
        if has_val_binds {
            for comp in &sccs.components {
                for &u in comp {
                    self.eval_node_order(
                        u.index(),
                        summaries,
                        expr_orders,
                        expr_summaries,
                        &mut scratch_diags,
                    );
                }
            }
        }
        for comp in &sccs.components {
            if comp.len() > 1 {
                for &u in comp {
                    self.eval_node_order(
                        u.index(),
                        summaries,
                        expr_orders,
                        expr_summaries,
                        &mut scratch_diags,
                    );
                }
            }
            for &u in comp {
                self.eval_node_order(u.index(), summaries, expr_orders, expr_summaries, diags);
            }
        }
    }

    fn eval_node_order(
        &mut self,
        nid: usize,
        summaries: &mut [OrderCapSummary],
        expr_orders: &mut DenseMap<u32, OrderLevelFacet>,
        expr_summaries: &mut DenseMap<u32, OrderCapSummary>,
        diags: &mut Vec<DiagDoc>,
    ) {
        if let CapNodeKey::Lambda(e) = self.nodes[nid].key
            && self.effects.is_branch_dead(e)
        {
            return;
        }
        let body = self.nodes[nid].body;
        let extras = self.nodes[nid].extra_exprs.clone();
        if body.is_none() && extras.is_empty() {
            return;
        }
        let mut fn_locals = FastHashMap::default();
        for (d, ord) in &self.nodes[nid].param_orders {
            fn_locals.insert(*d, ord.clone());
        }
        let body_ord = if let Some(b) = body {
            self.eval_order_tree(
                b,
                summaries,
                &mut fn_locals,
                expr_orders,
                expr_summaries,
                diags,
            )
        } else {
            OrderLevelFacet::Unordered
        };
        for extra in extras {
            let _ = self.eval_order_tree(
                extra,
                summaries,
                &mut fn_locals,
                expr_orders,
                expr_summaries,
                diags,
            );
        }
        if !body_ord.is_unordered() {
            if let CapNodeKey::Def(d) = self.nodes[nid].key {
                self.def_orders.insert(d, body_ord.clone());
            }
            if summaries[nid].order.is_unordered() {
                summaries[nid].order = body_ord;
                summaries[nid].digest = compute_order_cap_digest(&summaries[nid]);
            }
        }
    }

    fn eval_order_tree(
        &self,
        root: ExprId,
        summaries: &[OrderCapSummary],
        locals: &mut FastHashMap<DefId, OrderLevelFacet>,
        expr_orders: &mut DenseMap<u32, OrderLevelFacet>,
        expr_summaries: &mut DenseMap<u32, OrderCapSummary>,
        diags: &mut Vec<DiagDoc>,
    ) -> OrderLevelFacet {
        let mut stack = vec![OrderWork::Enter(root)];
        let mut kids = Vec::new();
        while let Some(item) = stack.pop() {
            match item {
                OrderWork::BindStmt(sid) => self.bind_order_stmt(sid, expr_orders, locals),
                OrderWork::BindMatchArm { pat, src } => {
                    self.bind_match_arm_order(pat, src, expr_orders, locals);
                }
                OrderWork::Enter(eid) => {
                    self.push_order_enter(eid, &mut stack, &mut kids, expr_orders, diags);
                }
                OrderWork::Finish(eid) => {
                    let ord = self.finish_order_expr(eid, summaries, locals, expr_orders, diags);
                    let _ = expr_orders.insert(eid.0, ord.clone());
                    let sum = build_expr_order_summary(self.effects.expr_effects(eid), ord);
                    let _ = expr_summaries.insert(eid.0, sum);
                }
            }
        }
        expr_orders
            .get(root.0)
            .cloned()
            .unwrap_or(OrderLevelFacet::Unordered)
    }

    fn push_order_enter(
        &self,
        eid: ExprId,
        stack: &mut Vec<OrderWork>,
        kids: &mut Vec<ExprId>,
        expr_orders: &mut DenseMap<u32, OrderLevelFacet>,
        diags: &mut Vec<DiagDoc>,
    ) {
        if self.effects.is_branch_dead(eid) {
            let _ = expr_orders.insert(eid.0, OrderLevelFacet::Unordered);
            return;
        }
        let Some(expr) = self.ast.expr(eid) else {
            return;
        };
        if matches!(expr, Expr::Lambda { .. }) {
            let _ = expr_orders.insert(eid.0, OrderLevelFacet::Unordered);
            return;
        }
        stack.push(OrderWork::Finish(eid));
        match expr {
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(OrderWork::Enter(*t));
                }
                for &sid in stmts.iter().rev() {
                    stack.push(OrderWork::BindStmt(sid));
                    kids.clear();
                    push_stmt_body_exprs(self.ast, sid, kids);
                    for &k in kids.iter().rev() {
                        stack.push(OrderWork::Enter(k));
                    }
                }
            }
            Expr::Match { .. } | Expr::Else { .. } => self.push_match_else_enter(expr, stack),
            Expr::ReadFacet { receiver, facet } => {
                let is_legal_main =
                    matches!(
                        self.ast.expr(*receiver),
                        Some(Expr::Name(s)) if self.is_entry_main_expr(*receiver, *s)
                    ) && matches!(self.interner.resolve(*facet), Some("args" | "files"));
                if !is_legal_main && !self.effects.is_branch_dead(*receiver) {
                    stack.push(OrderWork::Enter(*receiver));
                }
            }
            Expr::Call { callee, args } => {
                if matches!(
                    self.ast.expr(*callee),
                    Some(Expr::Name(s)) if self.is_entry_main_expr(*callee, *s)
                ) {
                    let sp = self.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
                    diags.push(make_main_misuse_diag(MainMisuseKind::CalledAsFunction, sp));
                } else if !self.effects.is_branch_dead(*callee) {
                    stack.push(OrderWork::Enter(*callee));
                }
                for a in args.iter().rev() {
                    if let Some(v) = a.value
                        && !self.effects.is_branch_dead(v)
                    {
                        stack.push(OrderWork::Enter(v));
                    }
                }
            }
            _ => {
                kids.clear();
                push_non_block_children(expr, kids);
                for &k in kids.iter().rev() {
                    if !self.effects.is_branch_dead(k) {
                        stack.push(OrderWork::Enter(k));
                    }
                }
            }
        }
    }

    fn push_match_else_enter(&self, expr: &Expr, stack: &mut Vec<OrderWork>) {
        match expr {
            Expr::Match { scrutinee, arms } => {
                for arm in arms.iter().rev() {
                    if !self.effects.is_branch_dead(arm.body) {
                        stack.push(OrderWork::Enter(arm.body));
                    }
                    if let Some(g) = arm.guard
                        && !self.effects.is_branch_dead(g)
                    {
                        stack.push(OrderWork::Enter(g));
                    }
                    stack.push(OrderWork::BindMatchArm {
                        pat: arm.pat,
                        src: *scrutinee,
                    });
                }
                stack.push(OrderWork::Enter(*scrutinee));
            }
            Expr::Else { expr: base, arms } => {
                for arm in arms.iter().rev() {
                    if !self.effects.is_branch_dead(arm.body) {
                        stack.push(OrderWork::Enter(arm.body));
                        if let Some(pat) = arm.pat {
                            stack.push(OrderWork::BindMatchArm { pat, src: *base });
                        }
                    }
                }
                stack.push(OrderWork::Enter(*base));
            }
            _ => {}
        }
    }

    fn finish_order_expr(
        &self,
        eid: ExprId,
        summaries: &[OrderCapSummary],
        locals: &FastHashMap<DefId, OrderLevelFacet>,
        expr_orders: &DenseMap<u32, OrderLevelFacet>,
        diags: &mut Vec<DiagDoc>,
    ) -> OrderLevelFacet {
        let Some(expr) = self.ast.expr(eid) else {
            return OrderLevelFacet::Unordered;
        };
        let span = self.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        let typed_seq = self
            .typed
            .map(|t| t.expr_order_fact(eid))
            .filter(|f| !f.is_unknown());
        match expr {
            Expr::Name(sym) => self.eval_name_order(eid, *sym, span, locals, typed_seq, diags),
            Expr::WithFacet { base, facet, args } => {
                if self.interner.resolve(*facet) == Some("order")
                    && let Some(ord) = parse_order_facet_args(self.ast, args, self.interner)
                {
                    return ord;
                }
                self.live_order(*base, expr_orders)
            }
            Expr::Block { stmts, tail } => self.finish_block_order(stmts, *tail, expr_orders),
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => self.join_live_branches(&[*then_branch], *else_branch, expr_orders),
            Expr::Match { arms, .. } => {
                let bodies: Vec<ExprId> = arms.iter().map(|a| a.body).collect();
                self.join_live_branches(&bodies, None, expr_orders)
            }
            Expr::Else { expr: base, arms } => {
                let mut branches = Vec::with_capacity(arms.len() + 1);
                branches.push(*base);
                branches.extend(arms.iter().map(|a| a.body));
                self.join_live_branches(&branches, None, expr_orders)
            }
            Expr::Call { callee, args } => {
                let ctx = (summaries, locals, expr_orders);
                self.eval_order_call(eid, *callee, args, ctx, span, diags)
            }
            Expr::MethodCall {
                receiver,
                method,
                args,
            } => self.eval_order_method(
                eid,
                *receiver,
                *method,
                args,
                (summaries, locals, expr_orders),
                span,
                diags,
            ),
            Expr::Range { .. } => OrderLevelFacet::Sequence(typed_seq.unwrap_or_else(|| {
                SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()))
            })),
            Expr::Array(xs) if xs.len() <= 1 => OrderLevelFacet::Sequence(SeqOrderFact::Trivial),
            _ => typed_seq.map_or(OrderLevelFacet::Unordered, OrderLevelFacet::Sequence),
        }
    }

    fn finish_block_order(
        &self,
        stmts: &[StmtId],
        tail: Option<ExprId>,
        expr_orders: &DenseMap<u32, OrderLevelFacet>,
    ) -> OrderLevelFacet {
        let mut rets = Vec::new();
        for &sid in stmts {
            if let Some(Stmt::Return(vs)) = self.ast.stmt(sid)
                && let Some(&first) = vs.first()
            {
                rets.push(first);
            }
        }
        self.join_live_branches(&rets, tail, expr_orders)
    }

    fn is_entry_main_expr(&self, eid: ExprId, sym: SymId) -> bool {
        if self.interner.resolve(sym) != Some("main") {
            return false;
        }
        !matches!(
            self.resolved.expr_resolution(eid),
            Some(Resolution::Single(d))
                if matches!(
                    self.resolved.def(*d).map(|info| info.kind),
                    Some(DefKind::Local | DefKind::Param)
                )
        )
    }

    fn eval_name_order(
        &self,
        eid: ExprId,
        sym: SymId,
        span: Span,
        locals: &FastHashMap<DefId, OrderLevelFacet>,
        typed_seq: Option<SeqOrderFact>,
        diags: &mut Vec<DiagDoc>,
    ) -> OrderLevelFacet {
        if self.is_entry_main_expr(eid, sym) {
            diags.push(make_main_misuse_diag(MainMisuseKind::UsedAsValue, span));
            return OrderLevelFacet::Unordered;
        }
        if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(eid) {
            if let Some(lo) = locals.get(d) {
                return lo.clone();
            }
            if let Some(do_) = self.def_orders.get(d) {
                return do_.clone();
            }
        }
        typed_seq.map_or(OrderLevelFacet::Unordered, OrderLevelFacet::Sequence)
    }

    fn join_live_branches(
        &self,
        branches: &[ExprId],
        extra: Option<ExprId>,
        expr_orders: &DenseMap<u32, OrderLevelFacet>,
    ) -> OrderLevelFacet {
        let mut acc: Option<OrderLevelFacet> = None;
        for &b in branches.iter().chain(extra.iter()) {
            if self.effects.is_branch_dead(b) {
                continue;
            }
            let bo = self.live_order(b, expr_orders);
            acc = Some(match acc {
                None => bo,
                Some(prev) => prev.join_branch(&bo),
            });
        }
        acc.unwrap_or(OrderLevelFacet::Unordered)
    }
}

fn build_expr_order_summary(
    effects: crate::effects::ExternalEffects,
    order: OrderLevelFacet,
) -> OrderCapSummary {
    let mut cap_sum = CapabilitySummary {
        effects,
        required: Vec::new(),
        passed_port_params: Vec::new(),
        digest: zed_hash::Digest::ZERO,
    };
    cap_sum.refresh_digest();
    let mut sum = OrderCapSummary {
        effects,
        order,
        nonblocking: NonblockingStatus::Nonblocking,
        capabilities: cap_sum,
        digest: zed_hash::Digest::ZERO,
    };
    sum.digest = compute_order_cap_digest(&sum);
    sum
}
