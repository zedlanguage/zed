//! Call, method, collection-join, and statement/pattern-binder helpers for
//! `order(...)` facet evaluation (`design/04-04 §5`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, Decl, Expr, ExprId, Pat, PatId, Stmt, StmtId};

use crate::order::{Monotonicity, OrderKeyId, OrderRelation, SeqOrderFact};

use super::OrderCapSummary;
use super::analyze::{CapNodeKey, OrderCapBuilder};
use super::order_rules::{OrderLevelFacet, check_order_join, is_order_join_op};

/// Shared evaluation context: callee summaries, local binder orders, and live expression orders.
pub(super) type OrderEvalCtx<'c> = (
    &'c [OrderCapSummary],
    &'c FastHashMap<DefId, OrderLevelFacet>,
    &'c DenseMap<u32, OrderLevelFacet>,
);

impl OrderCapBuilder<'_> {
    pub(super) fn bind_order_stmt(
        &self,
        sid: StmtId,
        expr_orders: &DenseMap<u32, OrderLevelFacet>,
        locals: &mut FastHashMap<DefId, OrderLevelFacet>,
    ) {
        let sp = self.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        let (targets, value, decl_def) = match self.ast.stmt(sid) {
            Some(Stmt::Bind { targets, value, .. }) => (targets.as_slice(), *value, None),
            Some(&Stmt::Decl(mut did)) => {
                while let Some(Decl::Annotated { decl, .. }) = self.ast.decl(did) {
                    did = *decl;
                }
                match self.ast.decl(did) {
                    Some(Decl::Bind { targets, value, .. }) => {
                        (targets.as_slice(), *value, self.resolved.decl_def(did))
                    }
                    _ => return,
                }
            }
            _ => return,
        };
        if let Some(ord) = expr_orders.get(value.0).filter(|o| !o.is_unordered())
            && let Some(BindTarget::Name(sym)) = targets.first()
            && let Some(d) = decl_def.or_else(|| self.binder_defs.get(&(*sym, sp)).copied())
        {
            locals.insert(d, ord.clone());
        }
    }

    pub(super) fn bind_match_arm_order(
        &self,
        pat: PatId,
        src: ExprId,
        expr_orders: &DenseMap<u32, OrderLevelFacet>,
        locals: &mut FastHashMap<DefId, OrderLevelFacet>,
    ) {
        let Some(ord) = expr_orders.get(src.0).filter(|o| !o.is_unordered()) else {
            return;
        };
        let sp = self.ast.pat_span(pat).unwrap_or_else(Span::synthetic);
        match self.ast.pat(pat) {
            Some(Pat::Name(sym))
            | Some(Pat::Is {
                binder: Some(sym), ..
            }) => {
                if let Some(&d) = self.binder_defs.get(&(*sym, sp)) {
                    locals.insert(d, ord.clone());
                }
            }
            Some(Pat::List {
                items,
                rest: Some(r),
            }) => {
                // Mirrors resolver binder spans: zero-width at pattern end after items.
                let rs = if items.is_empty() {
                    sp
                } else {
                    Span::new(sp.file, sp.end, sp.end)
                };
                if let Some(&d) = self.binder_defs.get(&(*r, rs)) {
                    locals.insert(d, ord.preserve_subsequence());
                }
            }
            _ => {}
        }
    }

    pub(super) fn eval_order_call(
        &self,
        eid: ExprId,
        callee: ExprId,
        args: &[CallArg],
        ctx: OrderEvalCtx<'_>,
        span: Span,
        diags: &mut Vec<DiagDoc>,
    ) -> OrderLevelFacet {
        let (summaries, _, _) = ctx;
        if let Some(Expr::Name(sym)) = self.ast.expr(callee)
            && let Some(name) = self.interner.resolve(*sym)
            && is_order_join_op(name)
            && args.len() >= 2
        {
            return self.check_join_args(eid, args, None, ctx, span, diags);
        }
        let mut targets = Vec::new();
        self.resolve_call_nodes(eid, Some(callee), &mut targets);
        if targets.len() == 1 {
            return summaries[targets[0] as usize].order.clone();
        }
        OrderLevelFacet::Unordered
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "method order evaluator handles join conflicts, subsequence/reverse/sort/map preservation, and user methods"
    )]
    pub(super) fn eval_order_method(
        &self,
        eid: ExprId,
        receiver: ExprId,
        method: SymId,
        args: &[CallArg],
        ctx: OrderEvalCtx<'_>,
        span: Span,
        diags: &mut Vec<DiagDoc>,
    ) -> OrderLevelFacet {
        let (summaries, _, expr_orders) = ctx;
        let recv_ord = self.live_order(receiver, expr_orders);
        let mname = self.interner.resolve(method).unwrap_or("");
        if is_order_join_op(mname) && !args.is_empty() {
            return self.check_join_args(eid, args, Some(&recv_ord), ctx, span, diags);
        }
        match mname {
            "where" | "filter" | "discard" | "take" | "drop" | "slice" | "sliceByKey"
            | "orderedValues" => recv_ord.preserve_subsequence(),
            "reverse" | "rev" => recv_ord.preserve_reverse(),
            "sort" | "sortBy" => {
                if let Some(typed) = self.typed
                    && !typed.expr_order_fact(eid).is_unknown()
                {
                    return OrderLevelFacet::Sequence(typed.expr_order_fact(eid));
                }
                OrderLevelFacet::Sequence(SeqOrderFact::Ordered(OrderRelation::stable_asc(
                    OrderKeyId::identity(),
                )))
            }
            "map" => {
                if let Some(typed) = self.typed
                    && !typed.expr_order_fact(eid).is_unknown()
                {
                    return OrderLevelFacet::Sequence(typed.expr_order_fact(eid));
                }
                recv_ord.preserve_map(Monotonicity::NonMonotone)
            }
            _ => {
                if let Some(typed) = self.typed {
                    if let Some(def_id) = typed.selected_call(eid)
                        && let Some(&nid) = self.node_idx.get(&CapNodeKey::Def(def_id))
                    {
                        return summaries[nid as usize].order.clone();
                    }
                    return OrderLevelFacet::Unordered;
                }
                let mut targets = Vec::new();
                self.resolve_method_nodes(eid, method, &mut targets);
                if targets.len() == 1 {
                    return summaries[targets[0] as usize].order.clone();
                }
                OrderLevelFacet::Unordered
            }
        }
    }

    fn check_join_args(
        &self,
        call_eid: ExprId,
        args: &[CallArg],
        recv: Option<&OrderLevelFacet>,
        ctx: OrderEvalCtx<'_>,
        span: Span,
        diags: &mut Vec<DiagDoc>,
    ) -> OrderLevelFacet {
        let (_, locals, expr_orders) = ctx;
        let mut iter_orders = Vec::with_capacity(args.len() + usize::from(recv.is_some()));
        if let Some(r) = recv {
            iter_orders.push(r.clone());
        }
        for (idx, a) in args.iter().enumerate() {
            if let Some(v) = a.value {
                iter_orders.push(self.live_order(v, expr_orders));
            } else if let Some(Resolution::Single(d)) =
                self.resolved.call_arg_pun_resolution(call_eid, idx)
            {
                // Punned `join(xs:, ys:)` arguments read their binder orders directly.
                let ord = locals.get(d).or_else(|| self.def_orders.get(d));
                iter_orders.push(ord.cloned().unwrap_or(OrderLevelFacet::Unordered));
            }
        }
        let Some(mut acc) = iter_orders.first().cloned() else {
            return OrderLevelFacet::Unordered;
        };
        for next in iter_orders.iter().skip(1) {
            match check_order_join(&acc, next, span) {
                Ok(joined) => acc = joined,
                Err(doc) => {
                    diags.push(*doc);
                    return OrderLevelFacet::Unordered;
                }
            }
        }
        acc
    }

    pub(super) fn live_order(
        &self,
        eid: ExprId,
        expr_orders: &DenseMap<u32, OrderLevelFacet>,
    ) -> OrderLevelFacet {
        if self.effects.is_branch_dead(eid) {
            OrderLevelFacet::Unordered
        } else {
            expr_orders
                .get(eid.0)
                .cloned()
                .unwrap_or(OrderLevelFacet::Unordered)
        }
    }
}
