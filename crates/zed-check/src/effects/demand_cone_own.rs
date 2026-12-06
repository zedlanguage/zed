//! Direct own-effect attribution (separating a node's own port/callee effect
//! from effects inherited from its arguments) and causal-site materialization
//! for [`super::demand_cone::RegionChecker`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::{DefId, DefKind, Resolution};
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};

use super::demand_cone::RegionChecker;
use super::demand_cone_keys::{DistinctKeyChecker, DistinctKeyHit, DkSpan, extract_const_key_sym};
use super::demand_cone_state::{ChainState, ExprCone, ParHit, SiteId, describe_effect_expr};
use super::direct::{
    builtin_call_effect_detail, is_builtin_or_unresolved_callee, is_pure_hof_combinator,
};
use super::par_bool_diag::EffectSiteKind;
use super::port_policy::PortCommuteFacet;

/// Own external-effect contribution introduced directly by an AST expression
/// (excluding effects merely forwarded from pure arguments).
#[derive(Clone, Copy, Debug)]
pub(super) struct OwnEffectSpec {
    pub(super) writes_external: bool,
    pub(super) writes_non_keypath: bool,
    pub(super) reads_order_dep: bool,
    pub(super) distinct_key: Option<(DefId, bool, Option<SymId>)>,
}

impl RegionChecker<'_> {
    pub(super) fn direct_own_effect(&self, eid: ExprId) -> Option<OwnEffectSpec> {
        let expr = self.ast.expr(eid)?;
        let fs = self.env.effects.expr_fact_summary(eid);
        if !fs.effects.writes_external && !fs.reads_order_dependent_external {
            return None;
        }
        match expr {
            Expr::Call { callee, args } => self.call_own_effect(eid, Some(*callee), None, args),
            Expr::MethodCall {
                receiver,
                method,
                args,
            }
            | Expr::MutMethodCall {
                receiver,
                method,
                args,
            } => self.method_own_effect(eid, *receiver, *method, args),
            Expr::InfixCall { .. } => self.call_own_effect(eid, None, None, &[]),
            Expr::Field { receiver, .. }
            | Expr::SafeField { receiver, .. }
            | Expr::ReadFacet { receiver, .. }
            | Expr::Index { receiver, .. } => {
                let recv_fs = self.env.effects.expr_fact_summary(*receiver);
                let new_write = fs.effects.writes_external && !recv_fs.effects.writes_external;
                let new_read =
                    fs.reads_order_dependent_external && !recv_fs.reads_order_dependent_external;
                if !new_write && !new_read {
                    return None;
                }
                Some(OwnEffectSpec {
                    writes_external: new_write,
                    writes_non_keypath: fs.writes_non_keypath_external,
                    reads_order_dep: new_read,
                    distinct_key: self.distinct_key_for_index_or_field(*receiver, expr),
                })
            }
            Expr::Name(_) => Some(OwnEffectSpec {
                writes_external: fs.effects.writes_external,
                writes_non_keypath: fs.writes_non_keypath_external,
                reads_order_dep: fs.reads_order_dependent_external,
                distinct_key: None,
            }),
            _ => None,
        }
    }

    fn call_own_effect(
        &self,
        call_id: ExprId,
        callee: Option<ExprId>,
        method: Option<SymId>,
        args: &[CallArg],
    ) -> Option<OwnEffectSpec> {
        let (mut writes, mut non_kp, mut order_dep, target_def) =
            self.callee_target_effects(call_id, callee);
        if self.is_hof_invocation(callee, method) {
            let (hw, hnk, ho) = self.hof_callback_effects(args);
            writes |= hw;
            non_kp |= hnk;
            order_dep |= ho;
        }
        if !writes && !order_dep {
            return None;
        }
        let distinct_key = target_def.and_then(|def_id| {
            (self.env.effects.port_commutes.get(&def_id) == Some(&PortCommuteFacet::DistinctKeys))
                .then(|| {
                    (
                        def_id,
                        writes,
                        self.extract_key_arg(Some(def_id), method, args),
                    )
                })
        });
        Some(OwnEffectSpec {
            writes_external: writes,
            writes_non_keypath: non_kp,
            reads_order_dep: order_dep,
            distinct_key,
        })
    }

    fn callee_target_effects(
        &self,
        call_id: ExprId,
        callee: Option<ExprId>,
    ) -> (bool, bool, bool, Option<DefId>) {
        let (mut writes, mut non_kp, mut order_dep) = (false, false, false);
        if let Some(&def_id) = self.env.selected_calls.get(call_id.0)
            && !self
                .resolved
                .def(def_id)
                .is_some_and(|d| matches!(d.kind, DefKind::Prelude { .. }))
        {
            let f = self.env.effects.def_fact_summary(def_id);
            return (
                f.effects.writes_external,
                f.writes_non_keypath_external,
                f.reads_order_dependent_external,
                Some(def_id),
            );
        }
        let Some(ce) = callee else {
            return (false, false, false, None);
        };
        if let Some(Expr::Lambda { .. }) = self.ast.expr(ce) {
            let f = self.env.effects.lambda_fact_summary(ce);
            return (
                f.effects.writes_external,
                f.writes_non_keypath_external,
                f.reads_order_dependent_external,
                None,
            );
        }
        match self.resolved.expr_resolution(ce) {
            Some(Resolution::Single(def_id))
                if !is_builtin_or_unresolved_callee(self.resolved, ce) =>
            {
                let f = self.env.effects.def_fact_summary(*def_id);
                return (
                    f.effects.writes_external,
                    f.writes_non_keypath_external,
                    f.reads_order_dependent_external,
                    Some(*def_id),
                );
            }
            Some(Resolution::Overload(set_id)) => {
                for &def_id in self.resolved.overload_candidates(*set_id) {
                    let f = self.env.effects.def_fact_summary(def_id);
                    writes |= f.effects.writes_external;
                    non_kp |= f.writes_non_keypath_external;
                    order_dep |= f.reads_order_dependent_external;
                }
            }
            _ => {
                if let Some(Expr::Name(sym)) = self.ast.expr(ce)
                    && let Some(name) = self.interner.resolve(*sym)
                {
                    let d = builtin_call_effect_detail(name);
                    writes |= d.effects.writes_external;
                    non_kp |= d.writes_non_keypath;
                    order_dep |= d.reads_order_dep;
                }
            }
        }
        (writes, non_kp, order_dep, None)
    }

    fn is_hof_invocation(&self, callee: Option<ExprId>, method: Option<SymId>) -> bool {
        method
            .and_then(|m| self.interner.resolve(m))
            .is_some_and(is_pure_hof_combinator)
            || callee
                .and_then(|c| match self.ast.expr(c) {
                    Some(Expr::Name(s)) if is_builtin_or_unresolved_callee(self.resolved, c) => {
                        self.interner.resolve(*s)
                    }
                    _ => None,
                })
                .is_some_and(is_pure_hof_combinator)
    }

    fn hof_callback_effects(&self, args: &[CallArg]) -> (bool, bool, bool) {
        let (mut writes, mut non_kp, mut order_dep) = (false, false, false);
        for arg in args {
            let Some(v) = arg.value else {
                continue;
            };
            if let Some(Expr::Lambda { .. }) = self.ast.expr(v) {
                let f = self.env.effects.lambda_fact_summary(v);
                writes |= f.effects.writes_external;
                non_kp |= f.writes_non_keypath_external;
                order_dep |= f.reads_order_dependent_external;
            } else if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(v) {
                let f = self.env.effects.def_fact_summary(*d);
                writes |= f.effects.writes_external;
                non_kp |= f.writes_non_keypath_external;
                order_dep |= f.reads_order_dependent_external;
            }
        }
        (writes, non_kp, order_dep)
    }

    fn method_own_effect(
        &self,
        call_id: ExprId,
        receiver: ExprId,
        method: SymId,
        args: &[CallArg],
    ) -> Option<OwnEffectSpec> {
        let callee_def = self.env.selected_calls.get(call_id.0).copied();
        if let Some(mut spec) = self.call_own_effect(call_id, None, Some(method), args) {
            self.apply_receiver_commute_policy(receiver, callee_def, method, args, &mut spec);
            return Some(spec);
        }
        let fs = self.env.effects.expr_fact_summary(call_id);
        let mname = self.interner.resolve(method).unwrap_or("");
        let is_port_write = matches!(
            mname,
            "set"
                | "put"
                | "insert"
                | "delete"
                | "remove"
                | "commit"
                | "rollback"
                | "write"
                | "push"
                | "send"
        );
        let is_port_read = matches!(
            mname,
            "read" | "get" | "load" | "storeRead" | "recv" | "next"
        );
        let direct_write = is_port_write && fs.effects.writes_external;
        let direct_read = is_port_read && fs.reads_order_dependent_external;
        if !direct_write && !direct_read {
            return None;
        }
        let mut spec = OwnEffectSpec {
            writes_external: direct_write,
            writes_non_keypath: direct_write && fs.writes_non_keypath_external,
            reads_order_dep: direct_read,
            distinct_key: None,
        };
        self.apply_receiver_commute_policy(receiver, callee_def, method, args, &mut spec);
        Some(spec)
    }

    fn extract_key_arg(
        &self,
        callee_def: Option<DefId>,
        method: Option<SymId>,
        args: &[CallArg],
    ) -> Option<SymId> {
        let first = args.first()?;
        if first.label.is_none() {
            return first.value.and_then(|v| extract_const_key_sym(self.ast, v));
        }
        let p0 = callee_def
            .and_then(|d| self.param0_by_def.get(&d).copied())
            .or_else(|| method.and_then(|m| self.param0_by_method.get(&m).copied().flatten()))?;
        args.iter()
            .find(|a| a.label == Some(p0))
            .and_then(|a| a.value)
            .and_then(|v| extract_const_key_sym(self.ast, v))
    }

    fn apply_receiver_commute_policy(
        &self,
        receiver: ExprId,
        callee_def: Option<DefId>,
        method: SymId,
        args: &[CallArg],
        spec: &mut OwnEffectSpec,
    ) {
        let Some(Resolution::Single(def_id)) = self.resolved.expr_resolution(receiver) else {
            return;
        };
        let Some(&facet) = self.env.effects.port_commutes.get(def_id) else {
            return;
        };
        match facet {
            PortCommuteFacet::All => {
                spec.writes_non_keypath = false;
                spec.reads_order_dep = false;
            }
            PortCommuteFacet::Keypath => spec.writes_non_keypath = false,
            PortCommuteFacet::Interchangeable => spec.reads_order_dep = false,
            PortCommuteFacet::DistinctKeys => {
                let key = self.extract_key_arg(callee_def, Some(method), args);
                spec.distinct_key = Some((*def_id, spec.writes_external, key));
            }
            PortCommuteFacet::None => {}
        }
    }

    fn distinct_key_for_index_or_field(
        &self,
        receiver: ExprId,
        expr: &Expr,
    ) -> Option<(DefId, bool, Option<SymId>)> {
        let Some(Resolution::Single(def_id)) = self.resolved.expr_resolution(receiver) else {
            return None;
        };
        if self.env.effects.port_commutes.get(def_id) != Some(&PortCommuteFacet::DistinctKeys) {
            return None;
        }
        let key = match expr {
            Expr::Index { index, .. } => extract_const_key_sym(self.ast, *index),
            _ => None,
        };
        Some((*def_id, false, key))
    }

    pub(super) fn materialize_own_effect(
        &mut self,
        eid: ExprId,
        spec: OwnEffectSpec,
        mut base: ExprCone,
        pred: ChainState,
    ) -> ExprCone {
        let span = self.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        let label = describe_effect_expr(self.ast, self.interner, eid, &self.env.effects);
        if let Some((port_def, is_write, const_key)) = spec.distinct_key {
            let kind = if is_write {
                EffectSiteKind::Write
            } else {
                EffectSiteKind::OrderDepRead
            };
            let dk_pred = self.chain_pred_with_dk(pred, base.dk_span);
            let site = self.state.alloc_site(span, kind, label, dk_pred);
            if is_write {
                base.par_write.get_or_insert(ParHit {
                    site,
                    via_local: None,
                });
            } else {
                base.par_order_dep_read.get_or_insert(ParHit {
                    site,
                    via_local: None,
                });
            }
            let hit_span = self.state.push_dk_hit(DistinctKeyHit {
                port_def,
                is_write,
                const_key,
                site,
                via_local: None,
            });
            base.dk_span = self.state.merge_dk_spans(base.dk_span, hit_span);
            return base;
        }
        if spec.writes_external {
            let site = self
                .state
                .alloc_site(span, EffectSiteKind::Write, label.clone(), pred);
            base.par_write.get_or_insert(ParHit {
                site,
                via_local: None,
            });
            if spec.writes_non_keypath && base.chain != ChainState::Conflicted {
                base.chain = ChainState::Ordered(site);
                base.chain_via_local = None;
            }
        }
        if spec.reads_order_dep {
            let site = self
                .state
                .alloc_site(span, EffectSiteKind::OrderDepRead, label, pred);
            base.par_order_dep_read.get_or_insert(ParHit {
                site,
                via_local: None,
            });
            if base.chain != ChainState::Conflicted && !spec.writes_non_keypath {
                base.chain = ChainState::Ordered(site);
                base.chain_via_local = None;
            }
        }
        base
    }

    pub(super) fn join_after_targets_cone(
        &mut self,
        parent_span: Span,
        targets: &[u32],
    ) -> ExprCone {
        let mut out = ExprCone::EMPTY;
        let mut acc_site: Option<(SiteId, u32)> = None;
        let mut dk_checker = DistinctKeyChecker::default();
        let mut emitted_dk = false;
        for (i, &lidx) in targets.iter().enumerate() {
            let loc = &self.state.locals[lidx as usize];
            let (rhs_eid, cone) = (loc.rhs_eid, loc.cone);
            out.par_write = out.par_write.or(cone.par_write);
            out.par_order_dep_read = out.par_order_dep_read.or(cone.par_order_dep_read);
            if !cone.dk_span.is_empty() {
                let hits: Vec<DistinctKeyHit> = self.state.dk_slice(cone.dk_span).to_vec();
                if !emitted_dk
                    && let Some((first, second)) =
                        dk_checker.check_and_insert_slice(i, rhs_eid, &hits, &self.state)
                {
                    self.emit_after_conflict(
                        parent_span,
                        (first.2.site, first.2.via_local.unwrap_or(lidx)),
                        (second.2.site, second.2.via_local.unwrap_or(lidx)),
                    );
                    emitted_dk = true;
                }
                out.dk_span = self.state.merge_dk_spans(out.dk_span, cone.dk_span);
            }
            match cone.chain {
                ChainState::Empty => {}
                ChainState::Conflicted => out.chain = ChainState::Conflicted,
                ChainState::Ordered(s2) => {
                    if let Some((s1, prev_lidx)) = acc_site {
                        if self.state.is_ancestor(s1, s2) {
                            acc_site = Some((s2, lidx));
                            out.chain = ChainState::Ordered(s2);
                            out.chain_via_local = cone.chain_via_local.or(Some(lidx));
                        } else if !self.state.is_ancestor(s2, s1) {
                            self.emit_after_conflict(parent_span, (s1, prev_lidx), (s2, lidx));
                            out.chain = ChainState::Conflicted;
                        }
                    } else {
                        acc_site = Some((s2, lidx));
                        out.chain = ChainState::Ordered(s2);
                        out.chain_via_local = cone.chain_via_local.or(Some(lidx));
                    }
                }
            }
        }
        out
    }

    fn emit_after_conflict(&mut self, parent_span: Span, a: (SiteId, u32), b: (SiteId, u32)) {
        let s1_span = self.state.locals[a.1 as usize].rhs_span;
        let s2_span = self.state.locals[b.1 as usize].rhs_span;
        let t1 = self
            .state
            .build_trace(0, s1_span, a.0, Some(a.1), self.interner);
        let t2 = self
            .state
            .build_trace(1, s2_span, b.0, Some(b.1), self.interner);
        super::par_bool_diag::emit_concurrent_external_effect(
            self.env,
            self.source,
            parent_span,
            &t1,
            &t2,
        );
    }

    pub(super) fn chain_pred_with_cone(&self, pred: ChainState, cone: ExprCone) -> ChainState {
        let p = self.merge_chain_no_diag(pred, cone.chain, pred);
        self.chain_pred_with_dk(p, cone.dk_span)
    }

    pub(super) fn chain_pred_with_dk(&self, mut pred: ChainState, span: DkSpan) -> ChainState {
        for hit in self.state.dk_slice(span) {
            pred = self.merge_chain_no_diag(pred, ChainState::Ordered(hit.site), pred);
        }
        pred
    }

    pub(super) fn merge_chain_no_diag(
        &self,
        a: ChainState,
        b: ChainState,
        fallback: ChainState,
    ) -> ChainState {
        match (a, b) {
            (ChainState::Empty, x) | (x, ChainState::Empty) => x,
            (ChainState::Conflicted, _) | (_, ChainState::Conflicted) => ChainState::Conflicted,
            (ChainState::Ordered(s1), ChainState::Ordered(s2)) => {
                if self.state.is_ancestor(s1, s2) {
                    ChainState::Ordered(s2)
                } else if self.state.is_ancestor(s2, s1) {
                    ChainState::Ordered(s1)
                } else {
                    fallback
                }
            }
        }
    }
}
