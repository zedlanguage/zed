//! Cancellable parallel-boolean (`&&&` / `|||`) verification and unforced
//! external-effect backward demand-cone scanning for
//! [`super::demand_cone::RegionChecker`] (`design/03-02 §2.6`, `design/03-06 §6.1`).

#![forbid(unsafe_code)]

use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{Decl, Expr, ExprId, ParBoolOp, Stmt, StmtId};

use super::demand_cone::RegionChecker;
use super::demand_cone_collect::push_live_children_with_via;
use super::demand_cone_state::{
    ChainState, ExprCone, ParHit, describe_effect_expr, extract_after_local_targets,
};
use super::direct::is_primed_loop_push;
use super::par_bool_diag::{EffectSiteKind, emit_par_bool_effect_error};
use super::walk::push_stmt_body_exprs;

impl RegionChecker<'_> {
    pub(super) fn finish_par_bool(
        &mut self,
        par_eid: ExprId,
        op: ParBoolOp,
        live_operands: &[(usize, ExprId)],
        forced_targets: &[u32],
        pred_conflicted: bool,
        vals: &mut Vec<ExprCone>,
    ) {
        let start = vals.len().saturating_sub(live_operands.len());
        let child_cones: Vec<ExprCone> = vals.drain(start..).collect();
        let par_span = self.ast.expr_span(par_eid).unwrap_or_else(Span::synthetic);
        let forced_stamp = if forced_targets.is_empty() {
            0
        } else {
            self.state.mark_forced_cone(forced_targets)
        };
        let mut emitted_par_err = false;
        for (&(op_idx, op_eid), &cone) in live_operands.iter().zip(&child_cones) {
            let op_span = self.ast.expr_span(op_eid).unwrap_or(par_span);
            let violation = if forced_stamp == 0 {
                cone.par_write.or(cone.par_order_dep_read)
            } else {
                self.find_unforced_par_hit(op_eid, forced_stamp)
            };
            if let Some(hit) = violation {
                let trace =
                    self.state
                        .build_trace(op_idx, op_span, hit.site, hit.via_local, self.interner);
                emit_par_bool_effect_error(self.env, self.source, par_span, op, &trace);
                emitted_par_err = true;
            }
        }
        let op_eids: Vec<ExprId> = live_operands.iter().map(|&(_, e)| e).collect();
        let out = if emitted_par_err || pred_conflicted {
            let mut acc = ExprCone::EMPTY;
            for &c in &child_cones {
                acc.par_write = acc.par_write.or(c.par_write);
                acc.par_order_dep_read = acc.par_order_dep_read.or(c.par_order_dep_read);
                acc.dk_span = self.state.merge_dk_spans(acc.dk_span, c.dk_span);
            }
            acc.chain = ChainState::Conflicted;
            acc
        } else {
            self.combine_unordered_cones(par_span, &op_eids, &child_cones)
        };
        vals.push(out);
    }

    fn find_unforced_par_hit(&mut self, root: ExprId, forced_stamp: u32) -> Option<ParHit> {
        let mut stack = vec![(root, None::<u32>)];
        let mut kids = Vec::new();
        let mut read_hit: Option<ParHit> = None;
        while let Some((eid, via_local)) = stack.pop() {
            if self.env.effects.is_branch_dead(eid) {
                continue;
            }
            let Some(expr) = self.ast.expr(eid) else {
                continue;
            };
            if matches!(expr, Expr::Lambda { .. }) {
                continue;
            }
            if let Expr::Annotated {
                annots,
                expr: inner,
            } = expr
            {
                let mut targets = Vec::new();
                extract_after_local_targets(
                    self.resolved,
                    self.interner,
                    annots,
                    &self.state.local_by_def,
                    &mut targets,
                );
                for lidx in targets {
                    self.push_unforced_local(lidx, forced_stamp, &mut stack);
                }
                stack.push((*inner, via_local));
                continue;
            }
            if let Expr::Name(_) = expr {
                if let Some(hit) = self.check_unforced_direct_hit(eid, via_local, &mut read_hit) {
                    return Some(hit);
                }
                if let Some(Resolution::Single(def_id)) = self.resolved.expr_resolution(eid)
                    && let Some(&lidx) = self.state.local_by_def.get(def_id)
                {
                    self.push_unforced_local(lidx, forced_stamp, &mut stack);
                }
                continue;
            }
            if let Expr::Block { stmts, tail } = expr {
                if let Some(hit) =
                    self.scan_unforced_block_stmts(stmts, *tail, via_local, &mut kids, &mut stack)
                {
                    return Some(hit);
                }
                continue;
            }
            if let Some(hit) = self.check_unforced_direct_hit(eid, via_local, &mut read_hit) {
                return Some(hit);
            }
            push_live_children_with_via(expr, via_local, &mut kids, &mut stack);
        }
        read_hit
    }

    fn push_unforced_local(
        &mut self,
        lidx: u32,
        forced_stamp: u32,
        stack: &mut Vec<(ExprId, Option<u32>)>,
    ) {
        let slot = lidx as usize;
        if self.state.forced_stamp[slot] == forced_stamp {
            return;
        }
        let loc = &self.state.locals[slot];
        if loc.cone.par_write.is_none() && loc.cone.par_order_dep_read.is_none() {
            return;
        }
        if self.state.visit_stamp[slot] != forced_stamp {
            self.state.visit_stamp[slot] = forced_stamp;
            stack.push((loc.rhs_eid, Some(lidx)));
        }
    }

    fn scan_unforced_block_stmts(
        &mut self,
        stmts: &[StmtId],
        tail: Option<ExprId>,
        via_local: Option<u32>,
        kids: &mut Vec<ExprId>,
        stack: &mut Vec<(ExprId, Option<u32>)>,
    ) -> Option<ParHit> {
        if let Some(t) = tail {
            stack.push((t, via_local));
        }
        for &sid in stmts {
            let Some(stmt) = self.ast.stmt(sid) else {
                continue;
            };
            match stmt {
                Stmt::Bind { local: true, .. } => continue,
                Stmt::Push { target, .. } if !is_primed_loop_push(target, self.interner) => {
                    let span = self.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
                    let site = self.state.alloc_site(
                        span,
                        EffectSiteKind::Write,
                        "port push `<-`".to_owned(),
                        ChainState::Empty,
                    );
                    return Some(ParHit { site, via_local });
                }
                Stmt::Emit { .. } => {
                    let span = self.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
                    let site = self.state.alloc_site(
                        span,
                        EffectSiteKind::Write,
                        "`emit` statement".to_owned(),
                        ChainState::Empty,
                    );
                    return Some(ParHit { site, via_local });
                }
                Stmt::Decl(raw_did) => {
                    let mut did = *raw_did;
                    while let Some(Decl::Annotated { decl, .. }) = self.ast.decl(did) {
                        did = *decl;
                    }
                    match self.ast.decl(did) {
                        Some(Decl::Bind { local: true, .. }) => continue,
                        Some(Decl::Push { target, .. })
                            if !is_primed_loop_push(target, self.interner) =>
                        {
                            let span = self.ast.decl_span(did).unwrap_or_else(Span::synthetic);
                            let site = self.state.alloc_site(
                                span,
                                EffectSiteKind::Write,
                                "port push `<-`".to_owned(),
                                ChainState::Empty,
                            );
                            return Some(ParHit { site, via_local });
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
            kids.clear();
            push_stmt_body_exprs(self.ast, sid, kids);
            stack.extend(kids.iter().map(|&k| (k, via_local)));
        }
        None
    }

    fn check_unforced_direct_hit(
        &mut self,
        eid: ExprId,
        via_local: Option<u32>,
        read_hit: &mut Option<ParHit>,
    ) -> Option<ParHit> {
        let spec = self.direct_own_effect(eid)?;
        let span = self.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        let label = describe_effect_expr(self.ast, self.interner, eid, &self.env.effects);
        if spec.writes_external {
            let site = self
                .state
                .alloc_site(span, EffectSiteKind::Write, label, ChainState::Empty);
            return Some(ParHit { site, via_local });
        }
        if spec.reads_order_dep && read_hit.is_none() {
            let site =
                self.state
                    .alloc_site(span, EffectSiteKind::OrderDepRead, label, ChainState::Empty);
            *read_hit = Some(ParHit { site, via_local });
        }
        None
    }
}
