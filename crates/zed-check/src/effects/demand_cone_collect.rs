//! Iterative region-root collection, operand enumeration, and local-binding
//! dependency traversal helpers backing [`super::demand_cone`] and
//! [`super::demand_cone_eval`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Stmt, StmtId};

use super::EffectTable;
use super::demand_cone::{DStep, RegionChecker};
use super::demand_cone_state::{ChainState, ExprCone, ParHit, extract_after_local_targets};
use super::direct::is_primed_loop_push;
use super::par_bool_diag::EffectSiteKind;
use super::port_policy::{PortCommuteFacet, is_builtin_keypath_push_target};
use super::walk::{push_non_block_children, push_stmt_body_exprs};

/// Collects direct local-binding dependencies (`data_deps U @after_deps`)
/// referenced anywhere in live subexpressions of `rhs_eid` (stopping at lambdas).
pub(super) fn collect_direct_local_deps(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    effects: &EffectTable,
    local_by_def: &FastHashMap<DefId, u32>,
    rhs_eid: ExprId,
    out: &mut Vec<u32>,
) {
    let mut seen: FastHashSet<u32> = out.iter().copied().collect();
    let mut stack = vec![rhs_eid];
    let mut kids = Vec::new();
    while let Some(eid) = stack.pop() {
        if effects.is_branch_dead(eid) {
            continue;
        }
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if matches!(expr, Expr::Lambda { .. }) {
            continue;
        }
        if let Expr::Name(_) = expr
            && let Some(Resolution::Single(def_id)) = resolved.expr_resolution(eid)
            && let Some(&lidx) = local_by_def.get(def_id)
        {
            if seen.insert(lidx) {
                out.push(lidx);
            }
            continue;
        }
        if let Expr::Annotated {
            annots,
            expr: inner,
        } = expr
        {
            let mut at = Vec::new();
            extract_after_local_targets(resolved, interner, annots, local_by_def, &mut at);
            for lidx in at {
                if seen.insert(lidx) {
                    out.push(lidx);
                }
            }
            stack.push(*inner);
            continue;
        }
        push_live_children_flat(ast, expr, &mut kids, &mut stack);
    }
}

pub(super) fn push_live_children_with_via(
    expr: &Expr,
    via_local: Option<u32>,
    kids: &mut Vec<ExprId>,
    stack: &mut Vec<(ExprId, Option<u32>)>,
) {
    kids.clear();
    push_non_block_children(expr, kids);
    stack.extend(kids.iter().map(|&k| (k, via_local)));
}

fn push_live_children_flat(
    ast: &AstArena,
    expr: &Expr,
    kids: &mut Vec<ExprId>,
    stack: &mut Vec<ExprId>,
) {
    if let Expr::Block { stmts, tail } = expr {
        if let Some(t) = tail {
            stack.push(*t);
        }
        for &sid in stmts {
            kids.clear();
            push_stmt_body_exprs(ast, sid, kids);
            stack.extend(kids.iter().copied());
        }
    } else {
        kids.clear();
        push_non_block_children(expr, kids);
        stack.extend(kids.iter().copied());
    }
}

impl RegionChecker<'_> {
    pub(super) fn step_block_work(
        &mut self,
        step: DStep,
        work: &mut Vec<DStep>,
        vals: &mut Vec<ExprCone>,
    ) {
        match step {
            DStep::ExecBlockStmt { sid, pred } => self.exec_block_stmt(sid, pred, work),
            DStep::FinishBindStmt {
                def_ids,
                rhs_eid,
                rhs_span,
                after_targets,
                exposed,
            } => self.finish_bind_stmt(&def_ids, rhs_eid, rhs_span, &after_targets, exposed, vals),
            DStep::FinishPushStmt {
                val_eid,
                span,
                keypath_only,
                key_count,
                after_cone,
                pred,
            } => self.finish_push_stmt(
                val_eid,
                span,
                keypath_only,
                key_count,
                after_cone,
                pred,
                vals,
            ),
            DStep::RecordBlockStmt { eid } => {
                let cone = vals.pop().unwrap_or(ExprCone::EMPTY);
                if !cone.is_empty() {
                    self.block_stmt_effects.push((eid, cone));
                }
            }
            DStep::FinishBlock {
                block_eid,
                has_tail,
                exposed_start,
                stmt_eff_start,
            } => self.finish_block(block_eid, has_tail, exposed_start, stmt_eff_start, vals),
            _ => {}
        }
    }

    pub(super) fn exec_block_stmt(&mut self, sid: StmtId, pred: ChainState, work: &mut Vec<DStep>) {
        let Some(stmt) = self.ast.stmt(sid) else {
            return;
        };
        let stmt_span = self.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        match stmt {
            Stmt::Bind {
                local,
                targets,
                value,
                ..
            } => self.schedule_bind(targets, *value, stmt_span, *local, &[], pred, work),
            Stmt::Decl(did) => self.exec_local_decl(*did, stmt_span, pred, work),
            Stmt::Push { target, value } => {
                self.schedule_push(target, *value, stmt_span, &[], pred, work);
            }
            Stmt::Expr(e)
            | Stmt::Initial { value: e, .. }
            | Stmt::While(e)
            | Stmt::Until(e)
            | Stmt::IndexedDef { value: e, .. } => {
                work.push(DStep::RecordBlockStmt { eid: *e });
                work.push(DStep::EnterExpr {
                    eid: *e,
                    pred,
                    forced_targets: Vec::new(),
                });
            }
            Stmt::Return(vs) => {
                for &v in vs.iter().rev() {
                    work.push(DStep::RecordBlockStmt { eid: v });
                    work.push(DStep::EnterExpr {
                        eid: v,
                        pred,
                        forced_targets: Vec::new(),
                    });
                }
            }
            Stmt::Break | Stmt::Error => {}
        }
    }

    fn exec_local_decl(
        &mut self,
        mut did: DeclId,
        stmt_span: Span,
        pred: ChainState,
        work: &mut Vec<DStep>,
    ) {
        let mut annots = Vec::new();
        while let Some(Decl::Annotated { annots: a, decl }) = self.ast.decl(did) {
            annots.extend(a.iter().cloned());
            did = *decl;
        }
        let dspan = self.ast.decl_span(did).unwrap_or(stmt_span);
        match self.ast.decl(did) {
            Some(Decl::Bind {
                local,
                targets,
                value,
                ..
            }) => self.schedule_bind(targets, *value, dspan, *local, &annots, pred, work),
            Some(Decl::Push { target, value }) => {
                self.schedule_push(target, *value, dspan, &annots, pred, work);
            }
            Some(Decl::Expr(e) | Decl::IndexedDef { value: e, .. }) => {
                let mut targets = Vec::new();
                extract_after_local_targets(
                    self.resolved,
                    self.interner,
                    &annots,
                    &self.state.local_by_def,
                    &mut targets,
                );
                let after_cone = self.join_after_targets_cone(dspan, &targets);
                let next_pred = self.chain_pred_with_cone(pred, after_cone);
                work.push(DStep::RecordBlockStmt { eid: *e });
                if !after_cone.is_empty() {
                    work.push(DStep::FinishAnnotated {
                        span: dspan,
                        after_cone,
                    });
                }
                work.push(DStep::EnterExpr {
                    eid: *e,
                    pred: next_pred,
                    forced_targets: targets,
                });
            }
            _ => {}
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "binding scheduler threads targets, rhs, span, visibility, annotations, pred, and worklist"
    )]
    fn schedule_bind(
        &mut self,
        targets: &[BindTarget],
        value: ExprId,
        stmt_span: Span,
        is_local: bool,
        decl_annots: &[Annot],
        pred: ChainState,
        work: &mut Vec<DStep>,
    ) {
        let mut decl_targets = Vec::new();
        extract_after_local_targets(
            self.resolved,
            self.interner,
            decl_annots,
            &self.state.local_by_def,
            &mut decl_targets,
        );
        let after_cone = self.join_after_targets_cone(stmt_span, &decl_targets);
        let next_pred = self.chain_pred_with_cone(pred, after_cone);
        let mut def_ids = Vec::new();
        for t in targets {
            if let BindTarget::Name(sym) = *t
                && let Some(d) = self.env.binder_def(sym, stmt_span)
            {
                def_ids.push((d, sym));
            }
        }
        let rhs_span = self.ast.expr_span(value).unwrap_or(stmt_span);
        work.push(DStep::FinishBindStmt {
            def_ids,
            rhs_eid: value,
            rhs_span,
            after_targets: decl_targets.clone(),
            exposed: !is_local,
        });
        if !after_cone.is_empty() {
            work.push(DStep::FinishAnnotated {
                span: stmt_span,
                after_cone,
            });
        }
        work.push(DStep::EnterExpr {
            eid: value,
            pred: next_pred,
            forced_targets: decl_targets,
        });
    }

    fn schedule_push(
        &mut self,
        target: &zed_syntax::ast::PushTarget,
        value: ExprId,
        span: Span,
        decl_annots: &[Annot],
        pred: ChainState,
        work: &mut Vec<DStep>,
    ) {
        if is_primed_loop_push(target, self.interner) {
            work.push(DStep::RecordBlockStmt { eid: value });
            work.push(DStep::EnterExpr {
                eid: value,
                pred,
                forced_targets: Vec::new(),
            });
            return;
        }
        let mut after_targets = Vec::new();
        extract_after_local_targets(
            self.resolved,
            self.interner,
            decl_annots,
            &self.state.local_by_def,
            &mut after_targets,
        );
        let after_cone = self.join_after_targets_cone(span, &after_targets);
        let after_pred = self.chain_pred_with_cone(pred, after_cone);
        let keypath_only = is_builtin_keypath_push_target(target, self.interner)
            || target.path.first().is_some_and(|sym| {
                self.env
                    .effects
                    .port_commutes_by_name
                    .get(sym)
                    .is_some_and(|c| matches!(c, PortCommuteFacet::All | PortCommuteFacet::Keypath))
            });
        work.push(DStep::FinishPushStmt {
            val_eid: value,
            span,
            keypath_only,
            key_count: target.keys.len() + 1,
            after_cone,
            pred,
        });
        for &k in target.keys.iter().rev() {
            work.push(DStep::EnterExpr {
                eid: k,
                pred,
                forced_targets: Vec::new(),
            });
        }
        work.push(DStep::EnterExpr {
            eid: value,
            pred: after_pred,
            forced_targets: after_targets,
        });
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "push finalizer merges key/value cones and records external push site into block effects"
    )]
    pub(super) fn finish_push_stmt(
        &mut self,
        val_eid: ExprId,
        span: Span,
        keypath_only: bool,
        key_count: usize,
        after_cone: ExprCone,
        pred: ChainState,
        vals: &mut Vec<ExprCone>,
    ) {
        let start = vals.len().saturating_sub(key_count);
        let cones: Vec<ExprCone> = vals.drain(start..).collect();
        let mut out = after_cone;
        let mut chain = self.chain_pred_with_cone(pred, after_cone);
        for c in cones {
            out.par_write = out.par_write.or(c.par_write);
            out.par_order_dep_read = out.par_order_dep_read.or(c.par_order_dep_read);
            out.dk_span = self.state.merge_dk_spans(out.dk_span, c.dk_span);
            chain = self.chain_pred_with_cone(chain, c);
        }
        let site = self.state.alloc_site(
            span,
            EffectSiteKind::Write,
            "port push `<-`".to_owned(),
            chain,
        );
        out.par_write.get_or_insert(ParHit {
            site,
            via_local: None,
        });
        out.chain = if keypath_only {
            chain
        } else {
            ChainState::Ordered(site)
        };
        self.block_stmt_effects.push((val_eid, out));
    }

    pub(super) fn finish_bind_stmt(
        &mut self,
        def_ids: &[(DefId, SymId)],
        rhs_eid: ExprId,
        rhs_span: Span,
        after_targets: &[u32],
        exposed: bool,
        vals: &mut Vec<ExprCone>,
    ) {
        let cone = vals.pop().unwrap_or(ExprCone::EMPTY);
        if def_ids.is_empty() {
            if !cone.is_empty() {
                self.block_stmt_effects.push((rhs_eid, cone));
            }
            return;
        }
        let mut deps: Vec<u32> = after_targets.to_vec();
        collect_direct_local_deps(
            self.ast,
            self.resolved,
            self.interner,
            &self.env.effects,
            &self.state.local_by_def,
            rhs_eid,
            &mut deps,
        );
        for &(def_id, sym) in def_ids {
            let lidx =
                self.state
                    .register_local(def_id, sym, rhs_eid, rhs_span, cone, deps.clone());
            if exposed {
                self.exposed_binds
                    .push((rhs_eid, self.state.locals[lidx as usize].cone));
            }
        }
    }

    pub(super) fn finish_block(
        &mut self,
        block_eid: ExprId,
        has_tail: bool,
        exposed_start: usize,
        stmt_eff_start: usize,
        vals: &mut Vec<ExprCone>,
    ) {
        let exposed: Vec<(ExprId, ExprCone)> = self.exposed_binds.drain(exposed_start..).collect();
        let mut items: Vec<(ExprId, ExprCone)> =
            self.block_stmt_effects.drain(stmt_eff_start..).collect();
        items.extend(exposed.into_iter().filter(|(_, c)| !c.is_empty()));
        if has_tail {
            let tail_cone = vals.pop().unwrap_or(ExprCone::EMPTY);
            if items.is_empty() {
                vals.push(tail_cone);
                return;
            }
            if !tail_cone.is_empty() {
                items.push((block_eid, tail_cone));
            }
        }
        if items.is_empty() {
            vals.push(ExprCone::EMPTY);
            return;
        }
        let block_span = self
            .ast
            .expr_span(block_eid)
            .unwrap_or_else(Span::synthetic);
        let op_ids: Vec<ExprId> = items.iter().map(|&(e, _)| e).collect();
        let op_cones: Vec<ExprCone> = items.iter().map(|&(_, c)| c).collect();
        let combined = self.combine_unordered_cones(block_span, &op_ids, &op_cones);
        vals.push(combined);
    }
}
