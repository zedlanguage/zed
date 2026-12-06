//! Strictly `O(V + E)` iterative universal backward demand-cone effect-conflict
//! checker (`E_CONCURRENT_EXTERNAL_EFFECT`) and cancellable parallel-boolean
//! checker (`E_PAR_BOOL_WRITES_EXTERNAL`, `E_PAR_BOOL_ORDER_DEPENDENT_READ`)
//! (`design/03-02 §2.6`, `design/03-06 §6.1`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Decl, DeclId, Expr, ExprId, ParBoolOp, Stmt, StmtId};

use crate::env::TypeEnv;

use super::demand_cone_own::OwnEffectSpec;
use super::demand_cone_state::{ChainState, ExprCone, RegionState, extract_after_local_targets};
use super::par_bool_diag::emit_cryptosafe_full_scan_note;
use super::walk::{push_non_block_children, push_stmt_body_exprs};

/// Runs the universal `O(V + E)` backward demand-cone effect-conflict checker
/// and cancellable `&&&`/`|||` checker across every callable/lambda/binding body
/// in the unit after [`super::infer_unit_effects`] has finalized dead branches
/// and transitive external effects.
pub(crate) fn check_unit_demand_cones(
    env: &mut TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    source: Option<&str>,
) {
    let (regions, (param0_by_def, param0_by_method)) =
        collect_region_roots(ast, top_decls, resolved);
    for root in regions {
        let mut checker = RegionChecker {
            env,
            ast,
            resolved,
            interner,
            source,
            param0_by_def: &param0_by_def,
            param0_by_method: &param0_by_method,
            state: RegionState::new(),
            exposed_binds: Vec::new(),
            block_stmt_effects: Vec::new(),
        };
        checker.check_root(root);
    }
    emit_sorted_cryptosafe_notes(env, ast);
}

fn emit_sorted_cryptosafe_notes(env: &mut TypeEnv, ast: &AstArena) {
    let mut ids: Vec<ExprId> = env
        .effects
        .cryptosafe_full_scan_par_bools
        .iter()
        .copied()
        .collect();
    ids.sort_by_key(|e| e.0);
    for eid in ids {
        if let Some(Expr::ParBool { op, .. }) = ast.expr(eid) {
            let span = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
            emit_cryptosafe_full_scan_note(env, span, *op);
        }
    }
}

pub(super) enum DStep {
    EnterExpr {
        eid: ExprId,
        pred: ChainState,
        forced_targets: Vec<u32>,
    },
    FinishAnnotated {
        span: Span,
        after_cone: ExprCone,
    },
    FinishUnordered {
        parent_eid: ExprId,
        operands: Vec<ExprId>,
        own: Option<OwnEffectSpec>,
        pred: ChainState,
    },
    AfterSeqFirst {
        rest: Vec<ExprId>,
        after_pred: ChainState,
    },
    FinishBranches {
        count: usize,
    },
    FinishParBool {
        par_eid: ExprId,
        op: ParBoolOp,
        live_operands: Vec<(usize, ExprId)>,
        forced_targets: Vec<u32>,
        pred_conflicted: bool,
    },
    ExecBlockStmt {
        sid: StmtId,
        pred: ChainState,
    },
    FinishBindStmt {
        def_ids: Vec<(DefId, SymId)>,
        rhs_eid: ExprId,
        rhs_span: Span,
        after_targets: Vec<u32>,
        exposed: bool,
    },
    FinishPushStmt {
        val_eid: ExprId,
        span: Span,
        keypath_only: bool,
        key_count: usize,
        after_cone: ExprCone,
        pred: ChainState,
    },
    RecordBlockStmt {
        eid: ExprId,
    },
    FinishBlock {
        block_eid: ExprId,
        has_tail: bool,
        exposed_start: usize,
        stmt_eff_start: usize,
    },
}

pub(super) struct RegionChecker<'a> {
    pub(super) env: &'a mut TypeEnv,
    pub(super) ast: &'a AstArena,
    pub(super) resolved: &'a ResolvedUnit,
    pub(super) interner: &'a Interner,
    pub(super) source: Option<&'a str>,
    pub(super) param0_by_def: &'a FastHashMap<DefId, SymId>,
    pub(super) param0_by_method: &'a FastHashMap<SymId, Option<SymId>>,
    pub(super) state: RegionState,
    pub(super) exposed_binds: Vec<(ExprId, ExprCone)>,
    pub(super) block_stmt_effects: Vec<(ExprId, ExprCone)>,
}

impl RegionChecker<'_> {
    fn check_root(&mut self, root: ExprId) {
        let mut work = vec![DStep::EnterExpr {
            eid: root,
            pred: ChainState::Empty,
            forced_targets: Vec::new(),
        }];
        let mut vals: Vec<ExprCone> = Vec::new();
        while let Some(step) = work.pop() {
            self.step_work(step, &mut work, &mut vals);
        }
    }

    pub(super) fn enter_expr(
        &mut self,
        eid: ExprId,
        pred: ChainState,
        mut forced_targets: Vec<u32>,
        work: &mut Vec<DStep>,
        vals: &mut Vec<ExprCone>,
    ) {
        if self.env.effects.is_branch_dead(eid) {
            vals.push(ExprCone::EMPTY);
            return;
        }
        let Some(expr) = self.ast.expr(eid) else {
            vals.push(ExprCone::EMPTY);
            return;
        };
        if matches!(expr, Expr::Lambda { .. }) {
            vals.push(ExprCone::EMPTY);
            return;
        }
        if let Expr::Annotated {
            annots,
            expr: inner,
        } = expr
        {
            let span = self.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
            let mut new_targets = Vec::new();
            extract_after_local_targets(
                self.resolved,
                self.interner,
                annots,
                &self.state.local_by_def,
                &mut new_targets,
            );
            let after_cone = self.join_after_targets_cone(span, &new_targets);
            let next_pred = self.chain_pred_with_cone(pred, after_cone);
            for t in new_targets {
                if !forced_targets.contains(&t) {
                    forced_targets.push(t);
                }
            }
            if !after_cone.is_empty() {
                work.push(DStep::FinishAnnotated { span, after_cone });
            }
            work.push(DStep::EnterExpr {
                eid: *inner,
                pred: next_pred,
                forced_targets,
            });
            return;
        }
        self.dispatch_enter_expr(eid, expr, pred, forced_targets, work, vals);
    }

    fn dispatch_enter_expr(
        &mut self,
        eid: ExprId,
        expr: &Expr,
        pred: ChainState,
        forced_targets: Vec<u32>,
        work: &mut Vec<DStep>,
        vals: &mut Vec<ExprCone>,
    ) {
        match expr {
            Expr::ParBool { op, operands } => {
                self.enter_par_bool(eid, *op, operands, pred, forced_targets, work);
            }
            Expr::Block { stmts, tail } => {
                self.enter_block(eid, stmts, *tail, pred, work);
            }
            Expr::Binary {
                op: BinOp::And | BinOp::Or,
                lhs,
                rhs,
            } => self.schedule_seq_first(*lhs, vec![*rhs], pred, work),
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let mut rest = vec![*then_branch];
                if let Some(eb) = else_branch {
                    rest.push(*eb);
                }
                self.schedule_seq_first(*cond, rest, pred, work);
            }
            Expr::Match { scrutinee, arms } => {
                let mut rest = Vec::with_capacity(arms.len() * 2);
                for arm in arms {
                    if let Some(g) = arm.guard {
                        rest.push(g);
                    }
                    rest.push(arm.body);
                }
                self.schedule_seq_first(*scrutinee, rest, pred, work);
            }
            Expr::Else { expr: base, arms } => {
                let rest = arms.iter().map(|a| a.body).collect();
                self.schedule_seq_first(*base, rest, pred, work);
            }
            Expr::Name(_) => self.enter_name_expr(eid, pred, vals),
            _ => self.enter_unordered_expr(eid, expr, pred, work, vals),
        }
    }

    fn enter_par_bool(
        &self,
        eid: ExprId,
        op: ParBoolOp,
        operands: &[ExprId],
        after_pred: ChainState,
        forced_targets: Vec<u32>,
        work: &mut Vec<DStep>,
    ) {
        let live: Vec<(usize, ExprId)> = operands
            .iter()
            .enumerate()
            .filter(|&(_, &opnd)| !self.env.effects.is_branch_dead(opnd))
            .map(|(i, &opnd)| (i, opnd))
            .collect();
        work.push(DStep::FinishParBool {
            par_eid: eid,
            op,
            live_operands: live.clone(),
            forced_targets,
            pred_conflicted: after_pred == ChainState::Conflicted,
        });
        for &(_, opnd) in live.iter().rev() {
            work.push(DStep::EnterExpr {
                eid: opnd,
                pred: after_pred,
                forced_targets: Vec::new(),
            });
        }
    }

    fn enter_block(
        &self,
        eid: ExprId,
        stmts: &[StmtId],
        tail: Option<ExprId>,
        after_pred: ChainState,
        work: &mut Vec<DStep>,
    ) {
        let exposed_start = self.exposed_binds.len();
        let stmt_eff_start = self.block_stmt_effects.len();
        work.push(DStep::FinishBlock {
            block_eid: eid,
            has_tail: tail.is_some(),
            exposed_start,
            stmt_eff_start,
        });
        if let Some(t) = tail {
            work.push(DStep::EnterExpr {
                eid: t,
                pred: after_pred,
                forced_targets: Vec::new(),
            });
        }
        for &sid in stmts.iter().rev() {
            work.push(DStep::ExecBlockStmt {
                sid,
                pred: after_pred,
            });
        }
    }

    fn schedule_seq_first(
        &self,
        first: ExprId,
        rest: Vec<ExprId>,
        after_pred: ChainState,
        work: &mut Vec<DStep>,
    ) {
        work.push(DStep::AfterSeqFirst { rest, after_pred });
        work.push(DStep::EnterExpr {
            eid: first,
            pred: after_pred,
            forced_targets: Vec::new(),
        });
    }

    pub(super) fn after_seq_first(
        &mut self,
        rest: &[ExprId],
        after_pred: ChainState,
        work: &mut Vec<DStep>,
        vals: &mut Vec<ExprCone>,
    ) {
        let first_cone = vals.pop().unwrap_or(ExprCone::EMPTY);
        let next_pred = self.chain_pred_with_cone(after_pred, first_cone);
        vals.push(first_cone);
        let live_rest: Vec<ExprId> = rest
            .iter()
            .copied()
            .filter(|&e| !self.env.effects.is_branch_dead(e))
            .collect();
        work.push(DStep::FinishBranches {
            count: live_rest.len() + 1,
        });
        for &e in live_rest.iter().rev() {
            work.push(DStep::EnterExpr {
                eid: e,
                pred: next_pred,
                forced_targets: Vec::new(),
            });
        }
    }
}

type Param0Maps = (FastHashMap<DefId, SymId>, FastHashMap<SymId, Option<SymId>>);

/// Collects every callable/binding/lambda root and 0th parameter names iteratively in `O(|AST|)`.
fn collect_region_roots(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
) -> (Vec<ExprId>, Param0Maps) {
    let mut roots = Vec::new();
    let mut maps: Param0Maps = (FastHashMap::default(), FastHashMap::default());
    let mut decl_work: Vec<DeclId> = top_decls.iter().rev().copied().collect();
    let mut expr_work: Vec<ExprId> = Vec::new();
    let mut kids = Vec::new();
    while !decl_work.is_empty() || !expr_work.is_empty() {
        while let Some(did) = decl_work.pop() {
            push_decl_region_roots(ast, resolved, did, &mut roots, &mut expr_work, &mut maps);
        }
        while let Some(eid) = expr_work.pop() {
            push_expr_region_roots(
                ast,
                eid,
                &mut roots,
                &mut decl_work,
                &mut expr_work,
                &mut kids,
            );
        }
    }
    (roots, maps)
}

fn push_decl_region_roots(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    mut did: DeclId,
    roots: &mut Vec<ExprId>,
    expr_work: &mut Vec<ExprId>,
    maps: &mut Param0Maps,
) {
    let outer_did = did;
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
        did = *decl;
    }
    match ast.decl(did) {
        Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
            if let Some(p0) = params.first() {
                if let Some(def_id) = resolved
                    .decl_def(outer_did)
                    .or_else(|| resolved.decl_def(did))
                {
                    maps.0.insert(def_id, p0.name);
                }
                if let Some(Decl::Method { name, .. }) = ast.decl(did) {
                    maps.1
                        .entry(*name)
                        .and_modify(|s| {
                            if *s != Some(p0.name) {
                                *s = None;
                            }
                        })
                        .or_insert(Some(p0.name));
                }
            }
            for p in params {
                if let Some(d) = p.default {
                    roots.push(d);
                    expr_work.push(d);
                }
            }
            roots.push(*body);
            expr_work.push(*body);
        }
        Some(
            Decl::Bind { value, .. }
            | Decl::Expr(value)
            | Decl::IndexedDef { value, .. }
            | Decl::Push { value, .. },
        ) => {
            roots.push(*value);
            expr_work.push(*value);
        }
        _ => {}
    }
}

fn push_expr_region_roots(
    ast: &AstArena,
    eid: ExprId,
    roots: &mut Vec<ExprId>,
    decl_work: &mut Vec<DeclId>,
    expr_work: &mut Vec<ExprId>,
    kids: &mut Vec<ExprId>,
) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Lambda { params, body } => {
            for p in params {
                if let Some(d) = p.default {
                    expr_work.push(d);
                }
            }
            roots.push(*body);
            expr_work.push(*body);
        }
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                expr_work.push(*t);
            }
            for &sid in stmts {
                if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
                    decl_work.push(*did);
                } else {
                    kids.clear();
                    push_stmt_body_exprs(ast, sid, kids);
                    expr_work.extend(kids.iter().copied());
                }
            }
        }
        _ => {
            kids.clear();
            push_non_block_children(expr, kids);
            expr_work.extend(kids.iter().copied());
        }
    }
}
