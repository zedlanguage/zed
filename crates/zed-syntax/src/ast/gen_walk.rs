//! Iterative `O(V + E)` structural loop syntax walker (`analyze_loop_syntax`).
//!
//! Uses an explicit heap work stack and `O(1)` [`SymSet`] deduplication so
//! loops with thousands of statements or generation variables run in strictly
//! linear time and `O(1)` native call stack.

use zed_intern::{Interner, SymId, SymSet};
use zed_span::Span;

use super::gen_ast::{
    BoundaryItem, GenVarUpdate, GenVarUpdateKind, IndexKey, InitTarget, InitialInfo, LoopKind,
    LoopSyntaxSummary, StepLocalInfo, StopKind, StopSite, extract_mut_root_var, is_primed_name,
    primed_base_name,
};
use super::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, PushTarget, Stmt, StmtId};

/// Iteratively inspects a `loop` or `for` expression and classifies its
/// generation variables, step-locals, `local`-hidden bindings, `initial`
/// declarations, `while`/`until`/`break` stops, and `::frames` lookback sites.
///
/// Stops at nested `loop`, lambda, function, and method boundaries; inside a
/// nested `for`, outer generation updates (`*.`, keyed primed pushes) and
/// `::frames` lookbacks remain visible while stops belong to the inner `for`.
#[must_use]
pub fn analyze_loop_syntax(
    arena: &AstArena,
    interner: &Interner,
    loop_expr: ExprId,
) -> LoopSyntaxSummary {
    let (kind, body) = match arena.expr(loop_expr) {
        Some(Expr::Loop { step_var, body }) => (
            LoopKind::Loop {
                step_var: *step_var,
            },
            *body,
        ),
        Some(Expr::For { body, .. }) => (LoopKind::For, *body),
        _ => return LoopSyntaxSummary::default(),
    };
    let mut summary = analyze_loop_body_syntax(arena, interner, body);
    summary.kind = Some(kind);
    summary
}

/// Iteratively analyzes a `loop` body expression directly without requiring its
/// enclosing [`Expr::Loop`] handle.
#[must_use]
pub fn analyze_loop_body_syntax(
    arena: &AstArena,
    interner: &Interner,
    body: ExprId,
) -> LoopSyntaxSummary {
    let mut summary = LoopSyntaxSummary::default();
    let mut work: Vec<WalkTask> = Vec::new();
    match arena.expr(body) {
        Some(Expr::Block { stmts, tail }) => {
            for &s in stmts {
                work.push(WalkTask::Stmt {
                    id: s,
                    top_level: true,
                    in_nested_for: false,
                });
            }
            if let Some(t) = *tail {
                work.push(WalkTask::Expr {
                    id: t,
                    in_nested_for: false,
                    top_level_stmt: None,
                });
            }
            work.reverse();
        }
        Some(_) => work.push(WalkTask::Expr {
            id: body,
            in_nested_for: false,
            top_level_stmt: None,
        }),
        None => return summary,
    }

    let mut walker = LoopWalker {
        arena,
        interner,
        summary: &mut summary,
        seen_gen_vars: SymSet::new(),
        seen_local_hidden: SymSet::new(),
        work,
    };
    walker.run();
    summary
}

#[derive(Clone, Copy)]
enum WalkTask {
    Stmt {
        id: StmtId,
        top_level: bool,
        in_nested_for: bool,
    },
    Expr {
        id: ExprId,
        in_nested_for: bool,
        top_level_stmt: Option<StmtId>,
    },
    Decl {
        id: DeclId,
        stmt: StmtId,
        top_level: bool,
        in_nested_for: bool,
    },
}

pub(super) struct LoopWalker<'a> {
    pub(super) arena: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) summary: &'a mut LoopSyntaxSummary,
    seen_gen_vars: SymSet,
    seen_local_hidden: SymSet,
    work: Vec<WalkTask>,
}

impl LoopWalker<'_> {
    fn run(&mut self) {
        while let Some(task) = self.work.pop() {
            let base = self.work.len();
            match task {
                WalkTask::Stmt {
                    id,
                    top_level,
                    in_nested_for,
                } => self.visit_stmt(id, top_level, in_nested_for),
                WalkTask::Expr {
                    id,
                    in_nested_for,
                    top_level_stmt,
                } => self.visit_expr(id, in_nested_for, top_level_stmt),
                WalkTask::Decl {
                    id,
                    stmt,
                    top_level,
                    in_nested_for,
                } => self.visit_decl(id, stmt, top_level, in_nested_for),
            }
            self.work[base..].reverse();
        }
    }

    fn record_gen_var(&mut self, sym: SymId) {
        if self.seen_gen_vars.insert(sym) {
            self.summary.gen_vars.push(sym);
        }
    }

    fn record_local_hidden(&mut self, sym: SymId) {
        if self.seen_local_hidden.insert(sym) {
            self.summary.local_hidden.push(sym);
        }
    }

    pub(super) fn push_expr(&mut self, id: ExprId, in_nested_for: bool) {
        self.work.push(WalkTask::Expr {
            id,
            in_nested_for,
            top_level_stmt: None,
        });
    }

    fn push_index_keys(&mut self, keys: &[IndexKey], in_nested_for: bool) {
        for key in keys {
            match *key {
                IndexKey::Bound { iter, .. } => self.push_expr(iter, in_nested_for),
                IndexKey::Expr { expr, .. } => self.push_expr(expr, in_nested_for),
            }
        }
    }

    fn record_bind_targets(
        &mut self,
        targets: &[BindTarget],
        local: bool,
        top_level: bool,
        stmt: StmtId,
        span: Span,
    ) {
        for target in targets {
            let BindTarget::Name(sym) = *target else {
                continue;
            };
            if primed_base_name(self.interner, sym).is_some() {
                let base_sym = is_primed_name(self.interner, sym);
                if let Some(base) = base_sym {
                    self.record_gen_var(base);
                }
                if local {
                    self.record_local_hidden(base_sym.unwrap_or(sym));
                }
                self.summary.gen_updates.push(GenVarUpdate {
                    sym,
                    base_sym,
                    kind: GenVarUpdateKind::PrimedBind,
                    local,
                    top_level,
                    span,
                    stmt: Some(stmt),
                    expr: None,
                });
            } else if top_level {
                if local {
                    self.record_local_hidden(sym);
                }
                self.summary.step_locals.push(StepLocalInfo {
                    name: sym,
                    local,
                    stmt,
                    span,
                });
            }
        }
    }

    fn record_push_target(
        &mut self,
        target: &PushTarget,
        top_level: bool,
        stmt: StmtId,
        span: Span,
        in_nested_for: bool,
    ) {
        if target.path.len() == 1 && target.port.is_none() {
            let sym = target.path[0];
            if primed_base_name(self.interner, sym).is_some() {
                let base_sym = is_primed_name(self.interner, sym);
                if let Some(base) = base_sym {
                    self.record_gen_var(base);
                }
                let kind = if target.keys.is_empty() {
                    GenVarUpdateKind::PrimedPush
                } else {
                    GenVarUpdateKind::PrimedKeyedPush
                };
                self.summary.gen_updates.push(GenVarUpdate {
                    sym,
                    base_sym,
                    kind,
                    local: false,
                    top_level,
                    span,
                    stmt: Some(stmt),
                    expr: None,
                });
            }
        }
        for &key in &target.keys {
            self.push_expr(key, in_nested_for);
        }
    }

    fn record_stop(
        &mut self,
        kind: StopKind,
        stmt: StmtId,
        cond: Option<ExprId>,
        span: Span,
        unconditional: bool,
    ) {
        self.summary.stops.push(StopSite {
            kind,
            stmt,
            cond,
            span,
            unconditional,
        });
    }

    fn visit_stmt(&mut self, id: StmtId, top_level: bool, in_nested_for: bool) {
        let Some(stmt) = self.arena.stmt(id) else {
            return;
        };
        let span = self.arena.stmt_span(id).unwrap_or_else(Span::synthetic);
        match stmt {
            Stmt::Bind {
                local,
                targets,
                value,
                ..
            } => {
                self.record_bind_targets(targets, *local, top_level, id, span);
                self.push_expr(*value, in_nested_for);
            }
            Stmt::Initial {
                target,
                value,
                carry_forward,
            } => self.visit_initial(id, target, *value, *carry_forward, span, in_nested_for),
            Stmt::While(cond) => {
                if !in_nested_for {
                    self.record_stop(StopKind::While, id, Some(*cond), span, top_level);
                }
                self.push_expr(*cond, in_nested_for);
            }
            Stmt::Until(cond) => {
                if !in_nested_for {
                    self.record_stop(StopKind::Until, id, Some(*cond), span, top_level);
                }
                self.push_expr(*cond, in_nested_for);
            }
            Stmt::Break => {
                if !in_nested_for {
                    self.record_stop(StopKind::Break, id, None, span, top_level);
                }
            }
            Stmt::IndexedDef {
                name,
                keys,
                value,
                boundaries,
            } => {
                self.record_bind_targets(&[BindTarget::Name(*name)], false, top_level, id, span);
                self.push_indexed_children(keys, *value, boundaries, in_nested_for);
            }
            Stmt::Return(vals) => {
                for &v in vals {
                    self.push_expr(v, in_nested_for);
                }
            }
            Stmt::Push { target, value } => {
                self.record_push_target(target, top_level, id, span, in_nested_for);
                self.push_expr(*value, in_nested_for);
            }
            Stmt::Emit { target, value } => {
                if let Some(t) = target {
                    self.record_push_target(t, top_level, id, span, in_nested_for);
                }
                self.push_expr(*value, in_nested_for);
            }
            Stmt::Expr(expr) => self.work.push(WalkTask::Expr {
                id: *expr,
                in_nested_for,
                top_level_stmt: top_level.then_some(id),
            }),
            Stmt::Decl(decl_id) => self.work.push(WalkTask::Decl {
                id: *decl_id,
                stmt: id,
                top_level,
                in_nested_for,
            }),
            Stmt::Error => {}
        }
    }

    fn visit_initial(
        &mut self,
        id: StmtId,
        target: &InitTarget,
        value: ExprId,
        carry_forward: bool,
        span: Span,
        in_nested_for: bool,
    ) {
        if !in_nested_for {
            self.summary.initials.push(InitialInfo {
                stmt: id,
                carry_forward,
                span,
            });
        }
        match target {
            InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => {
                self.push_index_keys(keys, in_nested_for);
            }
            InitTarget::Typed { .. } | InitTarget::Names(_) => {}
        }
        self.push_expr(value, in_nested_for);
    }

    fn push_indexed_children(
        &mut self,
        keys: &[IndexKey],
        value: ExprId,
        boundaries: &[BoundaryItem],
        in_nested_for: bool,
    ) {
        self.push_index_keys(keys, in_nested_for);
        self.push_expr(value, in_nested_for);
        for b in boundaries {
            self.push_index_keys(&b.keys, in_nested_for);
            self.push_expr(b.value, in_nested_for);
        }
    }

    fn visit_decl(&mut self, id: DeclId, stmt: StmtId, top_level: bool, in_nested_for: bool) {
        let Some(decl) = self.arena.decl(id) else {
            return;
        };
        let span = self.arena.decl_span(id).unwrap_or_else(Span::synthetic);
        match decl {
            Decl::Bind {
                local,
                targets,
                value,
                ..
            } => {
                self.record_bind_targets(targets, *local, top_level, stmt, span);
                self.push_expr(*value, in_nested_for);
            }
            Decl::IndexedDef {
                local,
                name,
                keys,
                value,
                boundaries,
            } => {
                self.record_bind_targets(&[BindTarget::Name(*name)], *local, top_level, stmt, span);
                self.push_indexed_children(keys, *value, boundaries, in_nested_for);
            }
            Decl::Push { target, value } => {
                self.record_push_target(target, top_level, stmt, span, in_nested_for);
                self.push_expr(*value, in_nested_for);
            }
            Decl::Expr(expr) => self.work.push(WalkTask::Expr {
                id: *expr,
                in_nested_for,
                top_level_stmt: top_level.then_some(stmt),
            }),
            Decl::Annotated { decl: inner, .. } => self.work.push(WalkTask::Decl {
                id: *inner,
                stmt,
                top_level,
                in_nested_for,
            }),
            Decl::Function { .. }
            | Decl::Method { .. }
            | Decl::Struct { .. }
            | Decl::TypeAlias { .. }
            | Decl::Interface { .. }
            | Decl::Law { .. }
            | Decl::Proof { .. }
            | Decl::Import { .. }
            | Decl::UnitAnnot(_)
            | Decl::Signature { .. }
            | Decl::Error => {}
        }
    }

    fn visit_expr(&mut self, id: ExprId, in_nested_for: bool, top_level_stmt: Option<StmtId>) {
        let Some(expr) = self.arena.expr(id) else {
            return;
        };
        let span = self.arena.expr_span(id).unwrap_or_else(Span::synthetic);
        if self.try_visit_frames_lookback(id, expr, span, in_nested_for) {
            return;
        }
        match expr {
            Expr::Loop { .. } | Expr::Lambda { .. } => {}
            Expr::MutMethodCall { receiver, args, .. } => {
                if let Some(root) = extract_mut_root_var(self.arena, *receiver) {
                    self.record_gen_var(root);
                    self.summary.gen_updates.push(GenVarUpdate {
                        sym: root,
                        base_sym: Some(root),
                        kind: GenVarUpdateKind::MutMethodCall,
                        local: false,
                        top_level: top_level_stmt.is_some(),
                        span,
                        stmt: top_level_stmt,
                        expr: Some(id),
                    });
                }
                self.push_expr(*receiver, in_nested_for);
                self.push_call_arg_values(args, in_nested_for);
            }
            Expr::For { gens, guard, body } => {
                for g in gens {
                    self.push_expr(g.iter, in_nested_for);
                }
                if let Some(gd) = *guard {
                    self.push_expr(gd, in_nested_for);
                }
                self.push_expr(*body, true);
            }
            Expr::Block { stmts, tail } => {
                for &s in stmts {
                    self.work.push(WalkTask::Stmt {
                        id: s,
                        top_level: false,
                        in_nested_for,
                    });
                }
                if let Some(t) = *tail {
                    self.push_expr(t, in_nested_for);
                }
            }
            _ => self.push_generic_expr_children(expr, in_nested_for),
        }
    }
}
