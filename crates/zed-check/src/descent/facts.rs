//! Strictly iterative path-sensitive AST fact extractor for `R4-02a/descent-table`.
//!
//! Walks a single callable's body once in `O(|AST|)` (zero native recursion)
//! tracking scoped structural subterm relations, active `zed-domains` numeric
//! guards/local definitions, variable shadowing, tail-call positions, per-branch
//! recursive fanout, loop/combinator occurrences, and heap allocations.

use zed_domains::Interval;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, DeclId, Expr, ExprId, Stmt};

use crate::descent::facts_call::detect_local_fn_cycle;
use crate::descent::facts_pat::{SubtermFact, extract_param_interval, is_structural_descent_type};
use crate::descent::numeric_expr::{
    AffineExpr, NumericGuard, extract_affine_expr, extract_numeric_guards,
};
use crate::descent::{DescentOrigin, SizeChangeGraph};
use crate::env::{FnSig, TypeEnv};
use crate::infer::CheckInputs;
/// Complete per-function body summary produced by one iterative AST traversal.
#[derive(Clone, Debug, Default)]
pub(crate) struct FnBodyAnalysis {
    pub(crate) intra_scc_calls: Vec<SizeChangeGraph>,
    pub(crate) external_callees: Vec<DefId>,
    pub(crate) loop_exprs: Vec<ExprId>,
    pub(crate) for_exprs: Vec<ExprId>,
    pub(crate) has_patch_or_splice: bool,
    pub(crate) has_fuel_op_in_closure: bool,
    pub(crate) finite_combinators: usize,
    pub(crate) has_non_finite_combinator: bool,
    pub(crate) has_heap_alloc: bool,
    pub(crate) indirect_calls: Vec<(ExprId, Span)>,
    pub(crate) local_rec_cycle: Option<DefId>,
    pub(crate) local_binding_count: usize,
    pub(crate) max_branch_rec_calls: usize,
    pub(crate) max_loop_depth: u32,
    pub(crate) param_lower_bounds: FastHashMap<usize, Int>,
    pub(crate) measure_verified: Option<bool>,
    pub(crate) measure_origins: Vec<DescentOrigin>,
    pub(crate) loop_measures: FastHashMap<ExprId, ExprId>,
    pub(crate) annotated_local_decls: Vec<DeclId>,
}
/// Inputs describing the callable currently being analyzed.
pub(crate) struct FnWalkSpec<'a> {
    pub(crate) def_id: DefId,
    pub(crate) sig: &'a FnSig,
    pub(crate) body: ExprId,
    pub(crate) scc_members: &'a FastHashSet<DefId>,
    pub(crate) explicit_measure: Option<&'a AffineExpr>,
    pub(crate) scc_measures: &'a FastHashMap<DefId, AffineExpr>,
}
/// Runs the strictly iterative path-sensitive body analysis for `spec`.
pub(crate) fn analyze_fn_body(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    spec: &FnWalkSpec<'_>,
) -> FnBodyAnalysis {
    let param_names: Vec<SymId> = spec.sig.params.iter().map(|p| p.name).collect();
    let param_intervals: Vec<Option<Interval>> = spec
        .sig
        .params
        .iter()
        .map(|p| extract_param_interval(&env.arena, p.ty))
        .collect();
    let mut subterms: FastHashMap<SymId, SubtermFact> = FastHashMap::default();
    for (i, p) in spec.sig.params.iter().enumerate() {
        if is_structural_descent_type(&env.arena, p.ty) {
            subterms.insert(
                p.name,
                SubtermFact {
                    param_index: i,
                    strict: false,
                },
            );
        }
    }

    let mut walker = BodyWalker {
        env,
        inputs,
        spec,
        param_names,
        param_intervals,
        guards: Vec::new(),
        local_defs: Vec::new(),
        subterms,
        subterm_undo: Vec::new(),
        shadowed_syms: Vec::new(),
        lambda_syms: FastHashSet::default(),
        lambda_undo: Vec::new(),
        local_fn_defs: FastHashSet::default(),
        local_fn_order: Vec::new(),
        local_fn_stack: Vec::new(),
        local_fn_edges: Vec::new(),
        loop_depth: 0,
        lambda_depth: 0,
        branch_rec_stack: vec![0usize],
        out: FnBodyAnalysis {
            measure_verified: spec.explicit_measure.map(|_| true),
            ..FnBodyAnalysis::default()
        },
    };
    walker.walk(spec.body);
    walker.out.local_rec_cycle =
        detect_local_fn_cycle(&walker.local_fn_order, &walker.local_fn_edges);
    walker.out.max_branch_rec_calls = walker
        .out
        .max_branch_rec_calls
        .max(walker.branch_rec_stack.first().copied().unwrap_or(0));
    walker.out
}
pub(crate) enum WalkOp {
    Visit {
        expr: ExprId,
        in_tail: bool,
    },
    BindLocal {
        sym: SymId,
        value: ExprId,
    },
    ShadowSyms(Vec<SymId>),
    PushGuards(Vec<NumericGuard>),
    PushSubterms(Vec<(SymId, SubtermFact)>),
    EnterLocalFn(DefId),
    ExitLocalFn,
    EnterBranch,
    ExitBranch,
    EnterLoop,
    ExitLoop,
    EnterLambda,
    ExitLambda,
    RestoreScope {
        guards_len: usize,
        locals_len: usize,
        subterm_undo_len: usize,
        shadowed_len: usize,
        lambda_undo_len: usize,
    },
}
pub(crate) struct BodyWalker<'a> {
    pub(crate) env: &'a TypeEnv,
    pub(crate) inputs: &'a CheckInputs<'a>,
    pub(crate) spec: &'a FnWalkSpec<'a>,
    pub(crate) param_names: Vec<SymId>,
    pub(crate) param_intervals: Vec<Option<Interval>>,
    pub(crate) guards: Vec<NumericGuard>,
    pub(crate) local_defs: Vec<(SymId, AffineExpr)>,
    pub(crate) subterms: FastHashMap<SymId, SubtermFact>,
    pub(crate) subterm_undo: Vec<(SymId, Option<SubtermFact>)>,
    pub(crate) shadowed_syms: Vec<SymId>,
    pub(crate) lambda_syms: FastHashSet<SymId>,
    lambda_undo: Vec<(SymId, bool)>,
    pub(crate) local_fn_defs: FastHashSet<DefId>,
    pub(crate) local_fn_order: Vec<DefId>,
    pub(crate) local_fn_stack: Vec<DefId>,
    pub(crate) local_fn_edges: Vec<(DefId, DefId)>,
    loop_depth: u32,
    pub(crate) lambda_depth: u32,
    pub(crate) branch_rec_stack: Vec<usize>,
    pub(crate) out: FnBodyAnalysis,
}

impl BodyWalker<'_> {
    fn walk(&mut self, root: ExprId) {
        let mut stack = vec![WalkOp::Visit {
            expr: root,
            in_tail: true,
        }];
        while let Some(op) = stack.pop() {
            match op {
                WalkOp::Visit { expr, in_tail } => self.visit_expr(expr, in_tail, &mut stack),
                WalkOp::BindLocal { sym, value } => self.record_local_binding(sym, value),
                WalkOp::ShadowSyms(syms) => self.shadow_syms(&syms),
                WalkOp::PushGuards(gs) => self.guards.extend(gs),
                WalkOp::PushSubterms(subs) => self.push_subterms(subs),
                WalkOp::EnterLocalFn(def_id) => self.local_fn_stack.push(def_id),
                WalkOp::ExitLocalFn => {
                    let _ = self.local_fn_stack.pop();
                }
                WalkOp::EnterBranch => self.branch_rec_stack.push(0),
                WalkOp::ExitBranch => {
                    if let Some(count) = self.branch_rec_stack.pop() {
                        self.out.max_branch_rec_calls = self.out.max_branch_rec_calls.max(count);
                    }
                }
                WalkOp::EnterLoop => {
                    self.loop_depth += 1;
                    self.out.max_loop_depth = self.out.max_loop_depth.max(self.loop_depth);
                }
                WalkOp::ExitLoop => {
                    self.loop_depth = self.loop_depth.saturating_sub(1);
                }
                WalkOp::EnterLambda => self.lambda_depth += 1,
                WalkOp::ExitLambda => {
                    self.lambda_depth = self.lambda_depth.saturating_sub(1);
                }
                WalkOp::RestoreScope {
                    guards_len,
                    locals_len,
                    subterm_undo_len,
                    shadowed_len,
                    lambda_undo_len,
                } => self.restore_scope(
                    guards_len,
                    locals_len,
                    subterm_undo_len,
                    shadowed_len,
                    lambda_undo_len,
                ),
            }
        }
    }
    pub(crate) fn push_scope_mark(&self, stack: &mut Vec<WalkOp>) {
        stack.push(WalkOp::RestoreScope {
            guards_len: self.guards.len(),
            locals_len: self.local_defs.len(),
            subterm_undo_len: self.subterm_undo.len(),
            shadowed_len: self.shadowed_syms.len(),
            lambda_undo_len: self.lambda_undo.len(),
        });
    }

    pub(crate) fn count_distinct_binders(&mut self, syms: &[SymId]) {
        for (i, &sym) in syms.iter().enumerate() {
            if !syms[..i].contains(&sym) {
                self.out.local_binding_count += 1;
            }
        }
    }

    fn push_subterms(&mut self, subs: Vec<(SymId, SubtermFact)>) {
        for (sym, fact) in subs {
            let prev = self.subterms.insert(sym, fact);
            self.subterm_undo.push((sym, prev));
        }
    }

    fn shadow_syms(&mut self, syms: &[SymId]) {
        for &sym in syms {
            let prev = self.subterms.remove(&sym);
            self.subterm_undo.push((sym, prev));
            let was_lam = self.lambda_syms.remove(&sym);
            self.lambda_undo.push((sym, was_lam));
            self.shadowed_syms.push(sym);
        }
    }

    fn restore_scope(
        &mut self,
        guards_len: usize,
        locals_len: usize,
        subterm_undo_len: usize,
        shadowed_len: usize,
        lambda_undo_len: usize,
    ) {
        self.guards.truncate(guards_len);
        self.local_defs.truncate(locals_len);
        self.shadowed_syms.truncate(shadowed_len);
        while self.subterm_undo.len() > subterm_undo_len {
            if let Some((sym, prev)) = self.subterm_undo.pop() {
                if let Some(old) = prev {
                    self.subterms.insert(sym, old);
                } else {
                    self.subterms.remove(&sym);
                }
            }
        }
        while self.lambda_undo.len() > lambda_undo_len {
            if let Some((sym, was_lam)) = self.lambda_undo.pop() {
                if was_lam {
                    self.lambda_syms.insert(sym);
                } else {
                    self.lambda_syms.remove(&sym);
                }
            }
        }
    }

    fn record_local_binding(&mut self, sym: SymId, value: ExprId) {
        self.out.local_binding_count += 1;
        let is_lam = matches!(self.inputs.ast.expr(value), Some(Expr::Lambda { .. }));
        let was_lam = if is_lam {
            !self.lambda_syms.insert(sym)
        } else {
            self.lambda_syms.remove(&sym)
        };
        self.lambda_undo.push((sym, was_lam));
        let sub_fact = self.expr_subterm_fact(value);
        let prev = match sub_fact {
            Some(fact) => self.subterms.insert(sym, fact),
            None => self.subterms.remove(&sym),
        };
        self.subterm_undo.push((sym, prev));

        if self.param_names.contains(&sym) || self.local_defs.iter().any(|(s, _)| *s == sym) {
            self.shadowed_syms.push(sym);
            return;
        }
        if self
            .env
            .expr_types
            .get(value.0)
            .is_some_and(|&t| extract_param_interval(&self.env.arena, t).is_some())
            && let Some(aff) = extract_affine_expr(self.inputs.ast, self.inputs.interner, value)
        {
            self.local_defs.push((sym, aff));
        }
    }

    fn visit_expr(&mut self, eid: ExprId, in_tail: bool, stack: &mut Vec<WalkOp>) {
        let Some(expr) = self.inputs.ast.expr(eid) else {
            return;
        };
        if !self.local_fn_stack.is_empty() {
            self.record_local_fn_expr_refs(eid, expr);
        }
        match expr {
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => self.visit_if(*cond, *then_branch, *else_branch, in_tail, stack),
            Expr::Match { scrutinee, arms } => {
                self.visit_match(*scrutinee, arms, in_tail, stack);
            }
            Expr::Block { stmts, tail } => self.visit_block(stmts, *tail, in_tail, stack),
            Expr::Call { callee, args } => {
                self.visit_call(eid, *callee, None, args, in_tail, stack);
            }
            Expr::MethodCall {
                receiver,
                method,
                args,
            } => self.visit_method_call(eid, *receiver, *method, args, in_tail, stack),
            Expr::InfixCall { lhs, rhs, .. } => {
                self.visit_infix_call(eid, *lhs, *rhs, in_tail, stack);
            }
            Expr::Loop { step_var, body } => self.visit_loop(eid, *step_var, *body, stack),
            Expr::For { gens, guard, body } => self.visit_for(eid, gens, *guard, *body, stack),
            Expr::Else { expr, arms } => self.visit_else(*expr, arms, in_tail, stack),
            Expr::Field { receiver, .. } | Expr::ReadFacet { receiver, .. } => {
                self.visit_field(eid, *receiver, in_tail, stack);
            }
            other => self.visit_leaf_or_compound(other, stack),
        }
    }

    fn visit_if(
        &mut self,
        cond: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
        in_tail: bool,
        stack: &mut Vec<WalkOp>,
    ) {
        let mut then_g = Vec::new();
        extract_numeric_guards(
            self.inputs.ast,
            self.inputs.interner,
            cond,
            true,
            &mut then_g,
        );
        let mut else_g = Vec::new();
        extract_numeric_guards(
            self.inputs.ast,
            self.inputs.interner,
            cond,
            false,
            &mut else_g,
        );
        if let Some(eb) = else_branch {
            self.push_scope_mark(stack);
            stack.push(WalkOp::ExitBranch);
            stack.push(WalkOp::Visit { expr: eb, in_tail });
            stack.push(WalkOp::EnterBranch);
            if !else_g.is_empty() {
                stack.push(WalkOp::PushGuards(else_g));
            }
        }
        self.push_scope_mark(stack);
        stack.push(WalkOp::ExitBranch);
        stack.push(WalkOp::Visit {
            expr: then_branch,
            in_tail,
        });
        stack.push(WalkOp::EnterBranch);
        if !then_g.is_empty() {
            stack.push(WalkOp::PushGuards(then_g));
        }
        push_non_tail(cond, stack);
    }

    fn visit_block(
        &mut self,
        stmts: &[zed_syntax::ast::StmtId],
        tail: Option<ExprId>,
        in_tail: bool,
        stack: &mut Vec<WalkOp>,
    ) {
        self.pre_register_local_fns(stmts);
        self.push_scope_mark(stack);
        if let Some(t) = tail {
            stack.push(WalkOp::Visit { expr: t, in_tail });
        }
        for &sid in stmts.iter().rev() {
            let Some(stmt) = self.inputs.ast.stmt(sid) else {
                continue;
            };
            match stmt {
                Stmt::Bind { targets, value, .. } => {
                    self.push_bind_targets(targets, *value, stack);
                }
                Stmt::Return(vals) => {
                    let tail_ret = vals.len() == 1 && in_tail;
                    for &v in vals.iter().rev() {
                        stack.push(WalkOp::Visit {
                            expr: v,
                            in_tail: tail_ret,
                        });
                    }
                }
                Stmt::IndexedDef {
                    name,
                    keys,
                    value,
                    boundaries,
                } => self.push_indexed_def(*name, keys, *value, boundaries, stack),
                Stmt::Initial { target, value, .. } => {
                    self.push_initial_stmt(target, *value, stack)
                }
                Stmt::Expr(e) => {
                    if let Some(else_g) = self.early_return_guard(*e) {
                        stack.push(WalkOp::PushGuards(else_g));
                    }
                    push_non_tail(*e, stack);
                }
                Stmt::Push { value: e, .. }
                | Stmt::Emit { value: e, .. }
                | Stmt::While(e)
                | Stmt::Until(e) => {
                    push_non_tail(*e, stack);
                }
                Stmt::Decl(did) => self.visit_local_decl(*did, stack),
                Stmt::Break | Stmt::Error => {}
            }
        }
    }

    fn early_return_guard(&self, eid: ExprId) -> Option<Vec<NumericGuard>> {
        let Expr::If {
            cond,
            then_branch,
            else_branch: None,
        } = self.inputs.ast.expr(eid)?
        else {
            return None;
        };
        let Expr::Block { stmts, tail: None } = self.inputs.ast.expr(*then_branch)? else {
            return None;
        };
        let returns = stmts
            .last()
            .and_then(|s| self.inputs.ast.stmt(*s))
            .is_some_and(|s| matches!(s, Stmt::Return(_)));
        if !returns {
            return None;
        }
        let mut else_g = Vec::new();
        extract_numeric_guards(
            self.inputs.ast,
            self.inputs.interner,
            *cond,
            false,
            &mut else_g,
        );
        (!else_g.is_empty()).then_some(else_g)
    }
}

pub(crate) fn push_non_tail(expr: ExprId, stack: &mut Vec<WalkOp>) {
    stack.push(WalkOp::Visit {
        expr,
        in_tail: false,
    });
}

pub(crate) fn push_args(args: &[CallArg], stack: &mut Vec<WalkOp>) {
    for arg in args.iter().rev() {
        if let Some(e) = arg.value {
            push_non_tail(e, stack);
        }
    }
}
