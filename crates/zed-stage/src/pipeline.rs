//! End-to-end interleaved `Check <-> PE` compilation driver (`compile_unit_interleaved`)
//! wiring `zed-check::cone`, [`CompileDag`], [`PeBarrierScheduler`], `eval_r1`,
//! `PreSpecZir` elaboration, and [`ResidualZir`] folding.

use zed_check::cone::{
    GuardDecision, KnownFacts, PendingPeBarrier, check_expr_frontier, check_guard_frontier,
    const_val_to_type,
};
use zed_check::{
    CheckInputs, CheckMode, ElaboratedUnit, FnContext, TypeEnv, TypedUnit, check_struct_defaults,
    check_unit_overload_coherence, standard_prelude_with_collections,
};
use zed_diag::Severity;
use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{Decl, DeclId, Expr, ExprId};
use zed_syntax::{ParseOutput, parse_module};
use zed_types::{TypeId, extract_atoms};
use zed_zir::ConstVal;

use crate::ast_walk::collect_expr_def_refs;
use crate::dag::{CompileDag, CompileNodeId, CompileNodeKind};
use crate::dag_build::build_unit_compile_dag;
use crate::eval_r1::{PeCache, PeEvalOutcome, PureFnTable, eval_r1_expr};
use crate::pe_barrier::{
    CheckOutcome, DagExecutor, PeBarrierScheduler, PeOutcome, ScheduleMetrics,
};
use crate::residual::ResidualZir;
use crate::unit_env::{
    ElabFoldOut, bind_fn_params, check_top_bind_decl, elaborate_and_fold, fn_return_ctx,
    prune_resolved_builtin_method_errors, seed_unit_headers, verify_fn_return,
};
use crate::{StageError, StageLimits};

/// Full output of [`compile_unit_interleaved`].
#[derive(Debug)]
pub struct StagedUnit {
    /// Parsed AST output.
    pub parsed: ParseOutput,
    /// Name resolution output.
    pub resolved: ResolvedUnit,
    /// Settled compile-time facts discovered across interleaved layers.
    pub known: KnownFacts,
    /// Interleaved single-pass checked unit with exact narrowed/constant types.
    pub typed: TypedUnit,
    /// Zero-duplication scheduler telemetry (`max_check_executions <= 1`).
    pub metrics: ScheduleMetrics,
    /// Elaborated `PreSpecZir` + `ModuleRcPlan` + `KernelOracle` (when error-free).
    pub elaborated: Option<ElaboratedUnit>,
    /// Residualized ZIR + parallel side-table (when error-free).
    pub residual: Option<ResidualZir>,
    /// Content hash of `PreSpecZir` (invariant under residual folding).
    pub pre_spec_hash: Option<Digest>,
    /// Content-addressed PE cache hits.
    pub pe_cache_hits: usize,
    /// Content-addressed PE cache misses.
    pub pe_cache_misses: usize,
}

/// Compiles `source` through the interleaved `Check <-> PE` compilation DAG,
/// enforcing the Zero-Duplication Barrier (`check_executions[v] <= 1`) and
/// producing both `PreSpecZir` and [`ResidualZir`].
pub fn compile_unit_interleaved(
    file: FileId,
    source: &str,
    interner: &mut Interner,
    limits: StageLimits,
) -> Result<StagedUnit, StageError> {
    let parsed = parse_module(file, source, interner);
    let prelude = standard_prelude_with_collections(interner);
    let mut resolved = resolve_unit(&parsed.arena, &parsed.top_decls, interner, &prelude);
    let built = build_unit_compile_dag(&parsed.arena, &parsed.top_decls, &resolved, interner);

    let mut env = TypeEnv::new(&resolved, interner);
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner,
        source: Some(source),
    };
    seed_unit_headers(&mut env, &inputs, &parsed.top_decls);

    let mut active_pure_fns = PureFnTable {
        purity: built.pure_fns.purity.clone(),
        ..PureFnTable::default()
    };
    let mut barrier = PendingPeBarrier::new();
    for &(def_id, _) in &built.bind_defs {
        barrier.block_def(def_id);
    }
    let mut known = KnownFacts::new();
    known.fn_purity = built.pure_fns.purity.clone();
    let mut exec = InterleavedExecutor {
        inputs,
        env: &mut env,
        known,
        barrier,
        all_pure_fns: &built.pure_fns,
        active_pure_fns: &mut active_pure_fns,
        arm_parent_if: &built.arm_parent_if,
        if_join_nodes: &built.if_join_nodes,
        arm_narrowings: FastHashMap::default(),
        arm_results: FastHashMap::default(),
        limits,
        pe_cache: PeCache::new(),
    };

    let mut scheduler = PeBarrierScheduler::new(&built.dag);
    let metrics = scheduler.run(&built.dag, &mut exec);
    check_unit_overload_coherence(exec.env, &exec.inputs);
    let (known, pe_cache_hits, pe_cache_misses) =
        (exec.known, exec.pe_cache.hits, exec.pe_cache.misses);
    let typed = env.into_typed_unit();
    prune_resolved_builtin_method_errors(&parsed.arena, &typed, interner, &mut resolved);

    let can_elab = parsed.errors.is_empty()
        && resolved.errors.is_empty()
        && !typed.has_errors()
        && metrics.refused_cycles.is_empty();
    let folded = if can_elab {
        let zargs = &active_pure_fns.settled_zero_arg;
        elaborate_and_fold(&parsed, &resolved, &typed, &known, zargs, interner)?
    } else {
        ElabFoldOut::default()
    };

    Ok(StagedUnit {
        parsed,
        resolved,
        known,
        typed,
        metrics,
        elaborated: folded.elaborated,
        residual: folded.residual,
        pre_spec_hash: folded.pre_spec_hash,
        pe_cache_hits,
        pe_cache_misses,
    })
}

struct InterleavedExecutor<'a> {
    inputs: CheckInputs<'a>,
    env: &'a mut TypeEnv,
    known: KnownFacts,
    barrier: PendingPeBarrier,
    all_pure_fns: &'a PureFnTable,
    active_pure_fns: &'a mut PureFnTable,
    arm_parent_if: &'a FastHashMap<CompileNodeId, ExprId>,
    if_join_nodes: &'a FastHashMap<CompileNodeId, ExprId>,
    arm_narrowings: FastHashMap<CompileNodeId, Vec<(DefId, TypeId)>>,
    arm_results: FastHashMap<ExprId, Vec<TypeId>>,
    limits: StageLimits,
    pe_cache: PeCache,
}

impl DagExecutor for InterleavedExecutor<'_> {
    fn execute_check(&mut self, dag: &CompileDag, node_id: CompileNodeId) -> CheckOutcome {
        match dag.node(node_id).map(|n| &n.kind) {
            Some(CompileNodeKind::CheckDecl { decl, def }) => {
                if let Some(&if_expr) = self.if_join_nodes.get(&node_id) {
                    self.check_if_join_node(*decl, *def, if_expr)
                } else {
                    self.check_decl_node(*decl, *def)
                }
            }
            Some(CompileNodeKind::CheckExpr { decl, expr }) => {
                self.check_arm_node(node_id, *decl, *expr)
            }
            _ => CheckOutcome::SettledDynamic,
        }
    }

    fn execute_pe(&mut self, dag: &CompileDag, node_id: CompileNodeId) -> PeOutcome {
        match dag.node(node_id).map(|n| &n.kind) {
            Some(CompileNodeKind::CheckDecl { decl, def }) => self.eval_bind_pe(*decl, *def),
            Some(CompileNodeKind::GuardSelect {
                decl,
                if_expr,
                then_node,
                else_node,
            }) => self.eval_guard_pe(*decl, *if_expr, *then_node, *else_node),
            _ => PeOutcome::Residualized,
        }
    }
}

impl InterleavedExecutor<'_> {
    fn has_new_error(&self, diag_before: usize) -> bool {
        self.env.diags[diag_before..]
            .iter()
            .any(|dg| dg.severity == Severity::Error)
    }

    fn check_decl_node(&mut self, decl: DeclId, def: Option<DefId>) -> CheckOutcome {
        let Some(d) = self.inputs.ast.decl(decl) else {
            return CheckOutcome::SettledDynamic;
        };
        match d {
            Decl::Bind {
                targets, ty, value, ..
            } => check_top_bind_decl(
                self.env,
                &self.inputs,
                &self.known,
                &mut self.barrier,
                decl,
                def,
                targets,
                *ty,
                *value,
            ),
            Decl::Function { body, .. } | Decl::Method { body, .. } => {
                self.check_fn_body(decl, def, *body)
            }
            Decl::Struct { .. } => {
                let diag_before = self.env.diags.len();
                check_struct_defaults(self.env, &self.inputs, decl);
                if self.has_new_error(diag_before) {
                    CheckOutcome::Poisoned
                } else {
                    CheckOutcome::SettledDynamic
                }
            }
            Decl::Expr(e) | Decl::Push { value: e, .. } => self.check_top_expr(*e),
            _ => CheckOutcome::SettledDynamic,
        }
    }

    fn check_top_expr(&mut self, expr: ExprId) -> CheckOutcome {
        let diag_before = self.env.diags.len();
        let out = check_expr_frontier(
            self.env,
            &self.inputs,
            &self.known,
            &self.barrier,
            expr,
            CheckMode::Synth,
            FnContext::default(),
        );
        debug_assert!(!out.blocked);
        if self.has_new_error(diag_before) {
            CheckOutcome::Poisoned
        } else {
            CheckOutcome::SettledDynamic
        }
    }

    fn check_fn_body(&mut self, decl: DeclId, def: Option<DefId>, expr: ExprId) -> CheckOutcome {
        let diag_before = self.env.diags.len();
        let mark = self.env.begin_tx();
        let fn_ctx = bind_fn_params(self.env, &self.inputs, decl);
        let mode = fn_ctx.ret_ty.map_or(CheckMode::Synth, CheckMode::Check);
        let out = check_expr_frontier(
            self.env,
            &self.inputs,
            &self.known,
            &self.barrier,
            expr,
            mode,
            fn_ctx,
        );
        debug_assert!(!out.blocked);
        let body_ty = out.expr_ty.unwrap_or(self.env.arena.never);
        verify_fn_return(self.env, &self.inputs, decl, expr, body_ty, fn_ctx);
        self.env.rollback_branch_narrowings(mark);
        if self.has_new_error(diag_before) {
            CheckOutcome::Poisoned
        } else {
            self.mark_fn_checked(def);
            CheckOutcome::SettledDynamic
        }
    }

    fn check_arm_node(
        &mut self,
        node_id: CompileNodeId,
        decl: DeclId,
        expr: ExprId,
    ) -> CheckOutcome {
        let diag_before = self.env.diags.len();
        let mark = self.env.begin_tx();
        let fn_ctx = bind_fn_params(self.env, &self.inputs, decl);
        if let Some(narrowed) = self.arm_narrowings.get(&node_id) {
            for &(def_id, ty) in narrowed {
                self.env.set_narrowed(def_id, ty);
            }
        }
        let mode = fn_ctx.ret_ty.map_or(CheckMode::Synth, CheckMode::Check);
        let out = check_expr_frontier(
            self.env,
            &self.inputs,
            &self.known,
            &self.barrier,
            expr,
            mode,
            fn_ctx,
        );
        debug_assert!(!out.blocked);
        let arm_ty = out.expr_ty.unwrap_or(self.env.arena.never);
        if let Some(&if_expr) = self.arm_parent_if.get(&node_id) {
            self.arm_results.entry(if_expr).or_default().push(arm_ty);
        }
        self.env.rollback_branch_narrowings(mark);
        if self.has_new_error(diag_before) {
            CheckOutcome::Poisoned
        } else {
            CheckOutcome::SettledDynamic
        }
    }

    fn check_if_join_node(
        &mut self,
        decl: DeclId,
        def: Option<DefId>,
        if_expr: ExprId,
    ) -> CheckOutcome {
        let diag_before = self.env.diags.len();
        let tys = self.arm_results.remove(&if_expr).unwrap_or_default();
        let joined = if tys.is_empty() {
            self.env.arena.unit
        } else {
            self.env.arena.union(tys)
        };
        self.env.set_expr_type(if_expr, joined);
        let fn_ctx = fn_return_ctx(self.env, &self.inputs, decl);
        verify_fn_return(self.env, &self.inputs, decl, if_expr, joined, fn_ctx);
        if self.has_new_error(diag_before) {
            CheckOutcome::Poisoned
        } else {
            self.mark_fn_checked(def);
            CheckOutcome::SettledDynamic
        }
    }

    fn mark_fn_checked(&mut self, def: Option<DefId>) {
        if let Some(d) = def
            && let Some(entry) = self.all_pure_fns.funcs.get(&d).cloned()
        {
            let is_zero_arg = entry.1.is_empty();
            let body = entry.2;
            self.active_pure_fns.funcs.insert(d, entry);
            if is_zero_arg && let PeEvalOutcome::Evaluated(val) = self.eval_cached(body) {
                self.active_pure_fns.settled_zero_arg.insert(d, val);
            }
        }
    }

    fn eval_bind_pe(&mut self, decl: DeclId, def: Option<DefId>) -> PeOutcome {
        let Some(Decl::Bind { value, .. }) = self.inputs.ast.decl(decl) else {
            return PeOutcome::Residualized;
        };
        let outcome = self.eval_cached(*value);
        if let Some(d) = def {
            self.barrier.unblock_def(d);
        }
        match outcome {
            PeEvalOutcome::Evaluated(val) => {
                self.known.const_exprs.insert(value.0, val.clone());
                if let Some(d) = def {
                    self.known.const_defs.insert(d, val.clone());
                    let cty = const_val_to_type(&mut self.env.arena, &val);
                    self.env.set_def_type(d, cty);
                }
                PeOutcome::Evaluated(val)
            }
            PeEvalOutcome::Residualized { .. } => PeOutcome::Residualized,
        }
    }

    fn eval_guard_pe(
        &mut self,
        decl: DeclId,
        if_expr: ExprId,
        then_node: Option<CompileNodeId>,
        else_node: Option<CompileNodeId>,
    ) -> PeOutcome {
        let diag_before = self.env.diags.len();
        let mark = self.env.begin_tx();
        let _ = bind_fn_params(self.env, &self.inputs, decl);
        let decision =
            check_guard_frontier(self.env, &self.inputs, &self.known, &self.barrier, if_expr);
        if let Some(Expr::If { cond, .. }) = self.inputs.ast.expr(if_expr)
            && let Some(&cty) = self.env.expr_types.get(cond.0)
        {
            let atoms = extract_atoms(&mut self.env.arena, cty);
            if atoms != self.env.arena.never {
                self.arm_results.entry(if_expr).or_default().push(atoms);
            }
        }
        self.env.rollback_branch_narrowings(mark);
        if self.has_new_error(diag_before) {
            return PeOutcome::Poisoned;
        }
        if matches!(decision, GuardDecision::BothLive { .. })
            && let Some(Expr::If { cond, .. }) = self.inputs.ast.expr(if_expr)
            && let PeEvalOutcome::Evaluated(ConstVal::Bool(b)) = self.eval_cached(*cond)
        {
            self.known.const_exprs.insert(cond.0, ConstVal::Bool(b));
            let cty = self.env.arena.bool_lit(b);
            self.env.set_expr_type(*cond, cty);
            if !b && else_node.is_none() {
                self.arm_results
                    .entry(if_expr)
                    .or_default()
                    .push(self.env.arena.unit);
            }
            return PeOutcome::PrunedArms {
                value: ConstVal::Bool(b),
                pruned: if b { else_node } else { then_node }.into_iter().collect(),
            };
        }
        self.apply_guard_decision(if_expr, then_node, else_node, decision)
    }

    fn apply_guard_decision(
        &mut self,
        if_expr: ExprId,
        then_node: Option<CompileNodeId>,
        else_node: Option<CompileNodeId>,
        decision: GuardDecision,
    ) -> PeOutcome {
        match decision {
            GuardDecision::TakeThen { .. } => PeOutcome::PrunedArms {
                value: ConstVal::Bool(true),
                pruned: else_node.into_iter().collect(),
            },
            GuardDecision::TakeElse { .. } => {
                if else_node.is_none() {
                    self.arm_results
                        .entry(if_expr)
                        .or_default()
                        .push(self.env.arena.unit);
                }
                PeOutcome::PrunedArms {
                    value: ConstVal::Bool(false),
                    pruned: then_node.into_iter().collect(),
                }
            }
            GuardDecision::BothLive {
                then_narrowed,
                else_narrowed,
                ..
            } => {
                if let Some(tn) = then_node {
                    self.arm_narrowings.insert(tn, then_narrowed);
                }
                if let Some(en) = else_node {
                    self.arm_narrowings.insert(en, else_narrowed);
                } else {
                    self.arm_results
                        .entry(if_expr)
                        .or_default()
                        .push(self.env.arena.unit);
                }
                PeOutcome::Residualized
            }
            GuardDecision::Blocked { .. } => PeOutcome::Poisoned,
        }
    }

    fn eval_cached(&mut self, expr: ExprId) -> PeEvalOutcome {
        let mut refs = Vec::new();
        collect_expr_def_refs(self.inputs.ast, self.inputs.resolved, expr, &mut refs);
        refs.sort_unstable();
        refs.dedup();
        let deps: Vec<(DefId, &ConstVal)> = refs
            .iter()
            .filter_map(|&d| self.known.const_defs.get(&d).map(|v| (d, v)))
            .collect();
        let key = PeCache::key_for_expr(expr, &deps);
        if let Some(cached) = self.pe_cache.get(&key) {
            return cached;
        }
        let outcome = eval_r1_expr(
            self.inputs.ast,
            self.inputs.resolved,
            self.inputs.interner,
            expr,
            &self.known.const_defs,
            self.active_pure_fns,
            self.limits,
        );
        self.pe_cache.insert(key, outcome.clone());
        outcome
    }
}
