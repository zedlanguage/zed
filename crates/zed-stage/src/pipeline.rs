//! End-to-end interleaved `Check <-> PE` compilation driver (`compile_unit_interleaved`)
//! wiring `zed-check::cone`, [`CompileDag`], [`PeBarrierScheduler`], `eval_r1`,
//! `PreSpecZir` elaboration, and [`crate::ResidualZir`] folding.

use zed_check::cone::{
    GuardDecision, KnownFacts, PendingPeBarrier, check_expr_frontier, check_guard_frontier,
    const_val_to_type,
};
use zed_check::{
    CheckInputs, CheckMode, FnContext, TypeEnv, check_struct_defaults,
    check_unit_overload_coherence, standard_prelude_with_collections,
};
use zed_diag::Severity;
use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::{DefId, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{Decl, DeclId, Expr, ExprId};
use zed_syntax::parse_module;
use zed_types::{TypeId, extract_atoms};
use zed_zir::ConstVal;

pub use crate::StagedUnit;
use crate::dag::{CompileDag, CompileNodeId, CompileNodeKind};
use crate::dag_build::build_unit_compile_dag;
use crate::eval_r1::{PeCache, PeEvalOutcome, PureFnTable};
use crate::pe_barrier::{CheckOutcome, DagExecutor, PeBarrierScheduler, PeOutcome};
use crate::stage_guard::{
    apply_guard_decision, check_stage_limit_errors, compute_guard_feeders, emit_blocked_check_diag,
    eval_cached_expr, limit_err_from_reason,
};
use crate::unit_env::{
    ElabFoldOut, bind_fn_params, check_top_bind_decl, elaborate_and_fold, fn_return_ctx,
    prune_resolved_builtin_method_errors, seed_unit_headers, verify_fn_return,
};
use crate::{StageError, StageLimits};

/// Compiles `source` through the interleaved `Check <-> PE` compilation DAG,
/// enforcing the Zero-Duplication Barrier (`check_executions[v] <= 1`) and
/// producing both `PreSpecZir` and [`crate::ResidualZir`].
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
    let (metrics, known, pe_cache_hits, pe_cache_misses) =
        run_interleaved_dag(&built, inputs, &mut env, &mut active_pure_fns, limits)?;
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

fn run_interleaved_dag(
    built: &crate::dag_build::BuiltUnitDag,
    inputs: CheckInputs<'_>,
    env: &mut TypeEnv,
    active_pure_fns: &mut PureFnTable,
    limits: StageLimits,
) -> Result<(crate::ScheduleMetrics, KnownFacts, usize, usize), StageError> {
    let mut barrier = PendingPeBarrier::new();
    for &(def_id, _) in &built.bind_defs {
        barrier.block_def(def_id);
    }
    let mut known = KnownFacts::new();
    known.fn_purity = built.pure_fns.purity.clone();
    let mut exec = InterleavedExecutor {
        inputs,
        env,
        known,
        barrier,
        all_pure_fns: &built.pure_fns,
        active_pure_fns,
        arm_parent_if: &built.arm_parent_if,
        if_join_nodes: &built.if_join_nodes,
        arm_narrowings: FastHashMap::default(),
        arm_results: FastHashMap::default(),
        limits,
        pe_cache: PeCache::new(),
        limit_error: None,
        deferred_limit_errors: Vec::new(),
        errored_nodes: FastHashSet::default(),
        guard_feeders: None,
    };
    let mut scheduler = PeBarrierScheduler::new(&built.dag);
    let metrics = scheduler.run(&built.dag, &mut exec);
    check_stage_limit_errors(
        &built.dag,
        exec.limit_error,
        exec.deferred_limit_errors,
        &exec.errored_nodes,
    )?;
    check_unit_overload_coherence(exec.env, &exec.inputs);
    Ok((
        metrics,
        exec.known,
        exec.pe_cache.hits,
        exec.pe_cache.misses,
    ))
}

pub(crate) struct InterleavedExecutor<'a> {
    pub(crate) inputs: CheckInputs<'a>,
    pub(crate) env: &'a mut TypeEnv,
    pub(crate) known: KnownFacts,
    pub(crate) barrier: PendingPeBarrier,
    pub(crate) all_pure_fns: &'a PureFnTable,
    pub(crate) active_pure_fns: &'a mut PureFnTable,
    pub(crate) arm_parent_if: &'a FastHashMap<CompileNodeId, ExprId>,
    pub(crate) if_join_nodes: &'a FastHashMap<CompileNodeId, ExprId>,
    pub(crate) arm_narrowings: FastHashMap<CompileNodeId, Vec<(DefId, TypeId)>>,
    pub(crate) arm_results: FastHashMap<ExprId, Vec<TypeId>>,
    pub(crate) limits: StageLimits,
    pub(crate) pe_cache: PeCache,
    pub(crate) limit_error: Option<StageError>,
    pub(crate) deferred_limit_errors: Vec<(CompileNodeId, StageError)>,
    pub(crate) errored_nodes: FastHashSet<CompileNodeId>,
    pub(crate) guard_feeders: Option<Vec<bool>>,
}

impl DagExecutor for InterleavedExecutor<'_> {
    fn execute_check(&mut self, dag: &CompileDag, node_id: CompileNodeId) -> CheckOutcome {
        let out = match dag.node(node_id).map(|n| &n.kind) {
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
        };
        if matches!(out, CheckOutcome::Poisoned) {
            self.errored_nodes.insert(node_id);
        }
        out
    }

    fn execute_pe(&mut self, dag: &CompileDag, node_id: CompileNodeId) -> PeOutcome {
        let out = match dag.node(node_id).map(|n| &n.kind) {
            Some(CompileNodeKind::CheckDecl { decl, def }) => {
                self.eval_bind_pe(dag, node_id, *decl, *def)
            }
            Some(CompileNodeKind::GuardSelect {
                decl,
                if_expr,
                then_node,
                else_node,
            }) => self.eval_guard_pe(*decl, *if_expr, *then_node, *else_node),
            _ => PeOutcome::Residualized,
        };
        if matches!(out, PeOutcome::Poisoned) {
            self.errored_nodes.insert(node_id);
        }
        out
    }
}

impl InterleavedExecutor<'_> {
    pub(crate) fn record_limit_error(&mut self, err: StageError) {
        if self.limit_error.is_none() {
            self.limit_error = Some(err);
        }
    }

    fn has_new_error(&self, diag_before: usize) -> bool {
        self.env.diags[diag_before..]
            .iter()
            .any(|dg| dg.severity == Severity::Error)
    }

    pub(crate) fn check_decl_node(&mut self, decl: DeclId, def: Option<DefId>) -> CheckOutcome {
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

    pub(crate) fn check_top_expr(&mut self, expr: ExprId) -> CheckOutcome {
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
        if out.blocked || out.expr_ty.is_none() {
            emit_blocked_check_diag(self.env, &self.inputs, expr);
            return CheckOutcome::Poisoned;
        }
        if self.has_new_error(diag_before) {
            CheckOutcome::Poisoned
        } else {
            CheckOutcome::SettledDynamic
        }
    }

    pub(crate) fn check_fn_body(
        &mut self,
        decl: DeclId,
        def: Option<DefId>,
        expr: ExprId,
    ) -> CheckOutcome {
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
        let Some(body_ty) = out.expr_ty.filter(|_| !out.blocked) else {
            emit_blocked_check_diag(self.env, &self.inputs, expr);
            self.env.rollback_branch_narrowings(mark);
            return CheckOutcome::Poisoned;
        };
        verify_fn_return(self.env, &self.inputs, decl, expr, body_ty, fn_ctx);
        self.env.rollback_branch_narrowings(mark);
        if self.has_new_error(diag_before) {
            CheckOutcome::Poisoned
        } else {
            self.mark_fn_checked(def);
            CheckOutcome::SettledDynamic
        }
    }

    pub(crate) fn check_arm_node(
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
        let Some(arm_ty) = out.expr_ty.filter(|_| !out.blocked) else {
            emit_blocked_check_diag(self.env, &self.inputs, expr);
            self.env.rollback_branch_narrowings(mark);
            return CheckOutcome::Poisoned;
        };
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

    pub(crate) fn check_if_join_node(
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

    pub(crate) fn eval_bind_pe(
        &mut self,
        dag: &CompileDag,
        node_id: CompileNodeId,
        decl: DeclId,
        def: Option<DefId>,
    ) -> PeOutcome {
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
            PeEvalOutcome::Residualized { reason } => {
                if let Some(err) = limit_err_from_reason(reason, self.limits) {
                    let feeders = self
                        .guard_feeders
                        .get_or_insert_with(|| compute_guard_feeders(dag));
                    if feeders.get(node_id.index()).copied().unwrap_or(false) {
                        self.record_limit_error(err);
                        return PeOutcome::Poisoned;
                    }
                    self.deferred_limit_errors.push((node_id, err));
                }
                PeOutcome::Residualized
            }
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
        {
            match self.eval_cached(*cond) {
                PeEvalOutcome::Evaluated(ConstVal::Bool(b)) => {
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
                PeEvalOutcome::Residualized { reason } => {
                    if let Some(err) = limit_err_from_reason(reason, self.limits) {
                        self.record_limit_error(err);
                        return PeOutcome::Poisoned;
                    }
                }
                PeEvalOutcome::Evaluated(_) => {}
            }
        }
        apply_guard_decision(
            self.env,
            &self.inputs,
            &mut self.arm_narrowings,
            &mut self.arm_results,
            if_expr,
            then_node,
            else_node,
            decision,
        )
    }

    fn eval_cached(&mut self, expr: ExprId) -> PeEvalOutcome {
        eval_cached_expr(
            &self.inputs,
            &self.known,
            self.active_pure_fns,
            self.limits,
            &mut self.pe_cache,
            expr,
        )
    }
}
