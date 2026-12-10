//! End-to-end interleaved `Check <-> PE` compilation driver (`compile_unit_interleaved`)
//! wiring `zed-check::cone`, [`CompileDag`], [`PeBarrierScheduler`], `eval_r1`,
//! `PreSpecZir` elaboration, and [`crate::ResidualZir`] folding.

#![forbid(unsafe_code)]

pub(crate) mod queries;
pub(crate) mod settle;

use zed_check::cone::{KnownFacts, PendingPeBarrier, check_expr_frontier};
use zed_check::{
    CheckInputs, CheckMode, FnContext, IntrinsicCheckConfig, TypeEnv, TypedUnit,
    check_struct_defaults, check_top_level_indexed_defs_unit, run_unit_post_checks,
};
use zed_diag::Severity;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_syntax::ParseOutput;
use zed_syntax::ast::{Decl, DeclId, ExprId};
use zed_types::TypeId;

pub use crate::StagedUnit;
use crate::dag::{CompileDag, CompileNodeId, CompileNodeKind};
use crate::dag_build::{BuiltUnitDag, IfJoinInfo, build_unit_compile_dag};
use crate::eval_r1::{PeCache, PeEvalOutcome, PureFnTable};
pub use crate::intrinsics_stage::compile_unit_interleaved;
use crate::pe_barrier::{CheckOutcome, DagExecutor, PeBarrierScheduler, PeOutcome};
use crate::pipeline_pe::bind_and_check_fn_params;
use crate::rec_effects::{
    RecEffectsTable, enforce_verified_rec_effects, publish_rec_effects_from_typed,
};
use crate::stage_guard::{check_stage_limit_errors, emit_blocked_check_diag};
use crate::unit_env::{
    check_top_bind_decl, finalize_staged_if_join_blocks, fn_return_ctx, seed_unit_headers,
    verify_fn_return,
};
use crate::unit_env_prune::prune_resolved_builtin_method_errors;
use crate::{StageError, StageLimits};

/// Optional post-check hook invoked after frontend contract checks and before ZIR elaboration.
pub type PostCheckHook<'a> =
    &'a mut dyn FnMut(&ParseOutput, &ResolvedUnit, &mut TypedUnit, &Interner);

/// Runs the interleaved `Check <-> PE` compilation DAG and residual ZIR builder
/// over an already-parsed and already-resolved unit with explicit intrinsic config.
pub(crate) fn compile_parsed_unit_with_intrinsics(
    parsed: ParseOutput,
    mut resolved: ResolvedUnit,
    source: Option<&str>,
    (intrinsic_cfg, limits, settle_production): (IntrinsicCheckConfig, StageLimits, bool),
    interner: &mut Interner,
    post_check_hook: Option<PostCheckHook<'_>>,
) -> Result<StagedUnit, StageError> {
    let mut built = build_unit_compile_dag(&parsed.arena, &parsed.top_decls, &resolved, interner);
    let mut active_pure_fns = PureFnTable {
        purity: built.pure_fns.purity.clone(),
        ..PureFnTable::default()
    };
    let (mut typed, dag_out) = run_interleaved_dag(
        &built,
        &parsed,
        &resolved,
        source,
        intrinsic_cfg,
        interner,
        &mut active_pure_fns,
        limits,
    )?;
    if settle_production {
        queries::audit(
            &parsed,
            &resolved,
            &mut typed,
            interner,
            &dag_out.pruned_dead_exprs,
        );
    }
    let mut rec_effects = finalize_unit_effects(
        &parsed,
        &mut resolved,
        source,
        interner,
        &dag_out.pruned_dead_exprs,
        &mut built.dag,
        &mut typed,
    );
    if let Some(hook) = post_check_hook {
        hook(&parsed, &resolved, &mut typed, interner);
    }
    let (folded, spec, spec_dedup) = settle::specialize(
        (&parsed, &resolved, &mut typed),
        &dag_out,
        &active_pure_fns,
        &mut built,
        &mut rec_effects,
        interner,
        limits,
    )?;
    let unit = StagedUnit {
        staging: Default::default(),
        parsed,
        resolved,
        known: dag_out.known,
        typed,
        metrics: dag_out.metrics,
        elaborated: folded.elaborated,
        residual: folded.residual,
        pre_spec_hash: folded.pre_spec_hash,
        pe_cache_hits: dag_out.pe_cache_hits,
        pe_cache_misses: dag_out.pe_cache_misses,
        rec_effects,
        spec,
        spec_dedup,
    };
    if settle_production {
        settle::finish(unit, interner, limits)
    } else {
        Ok(unit)
    }
}

fn finalize_unit_effects(
    parsed: &ParseOutput,
    resolved: &mut ResolvedUnit,
    source: Option<&str>,
    interner: &mut Interner,
    pruned_dead_exprs: &[ExprId],
    dag: &mut CompileDag,
    typed: &mut TypedUnit,
) -> RecEffectsTable {
    let (ast, decls) = (&parsed.arena, parsed.top_decls.as_slice());
    zed_check::contracts::check_contracts(typed, ast, decls, resolved, interner, source);
    check_top_level_indexed_defs_unit(typed, ast, decls, resolved, interner, source);
    zed_check::ffi::wire::wire_check_unit_ffi(typed, ast, decls, interner);
    prune_resolved_builtin_method_errors(
        &parsed.arena,
        typed,
        interner,
        pruned_dead_exprs,
        resolved,
    );
    zed_check::facet_wire::check_typed_unit_facets(typed, ast, decls, resolved, interner);
    zed_check::theories_wire::check_unit_theories(typed, ast, decls, resolved, interner);
    let rec_effects = publish_rec_effects_from_typed(
        &parsed.arena,
        &parsed.top_decls,
        resolved,
        typed,
        interner,
        dag,
    );
    enforce_verified_rec_effects(typed, &rec_effects, interner);
    rec_effects
}

struct InterleavedDagOut {
    metrics: crate::ScheduleMetrics,
    known: KnownFacts,
    pruned_if_arms: FastHashMap<ExprId, bool>,
    pruned_dead_exprs: Vec<ExprId>,
    pe_cache_hits: usize,
    pe_cache_misses: usize,
}

#[expect(
    clippy::too_many_arguments,
    reason = "interleaved DAG runner threads unit inputs and intrinsic authority config"
)]
fn run_interleaved_dag(
    built: &BuiltUnitDag,
    parsed: &ParseOutput,
    resolved: &ResolvedUnit,
    source: Option<&str>,
    intrinsic_cfg: IntrinsicCheckConfig,
    interner: &mut Interner,
    active_pure_fns: &mut PureFnTable,
    limits: StageLimits,
) -> Result<(TypedUnit, InterleavedDagOut), StageError> {
    let mut env = TypeEnv::new(resolved, interner);
    env.intrinsic_config = intrinsic_cfg;
    let fuel_exhaust_sym = interner.intern("fuelExhausted");
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved,
        interner,
        source,
    };
    seed_unit_headers(&mut env, &inputs, &parsed.top_decls);
    zed_check::contracts::refine_signatures(&mut env, &inputs, &parsed.top_decls);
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
        active_pure_fns,
        arm_parent_if: &built.arm_parent_if,
        if_join_nodes: &built.if_join_nodes,
        guard_prune_subtrees: &built.guard_prune_subtrees,
        arm_narrowings: FastHashMap::default(),
        arm_results: FastHashMap::default(),
        pruned_if_arms: FastHashMap::default(),
        pruned_dead_exprs: Vec::new(),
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
    run_unit_post_checks(exec.env, &exec.inputs, &parsed.top_decls, fuel_exhaust_sym);
    zed_check::block_check::finalize_staged_unit_uniform_blocks(
        exec.env,
        &exec.inputs,
        &parsed.top_decls,
    );
    let out = InterleavedDagOut {
        metrics,
        known: exec.known,
        pruned_if_arms: exec.pruned_if_arms,
        pruned_dead_exprs: exec.pruned_dead_exprs,
        pe_cache_hits: exec.pe_cache.hits,
        pe_cache_misses: exec.pe_cache.misses,
    };
    zed_check::codec::check_staged_port_views(
        &mut env,
        &parsed.arena,
        &parsed.top_decls,
        resolved,
        interner,
    );
    Ok((env.into_typed_unit(), out))
}

pub(crate) struct InterleavedExecutor<'a> {
    pub(crate) inputs: CheckInputs<'a>,
    pub(crate) env: &'a mut TypeEnv,
    pub(crate) known: KnownFacts,
    pub(crate) barrier: PendingPeBarrier,
    pub(crate) all_pure_fns: &'a PureFnTable,
    pub(crate) active_pure_fns: &'a mut PureFnTable,
    pub(crate) arm_parent_if: &'a FastHashMap<CompileNodeId, ExprId>,
    pub(crate) if_join_nodes: &'a FastHashMap<CompileNodeId, IfJoinInfo>,
    pub(crate) guard_prune_subtrees: &'a FastHashMap<CompileNodeId, Vec<CompileNodeId>>,
    pub(crate) arm_narrowings: FastHashMap<CompileNodeId, Vec<(DefId, TypeId)>>,
    pub(crate) arm_results: FastHashMap<ExprId, Vec<TypeId>>,
    pub(crate) pruned_if_arms: FastHashMap<ExprId, bool>,
    pub(crate) pruned_dead_exprs: Vec<ExprId>,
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
                if let Some(info) = self.if_join_nodes.get(&node_id) {
                    self.check_if_join_node(node_id, *decl, *def, info)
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
            }) => self.eval_guard_pe(node_id, *decl, *if_expr, *then_node, *else_node),
            Some(CompileNodeKind::PeSpecialize { .. }) => {
                PeOutcome::Evaluated(zed_zir::ConstVal::Unit)
            }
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

    pub(crate) fn has_new_error(&self, diag_before: usize) -> bool {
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
        let (diag_before, mark) = (self.env.diags.len(), self.env.begin_tx());
        let fn_ctx =
            bind_and_check_fn_params(self.env, &self.inputs, &self.known, &self.barrier, decl);
        zed_check::arrow_names::set_expected_fn_ret_shape(self.env, def, expr);
        let out = check_expr_frontier(
            self.env,
            &self.inputs,
            &self.known,
            &self.barrier,
            expr,
            fn_ctx.ret_ty.map_or(CheckMode::Synth, CheckMode::Check),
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
        let (diag_before, mark) = (self.env.diags.len(), self.env.begin_tx());
        let fn_ctx =
            bind_and_check_fn_params(self.env, &self.inputs, &self.known, &self.barrier, decl);
        if let Some(narrowed) = self.arm_narrowings.get(&node_id) {
            for &(def_id, ty) in narrowed {
                self.env.set_narrowed(def_id, ty);
            }
        }
        let out = check_expr_frontier(
            self.env,
            &self.inputs,
            &self.known,
            &self.barrier,
            expr,
            fn_ctx.ret_ty.map_or(CheckMode::Synth, CheckMode::Check),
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
        node_id: CompileNodeId,
        decl: DeclId,
        def: Option<DefId>,
        info: &IfJoinInfo,
    ) -> CheckOutcome {
        let diag_before = self.env.diags.len();
        let tys = self.arm_results.remove(&info.if_expr).unwrap_or_default();
        let joined = if tys.is_empty() {
            self.env.arena.unit
        } else {
            self.env.arena.union(tys)
        };
        finalize_staged_if_join_blocks(self.env, &self.inputs, info, joined, &self.pruned_if_arms);
        if !info.is_root {
            if let Some(&parent_if) = self.arm_parent_if.get(&node_id) {
                self.arm_results.entry(parent_if).or_default().push(joined);
            }
            return CheckOutcome::SettledDynamic;
        }
        let fn_ctx = fn_return_ctx(self.env, &self.inputs, decl);
        verify_fn_return(self.env, &self.inputs, decl, info.if_expr, joined, fn_ctx);
        if self.has_new_error(diag_before) {
            return CheckOutcome::Poisoned;
        }
        self.mark_fn_checked(def);
        CheckOutcome::SettledDynamic
    }

    fn mark_fn_checked(&mut self, def: Option<DefId>) {
        if let Some(d) = def
            && let Some(entry) = self.all_pure_fns.funcs.get(&d).cloned()
        {
            let (is_zero_arg, body) = (entry.1.is_empty(), entry.2);
            self.active_pure_fns.funcs.insert(d, entry);
            if is_zero_arg && let PeEvalOutcome::Evaluated(val) = self.eval_cached(body) {
                self.active_pure_fns.settled_zero_arg.insert(d, val);
            }
        }
    }
}
