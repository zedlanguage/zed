//! PE binding evaluation, `GuardSelect` static pruning, and inherited
//! narrowing propagation methods for [`InterleavedExecutor`].

use zed_check::TypedUnit;
use zed_check::cone::{GuardDecision, KnownFacts, check_guard_frontier, const_val_to_type};
use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_syntax::ParseOutput;
use zed_syntax::ast::{Decl, DeclId, Expr, ExprId};
use zed_types::extract_atoms;
use zed_zir::ConstVal;

use crate::dag::{CompileDag, CompileNodeId, CycleWitness};
use crate::dag_build::BuiltUnitDag;
use crate::eval_r1::{PeEvalOutcome, PureFnTable};
use crate::pe_barrier::PeOutcome;
use crate::pipeline::InterleavedExecutor;
use crate::rec_effects::{RecEffectsTable, reverify_rec_effects_against_zir};
use crate::spec::{SpecConfig, SpecializedUnit, specialize_unit_with_config};
use crate::stage_guard::{
    apply_guard_decision, compute_guard_feeders, eval_cached_expr, limit_err_from_reason,
};
use crate::unit_env::{ElabFoldOut, bind_fn_params, elaborate_and_fold};
use crate::{StageError, StageLimits};

#[expect(
    clippy::too_many_arguments,
    reason = "elaborate-and-verify helper threads parsed, resolved, typed, known, pruned arms, settled zero-arg, refused cycles, effects, limits, and interner"
)]
pub(crate) fn elaborate_and_verify_folded(
    parsed: &ParseOutput,
    resolved: &ResolvedUnit,
    typed: &mut TypedUnit,
    known: &KnownFacts,
    pruned_if_arms: &FastHashMap<ExprId, bool>,
    settled_zero_arg: &FastHashMap<DefId, ConstVal>,
    refused_cycles: &[CycleWitness],
    rec_effects: &mut RecEffectsTable,
    limits: StageLimits,
    interner: &mut Interner,
) -> Result<ElabFoldOut, StageError> {
    let can_elab = parsed.errors.is_empty()
        && resolved.errors.is_empty()
        && !typed.has_errors()
        && refused_cycles.is_empty();
    let mut folded = if can_elab {
        elaborate_and_fold(
            parsed,
            resolved,
            typed,
            known,
            pruned_if_arms,
            settled_zero_arg,
            limits,
            interner,
        )?
    } else {
        ElabFoldOut::default()
    };
    if let Some(elab) = folded.elaborated.as_ref()
        && reverify_rec_effects_against_zir(
            rec_effects,
            &elab.module,
            &elab.func_ids,
            typed,
            interner,
        ) > 0
        && typed.has_errors()
    {
        folded = ElabFoldOut::default();
    }
    Ok(folded)
}

#[expect(
    clippy::too_many_arguments,
    reason = "unit specialization wrapper threads parsed, resolved, typed, known, pure table, interner, built DAG, refused cycles, and limits"
)]
pub(crate) fn run_unit_specialization(
    parsed: &ParseOutput,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    known: &KnownFacts,
    pure_fns: &PureFnTable,
    interner: &Interner,
    built: &mut BuiltUnitDag,
    refused_cycles: &[CycleWitness],
    limits: StageLimits,
) -> SpecializedUnit {
    if !refused_cycles.is_empty() {
        return SpecializedUnit {
            self_ref_cycles: refused_cycles.to_vec(),
            ..SpecializedUnit::default()
        };
    }
    let config = SpecConfig {
        limits,
        ..SpecConfig::default()
    };
    specialize_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        resolved,
        typed,
        &known.const_defs,
        pure_fns,
        interner,
        &mut built.dag,
        Some(&built.def_sig_nodes),
        config,
    )
}

impl InterleavedExecutor<'_> {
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

    pub(crate) fn eval_guard_pe(
        &mut self,
        node_id: CompileNodeId,
        decl: DeclId,
        if_expr: ExprId,
        then_node: Option<CompileNodeId>,
        else_node: Option<CompileNodeId>,
    ) -> PeOutcome {
        let diag_before = self.env.diags.len();
        let mark = self.env.begin_tx();
        let _ = bind_fn_params(self.env, &self.inputs, decl);
        let inherited = self.arm_narrowings.get(&node_id).cloned();
        if let Some(narrowed) = inherited.as_deref() {
            for &(def_id, ty) in narrowed {
                self.env.set_narrowed(def_id, ty);
            }
        }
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
            && let Some(outcome) = self.try_eval_guard_const(if_expr, then_node, else_node)
        {
            return outcome;
        }
        let out = apply_guard_decision(
            self.env,
            &self.inputs,
            &mut self.arm_narrowings,
            &mut self.arm_results,
            if_expr,
            then_node,
            else_node,
            decision,
        );
        if let Some(base) = inherited {
            for arm in [then_node, else_node].into_iter().flatten() {
                if let Some(dst) = self.arm_narrowings.get_mut(&arm) {
                    let mut merged = base.clone();
                    merged.extend_from_slice(dst);
                    *dst = merged;
                }
            }
        }
        match out {
            PeOutcome::PrunedArms {
                value: ConstVal::Bool(b),
                pruned,
            } => self.finalize_guard_prune(if_expr, b, pruned),
            other => other,
        }
    }

    fn try_eval_guard_const(
        &mut self,
        if_expr: ExprId,
        then_node: Option<CompileNodeId>,
        else_node: Option<CompileNodeId>,
    ) -> Option<PeOutcome> {
        let Some(Expr::If { cond, .. }) = self.inputs.ast.expr(if_expr) else {
            return None;
        };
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
                let pruned = if b { else_node } else { then_node }.into_iter().collect();
                Some(self.finalize_guard_prune(if_expr, b, pruned))
            }
            PeEvalOutcome::Residualized { reason } => {
                if let Some(err) = limit_err_from_reason(reason, self.limits) {
                    self.record_limit_error(err);
                    return Some(PeOutcome::Poisoned);
                }
                None
            }
            PeEvalOutcome::Evaluated(_) => None,
        }
    }

    fn finalize_guard_prune(
        &mut self,
        if_expr: ExprId,
        take_then: bool,
        pruned: Vec<CompileNodeId>,
    ) -> PeOutcome {
        self.pruned_if_arms.insert(if_expr, take_then);
        if let Some(Expr::If {
            then_branch,
            else_branch,
            ..
        }) = self.inputs.ast.expr(if_expr)
            && let Some(dead) = if take_then {
                *else_branch
            } else {
                Some(*then_branch)
            }
        {
            self.pruned_dead_exprs.push(dead);
        }
        let mut expanded = Vec::with_capacity(pruned.len());
        for nid in pruned {
            if let Some(sub) = self.guard_prune_subtrees.get(&nid) {
                expanded.extend(sub.iter().copied());
            } else {
                expanded.push(nid);
            }
        }
        PeOutcome::PrunedArms {
            value: ConstVal::Bool(take_then),
            pruned: expanded,
        }
    }

    pub(crate) fn eval_cached(&mut self, expr: ExprId) -> PeEvalOutcome {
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
