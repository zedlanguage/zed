//! PE binding evaluation, `GuardSelect` static pruning, and inherited
//! narrowing propagation methods for [`InterleavedExecutor`].

use zed_check::arrow_names::{
    bind_param_shape, check_param_default_shape, set_expected_param_default_shape,
};
use zed_check::cone::{
    GuardDecision, KnownFacts, PendingPeBarrier, check_expr_frontier, check_guard_frontier,
    const_val_to_type,
};
use zed_check::failure::{CheckExpectation, check_subtype_with_repairs};
use zed_check::where_refine::bind_param_refinement;
use zed_check::{
    CheckInputs, CheckMode, FnContext, TypeEnv, TypedUnit, has_explicit_loose_atoms,
    resolve_named_receiver_ty,
};
use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_syntax::ParseOutput;
use zed_syntax::ast::{Decl, DeclId, Expr, ExprId};
use zed_types::{TypeId, extract_atoms, without_atoms};
use zed_zir::ConstVal;

use crate::dag::{CompileDag, CompileNodeId, CycleWitness};
use crate::dag_build::BuiltUnitDag;
use crate::eval_r1::{PeEvalOutcome, PureFnTable};
use crate::pe_barrier::PeOutcome;
use crate::pipeline::InterleavedExecutor;
use crate::rec_effects::{RecEffectsTable, reverify_rec_effects_against_zir};
use crate::spec::{SpecConfig, SpecializedUnit, specialize_unit_with_config};
use crate::stage_guard::{
    apply_guard_decision, compute_guard_feeders, emit_blocked_check_diag, eval_cached_expr,
    limit_err_from_reason,
};
use crate::unit_env::{ElabFoldOut, bind_fn_params, elaborate_and_fold};
use crate::{StageError, StageLimits};

fn check_single_param_default(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    known: &KnownFacts,
    barrier: &PendingPeBarrier,
    p: &zed_syntax::ast::Param,
    pty: zed_types::TypeId,
    def_ctx: FnContext,
) -> bool {
    let Some(def_expr) = p.default else {
        return false;
    };
    if env.expr_types.get(def_expr.0).is_some() {
        return false;
    }
    let out = check_expr_frontier(
        env,
        inputs,
        known,
        barrier,
        def_expr,
        CheckMode::Check(pty),
        def_ctx,
    );
    let Some(dty) = out.expr_ty.filter(|_| !out.blocked) else {
        emit_blocked_check_diag(env, inputs, def_expr);
        return true;
    };
    let dspan = inputs.ast.expr_span(def_expr).unwrap_or(p.span);
    let _ = check_subtype_with_repairs(
        env,
        inputs.interner,
        inputs.source,
        dty,
        CheckExpectation {
            expected: pty,
            expr_id: Some(def_expr),
            span: dspan,
            annot_span: p.ty.and_then(|t| inputs.ast.type_span(t)),
            context: "default parameter value mismatch",
            is_return: false,
        },
    );
    false
}

/// Binds callable parameters left-to-right and typechecks any unchecked
/// parameter default expressions in declaration order with `this_ty` and
/// preceding parameters in scope (`R9-04c/A8`). Blocked defaults record a
/// diagnostic in `env.diags` so callers poison cleanly via `has_new_error`.
pub(crate) fn bind_and_check_fn_params(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    known: &KnownFacts,
    barrier: &PendingPeBarrier,
    decl_id: DeclId,
) -> FnContext {
    let id = crate::ast_walk::unwrap_decl_id(inputs.ast, decl_id);
    let (params, ret_ty, this_ty) = match inputs.ast.decl(id) {
        Some(Decl::Function { params, ret_ty, .. }) => (params.as_slice(), *ret_ty, None),
        Some(Decl::Method {
            receiver,
            params,
            ret_ty,
            ..
        }) => (
            params.as_slice(),
            *ret_ty,
            Some(resolve_named_receiver_ty(env, inputs, *receiver)),
        ),
        _ => return FnContext::default(),
    };
    let span = inputs
        .ast
        .decl_span(id)
        .unwrap_or_else(zed_span::Span::synthetic);
    let fn_def = inputs.resolved.decl_def(id);
    env.set_active_fn_def(fn_def);
    let sig = fn_def.and_then(|d| env.fn_sigs.get(&d).cloned());
    let offset = usize::from(this_ty.is_some());
    let def_ctx = FnContext {
        this_ty,
        ..FnContext::default()
    };
    for (i, p) in params.iter().enumerate() {
        let pty = sig
            .as_ref()
            .and_then(|s| s.params.get(i + offset).map(|ps| ps.ty))
            .unwrap_or(env.arena.any);
        if let Some(def_expr) = p.default {
            set_expected_param_default_shape(env, fn_def, i + offset, def_expr);
        }
        let blocked = check_single_param_default(env, inputs, known, barrier, p, pty, def_ctx);
        if !blocked && let Some(def_expr) = p.default {
            let dspan = inputs.ast.expr_span(def_expr).unwrap_or(p.span);
            let aspan = p.ty.and_then(|t| inputs.ast.type_span(t));
            check_param_default_shape(env, inputs, fn_def, i + offset, def_expr, dspan, aspan);
        }
        if let Some(pdef) = env.binder_def(p.name, p.span) {
            env.set_def_type(pdef, pty);
            env.bind_scope_sym(p.name, pdef);
            bind_param_refinement(env, fn_def, i + offset, pdef);
            bind_param_shape(env, fn_def, i + offset, pdef);
        }
    }
    let declared_ret = ret_ty.and_then(|tid| {
        sig.as_ref()
            .map(|s| (s.ret_ty, inputs.ast.type_span(tid).unwrap_or(span)))
    });
    FnContext {
        ret_ty: declared_ret.map(|(t, _)| t),
        ret_span: declared_ret.map(|(_, s)| s),
        this_ty,
    }
}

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
        match elaborate_and_fold(
            parsed,
            resolved,
            typed,
            known,
            pruned_if_arms,
            settled_zero_arg,
            limits,
            interner,
        ) {
            Ok(out) => out,
            Err(StageError::Elab(zed_check::elab::ElabError::AmbientStdioCapability {
                name,
                span,
            })) => {
                let mut doc = zed_diag::DiagDoc::error(
                    "E_CAP_UNGRANTED",
                    span,
                    format!(
                        "ambient stdio call `{name}(...)` requires an explicit capability port"
                    ),
                );
                doc.notes.push(
                    "replace ambient stdio with an explicit port push such as `m.stdout <- ...;` or `m.stderr <- ...;`".to_owned(),
                );
                typed.diags.push(doc);
                ElabFoldOut::default()
            }
            Err(err) => return Err(err),
        }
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

pub(crate) fn reject_top_wildcard_atom(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ty: TypeId,
    value: ExprId,
    span: zed_span::Span,
) {
    if !has_explicit_loose_atoms(&env.arena, ty) {
        return;
    }
    let non_atom = without_atoms(&mut env.arena, ty);
    let vspan = inputs.ast.expr_span(value).unwrap_or(span);
    let exp = CheckExpectation {
        expected: non_atom,
        expr_id: Some(value),
        span: vspan,
        annot_span: None,
        context: "unhandled failure discarded by top-level wildcard binding",
        is_return: false,
    };
    let _ = check_subtype_with_repairs(env, inputs.interner, inputs.source, ty, exp);
}

/// Binds a user facet declaration `name: Facet(E, V) = Facet(...)` to its
/// declared type without typing or running its value (`design/04-04 §2.2`).
pub(crate) fn try_settle_user_facet_decl(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    barrier: &mut zed_check::cone::PendingPeBarrier,
    ty_ast: Option<zed_syntax::ast::TypeId>,
    (targets, def, value, expected, span): (
        &[zed_syntax::ast::BindTarget],
        Option<DefId>,
        ExprId,
        Option<TypeId>,
        zed_span::Span,
    ),
) -> Option<crate::pe_barrier::CheckOutcome> {
    if !ty_ast.is_some_and(|t| zed_check::facet_wire::is_facet_type(inputs.ast, t, inputs.interner))
    {
        return None;
    }
    let ty = expected.unwrap_or(env.arena.any);
    for d in crate::unit_env::bind_top_targets(env, inputs, targets, def, value, ty, span) {
        barrier.unblock_def(d);
    }
    Some(crate::pe_barrier::CheckOutcome::SettledDynamic)
}
