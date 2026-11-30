//! Fail-closed stage limit propagation (`S4-03`), DAG reachability queries,
//! content-addressed PE memo lookup, and blocked-check diagnostics (`S4-09`).

use std::collections::VecDeque;

use zed_check::cone::{GuardDecision, KnownFacts};
use zed_check::{CheckInputs, TypeEnv};
use zed_diag::{DiagCode, DiagDoc};
use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::TypeId;
use zed_zir::ConstVal;

use crate::ast_walk::collect_expr_def_refs;
use crate::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind};
use crate::eval_r1::{PeCache, PeEvalOutcome, PureFnTable, ResidualReason, eval_r1_expr};
use crate::pe_barrier::PeOutcome;
use crate::{StageError, StageLimits};

/// Emits a hard error diagnostic when a check frontier remained blocked on an
/// unresolved compile-time PE dependency (fail-closed: never fall back to `never`).
pub(crate) fn emit_blocked_check_diag(env: &mut TypeEnv, inputs: &CheckInputs<'_>, expr: ExprId) {
    let span = inputs.ast.expr_span(expr).unwrap_or_else(Span::synthetic);
    env.push_diag(DiagDoc::error(
        DiagCode("E_STAGE_BLOCKED_CHECK"),
        span,
        "type check blocked on unresolved compile-time dependency",
    ));
}

/// Converts a resource-limit [`ResidualReason`] into its fail-closed [`StageError`].
#[must_use]
pub(crate) const fn limit_err_from_reason(
    reason: ResidualReason,
    limits: StageLimits,
) -> Option<StageError> {
    match reason {
        ResidualReason::WorkLimitExceeded => Some(StageError::WorkLimitExceeded {
            limit: limits.work_limit,
        }),
        ResidualReason::MemoryLimitExceeded => Some(StageError::MemoryLimitExceeded {
            limit: limits.mem_limit_bytes,
        }),
        ResidualReason::Impure
        | ResidualReason::NonStaticOperand
        | ResidualReason::RuntimeFailure => None,
    }
}

/// Computes in `O(V + E)` (reverse BFS) the boolean mask of nodes that reach
/// any `GuardSelect` node or `PeOutcome` edge along a non-empty outgoing path,
/// so a resource limit at any marked node could alter dead-arm pruning (`S4-03`).
#[must_use]
pub(crate) fn compute_guard_feeders(dag: &CompileDag) -> Vec<bool> {
    let n = dag.len();
    let mut feeds = vec![false; n];
    let mut q = VecDeque::new();
    for i in 0..n {
        let v = CompileNodeId(i as u32);
        let is_guard = dag
            .node(v)
            .is_some_and(|nd| matches!(nd.kind, CompileNodeKind::GuardSelect { .. }));
        for &(pred, kind) in dag.incoming(v) {
            if (is_guard || matches!(kind, EdgeKind::PeOutcome)) && !feeds[pred.index()] {
                feeds[pred.index()] = true;
                q.push_back(pred);
            }
        }
    }
    while let Some(u) = q.pop_front() {
        for &(pred, _) in dag.incoming(u) {
            if !feeds[pred.index()] {
                feeds[pred.index()] = true;
                q.push_back(pred);
            }
        }
    }
    feeds
}

/// Evaluates `expr` via `pe_cache` using settled `known` constants and
/// `active_pure_fns` under `limits`.
pub(crate) fn eval_cached_expr(
    inputs: &CheckInputs<'_>,
    known: &KnownFacts,
    active_pure_fns: &PureFnTable,
    limits: StageLimits,
    pe_cache: &mut PeCache,
    expr: ExprId,
) -> PeEvalOutcome {
    let mut refs = Vec::new();
    collect_expr_def_refs(inputs.ast, inputs.resolved, expr, &mut refs);
    refs.sort_unstable();
    refs.dedup();
    let deps: Vec<(DefId, &ConstVal)> = refs
        .iter()
        .filter_map(|&d| known.const_defs.get(&d).map(|v| (d, v)))
        .collect();
    let key = PeCache::key_for_expr(expr, &deps);
    if let Some(cached) = pe_cache.get(&key) {
        return cached;
    }
    let outcome = eval_r1_expr(
        inputs.ast,
        inputs.resolved,
        inputs.interner,
        expr,
        &known.const_defs,
        active_pure_fns,
        limits,
    );
    pe_cache.insert(key, outcome.clone());
    outcome
}

/// Checks in `O(V + E)` total whether a fatal or error-reaching deferred stage
/// limit was tripped (single reverse BFS from `errored_nodes`).
pub(crate) fn check_stage_limit_errors(
    dag: &CompileDag,
    limit_error: Option<StageError>,
    deferred: Vec<(CompileNodeId, StageError)>,
    errored_nodes: &FastHashSet<CompileNodeId>,
) -> Result<(), StageError> {
    if let Some(err) = limit_error {
        return Err(err);
    }
    if deferred.is_empty() || errored_nodes.is_empty() {
        return Ok(());
    }
    let mut reaches = vec![false; dag.len()];
    let mut q = VecDeque::new();
    for &e in errored_nodes {
        for &(pred, _) in dag.incoming(e) {
            if !reaches[pred.index()] {
                reaches[pred.index()] = true;
                q.push_back(pred);
            }
        }
    }
    while let Some(u) = q.pop_front() {
        for &(pred, _) in dag.incoming(u) {
            if !reaches[pred.index()] {
                reaches[pred.index()] = true;
                q.push_back(pred);
            }
        }
    }
    for (nid, err) in deferred {
        if reaches.get(nid.index()).copied().unwrap_or(false) {
            return Err(err);
        }
    }
    Ok(())
}

/// Applies a [`GuardDecision`] to branch narrowings/results and returns its
/// [`PeOutcome`], failing closed on [`GuardDecision::Blocked`].
#[expect(
    clippy::too_many_arguments,
    reason = "guard decision helper threads env, inputs, narrowings, results, expr, arm nodes, and decision"
)]
pub(crate) fn apply_guard_decision(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    arm_narrowings: &mut FastHashMap<CompileNodeId, Vec<(DefId, TypeId)>>,
    arm_results: &mut FastHashMap<ExprId, Vec<TypeId>>,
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
                arm_results.entry(if_expr).or_default().push(env.arena.unit);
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
                arm_narrowings.insert(tn, then_narrowed);
            }
            if let Some(en) = else_node {
                arm_narrowings.insert(en, else_narrowed);
            } else {
                arm_results.entry(if_expr).or_default().push(env.arena.unit);
            }
            PeOutcome::Residualized
        }
        GuardDecision::Blocked { .. } => {
            emit_blocked_check_diag(env, inputs, if_expr);
            PeOutcome::Poisoned
        }
    }
}

#[cfg(test)]
mod tests {
    use zed_check::cone::{GuardDecision, KnownFacts, PendingPeBarrier};
    use zed_check::{CheckInputs, TypeEnv, standard_prelude_with_collections};
    use zed_diag::DiagCode;
    use zed_hash::{FastHashMap, FastHashSet};
    use zed_intern::Interner;
    use zed_resolve::{DefId, resolve_unit};
    use zed_span::{FileId, Span};
    use zed_syntax::ast::{Decl, Expr};
    use zed_syntax::parse_module;

    use super::*;
    use crate::dag::CompileDag;
    use crate::eval_r1::{PeCache, PureFnTable};
    use crate::pe_barrier::CheckOutcome;
    use crate::pipeline::InterleavedExecutor;
    use crate::unit_env::{check_top_bind_decl, seed_unit_headers};

    #[test]
    fn limit_err_and_reachability_helpers_behave_deterministically() {
        let lim = StageLimits {
            work_limit: 7,
            mem_limit_bytes: 128,
        };
        assert_eq!(
            limit_err_from_reason(ResidualReason::WorkLimitExceeded, lim),
            Some(StageError::WorkLimitExceeded { limit: 7 })
        );
        assert_eq!(
            limit_err_from_reason(ResidualReason::MemoryLimitExceeded, lim),
            Some(StageError::MemoryLimitExceeded { limit: 128 })
        );
        assert_eq!(limit_err_from_reason(ResidualReason::Impure, lim), None);
        assert_eq!(
            limit_err_from_reason(ResidualReason::NonStaticOperand, lim),
            None
        );
        assert_eq!(
            limit_err_from_reason(ResidualReason::RuntimeFailure, lim),
            None
        );

        let mut dag = CompileDag::new();
        let n0 = dag.add_node(CompileNodeKind::Sig(DefId(0)), "n0", Span::synthetic());
        let n1 = dag.add_node(CompileNodeKind::Sig(DefId(1)), "n1", Span::synthetic());
        let n2 = dag.add_node(
            CompileNodeKind::GuardSelect {
                decl: zed_syntax::ast::DeclId(0),
                if_expr: ExprId(0),
                then_node: None,
                else_node: None,
            },
            "g",
            Span::synthetic(),
        );
        let n3 = dag.add_node(CompileNodeKind::Sig(DefId(3)), "n3", Span::synthetic());
        dag.add_edge(n0, n1, EdgeKind::HardDep);
        dag.add_edge(n1, n2, EdgeKind::PePrecondition);
        let feeders = compute_guard_feeders(&dag);
        assert!(feeders[n0.index()]);
        assert!(feeders[n1.index()]);
        assert!(!feeders[n3.index()]);
        let mut targets = FastHashSet::default();
        assert!(check_stage_limit_errors(&dag, None, vec![], &targets).is_ok());
        targets.insert(n2);
        let err = StageError::WorkLimitExceeded { limit: 7 };
        assert_eq!(
            check_stage_limit_errors(&dag, None, vec![(n0, err.clone())], &targets),
            Err(err.clone())
        );
        assert!(check_stage_limit_errors(&dag, None, vec![(n3, err)], &targets).is_ok());
    }

    #[test]
    fn blocked_check_paths_fail_closed_with_diagnostic_never_silent_never() {
        let mut interner = Interner::new();
        let src = "\
k = 1 + 2;
b = k + 1;
k + 2;
f() -> int = k + 3;
g() -> int = if true { k + 4 } else { 0 };
";
        let parsed = parse_module(FileId(0), src, &mut interner);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let mut env = TypeEnv::new(&resolved, &mut interner);
        let inputs = CheckInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            source: Some(src),
        };
        seed_unit_headers(&mut env, &inputs, &parsed.top_decls);
        let k_def = resolved.decl_def(parsed.top_decls[0]).expect("k def");
        let mut barrier = PendingPeBarrier::new();
        barrier.block_def(k_def);
        let known = KnownFacts::new();

        // 1. Top bind blocked (`unit_env::check_top_bind_decl`)
        let b_decl = parsed.top_decls[1];
        let b_def = resolved.decl_def(b_decl);
        let mut ran = 0usize;
        if let Some(Decl::Bind {
            targets, ty, value, ..
        }) = parsed.arena.decl(b_decl)
        {
            let b_out = check_top_bind_decl(
                &mut env,
                &inputs,
                &known,
                &mut barrier,
                b_decl,
                b_def,
                targets,
                *ty,
                *value,
            );
            assert!(matches!(b_out, CheckOutcome::Poisoned));
            ran += 1;
        }

        // 2-5. Top expr, fn body, if arm, and GuardDecision::Blocked (`pipeline` + `stage_guard`)
        let all_pure = PureFnTable::default();
        let mut active_pure = PureFnTable::default();
        let empty_map = FastHashMap::default();
        let mut exec = InterleavedExecutor {
            inputs,
            env: &mut env,
            known,
            barrier,
            all_pure_fns: &all_pure,
            active_pure_fns: &mut active_pure,
            arm_parent_if: &empty_map,
            if_join_nodes: &empty_map,
            arm_narrowings: FastHashMap::default(),
            arm_results: FastHashMap::default(),
            limits: StageLimits::default(),
            pe_cache: PeCache::new(),
            limit_error: None,
            deferred_limit_errors: Vec::new(),
            errored_nodes: FastHashSet::default(),
            guard_feeders: None,
        };
        if let Some(Decl::Expr(top_e)) = parsed.arena.decl(parsed.top_decls[2]) {
            assert!(matches!(
                exec.check_top_expr(*top_e),
                CheckOutcome::Poisoned
            ));
            ran += 1;
        }

        let f_decl = parsed.top_decls[3];
        if let Some(Decl::Function { body, .. }) = parsed.arena.decl(f_decl) {
            assert!(matches!(
                exec.check_fn_body(f_decl, resolved.decl_def(f_decl), *body),
                CheckOutcome::Poisoned
            ));
            ran += 1;
        }

        let g_decl = parsed.top_decls[4];
        if let Some(Decl::Function { body: g_body, .. }) = parsed.arena.decl(g_decl)
            && let Some(Expr::If { then_branch, .. }) = parsed.arena.expr(*g_body)
        {
            assert!(matches!(
                exec.check_arm_node(CompileNodeId(0), g_decl, *then_branch),
                CheckOutcome::Poisoned
            ));
            let g_out = apply_guard_decision(
                exec.env,
                &exec.inputs,
                &mut exec.arm_narrowings,
                &mut exec.arm_results,
                *g_body,
                None,
                None,
                GuardDecision::Blocked { blockers: vec![] },
            );
            assert!(matches!(g_out, PeOutcome::Poisoned));
            ran += 2;
        }
        assert_eq!(ran, 5);

        let blocked_diags = exec
            .env
            .diags
            .iter()
            .filter(|d| d.code == DiagCode("E_STAGE_BLOCKED_CHECK"))
            .count();
        assert_eq!(blocked_diags, 5);

        // Also cover defensive non-matching arms of `InterleavedExecutor` and `unit_env` helpers.
        let mut dummy_dag = CompileDag::new();
        let sig_n = dummy_dag.add_node(CompileNodeKind::Sig(k_def), "sig", Span::synthetic());
        assert!(matches!(
            crate::pe_barrier::DagExecutor::execute_pe(&mut exec, &dummy_dag, sig_n),
            PeOutcome::Residualized
        ));
        let _ = crate::unit_env::bind_fn_params(exec.env, &exec.inputs, b_decl);
        let _ = crate::unit_env::fn_return_ctx(exec.env, &exec.inputs, b_decl);
        assert!(matches!(
            exec.check_decl_node(zed_syntax::ast::DeclId(99_999), None),
            CheckOutcome::SettledDynamic
        ));
        assert!(matches!(
            exec.check_if_join_node(f_decl, None, ExprId(99_999)),
            CheckOutcome::Poisoned
        ));
        assert!(matches!(
            exec.eval_bind_pe(&dummy_dag, sig_n, f_decl, None),
            PeOutcome::Residualized
        ));
        exec.record_limit_error(StageError::WorkLimitExceeded { limit: 1 });
        exec.record_limit_error(StageError::WorkLimitExceeded { limit: 2 });
        assert_eq!(
            exec.limit_error,
            Some(StageError::WorkLimitExceeded { limit: 1 })
        );
    }

    #[test]
    fn scope_frames_empty_stack_guards_return_exact_bytes() {
        let mut scopes = crate::eval_ops::ScopeFrames::new();
        assert_eq!(scopes.pop_block(), 0);
        assert_eq!(scopes.pop_call(), 0);
        assert_eq!(scopes.pop_call(), 0);
        assert_eq!(
            scopes.bind_local(zed_intern::SymId(0), ConstVal::Unit, 16),
            16
        );
        // Exercise non-blocked pipeline + settled_zero_arg memory limit in `--lib` test binary.
        let mut interner = Interner::new();
        let ok_src = "\
k = 1 + 2;
a: int = 1;
x, y = (1, 2);
k + 1;
f(x: int) -> int = if k == 3 { x + k } else { x / 0 };
g(x: int) -> int = if x > 0 { x } else { -x };
";
        let st = crate::compile_unit_interleaved(
            FileId(99),
            ok_src,
            &mut interner,
            StageLimits::default(),
        )
        .expect("lib smoke staging ok");
        assert!(!st.typed.has_errors());
        assert_eq!(st.metrics.pruned_nodes, 1);

        let zsrc = "z() -> int = 123456;\nc = z();\n";
        let zp = parse_module(FileId(100), zsrc, &mut interner);
        let prelude = standard_prelude_with_collections(&mut interner);
        let zr = resolve_unit(&zp.arena, &zp.top_decls, &interner, &prelude);
        let mut zfns = PureFnTable::default();
        for &d in &zp.top_decls {
            zfns.register_decl(&zp.arena, &zr, d);
        }
        if let Some(zdef) = zr.decl_def(zp.top_decls[0]) {
            zfns.settled_zero_arg
                .insert(zdef, ConstVal::Int(zed_num::Int::from(123_456)));
        }
        if let Some(Decl::Bind { value, .. }) = zp.arena.decl(zp.top_decls[1]) {
            assert_eq!(
                eval_r1_expr(
                    &zp.arena,
                    &zr,
                    &interner,
                    *value,
                    &FastHashMap::default(),
                    &zfns,
                    StageLimits {
                        work_limit: 100,
                        mem_limit_bytes: 18,
                    },
                ),
                PeEvalOutcome::Residualized {
                    reason: ResidualReason::MemoryLimitExceeded
                }
            );
        }
    }
}
