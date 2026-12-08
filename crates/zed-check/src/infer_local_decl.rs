//! Iterative type checking for block-local `Stmt::Decl` statements
//! (`Decl::Function`, `Decl::Method`, `Decl::Bind`, `Decl::TypeAlias`,
//! `Decl::Struct`, `Decl::Signature`, `Decl::UnitAnnot`, `Decl::Expr`).

mod prepass;

use zed_diag::DiagDoc;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{Annot, Decl, DeclId, ExprId, Param, TestCase};
use zed_types::{TypeId, extract_atoms, is_subtype, without_atoms};

use self::prepass::lower_local_callable_sig;
pub(crate) use self::prepass::prepass_block_local_fns_at_entry;
use crate::diag::{E_CONTRACT_NOT_BOOL, E_TYPE_MISMATCH, MismatchDiag, type_mismatch_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::failure::{CheckExpectation, check_subtype_with_repairs};
use crate::infer::{CheckInputs, CheckMode, FnContext};
use crate::infer_decl::order::invalidate_overload_cache;
use crate::infer_step::{CallableFrame, LocalFnBodySpec, LocalFnFinishSpec, Step};
use crate::record::{check_struct_defaults, register_struct_decl, resolve_named_receiver_ty};
use crate::ty_lower::{lower_struct_by_def, lower_type};

/// Enqueues iterative type-checking steps for a block-local `Stmt::Decl`.
pub(crate) fn exec_local_decl(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &[CallableFrame],
    raw_decl_id: DeclId,
    stmt_span: Span,
    work: &mut Vec<Step>,
) {
    let (decl_id, annots) = unwrap_decl_annots(inputs.ast, raw_decl_id);
    let Some(decl) = inputs.ast.decl(decl_id) else {
        return;
    };
    let dspan = inputs.ast.decl_span(decl_id).unwrap_or(stmt_span);
    match decl {
        Decl::Bind {
            targets, ty, value, ..
        } => {
            crate::block_check::note_decl_bind(env, inputs, decl_id, dspan);
            exec_local_bind(env, inputs, targets, *ty, *value, dspan, work);
        }
        Decl::Function {
            name,
            params,
            ret_ty,
            body,
            tests,
            ..
        } => {
            let inp = LocalCallableInput {
                decl_id,
                name: *name,
                params,
                ret_ty_ast: *ret_ty,
                body: *body,
                tests,
                annots,
                this_ty: callables.last().and_then(|f| f.ctx.this_ty),
                is_method: false,
                decl_span: dspan,
            };
            schedule_local_callable(env, inputs, inp, work);
        }
        Decl::Method {
            receiver,
            name,
            params,
            ret_ty,
            body,
            tests,
            ..
        } => {
            let inp = LocalCallableInput {
                decl_id,
                name: *name,
                params,
                ret_ty_ast: *ret_ty,
                body: *body,
                tests,
                annots,
                this_ty: Some(resolve_named_receiver_ty(env, inputs, *receiver)),
                is_method: true,
                decl_span: dspan,
            };
            schedule_local_callable(env, inputs, inp, work);
        }
        Decl::TypeAlias { ty, .. } => exec_local_type_alias(env, inputs, decl_id, *ty),
        Decl::Struct { .. } => exec_local_struct(env, inputs, decl_id),
        Decl::Interface { .. } | Decl::Law { .. } | Decl::Proof { .. } => {
            crate::infer_decl::spec_decls::exec_local_spec_decl(env, inputs, decl_id, decl);
        }
        Decl::Signature { ty, .. } => exec_local_sig(env, inputs, decl_id, *ty),
        Decl::Expr(e) => exec_local_discard_expr(*e, work),
        Decl::Push { value: e, .. } => exec_local_push(env, inputs, decl_id, *e, dspan, work),
        Decl::UnitAnnot(annot) => {
            push_contract_annot_steps(env, inputs, std::slice::from_ref(annot), work);
        }
        Decl::Import { .. } | Decl::IndexedDef { .. } | Decl::Error | Decl::Annotated { .. } => {}
    }
}

fn unwrap_decl_annots(
    ast: &zed_syntax::ast::AstArena,
    mut decl_id: DeclId,
) -> (DeclId, Vec<Annot>) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(decl_id) {
        annots.extend(a.iter().cloned());
        decl_id = *decl;
    }
    (decl_id, annots)
}

fn exec_local_discard_expr(id: ExprId, work: &mut Vec<Step>) {
    work.push(Step::PopDiscard);
    work.push(Step::EnterExpr {
        id,
        mode: CheckMode::Synth,
    });
}

fn exec_local_type_alias(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
    ty: zed_syntax::ast::TypeId,
) {
    if let Some(def_id) = inputs.resolved.decl_def(decl_id) {
        env.type_aliases.insert(def_id, ty);
        let lowered = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, ty);
        env.lowered_aliases.insert(def_id, lowered);
    }
}

fn exec_local_struct(env: &mut TypeEnv, inputs: &CheckInputs<'_>, decl_id: DeclId) {
    register_struct_decl(env, inputs, decl_id);
    if let Some(def_id) = inputs.resolved.decl_def(decl_id) {
        let _ = lower_struct_by_def(env, inputs.ast, inputs.resolved, inputs.interner, def_id);
    }
    check_struct_defaults(env, inputs, decl_id);
}

fn exec_local_sig(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
    ty: zed_syntax::ast::TypeId,
) {
    let lowered = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, ty);
    if let Some(def_id) = inputs.resolved.decl_def(decl_id) {
        env.set_def_type(def_id, lowered);
    }
}

fn exec_local_bind(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    targets: &[zed_syntax::ast::BindTarget],
    ty: Option<zed_syntax::ast::TypeId>,
    value: ExprId,
    dspan: Span,
    work: &mut Vec<Step>,
) {
    let ann = ty.map(|tid| {
        let lowered = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid);
        crate::where_refine::record_bind_refinement(env, tid, dspan);
        (lowered, inputs.ast.type_span(tid).unwrap_or(dspan))
    });
    let mode = ann.map_or(CheckMode::Synth, |(t, _)| CheckMode::Check(t));
    work.push(Step::FinishBindStmt {
        targets: targets.to_vec(),
        ann_ty: ann,
        val_expr: value,
        stmt_span: dspan,
    });
    work.push(Step::EnterExpr { id: value, mode });
}

fn exec_local_push(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
    e: ExprId,
    dspan: Span,
    work: &mut Vec<Step>,
) {
    if let Some((ack_sym, _)) = inputs.ast.decl_ack_target(decl_id)
        && let Some(def_id) = env.binder_def(ack_sym, dspan)
    {
        env.set_def_type(def_id, env.arena.unit);
        env.bind_scope_sym(ack_sym, def_id);
    }
    work.push(Step::PopDiscard);
    work.push(Step::EnterExpr {
        id: e,
        mode: CheckMode::Synth,
    });
}

/// Executes iterative completion steps produced by [`exec_local_decl`].
pub(crate) fn step_local_decl(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut Vec<CallableFrame>,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match step {
        Step::EnterLocalFnBody(spec) => enter_local_fn_body(env, inputs, callables, *spec, work),
        Step::FinishLocalFn(spec) => finish_local_fn(env, inputs, callables, *spec, vals),
        Step::FinishLocalExpect {
            expected,
            expr_id,
            annot_span,
            span,
            context,
        } => {
            let found = vals.pop().unwrap_or(env.arena.never);
            let _ = check_subtype_with_repairs(
                env,
                inputs.interner,
                inputs.source,
                found,
                CheckExpectation {
                    expected,
                    expr_id: Some(expr_id),
                    span,
                    annot_span,
                    context,
                    is_return: false,
                },
            );
        }
        Step::FinishLocalContractPred { annot_name, span } => {
            let pred_ty = vals.pop().unwrap_or(env.arena.never);
            let pure = without_atoms(&mut env.arena, pred_ty);
            if !is_subtype(&env.arena, pure, env.arena.bool_ty).unwrap_or(false) {
                let name = inputs.interner.resolve(annot_name).unwrap_or("");
                let ctx_msg = format!("`@{name}` contract predicate must be `bool`");
                let d = type_mismatch_diag(
                    &env.arena,
                    inputs.interner,
                    MismatchDiag {
                        code: E_CONTRACT_NOT_BOOL,
                        span,
                        expected: env.arena.bool_ty,
                        found: pure,
                        context: &ctx_msg,
                        expected_span: None,
                        repairs: Vec::new(),
                    },
                );
                push_constrained_diag(env, inputs.interner, d);
            }
        }
        _ => {}
    }
}

struct LocalCallableInput<'a> {
    decl_id: DeclId,
    name: SymId,
    params: &'a [Param],
    ret_ty_ast: Option<zed_syntax::ast::TypeId>,
    body: ExprId,
    tests: &'a [TestCase],
    annots: Vec<Annot>,
    this_ty: Option<TypeId>,
    is_method: bool,
    decl_span: Span,
}

fn schedule_local_callable(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    inp: LocalCallableInput<'_>,
    work: &mut Vec<Step>,
) {
    let (_, param_tys, declared_ret) =
        lower_local_callable_sig(env, inputs, inp.params, inp.ret_ty_ast, inp.decl_span);
    let def_id = inputs.resolved.decl_def(inp.decl_id);
    if let Some(d) = def_id {
        let off = usize::from(inp.is_method);
        crate::where_refine::record_callable_refinements(env, d, inp.params, off, inp.ret_ty_ast);
        if !env.def_types.contains_key(d) {
            let fn_ty = env.arena.func(
                param_tys.clone(),
                declared_ret.map_or(env.arena.any, |(t, _)| t),
            );
            env.set_def_type(d, fn_ty);
        }
        if !inp.is_method {
            env.bind_scope_sym(inp.name, d);
        }
    }
    for tc in inp.tests.iter().rev() {
        for id in [tc.expected, tc.input] {
            work.push(Step::PopDiscard);
            work.push(Step::EnterExpr {
                id,
                mode: CheckMode::Synth,
            });
        }
    }
    work.push(Step::EnterLocalFnBody(Box::new(LocalFnBodySpec {
        def_id,
        params: inp.params.to_vec(),
        param_tys: param_tys.clone(),
        declared_ret,
        body: inp.body,
        this_ty: inp.this_ty,
        decl_span: inp.decl_span,
        annots: inp.annots,
        proofs: inputs.ast.decl_proofs(inp.decl_id).to_vec(),
    })));
    for (p, &pty) in inp.params.iter().zip(&param_tys).rev() {
        if let Some(def_expr) = p.default {
            work.push(Step::FinishLocalExpect {
                expected: pty,
                expr_id: def_expr,
                annot_span: p.ty.and_then(|t| inputs.ast.type_span(t)),
                span: inputs.ast.expr_span(def_expr).unwrap_or(p.span),
                context: "default parameter value mismatch",
            });
            work.push(Step::EnterExpr {
                id: def_expr,
                mode: CheckMode::Check(pty),
            });
        }
    }
}

fn enter_local_fn_body(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut Vec<CallableFrame>,
    spec: LocalFnBodySpec,
    work: &mut Vec<Step>,
) {
    let mark = env.begin_tx();
    for (i, (p, &pty)) in spec.params.iter().zip(&spec.param_tys).enumerate() {
        if let Some(pdef) = env.binder_def(p.name, p.span) {
            env.set_def_type(pdef, pty);
            env.bind_scope_sym(p.name, pdef);
            crate::where_refine::bind_param_refinement(env, spec.def_id, i, pdef);
        }
    }
    let fn_ctx = FnContext {
        ret_ty: spec.declared_ret.map(|(t, _)| t),
        ret_span: spec.declared_ret.map(|(_, s)| s),
        this_ty: spec.this_ty,
    };
    callables.push(CallableFrame::with_def(fn_ctx, spec.def_id));
    let has_checked_annot = spec
        .annots
        .iter()
        .any(|a| inputs.interner.resolve(a.name) == Some("checked"));
    let body_mode = spec
        .declared_ret
        .map_or(CheckMode::Synth, |(t, _)| CheckMode::Check(t));
    work.push(Step::FinishLocalFn(Box::new(LocalFnFinishSpec {
        def_id: spec.def_id,
        param_tys: spec.param_tys,
        declared_ret: spec.declared_ret,
        body: spec.body,
        decl_span: spec.decl_span,
        has_checked_annot,
        mark,
    })));
    crate::infer_decl::spec_decls::push_local_proof_steps(&spec.proofs, work);
    push_contract_annot_steps(env, inputs, &spec.annots, work);
    work.push(Step::EnterExpr {
        id: spec.body,
        mode: body_mode,
    });
}

fn finish_local_fn(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut Vec<CallableFrame>,
    spec: LocalFnFinishSpec,
    vals: &mut Vec<TypeId>,
) {
    let body_ty = vals.pop().unwrap_or(env.arena.never);
    let mut return_tys = callables.pop().map(|f| f.return_tys).unwrap_or_default();
    let body_span = inputs.ast.expr_span(spec.body).unwrap_or(spec.decl_span);
    if let Some((exp_ret, ret_span)) = spec.declared_ret {
        let _ = check_subtype_with_repairs(
            env,
            inputs.interner,
            inputs.source,
            body_ty,
            CheckExpectation {
                expected: exp_ret,
                expr_id: Some(spec.body),
                span: body_span,
                annot_span: Some(ret_span),
                context: "return type mismatch",
                is_return: true,
            },
        );
        crate::where_refine::check_fn_ret_refinement(
            env,
            inputs,
            spec.def_id,
            spec.body,
            body_ty,
            body_span,
            ret_span,
        );
    } else {
        let actual_ret = if return_tys.is_empty() {
            body_ty
        } else {
            return_tys.push(body_ty);
            env.arena.union(return_tys)
        };
        if spec.has_checked_annot {
            let escaped = extract_atoms(&mut env.arena, actual_ret);
            if escaped != env.arena.never {
                let expected = without_atoms(&mut env.arena, actual_ret);
                let _ = check_subtype_with_repairs(
                    env,
                    inputs.interner,
                    inputs.source,
                    actual_ret,
                    CheckExpectation {
                        expected,
                        expr_id: Some(spec.body),
                        span: body_span,
                        annot_span: None,
                        context: "`@checked` function has unhandled failure",
                        is_return: true,
                    },
                );
            }
        }
        if let Some(d) = spec.def_id {
            let updated = env.arena.func(spec.param_tys, actual_ret);
            env.set_def_type(d, updated);
            if let Some(sig) = env.fn_sigs.get_mut(&d) {
                let prev_ret = sig.ret_ty;
                sig.ret_ty = actual_ret;
                if actual_ret != prev_ret {
                    invalidate_overload_cache(env, inputs.resolved, d);
                }
            }
        }
    }
    env.rollback_branch_narrowings(spec.mark);
}

fn push_contract_annot_steps(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    annots: &[Annot],
    work: &mut Vec<Step>,
) {
    for annot in annots.iter().rev() {
        let name = inputs.interner.resolve(annot.name).unwrap_or("");
        if !matches!(name, "checked" | "ensure" | "invariant") {
            continue;
        }
        if matches!(name, "ensure" | "invariant") && annot.args.is_empty() {
            push_constrained_diag(
                env,
                inputs.interner,
                DiagDoc::error(
                    E_TYPE_MISMATCH,
                    annot.span,
                    format!("`@{name}` requires a boolean predicate argument"),
                ),
            );
            continue;
        }
        for (expr_id, span) in annot
            .args
            .iter()
            .rev()
            .filter_map(|a| a.value.map(|e| (e, a.span)))
        {
            work.push(Step::FinishLocalContractPred {
                annot_name: annot.name,
                span,
            });
            work.push(Step::EnterExpr {
                id: expr_id,
                mode: CheckMode::Synth,
            });
        }
    }
}
