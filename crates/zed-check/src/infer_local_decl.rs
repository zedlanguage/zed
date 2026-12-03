//! Iterative type checking for block-local `Stmt::Decl` statements
//! (`Decl::Function`, `Decl::Method`, `Decl::Bind`, `Decl::TypeAlias`,
//! `Decl::Struct`, `Decl::Signature`, `Decl::UnitAnnot`, `Decl::Expr`).

use zed_diag::DiagDoc;
use zed_intern::SymId;
use zed_resolve::{DefId, DefKind, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{Annot, Decl, DeclId, ExprId, Param, TestCase};
use zed_types::{TypeId, extract_atoms, is_subtype, without_atoms};

use crate::diag::{E_CONTRACT_NOT_BOOL, E_TYPE_MISMATCH, MismatchDiag, type_mismatch_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::env::{FnSig, ParamSig, TypeEnv};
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
    let mut annots: Vec<Annot> = Vec::new();
    let mut decl_id = raw_decl_id;
    while let Some(Decl::Annotated { annots: a, decl }) = inputs.ast.decl(decl_id) {
        annots.extend(a.iter().cloned());
        decl_id = *decl;
    }
    let Some(decl) = inputs.ast.decl(decl_id) else {
        return;
    };
    let dspan = inputs.ast.decl_span(decl_id).unwrap_or(stmt_span);
    match decl {
        Decl::Bind {
            targets, ty, value, ..
        } => exec_local_bind(env, inputs, targets, *ty, *value, dspan, work),
        Decl::Function { .. } | Decl::Method { .. } => {
            let this_ty = callables.last().and_then(|f| f.ctx.this_ty);
            exec_local_callable_decl(env, inputs, (decl_id, decl, dspan), (annots, this_ty), work);
        }
        Decl::TypeAlias { ty, .. } => {
            if let Some(def_id) = inputs.resolved.decl_def(decl_id) {
                env.type_aliases.insert(def_id, *ty);
                let lowered = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, *ty);
                env.lowered_aliases.insert(def_id, lowered);
            }
        }
        Decl::Struct { .. } => {
            register_struct_decl(env, inputs, decl_id);
            if let Some(def_id) = inputs.resolved.decl_def(decl_id) {
                let _ =
                    lower_struct_by_def(env, inputs.ast, inputs.resolved, inputs.interner, def_id);
            }
            check_struct_defaults(env, inputs, decl_id);
        }
        Decl::Signature { ty, .. } => {
            let lowered = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, *ty);
            if let Some(def_id) = inputs.resolved.decl_def(decl_id) {
                env.set_def_type(def_id, lowered);
            }
        }
        Decl::Expr(e) | Decl::Push { value: e, .. } => {
            work.push(Step::PopDiscard);
            work.push(Step::EnterExpr {
                id: *e,
                mode: CheckMode::Synth,
            });
        }
        Decl::UnitAnnot(annot) => {
            push_contract_annot_steps(env, inputs, std::slice::from_ref(annot), work);
        }
        Decl::Import { .. } | Decl::IndexedDef { .. } | Decl::Error | Decl::Annotated { .. } => {}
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
        let sp = inputs.ast.type_span(tid).unwrap_or(dspan);
        (lowered, sp)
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

fn exec_local_callable_decl(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    target: (DeclId, &Decl, Span),
    meta: (Vec<Annot>, Option<TypeId>),
    work: &mut Vec<Step>,
) {
    let (decl_id, decl, dspan) = target;
    let (annots, outer_this) = meta;
    match decl {
        Decl::Function {
            name,
            params,
            ret_ty,
            body,
            tests,
            ..
        } => {
            let input = LocalCallableInput {
                decl_id,
                name: *name,
                params,
                ret_ty_ast: *ret_ty,
                body: *body,
                tests,
                annots,
                this_ty: outer_this,
                is_method: false,
                decl_span: dspan,
            };
            schedule_local_callable(env, inputs, input, work);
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
            let recv_ty = resolve_named_receiver_ty(env, inputs, *receiver);
            let input = LocalCallableInput {
                decl_id,
                name: *name,
                params,
                ret_ty_ast: *ret_ty,
                body: *body,
                tests,
                annots,
                this_ty: Some(recv_ty),
                is_method: true,
                decl_span: dspan,
            };
            schedule_local_callable(env, inputs, input, work);
        }
        _ => {}
    }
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
    let param_sigs: Vec<ParamSig> = inp
        .params
        .iter()
        .map(|p| ParamSig {
            name: p.name,
            positional: p.positional,
            ty: p.ty.map_or(env.arena.any, |tid| {
                lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid)
            }),
            has_default: p.default.is_some(),
            span: p.span,
        })
        .collect();
    let param_tys: Vec<TypeId> = param_sigs.iter().map(|p| p.ty).collect();
    let declared_ret = inp.ret_ty_ast.map(|tid| {
        let t = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid);
        (t, inputs.ast.type_span(tid).unwrap_or(inp.decl_span))
    });
    let def_id = inputs.resolved.decl_def(inp.decl_id);
    if let Some(d) = def_id {
        let ret_ty = declared_ret.map_or(env.arena.any, |(t, _)| t);
        register_local_callable_def(env, inputs, &inp, d, param_sigs, &param_tys, ret_ty);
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

fn register_local_callable_def(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    inp: &LocalCallableInput<'_>,
    d: DefId,
    params: Vec<ParamSig>,
    param_tys: &[TypeId],
    ret_ty: TypeId,
) {
    let fn_ty = env.arena.func(param_tys.to_vec(), ret_ty);
    env.set_def_type(d, fn_ty);
    if !inp.is_method {
        if is_overloaded_local_fn(env, inputs.resolved, inp.name, d) {
            let sig = FnSig {
                def_id: d,
                name: inp.name,
                params,
                ret_ty,
                is_method: false,
                is_prelude: false,
                span: inp.decl_span,
                ret_span: inp.ret_ty_ast.and_then(|t| inputs.ast.type_span(t)),
            };
            env.fn_sigs.insert(d, sig);
        }
        env.bind_scope_sym(inp.name, d);
    }
}

fn is_overloaded_local_fn(env: &TypeEnv, res: &ResolvedUnit, name: SymId, d: DefId) -> bool {
    res.def(d).is_some_and(|info| {
        let sid = info.scope;
        env.lookup_scope_sym(name)
            .is_some_and(|p| p != d && res.def(p).map(|i| i.scope) == Some(sid))
            || res.scopes.get(sid).is_some_and(|scope| {
                let start = scope.defs.binary_search(&d).map_or(0, |i| i + 1);
                scope.defs[start..].iter().any(|&o| {
                    res.def(o)
                        .is_some_and(|i| i.name == name && matches!(i.kind, DefKind::Func))
                })
            })
    })
}

fn enter_local_fn_body(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &mut Vec<CallableFrame>,
    spec: LocalFnBodySpec,
    work: &mut Vec<Step>,
) {
    let mark = env.begin_tx();
    for (p, &pty) in spec.params.iter().zip(&spec.param_tys) {
        if let Some(pdef) = env.binder_def(p.name, p.span) {
            env.set_def_type(pdef, pty);
            env.bind_scope_sym(p.name, pdef);
        }
    }
    let fn_ctx = FnContext {
        ret_ty: spec.declared_ret.map(|(t, _)| t),
        ret_span: spec.declared_ret.map(|(_, s)| s),
        this_ty: spec.this_ty,
    };
    callables.push(CallableFrame::new(fn_ctx));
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
