//! Surface typechecking and fail-closed security/purity verification for
//! in-language `.zed` `compile(target, static_args...)` expressions
//! (`R7-01/rt-compile`, `design/05-02 §3.2, §3.6, §3.7`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Decl, DeclId, Expr, ExprId};
use zed_types::{TypeId, TypeNode, is_subtype, without_atoms};

use crate::calls::{CallSite, ResolvedCallArg};
use crate::diag::{E_TYPE_MISMATCH, MismatchDiag, type_mismatch_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::env::{TypeEnv, TypedUnit};
use crate::infer::CheckInputs;
use crate::intrinsics::decl_has_cryptosafe_annot;
use crate::lit::eval_const_int;
use crate::rec::peel_mu_head;
use crate::taint::TaintTable;

/// Permanent diagnostic code for fail-closed `compile(...)` security, purity,
/// arity, or `StageLimits` refusals.
pub const E_RT_COMPILE_REFUSED: &str = "E_RT_COMPILE_REFUSED";

/// Default compile-time / runtime specialization step ceiling (`W = 10^8`).
pub const DEFAULT_RT_COMPILE_WORK_LIMIT: u64 = 100_000_000;
/// Default compile-time / runtime specialization graph byte ceiling (`M = 64 MiB`).
pub const DEFAULT_RT_COMPILE_MEM_LIMIT: usize = 64 * 1024 * 1024;

/// Checked lowering metadata recorded for one surface `compile(...)` expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RtCompileSitePlan {
    /// Target function expression (`args[0]`).
    pub target_expr: ExprId,
    /// Resolved direct top-level function handle if `target_expr` names one.
    pub target_def: Option<DefId>,
    /// Ordered static specialization argument expressions.
    pub static_args: Vec<ExprId>,
    /// Optional explicit `workLimit:` argument expression.
    pub work_limit_expr: Option<ExprId>,
    /// Optional explicit `memLimit:` argument expression.
    pub mem_limit_expr: Option<ExprId>,
    /// Surviving parameter count of the returned specialized callable handle.
    pub remaining_arity: usize,
    /// Source span of the `compile(...)` call expression.
    pub span: Span,
}

/// Checks an in-language `compile(target, static_args... [, workLimit:, memLimit:])`
/// call expression, returning its specialized function arrow type `(P_m..) -> R`.
pub(crate) fn try_check_rt_compile_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    let Expr::Call { args: ast_args, .. } = inputs.ast.expr(site.call_id)? else {
        return None;
    };
    env.resolved_builtin_spans.insert(site.span);
    let Some((first_arg, tail_args)) = args.split_first() else {
        push_refusal(
            env,
            inputs.interner,
            site.span,
            "`compile(...)` requires a pure function or closure as its first argument",
        );
        return Some(env.arena.never);
    };
    if first_arg.label.is_some() {
        push_refusal(
            env,
            inputs.interner,
            first_arg.span,
            "`compile(...)` target function must be passed positionally",
        );
        return Some(env.arena.never);
    }
    let Some(target_expr) = ast_args.first().and_then(|a| a.value) else {
        push_refusal(
            env,
            inputs.interner,
            site.span,
            "`compile(...)` target argument must have a value",
        );
        return Some(env.arena.never);
    };
    let pure_target = without_atoms(&mut env.arena, first_arg.ty);
    let Some(TypeNode::Fn { params, ret }) = env
        .arena
        .get(peel_mu_head(&env.arena, pure_target))
        .cloned()
    else {
        push_refusal(
            env,
            inputs.interner,
            first_arg.span,
            "`compile(...)` first argument must be a callable function or closure",
        );
        return Some(env.arena.never);
    };
    let Some(part) = partition_compile_args(env, inputs, tail_args, &ast_args[1..]) else {
        return Some(env.arena.never);
    };
    if !check_static_arg_subtypes(env, inputs, &part.static_vals, &params, site.span) {
        return Some(env.arena.never);
    }
    let target_def = resolve_direct_fn_def(inputs.resolved, target_expr);
    let rem_params: Vec<TypeId> = params[part.static_vals.len()..].to_vec();
    let plan = RtCompileSitePlan {
        target_expr,
        target_def,
        static_args: part.static_exprs,
        work_limit_expr: part.work_expr,
        mem_limit_expr: part.mem_expr,
        remaining_arity: rem_params.len(),
        span: site.span,
    };
    env.r7.rt_compile_sites.insert(site.call_id, plan);
    Some(env.arena.func(rem_params, ret))
}

fn check_static_arg_subtypes(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    static_vals: &[ResolvedCallArg],
    params: &[TypeId],
    span: Span,
) -> bool {
    if static_vals.len() > params.len() {
        push_refusal(
            env,
            inputs.interner,
            span,
            format!(
                "`compile(...)` received {} static argument(s) for a target taking {}",
                static_vals.len(),
                params.len()
            ),
        );
        return false;
    }
    for (arg, &param_ty) in static_vals.iter().zip(params.iter()) {
        if !is_subtype(&env.arena, arg.ty, param_ty).unwrap_or(false) {
            let d = type_mismatch_diag(
                &env.arena,
                inputs.interner,
                MismatchDiag {
                    code: E_TYPE_MISMATCH,
                    span: arg.span,
                    expected: param_ty,
                    found: arg.ty,
                    context: "`compile(...)` static argument type mismatch",
                    expected_span: None,
                    repairs: Vec::new(),
                },
            );
            push_constrained_diag(env, inputs.interner, d);
        }
    }
    true
}

struct CompileArgsPartition {
    static_vals: Vec<ResolvedCallArg>,
    static_exprs: Vec<ExprId>,
    work_expr: Option<ExprId>,
    mem_expr: Option<ExprId>,
}

fn partition_compile_args(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    tail_args: &[ResolvedCallArg],
    tail_ast: &[CallArg],
) -> Option<CompileArgsPartition> {
    let mut static_vals = Vec::new();
    let mut static_exprs = Vec::new();
    let mut work_expr = None;
    let mut mem_expr = None;
    let mut saw_named = false;
    for (arg, ast_arg) in tail_args.iter().zip(tail_ast.iter()) {
        let Some(expr_id) = ast_arg.value else {
            push_refusal(
                env,
                inputs.interner,
                arg.span,
                "`compile(...)` arguments must provide explicit values",
            );
            return None;
        };
        if let Some(lbl) = arg.label {
            saw_named = true;
            let lname = inputs.interner.resolve(lbl).unwrap_or("");
            match lname {
                "workLimit" if work_expr.is_none() => {
                    check_limit_arg(env, inputs, "workLimit", expr_id, arg)?;
                    work_expr = Some(expr_id);
                }
                "memLimit" if mem_expr.is_none() => {
                    check_limit_arg(env, inputs, "memLimit", expr_id, arg)?;
                    mem_expr = Some(expr_id);
                }
                _ => {
                    push_refusal(
                        env,
                        inputs.interner,
                        arg.span,
                        format!(
                            "unknown or duplicate named `compile(...)` option `{lname}`; expected `workLimit:` or `memLimit:`"
                        ),
                    );
                    return None;
                }
            }
        } else {
            if saw_named {
                push_refusal(
                    env,
                    inputs.interner,
                    arg.span,
                    "positional static arguments must precede `workLimit:`/`memLimit:`",
                );
                return None;
            }
            static_vals.push(*arg);
            static_exprs.push(expr_id);
        }
    }
    Some(CompileArgsPartition {
        static_vals,
        static_exprs,
        work_expr,
        mem_expr,
    })
}

fn check_limit_arg(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    label: &str,
    expr_id: ExprId,
    arg: &ResolvedCallArg,
) -> Option<()> {
    if !is_subtype(&env.arena, arg.ty, env.arena.int_ty).unwrap_or(false) {
        push_refusal(
            env,
            inputs.interner,
            arg.span,
            format!("`compile(..., {label}:)` requires an `int` limit"),
        );
        return None;
    }
    if let Some(n) = eval_const_int(inputs.ast, inputs.interner, expr_id)
        && n.to_i64().is_none_or(|v| v <= 0)
    {
        push_refusal(
            env,
            inputs.interner,
            arg.span,
            format!("`compile(..., {label}:)` StageLimits bound must be strictly positive (> 0)"),
        );
        return None;
    }
    Some(())
}

fn resolve_direct_fn_def(resolved: &ResolvedUnit, expr_id: ExprId) -> Option<DefId> {
    match resolved.expr_resolution(expr_id) {
        Some(Resolution::Single(def_id)) => Some(*def_id),
        _ => None,
    }
}

/// Fail-closed security and purity verification for every checked `compile(...)`
/// site after effects and taint summaries settle (`facet_wire::check_typed_unit_facets`).
pub(crate) fn check_unit_rt_compile_security(
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    taint: &TaintTable,
    interner: &Interner,
) {
    if typed.r7.rt_compile_sites.is_empty() {
        return;
    }
    let mut crypto_defs = zed_hash::FastHashSet::default();
    for &raw_id in top_decls {
        if decl_has_cryptosafe_annot(ast, interner, raw_id) {
            let mut inner = raw_id;
            while let Some(Decl::Annotated { decl, .. }) = ast.decl(inner) {
                inner = *decl;
            }
            if let Some(def_id) = resolved.decl_def(inner) {
                crypto_defs.insert(def_id);
            }
        }
    }
    let secret_label = taint.lattice.lookup_name("secret");
    let mut sites: Vec<(ExprId, RtCompileSitePlan)> = typed
        .r7
        .rt_compile_sites
        .iter()
        .map(|(&k, v)| (k, v.clone()))
        .collect();
    sites.sort_by_key(|(k, _)| *k);
    for (call_id, site) in sites {
        if taint.expr_summary(call_id).in_cryptosafe {
            typed.diags.push(DiagDoc::error(
                E_RT_COMPILE_REFUSED,
                site.span,
                "`compile(...)` is forbidden inside `@cryptosafe` scopes (`design/05-02 §3.6`)",
            ));
        }
        check_target_security(typed, taint, &crypto_defs, secret_label, &site);
        for &arg_id in &site.static_args {
            check_arg_taint(typed, ast, taint, secret_label, arg_id, site.span);
        }
    }
}

fn check_target_security(
    typed: &mut TypedUnit,
    taint: &TaintTable,
    crypto_defs: &zed_hash::FastHashSet<DefId>,
    secret_label: Option<crate::taint::TaintLabelId>,
    site: &RtCompileSitePlan,
) {
    if let Some(def_id) = site.target_def {
        let sum = taint.def_summary(def_id);
        if crypto_defs.contains(&def_id) || sum.in_cryptosafe {
            typed.diags.push(DiagDoc::error(
                E_RT_COMPILE_REFUSED,
                site.span,
                "cannot specialize `@cryptosafe` target function with `compile(...)`",
            ));
        }
        let eff = typed.effects.def_effects(def_id);
        if eff.reads_external || eff.writes_external {
            typed.diags.push(DiagDoc::error(
                E_RT_COMPILE_REFUSED,
                site.span,
                "`compile(...)` requires a pure closed target (target performs external I/O)",
            ));
        }
        if !sum.secret_taint.is_clean()
            || secret_label.is_some_and(|lbl| sum.has_label(&taint.lattice, lbl))
        {
            typed.diags.push(DiagDoc::error(
                E_RT_COMPILE_REFUSED,
                site.span,
                "`compile(...)` refused: target carries `#secret` taint",
            ));
        }
    } else {
        let eff = typed.effects.lambda_effects(site.target_expr);
        if eff.reads_external || eff.writes_external {
            typed.diags.push(DiagDoc::error(
                E_RT_COMPILE_REFUSED,
                site.span,
                "`compile(...)` requires a pure closed closure expression (closure performs external I/O)",
            ));
        }
        let sum = taint.expr_summary(site.target_expr);
        if !sum.secret_taint.is_clean()
            || secret_label.is_some_and(|lbl| sum.has_label(&taint.lattice, lbl))
        {
            typed.diags.push(DiagDoc::error(
                E_RT_COMPILE_REFUSED,
                site.span,
                "`compile(...)` refused: target closure captures `#secret` data",
            ));
        } else if !sum.is_clean() {
            typed.diags.push(DiagDoc::error(
                E_RT_COMPILE_REFUSED,
                site.span,
                "`compile(...)` refused: target closure captures `#untrusted` data",
            ));
        }
    }
}

fn check_arg_taint(
    typed: &mut TypedUnit,
    ast: &AstArena,
    taint: &TaintTable,
    secret_label: Option<crate::taint::TaintLabelId>,
    arg_id: ExprId,
    call_span: Span,
) {
    let arg_span = ast.expr_span(arg_id).unwrap_or(call_span);
    let sum = taint.expr_summary(arg_id);
    if !sum.secret_taint.is_clean()
        || secret_label.is_some_and(|lbl| sum.has_label(&taint.lattice, lbl))
    {
        typed.diags.push(DiagDoc::error(
            E_RT_COMPILE_REFUSED,
            arg_span,
            "`compile(...)` refused: `#secret` static argument is forbidden",
        ));
    } else if !sum.is_clean() {
        typed.diags.push(DiagDoc::error(
            E_RT_COMPILE_REFUSED,
            arg_span,
            "`compile(...)` refused: `#untrusted` static argument requires `@sanitizer` before specialization",
        ));
    }
}

fn push_refusal(env: &mut TypeEnv, interner: &Interner, span: Span, msg: impl Into<String>) {
    push_constrained_diag(
        env,
        interner,
        DiagDoc::error(E_RT_COMPILE_REFUSED, span, msg.into()),
    );
}
