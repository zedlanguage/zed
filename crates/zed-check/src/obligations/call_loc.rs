//! Strictly iterative `O(V + E)` diagnostic-only `callLocation` purity checker
//! (`design/04-06 §1.1(6)`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BinOp, CallArg, Decl, DeclId, Expr, ExprId, PatId, StmtId, StructField,
};

use super::call_loc_hash::effect::call_has_diag_effect;
use super::call_loc_hash::{
    ScopedDiagEnv, collect_diag_fn_index, has_annot, is_diag_push_target, is_primed_loop_push,
    peel_annots, sym_str,
};
use super::call_loc_walk::{
    push_index_keys, step_expr_compound, step_nested_decl, step_stmt, untaint_pattern,
};
use super::model::{CallLocationEscapeKind, CallLocationViolation};

/// Result of scanning a compilation unit for `callLocation` usage.
pub(super) struct CallLocationReport {
    pub(super) valid_uses: usize,
    pub(super) violations: Vec<CallLocationViolation>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum UseRole {
    DiagnosticSink,
    Statement,
    ReturnValue,
    Comparison,
    PureValue,
}

impl UseRole {
    /// Returns `true` iff a diagnostic call or `@log` annotation in this
    /// position may receive `UseRole::DiagnosticSink` (exclusively when its
    /// value is discarded or already inside a diagnostic sink).
    pub(super) const fn allows_diagnostic_sink(self) -> bool {
        matches!(self, Self::DiagnosticSink | Self::Statement)
    }

    /// Demotes discarded statement position to `PureValue` when descending into
    /// a value-consuming subexpression.
    pub(super) const fn into_value_role(self) -> Self {
        match self {
            Self::Statement => Self::PureValue,
            other => other,
        }
    }
}

pub(super) struct WalkCtx<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) env: ScopedDiagEnv<'a>,
    pub(super) in_memoized: bool,
    pub(super) in_diagnostic_fn: bool,
    pub(super) in_diag_region: bool,
    pub(super) in_nested_callable: bool,
    pub(super) diag_loop_depth: usize,
    pub(super) valid_uses: usize,
    pub(super) violations: Vec<CallLocationViolation>,
}

impl WalkCtx<'_> {
    pub(super) fn is_call_location_sym(&self, sym: SymId) -> bool {
        self.env.is_call_location_sym(self.interner, sym)
    }

    pub(super) fn is_direct_call_loc_expr(&self, expr_id: ExprId) -> bool {
        matches!(self.ast.expr(expr_id), Some(Expr::Name(s)) if self.is_call_location_sym(*s))
    }

    fn push_violation(&mut self, span: Span, kind: CallLocationEscapeKind, detail: &str) {
        self.violations.push(CallLocationViolation {
            span,
            kind,
            detail: detail.to_owned(),
        });
    }

    pub(super) fn record_observation(&mut self, span: Span, role: UseRole) {
        use CallLocationEscapeKind as K;
        let (kind, msg) = if self.in_memoized {
            (
                K::MemoizedKey,
                "observed inside `@memoized` function or cache key",
            )
        } else {
            match role {
                UseRole::DiagnosticSink => {
                    self.valid_uses += 1;
                    return;
                }
                UseRole::ReturnValue if self.in_diagnostic_fn => {
                    self.valid_uses += 1;
                    return;
                }
                UseRole::Comparison => (
                    K::EqualityOrComparison,
                    "cannot participate in structural equality or ordering",
                ),
                UseRole::ReturnValue => (
                    K::PureValueReturn,
                    "cannot be returned from a pure runtime function",
                ),
                UseRole::PureValue | UseRole::Statement => (
                    K::PureComputation,
                    "cannot be observed in pure runtime computation",
                ),
            }
        };
        self.push_violation(span, kind, msg);
    }

    pub(super) fn record_diag_effect(&mut self, span: Span, detail: &str) {
        self.push_violation(span, CallLocationEscapeKind::PureComputation, detail);
    }
}

pub(super) enum Task {
    Expr(ExprId, UseRole),
    Stmt(StmtId, UseRole),
    Decl(DeclId, UseRole),
    BindLocal(SymId, bool, bool, bool),
    UntaintPat(PatId),
    EnterScope,
    PopScope,
    SetDiagRegion(bool),
    SetNestedCallable(bool),
    SetDiagLoopDepth(usize),
    RestoreFlags(bool, bool, bool, bool, usize),
}

/// Checks diagnostic-only `callLocation` discipline across `top_decls`.
pub(super) fn check_call_locations(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> CallLocationReport {
    let diag_index = collect_diag_fn_index(ast, top_decls, interner);
    let mut valid_uses = 0usize;
    let mut violations = Vec::new();

    for &decl_id in top_decls {
        let (annots, inner_id) = peel_annots(ast, decl_id);
        let in_memoized = has_annot(&annots, interner, "memoized");
        let is_diag_or_log =
            has_annot(&annots, interner, "diagnostic") || has_annot(&annots, interner, "log");
        let in_diagnostic_fn = is_diag_or_log || has_annot(&annots, interner, "law");

        let mut ctx = WalkCtx {
            ast,
            interner,
            env: ScopedDiagEnv::new(&diag_index),
            in_memoized,
            in_diagnostic_fn,
            in_diag_region: is_diag_or_log,
            in_nested_callable: is_diag_or_log,
            diag_loop_depth: 0,
            valid_uses: 0,
            violations: Vec::new(),
        };

        let mut stack = Vec::new();
        push_annot_tasks(&mut ctx, &mut stack, &annots);
        seed_decl_root(&mut ctx, &mut stack, inner_id);
        run_walk(&mut ctx, &mut stack);
        valid_uses += ctx.valid_uses;
        violations.extend(ctx.violations);
    }

    CallLocationReport {
        valid_uses,
        violations,
    }
}

fn seed_decl_root(ctx: &mut WalkCtx<'_>, stack: &mut Vec<Task>, inner_id: DeclId) {
    let span = ctx.ast.decl_span(inner_id).unwrap_or_else(Span::synthetic);
    match ctx.ast.decl(inner_id) {
        Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
            let root_role = if ctx.in_diagnostic_fn {
                UseRole::DiagnosticSink
            } else {
                UseRole::ReturnValue
            };
            stack.push(Task::Expr(*body, root_role));
            seed_param_defaults(ctx, stack, params);
        }
        Some(Decl::Bind { value, .. }) => {
            stack.push(Task::Expr(*value, UseRole::PureValue));
        }
        Some(Decl::Push { target, value }) => {
            let is_diag_port = is_diag_push_target(target, &ctx.env, ctx.interner);
            if ctx.in_diagnostic_fn && !is_primed_loop_push(target, ctx.interner) && !is_diag_port {
                ctx.record_diag_effect(
                    span,
                    "non-diagnostic external port write inside `@diagnostic` declaration",
                );
            }
            stack.extend(
                target
                    .keys
                    .iter()
                    .map(|&k| Task::Expr(k, UseRole::PureValue)),
            );
            stack.push(Task::Expr(
                *value,
                if is_diag_port {
                    UseRole::DiagnosticSink
                } else {
                    UseRole::PureValue
                },
            ));
        }
        Some(Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => {
            for b in boundaries {
                stack.push(Task::Expr(b.value, UseRole::PureValue));
                push_index_keys(stack, &b.keys);
            }
            stack.push(Task::Expr(*value, UseRole::PureValue));
            push_index_keys(stack, keys);
        }
        Some(Decl::Struct { fields, .. }) => {
            for f in fields {
                if let StructField::Typed {
                    default: Some(def), ..
                } = f
                {
                    stack.push(Task::Expr(*def, UseRole::PureValue));
                }
            }
        }
        Some(Decl::Expr(value)) => {
            stack.push(Task::Expr(
                *value,
                if ctx.in_diagnostic_fn {
                    UseRole::DiagnosticSink
                } else {
                    UseRole::Statement
                },
            ));
        }
        _ => {}
    }
}

pub(super) fn seed_param_defaults(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    params: &[zed_syntax::ast::Param],
) {
    for p in params {
        if let Some(def) = p.default {
            if ctx.is_direct_call_loc_expr(def) {
                stack.push(Task::BindLocal(p.name, true, false, true));
                if ctx.in_memoized {
                    let sp = ctx.ast.expr_span(def).unwrap_or_else(Span::synthetic);
                    ctx.record_observation(sp, UseRole::PureValue);
                } else {
                    ctx.valid_uses += 1;
                }
            } else {
                stack.push(Task::BindLocal(p.name, false, false, true));
                stack.push(Task::Expr(def, UseRole::PureValue));
            }
        } else {
            stack.push(Task::BindLocal(p.name, false, false, true));
        }
    }
}

fn run_walk(ctx: &mut WalkCtx<'_>, stack: &mut Vec<Task>) {
    while let Some(task) = stack.pop() {
        match task {
            Task::Expr(id, role) => step_expr(ctx, stack, id, role),
            Task::Stmt(id, role) => step_stmt(ctx, stack, id, role),
            Task::Decl(id, role) => step_nested_decl(ctx, stack, id, role),
            Task::BindLocal(sym, tainted, is_impure, is_unk) => {
                ctx.env.set_local_var(sym, tainted, is_impure, is_unk);
            }
            Task::UntaintPat(pid) => untaint_pattern(ctx, pid),
            Task::EnterScope => ctx.env.push_scope(),
            Task::PopScope => ctx.env.pop_scope(),
            Task::SetDiagRegion(flag) => ctx.in_diag_region = flag,
            Task::SetNestedCallable(flag) => ctx.in_nested_callable = flag,
            Task::SetDiagLoopDepth(d) => ctx.diag_loop_depth = d,
            Task::RestoreFlags(diag, memo, region, nested, loop_d) => {
                ctx.in_diagnostic_fn = diag;
                ctx.in_memoized = memo;
                ctx.in_diag_region = region;
                ctx.in_nested_callable = nested;
                ctx.diag_loop_depth = loop_d;
            }
        }
    }
}

fn sink_arg_role(ctx: &WalkCtx<'_>, sym: SymId, role: UseRole) -> UseRole {
    if ctx.env.is_effective_diagnostic_sink(ctx.interner, sym) {
        if role.allows_diagnostic_sink() {
            UseRole::DiagnosticSink
        } else {
            role.into_value_role()
        }
    } else {
        UseRole::PureValue
    }
}

fn step_expr(ctx: &mut WalkCtx<'_>, stack: &mut Vec<Task>, id: ExprId, role: UseRole) {
    let Some(expr) = ctx.ast.expr(id) else {
        return;
    };
    let span = ctx.ast.expr_span(id).unwrap_or_else(Span::synthetic);
    match expr {
        Expr::Name(sym) => {
            if ctx.is_call_location_sym(*sym)
                || (ctx.env.is_leaking_diag_fn(*sym) && !role.allows_diagnostic_sink())
            {
                ctx.record_observation(span, role);
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let is_cmp = matches!(
                op,
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            );
            let child_role = if is_cmp {
                UseRole::Comparison
            } else if role == UseRole::DiagnosticSink {
                UseRole::DiagnosticSink
            } else {
                UseRole::PureValue
            };
            stack.extend([Task::Expr(*rhs, child_role), Task::Expr(*lhs, child_role)]);
        }
        Expr::InfixCall { op, lhs, rhs } => {
            if ctx.in_diag_region && ctx.env.is_effectful_callee(ctx.interner, *op, false) {
                ctx.record_diag_effect(span, "effectful call inside `@diagnostic` region");
            }
            if ctx.env.is_leaking_diag_fn(*op) && !role.allows_diagnostic_sink() {
                ctx.record_observation(span, role);
            }
            let child_role = sink_arg_role(ctx, *op, role);
            let synth = [
                CallArg {
                    label: None,
                    value: Some(*rhs),
                    span,
                },
                CallArg {
                    label: None,
                    value: Some(*lhs),
                    span,
                },
            ];
            push_call_args_in_role(ctx, stack, None, &synth, child_role);
        }
        Expr::Call { callee, args } => step_call_expr(ctx, stack, *callee, args, span, role),
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            step_method_call_expr(ctx, stack, *receiver, *method, args, span, role);
        }
        Expr::MutMethodCall { receiver, args, .. } => {
            if ctx.in_diag_region {
                ctx.record_diag_effect(
                    span,
                    "non-diagnostic mutating call inside `@diagnostic` region",
                );
            }
            args.iter()
                .for_each(|a| push_arg(ctx, stack, a, UseRole::PureValue));
            stack.push(Task::Expr(*receiver, UseRole::PureValue));
        }
        _ => step_expr_compound(ctx, stack, expr, role),
    }
}

fn step_method_call_expr(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    receiver: ExprId,
    method: SymId,
    args: &[CallArg],
    span: Span,
    role: UseRole,
) {
    if ctx.in_diag_region
        && call_has_diag_effect(ctx.ast, ctx.interner, &mut ctx.env, method, args, false)
    {
        ctx.record_diag_effect(span, "effectful call inside `@diagnostic` region");
    }
    if ctx.env.is_leaking_diag_fn(method) && !role.allows_diagnostic_sink() {
        ctx.record_observation(span, role);
    }
    let arg_role = sink_arg_role(ctx, method, role);
    push_call_args_in_role(ctx, stack, Some(receiver), args, arg_role);
}

fn push_call_args_in_role(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    receiver: Option<ExprId>,
    args: &[CallArg],
    arg_role: UseRole,
) {
    let enter_diag = arg_role == UseRole::DiagnosticSink && !ctx.in_diag_region;
    if enter_diag {
        stack.push(Task::SetDiagRegion(false));
    }
    args.iter().for_each(|a| push_arg(ctx, stack, a, arg_role));
    if let Some(r) = receiver {
        stack.push(Task::Expr(r, arg_role));
    }
    if enter_diag {
        stack.push(Task::SetDiagRegion(true));
    }
}

fn step_call_expr(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    callee: ExprId,
    args: &[CallArg],
    span: Span,
    role: UseRole,
) {
    if let Some(Expr::Name(sym)) = ctx.ast.expr(callee) {
        if ctx.in_diag_region
            && call_has_diag_effect(ctx.ast, ctx.interner, &mut ctx.env, *sym, args, true)
        {
            ctx.record_diag_effect(span, "effectful call inside `@diagnostic` region");
        }
        if ctx.is_call_location_sym(*sym) {
            ctx.record_observation(span, role.into_value_role());
        } else if ctx.env.is_leaking_diag_fn(*sym) && !role.allows_diagnostic_sink() {
            ctx.record_observation(span, role);
        }
        let arg_role = sink_arg_role(ctx, *sym, role);
        push_call_args_in_role(ctx, stack, None, args, arg_role);
    } else {
        if ctx.in_diag_region && !matches!(ctx.ast.expr(callee), Some(Expr::Lambda { .. })) {
            ctx.record_diag_effect(
                span,
                "indirect call with unknown effect inside `@diagnostic` region",
            );
        }
        args.iter()
            .for_each(|a| push_arg(ctx, stack, a, UseRole::PureValue));
        stack.push(Task::Expr(callee, UseRole::PureValue));
    }
}

pub(super) fn push_arg(ctx: &mut WalkCtx<'_>, stack: &mut Vec<Task>, arg: &CallArg, role: UseRole) {
    if let Some(v) = arg.value {
        stack.push(Task::Expr(v, role));
    } else if let Some(label) = arg.label
        && (ctx.is_call_location_sym(label)
            || (ctx.env.is_leaking_diag_fn(label) && !role.allows_diagnostic_sink()))
    {
        ctx.record_observation(arg.span, role);
    }
}

pub(super) fn push_annot_tasks(ctx: &mut WalkCtx<'_>, stack: &mut Vec<Task>, annots: &[Annot]) {
    let prev_diag = ctx.in_diag_region;
    for a in annots {
        let name = sym_str(ctx.interner, a.name);
        let is_diag_annot = matches!(name, "log" | "diagnostic");
        let role = if is_diag_annot || matches!(name, "ensure" | "invariant" | "law") {
            UseRole::DiagnosticSink
        } else {
            UseRole::PureValue
        };
        let enter_diag = is_diag_annot && !prev_diag;
        if enter_diag {
            stack.push(Task::SetDiagRegion(false));
        }
        a.args
            .iter()
            .for_each(|arg| push_arg(ctx, stack, arg, role));
        if enter_diag {
            stack.push(Task::SetDiagRegion(true));
        }
    }
}
