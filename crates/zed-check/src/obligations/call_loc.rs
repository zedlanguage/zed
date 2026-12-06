//! Strictly iterative `O(V + E)` diagnostic-only `callLocation` purity checker
//! (`design/04-06 §1.1(6)`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, BinOp, CallArg, Decl, DeclId, Expr, ExprId, PatId, StmtId};

use super::call_loc_hash::{
    CALL_LOCATION_IDENT, DiagFnIndex, collect_diag_fn_index, has_annot, peel_annots, sym_str,
};
use super::call_loc_walk::{step_expr_compound, step_nested_decl, step_stmt};
use super::model::{CallLocationEscapeKind, CallLocationViolation};

/// Result of scanning a compilation unit for `callLocation` usage.
pub(super) struct CallLocationReport {
    pub(super) valid_uses: usize,
    pub(super) violations: Vec<CallLocationViolation>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum UseRole {
    DiagnosticSink,
    ReturnValue,
    Comparison,
    PureValue,
}

pub(super) struct WalkCtx<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) diag_index: &'a DiagFnIndex,
    pub(super) in_memoized: bool,
    pub(super) in_diagnostic_fn: bool,
    pub(super) tainted: FastHashSet<SymId>,
    pub(super) undo: Vec<(SymId, bool)>,
    pub(super) marks: Vec<usize>,
    pub(super) local_diag: FastHashMap<SymId, bool>,
    pub(super) diag_undo: Vec<(SymId, Option<bool>)>,
    pub(super) diag_marks: Vec<usize>,
    pub(super) valid_uses: usize,
    pub(super) violations: Vec<CallLocationViolation>,
}

impl WalkCtx<'_> {
    pub(super) fn push_scope(&mut self) {
        self.marks.push(self.undo.len());
        self.diag_marks.push(self.diag_undo.len());
    }

    pub(super) fn pop_scope(&mut self) {
        if let Some(mark) = self.marks.pop() {
            while self.undo.len() > mark {
                if let Some((sym, prev)) = self.undo.pop() {
                    if prev {
                        self.tainted.insert(sym);
                    } else {
                        self.tainted.remove(&sym);
                    }
                }
            }
        }
        if let Some(mark) = self.diag_marks.pop() {
            while self.diag_undo.len() > mark {
                if let Some((sym, prev)) = self.diag_undo.pop() {
                    match prev {
                        Some(v) => {
                            self.local_diag.insert(sym, v);
                        }
                        None => {
                            self.local_diag.remove(&sym);
                        }
                    }
                }
            }
        }
    }

    pub(super) fn set_taint(&mut self, sym: SymId, is_tainted: bool) {
        let prev = self.tainted.contains(&sym);
        if is_tainted {
            self.tainted.insert(sym);
        } else {
            self.tainted.remove(&sym);
        }
        self.undo.push((sym, prev));
        self.set_local_diag(sym, false);
    }

    pub(super) fn set_local_diag(&mut self, sym: SymId, is_diag: bool) {
        let prev = self.local_diag.insert(sym, is_diag);
        self.diag_undo.push((sym, prev));
    }

    pub(super) fn is_effective_diagnostic_sink(&self, sym: SymId) -> bool {
        if let Some(&ov) = self.local_diag.get(&sym) {
            return ov;
        }
        self.diag_index.is_top_diagnostic(self.interner, sym)
    }

    pub(super) fn is_call_location_sym(&self, sym: SymId) -> bool {
        sym_str(self.interner, sym) == CALL_LOCATION_IDENT || self.tainted.contains(&sym)
    }

    pub(super) fn is_direct_call_loc_expr(&self, expr_id: ExprId) -> bool {
        matches!(self.ast.expr(expr_id), Some(Expr::Name(s)) if self.is_call_location_sym(*s))
    }

    pub(super) fn record_observation(&mut self, span: Span, role: UseRole) {
        if self.in_memoized {
            self.violations.push(CallLocationViolation {
                span,
                kind: CallLocationEscapeKind::MemoizedKey,
                detail: "observed inside `@memoized` function or cache key".to_owned(),
            });
            return;
        }
        match role {
            UseRole::DiagnosticSink => self.valid_uses += 1,
            UseRole::Comparison => self.violations.push(CallLocationViolation {
                span,
                kind: CallLocationEscapeKind::EqualityOrComparison,
                detail: "cannot participate in structural equality or ordering".to_owned(),
            }),
            UseRole::ReturnValue => {
                if self.in_diagnostic_fn {
                    self.valid_uses += 1;
                } else {
                    self.violations.push(CallLocationViolation {
                        span,
                        kind: CallLocationEscapeKind::PureValueReturn,
                        detail: "cannot be returned from a pure runtime function".to_owned(),
                    });
                }
            }
            UseRole::PureValue => self.violations.push(CallLocationViolation {
                span,
                kind: CallLocationEscapeKind::PureComputation,
                detail: "cannot be observed in pure runtime computation".to_owned(),
            }),
        }
    }
}

pub(super) enum Task {
    Expr(ExprId, UseRole),
    Stmt(StmtId, UseRole),
    Decl(DeclId),
    BindTaint(SymId, bool),
    UntaintPat(PatId),
    EnterScope,
    PopScope,
    RestoreFlags(bool, bool),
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
        let in_diagnostic_fn = has_annot(&annots, interner, "diagnostic")
            || has_annot(&annots, interner, "log")
            || has_annot(&annots, interner, "law");

        let mut ctx = WalkCtx {
            ast,
            interner,
            diag_index: &diag_index,
            in_memoized,
            in_diagnostic_fn,
            tainted: FastHashSet::default(),
            undo: Vec::new(),
            marks: Vec::new(),
            local_diag: FastHashMap::default(),
            diag_undo: Vec::new(),
            diag_marks: Vec::new(),
            valid_uses: 0,
            violations: Vec::new(),
        };

        let mut stack = Vec::new();
        push_annot_tasks(&mut stack, &annots, interner);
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
        Some(Decl::Bind { value, .. } | Decl::Push { value, .. }) => {
            stack.push(Task::Expr(*value, UseRole::PureValue));
        }
        Some(Decl::IndexedDef {
            value, boundaries, ..
        }) => {
            for b in boundaries {
                stack.push(Task::Expr(b.value, UseRole::PureValue));
            }
            stack.push(Task::Expr(*value, UseRole::PureValue));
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
                stack.push(Task::BindTaint(p.name, true));
                if ctx.in_memoized {
                    let sp = ctx.ast.expr_span(def).unwrap_or_else(Span::synthetic);
                    ctx.record_observation(sp, UseRole::PureValue);
                } else {
                    ctx.valid_uses += 1;
                }
            } else {
                stack.push(Task::BindTaint(p.name, false));
                stack.push(Task::Expr(def, UseRole::PureValue));
            }
        } else {
            stack.push(Task::BindTaint(p.name, false));
        }
    }
}

fn run_walk(ctx: &mut WalkCtx<'_>, stack: &mut Vec<Task>) {
    while let Some(task) = stack.pop() {
        match task {
            Task::Expr(id, role) => step_expr(ctx, stack, id, role),
            Task::Stmt(id, role) => step_stmt(ctx, stack, id, role),
            Task::Decl(id) => step_nested_decl(ctx, stack, id),
            Task::BindTaint(sym, tainted) => ctx.set_taint(sym, tainted),
            Task::UntaintPat(pid) => untaint_pattern(ctx, pid),
            Task::EnterScope => ctx.push_scope(),
            Task::PopScope => ctx.pop_scope(),
            Task::RestoreFlags(diag, memo) => {
                ctx.in_diagnostic_fn = diag;
                ctx.in_memoized = memo;
            }
        }
    }
}

fn untaint_pattern(ctx: &mut WalkCtx<'_>, root: PatId) {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ctx.ast.pat(pid) else {
            continue;
        };
        match pat {
            zed_syntax::ast::Pat::Name(sym) => ctx.set_taint(*sym, false),
            zed_syntax::ast::Pat::Is {
                binder: Some(sym), ..
            } => ctx.set_taint(*sym, false),
            zed_syntax::ast::Pat::Tuple(ps) | zed_syntax::ast::Pat::Or(ps) => {
                stack.extend(ps.iter().copied());
            }
            zed_syntax::ast::Pat::Atom {
                fields, positional, ..
            } => {
                stack.extend(positional.iter().copied());
                for f in fields {
                    if let Some(p) = f.pat {
                        stack.push(p);
                    } else {
                        ctx.set_taint(f.name, false);
                    }
                }
            }
            zed_syntax::ast::Pat::Ctor { fields, .. } | zed_syntax::ast::Pat::Record(fields) => {
                for f in fields {
                    if let Some(p) = f.pat {
                        stack.push(p);
                    } else {
                        ctx.set_taint(f.name, false);
                    }
                }
            }
            zed_syntax::ast::Pat::List { items, rest } => {
                stack.extend(items.iter().copied());
                if let Some(r) = rest {
                    ctx.set_taint(*r, false);
                }
            }
            _ => {}
        }
    }
}

fn step_expr(ctx: &mut WalkCtx<'_>, stack: &mut Vec<Task>, id: ExprId, role: UseRole) {
    let Some(expr) = ctx.ast.expr(id) else {
        return;
    };
    let span = ctx.ast.expr_span(id).unwrap_or_else(Span::synthetic);
    match expr {
        Expr::Name(sym) => {
            if ctx.is_call_location_sym(*sym) {
                ctx.record_observation(span, role);
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let child_role = if matches!(
                op,
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            ) {
                UseRole::Comparison
            } else if role == UseRole::DiagnosticSink {
                UseRole::DiagnosticSink
            } else {
                UseRole::PureValue
            };
            stack.push(Task::Expr(*rhs, child_role));
            stack.push(Task::Expr(*lhs, child_role));
        }
        Expr::InfixCall { op, lhs, rhs } => {
            let child_role = if ctx.is_effective_diagnostic_sink(*op) {
                UseRole::DiagnosticSink
            } else {
                UseRole::PureValue
            };
            stack.push(Task::Expr(*rhs, child_role));
            stack.push(Task::Expr(*lhs, child_role));
        }
        Expr::Call { callee, args } => {
            let arg_role = if is_diagnostic_callee(ctx, *callee) {
                UseRole::DiagnosticSink
            } else {
                UseRole::PureValue
            };
            for arg in args {
                push_arg(ctx, stack, arg, arg_role);
            }
            stack.push(Task::Expr(*callee, UseRole::PureValue));
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        }
        | Expr::MutMethodCall {
            receiver,
            method,
            args,
        } => {
            let arg_role = if ctx.is_effective_diagnostic_sink(*method) {
                UseRole::DiagnosticSink
            } else {
                UseRole::PureValue
            };
            for arg in args {
                push_arg(ctx, stack, arg, arg_role);
            }
            stack.push(Task::Expr(*receiver, arg_role));
        }
        _ => step_expr_compound(ctx, stack, expr, role),
    }
}

pub(super) fn push_arg(ctx: &mut WalkCtx<'_>, stack: &mut Vec<Task>, arg: &CallArg, role: UseRole) {
    if let Some(v) = arg.value {
        stack.push(Task::Expr(v, role));
    } else if let Some(label) = arg.label
        && ctx.is_call_location_sym(label)
    {
        ctx.record_observation(arg.span, role);
    }
}

pub(super) fn push_annot_tasks(stack: &mut Vec<Task>, annots: &[Annot], interner: &Interner) {
    for a in annots {
        let name = sym_str(interner, a.name);
        let role = if matches!(name, "ensure" | "invariant" | "law" | "log" | "diagnostic") {
            UseRole::DiagnosticSink
        } else {
            UseRole::PureValue
        };
        for arg in &a.args {
            if let Some(v) = arg.value {
                stack.push(Task::Expr(v, role));
            }
        }
    }
}

fn is_diagnostic_callee(ctx: &WalkCtx<'_>, callee: ExprId) -> bool {
    match ctx.ast.expr(callee) {
        Some(Expr::Name(sym)) => ctx.is_effective_diagnostic_sink(*sym),
        _ => false,
    }
}
