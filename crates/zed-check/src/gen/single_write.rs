//! Path-sensitive single-mutation-per-iteration loop analysis (`R9-04`,
//! `design/03-05b §3`): emits `E_DUPLICATE_NEXT_STATE_ASSIGN` on any
//! statically reachable path writing a loop-carried `x'` more than once and
//! `W_REDUNDANT_SELF_NEXT_ASSIGN` on no-op `x' = x;` self-assignments.

#![forbid(unsafe_code)]

#[path = "single_write/control.rs"]
mod control;
#[path = "single_write/diag.rs"]
mod diag;
#[path = "single_write/env.rs"]
mod env;
#[path = "single_write/lattice.rs"]
mod lattice;
#[path = "single_write/nested.rs"]
mod nested;
#[path = "single_write/transfer.rs"]
mod transfer;
#[path = "single_write/trip.rs"]
mod trip;
#[path = "single_write/writes.rs"]
mod writes;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BoundaryItem, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget, Stmt, StmtId,
    StructField, analyze_loop_syntax,
};

use crate::effects::push_non_block_children;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

/// Discovered live `Expr::Loop` together with its owned loop-carried variables.
pub(super) struct LoopEntry {
    pub(super) body: ExprId,
    pub(super) own_vars: FastHashSet<SymId>,
    pub(super) init_defs: FastHashMap<SymId, DefId>,
}

/// Runs the single-mutation lattice over every live `loop` in the unit.
pub(crate) fn check_unit_single_write(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
) {
    let loops = discover_unit_loops(env, inputs, top_decls);
    for entry in &loops {
        transfer::check_loop(env, inputs, entry);
    }
}

enum DiscoverTask {
    Decl(DeclId),
    Stmt(StmtId),
    Expr(ExprId),
    PushLoopScope(Vec<SymId>),
    PopLoopScope(usize),
    PushCallableBarrier,
    PopCallableBarrier,
}

/// Iteratively discovers every live `Expr::Loop` across `top_decls` (including
/// inside nested functions, methods, lambdas, and nested loops), computing each
/// loop's owned generation variables without capturing outer-loop variables.
fn discover_unit_loops(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
) -> Vec<LoopEntry> {
    let mut out = Vec::new();
    let mut outer_stack: Vec<SymId> = Vec::new();
    let mut callable_base: Vec<usize> = vec![0];
    let mut child_buf: Vec<ExprId> = Vec::new();
    let mut work: Vec<DiscoverTask> = top_decls
        .iter()
        .rev()
        .copied()
        .map(DiscoverTask::Decl)
        .collect();

    while let Some(task) = work.pop() {
        match task {
            DiscoverTask::PushLoopScope(vars) => outer_stack.extend(vars),
            DiscoverTask::PopLoopScope(prev_len) => outer_stack.truncate(prev_len),
            DiscoverTask::PushCallableBarrier => callable_base.push(outer_stack.len()),
            DiscoverTask::PopCallableBarrier => {
                if callable_base.len() > 1 {
                    let _ = callable_base.pop();
                }
            }
            DiscoverTask::Decl(did) => push_decl_discover_tasks(inputs.ast, did, &mut work),
            DiscoverTask::Stmt(sid) => push_stmt_discover_tasks(inputs.ast, sid, &mut work),
            DiscoverTask::Expr(eid) => {
                if env.effects.dead_branches.is_branch_dead(eid) {
                    continue;
                }
                let base = callable_base.last().copied().unwrap_or(0);
                step_expr_discover(
                    env,
                    inputs,
                    eid,
                    &outer_stack[base..],
                    outer_stack.len(),
                    &mut child_buf,
                    &mut work,
                    &mut out,
                );
            }
        }
    }
    out
}

fn push_decl_discover_tasks(ast: &AstArena, mut did: DeclId, work: &mut Vec<DiscoverTask>) {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
        did = *decl;
    }
    let Some(decl) = ast.decl(did) else {
        return;
    };
    match decl {
        Decl::Function {
            params,
            body,
            tests,
            ..
        }
        | Decl::Method {
            params,
            body,
            tests,
            ..
        } => {
            work.push(DiscoverTask::PopCallableBarrier);
            for tc in tests.iter().rev() {
                work.push(DiscoverTask::Expr(tc.expected));
                work.push(DiscoverTask::Expr(tc.input));
            }
            work.push(DiscoverTask::Expr(*body));
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    work.push(DiscoverTask::Expr(d));
                }
            }
            work.push(DiscoverTask::PushCallableBarrier);
        }
        Decl::Struct { fields, .. } => {
            for f in fields.iter().rev() {
                if let StructField::Typed {
                    default: Some(d), ..
                } = f
                {
                    work.push(DiscoverTask::Expr(*d));
                }
            }
        }
        Decl::Bind { value, .. } | Decl::Expr(value) => work.push(DiscoverTask::Expr(*value)),
        Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => push_indexed_discover(keys, *value, boundaries, work),
        Decl::Push { target, value } => {
            work.push(DiscoverTask::Expr(*value));
            for &k in target.keys.iter().rev() {
                work.push(DiscoverTask::Expr(k));
            }
        }
        _ => {}
    }
}

fn push_stmt_discover_tasks(ast: &AstArena, sid: StmtId, work: &mut Vec<DiscoverTask>) {
    let Some(stmt) = ast.stmt(sid) else {
        return;
    };
    match stmt {
        Stmt::Decl(did) => work.push(DiscoverTask::Decl(*did)),
        Stmt::Bind { value, .. }
        | Stmt::While(value)
        | Stmt::Until(value)
        | Stmt::Emit {
            target: None,
            value,
        }
        | Stmt::Expr(value) => work.push(DiscoverTask::Expr(*value)),
        Stmt::Initial { target, value, .. } => {
            work.push(DiscoverTask::Expr(*value));
            if let InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } =
                target
            {
                push_keys_discover(keys, work);
            }
        }
        Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => push_indexed_discover(keys, *value, boundaries, work),
        Stmt::Push { target, value }
        | Stmt::Emit {
            target: Some(target),
            value,
        } => {
            work.push(DiscoverTask::Expr(*value));
            for &k in target.keys.iter().rev() {
                work.push(DiscoverTask::Expr(k));
            }
        }
        Stmt::Return(vals) => {
            for &v in vals.iter().rev() {
                work.push(DiscoverTask::Expr(v));
            }
        }
        Stmt::Break | Stmt::Error => {}
    }
}

fn push_indexed_discover(
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    work: &mut Vec<DiscoverTask>,
) {
    for b in boundaries.iter().rev() {
        work.push(DiscoverTask::Expr(b.value));
        push_keys_discover(&b.keys, work);
    }
    work.push(DiscoverTask::Expr(value));
    push_keys_discover(keys, work);
}

fn push_keys_discover(keys: &[IndexKey], work: &mut Vec<DiscoverTask>) {
    for key in keys.iter().rev() {
        match *key {
            IndexKey::Bound { iter, .. } => work.push(DiscoverTask::Expr(iter)),
            IndexKey::Expr { expr, .. } => work.push(DiscoverTask::Expr(expr)),
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative loop discovery threads env, inputs, scope slices, scratch buffer, worklist, and output"
)]
fn step_expr_discover(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    eid: ExprId,
    active_outer: &[SymId],
    prev_outer_len: usize,
    child_buf: &mut Vec<ExprId>,
    work: &mut Vec<DiscoverTask>,
    out: &mut Vec<LoopEntry>,
) {
    let Some(expr) = inputs.ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Lambda { params, body } => {
            work.push(DiscoverTask::PopCallableBarrier);
            work.push(DiscoverTask::Expr(*body));
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    work.push(DiscoverTask::Expr(d));
                }
            }
            work.push(DiscoverTask::PushCallableBarrier);
        }
        Expr::Loop { body, .. } => {
            let entry = build_loop_entry(env, inputs, eid, *body, active_outer);
            let pushed_vars: Vec<SymId> = entry.own_vars.iter().copied().collect();
            out.push(entry);
            schedule_loop_discover_children(inputs.ast, *body, pushed_vars, prev_outer_len, work);
        }
        Expr::Block { stmts, tail } => {
            if let Some(t) = *tail {
                work.push(DiscoverTask::Expr(t));
            }
            for &s in stmts.iter().rev() {
                work.push(DiscoverTask::Stmt(s));
            }
        }
        _ => {
            child_buf.clear();
            push_non_block_children(expr, child_buf);
            for &child in child_buf.iter().rev() {
                work.push(DiscoverTask::Expr(child));
            }
        }
    }
}

fn build_loop_entry(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    loop_id: ExprId,
    body: ExprId,
    active_outer: &[SymId],
) -> LoopEntry {
    let summary = analyze_loop_syntax(inputs.ast, inputs.interner, loop_id);
    let mut own_vars = FastHashSet::default();
    let mut init_defs = FastHashMap::default();
    for init in &summary.initials {
        let Some(Stmt::Initial { target, .. }) = inputs.ast.stmt(init.stmt) else {
            continue;
        };
        record_init_target_defs(env, target, init.span, &mut own_vars, &mut init_defs);
    }
    for upd in &summary.gen_updates {
        let key = upd.base_sym.unwrap_or(upd.sym);
        if !active_outer.contains(&key) {
            own_vars.insert(key);
        }
    }
    LoopEntry {
        body,
        own_vars,
        init_defs,
    }
}

fn record_init_target_defs(
    env: &TypeEnv,
    target: &InitTarget,
    span: Span,
    own_vars: &mut FastHashSet<SymId>,
    init_defs: &mut FastHashMap<SymId, DefId>,
) {
    let mut add = |sym: SymId| {
        own_vars.insert(sym);
        if !init_defs.contains_key(&sym)
            && let Some(def_id) = env.binder_def(sym, span)
        {
            init_defs.insert(sym, def_id);
        }
    };
    match target {
        InitTarget::Typed { name, .. } | InitTarget::Indexed { name, .. } => add(*name),
        InitTarget::Names(names) => {
            for &n in names {
                add(n);
            }
        }
        InitTarget::FrameBoundary { field, .. } => add(*field),
    }
}

fn schedule_loop_discover_children(
    ast: &AstArena,
    body: ExprId,
    own_vars: Vec<SymId>,
    prev_outer_len: usize,
    work: &mut Vec<DiscoverTask>,
) {
    work.push(DiscoverTask::PopLoopScope(prev_outer_len));
    if let Some(Expr::Block { stmts, tail }) = ast.expr(body) {
        if let Some(t) = *tail {
            work.push(DiscoverTask::Expr(t));
        }
        for &s in stmts.iter().rev() {
            if !matches!(ast.stmt(s), Some(Stmt::Initial { .. })) {
                work.push(DiscoverTask::Stmt(s));
            }
        }
        work.push(DiscoverTask::PushLoopScope(own_vars));
        for &s in stmts.iter().rev() {
            if matches!(ast.stmt(s), Some(Stmt::Initial { .. })) {
                work.push(DiscoverTask::Stmt(s));
            }
        }
    } else {
        work.push(DiscoverTask::Expr(body));
        work.push(DiscoverTask::PushLoopScope(own_vars));
    }
}
