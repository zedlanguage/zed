//! Algebraic injectivity verification for keyed `*.` mutating writes inside
//! `for` and `IndexedDef` bodies (`design/03-04 §4.1`, `design/06-04 §4.3 #24`).

use zed_domains::{InjectivityOutcome, KeyDomain, KeyExpr, check_injective};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, Expr, ExprId, InitTarget, Pat, PatId, Stmt, StmtId,
};
use zed_types::TypeId;

use crate::env::TypeEnv;
use crate::gen_check::boundary_expr::push_expr_children;
use crate::infer::CheckInputs;
use crate::witness::{
    KeyMapCheckResult, WitnessContext, check_key_map_expr, extract_key_expr, type_to_key_domain,
};

pub(crate) const MASKED_KEY_SYM: SymId = SymId(u32::MAX);
pub(crate) const MASKED_KEY_DEF: DefId = DefId(u32::MAX);

/// Diagnostic code: keyed `*.` mutating call inside a `for` or `IndexedDef`
/// uses a non-injective or unverified index expression (`design/03-04 §4.1`).
pub const E_GEN_NON_INJECTIVE_MUT_KEY: &str = "E_GEN_NON_INJECTIVE_MUT_KEY";

/// Violation emitted when a `*.` mutating call inside a `for` or `IndexedDef`
/// over a domain of size `> 1` either lacks any key index or fails the
/// algebraic injectivity catalog (`design/03-04 §4.1`, `design/06-04 §4.3 #24`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NonInjectiveMutViolation {
    /// Expression handle of the colliding `*.` call.
    pub expr: ExprId,
    /// Source span of the `*.` call.
    pub span: Span,
    /// True when the receiver has no index expressions at all (`acc*.push(x)`).
    pub unindexed: bool,
    /// Human-readable reason / collision witness summary.
    pub reason: String,
}

enum MutScanTask {
    Expr(ExprId),
    PushShadow(Vec<SymId>),
    PopShadow(Vec<SymId>),
}

struct MutScanState<'a> {
    base_ctx: WitnessContext<'a>,
    base_domains: Vec<KeyDomain>,
    key_syms: FastHashSet<SymId>,
    shadowed: FastHashMap<SymId, u32>,
    shadow_count: usize,
    source: Option<&'a str>,
    violations: Vec<NonInjectiveMutViolation>,
}

/// Iteratively inspects `body` for `*.` mutating calls, verifying that every
/// keyed `*.` write over `key_params` carries a verified
/// [`zed_domains::InjectivityWitness`] (Entries 1–10), descending into
/// `Stmt::Decl` and non-shadowing `Expr::Loop` bodies.
#[must_use]
pub fn find_non_injective_mut_calls(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    body: ExprId,
    key_params: &[(SymId, Option<DefId>, TypeId)],
) -> Vec<NonInjectiveMutViolation> {
    let mut state = MutScanState {
        base_ctx: WitnessContext {
            ast: inputs.ast,
            resolved: inputs.resolved,
            interner: inputs.interner,
            arena: &env.arena,
            key_params: key_params.to_vec(),
            value_param: None,
            injective_fns: env.remaps.injective_fns.clone(),
            unique_fields: env.remaps.unique_fields.clone(),
        },
        base_domains: key_params
            .iter()
            .map(|&(_, _, ty)| type_to_key_domain(&env.arena, ty))
            .collect(),
        key_syms: key_params
            .iter()
            .filter(|&&(s, _, _)| s != MASKED_KEY_SYM)
            .map(|&(s, _, _)| s)
            .collect(),
        shadowed: FastHashMap::default(),
        shadow_count: 0,
        source: inputs.source,
        violations: Vec::new(),
    };

    let mut tasks = vec![MutScanTask::Expr(body)];
    let mut child_buf = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            MutScanTask::PushShadow(syms) => apply_shadow(&mut state, syms, true),
            MutScanTask::PopShadow(syms) => apply_shadow(&mut state, syms, false),
            MutScanTask::Expr(eid) => {
                step_mut_scan_expr(&mut state, eid, &mut tasks, &mut child_buf);
            }
        }
    }
    state.violations
}

fn apply_shadow(state: &mut MutScanState<'_>, syms: Vec<SymId>, push: bool) {
    for s in syms {
        if push {
            let e = state.shadowed.entry(s).or_insert(0);
            if *e == 0 && state.key_syms.contains(&s) {
                state.shadow_count += 1;
            }
            *e += 1;
        } else if let Some(e) = state.shadowed.get_mut(&s) {
            *e = e.saturating_sub(1);
            if *e == 0 && state.key_syms.contains(&s) {
                state.shadow_count = state.shadow_count.saturating_sub(1);
            }
        }
    }
}

fn step_mut_scan_expr(
    state: &mut MutScanState<'_>,
    eid: ExprId,
    tasks: &mut Vec<MutScanTask>,
    child_buf: &mut Vec<ExprId>,
) {
    let ast = state.base_ctx.ast;
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Lambda { .. } => {}
        Expr::Loop { step_var, body: lb } => {
            if let Some(sv) = *step_var {
                tasks.push(MutScanTask::PopShadow(vec![sv]));
                tasks.push(MutScanTask::Expr(*lb));
                tasks.push(MutScanTask::PushShadow(vec![sv]));
            } else {
                tasks.push(MutScanTask::Expr(*lb));
            }
        }
        Expr::For {
            gens,
            guard,
            body: fb,
        } => push_for_scan_tasks(gens, *guard, *fb, tasks),
        Expr::MutMethodCall { receiver, args, .. } => {
            check_mut_receiver_injective(state, eid, *receiver);
            tasks.push(MutScanTask::Expr(*receiver));
            for a in args {
                if let Some(v) = a.value {
                    tasks.push(MutScanTask::Expr(v));
                }
            }
        }
        Expr::Block { stmts, tail } => push_block_scan_tasks(ast, stmts, *tail, tasks),
        Expr::Match { scrutinee, arms } => {
            for arm in arms.iter().rev() {
                push_arm_scan_tasks(ast, Some(arm.pat), arm.guard, arm.body, tasks);
            }
            tasks.push(MutScanTask::Expr(*scrutinee));
        }
        Expr::Else { expr: base, arms } => {
            for arm in arms.iter().rev() {
                push_arm_scan_tasks(ast, arm.pat, None, arm.body, tasks);
            }
            tasks.push(MutScanTask::Expr(*base));
        }
        _ => {
            child_buf.clear();
            push_expr_children(ast, expr, child_buf);
            tasks.extend(child_buf.drain(..).map(MutScanTask::Expr));
        }
    }
}

fn push_arm_scan_tasks(
    ast: &AstArena,
    pat: Option<PatId>,
    guard: Option<ExprId>,
    body: ExprId,
    tasks: &mut Vec<MutScanTask>,
) {
    let mut binders = Vec::new();
    if let Some(pid) = pat {
        collect_pat_binders(ast, pid, &mut binders);
    }
    if !binders.is_empty() {
        tasks.push(MutScanTask::PopShadow(binders.clone()));
    }
    tasks.push(MutScanTask::Expr(body));
    if let Some(gd) = guard {
        tasks.push(MutScanTask::Expr(gd));
    }
    if !binders.is_empty() {
        tasks.push(MutScanTask::PushShadow(binders));
    }
}

fn push_for_scan_tasks(
    gens: &[zed_syntax::ast::ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    tasks: &mut Vec<MutScanTask>,
) {
    let mut all_sh = Vec::new();
    for g in gens {
        collect_bind_targets(&g.binders, &mut all_sh);
    }
    if !all_sh.is_empty() {
        tasks.push(MutScanTask::PopShadow(all_sh));
    }
    tasks.push(MutScanTask::Expr(body));
    if let Some(gd) = guard {
        tasks.push(MutScanTask::Expr(gd));
    }
    for g in gens.iter().rev() {
        let mut g_sh = Vec::new();
        collect_bind_targets(&g.binders, &mut g_sh);
        if !g_sh.is_empty() {
            tasks.push(MutScanTask::PushShadow(g_sh));
        }
        tasks.push(MutScanTask::Expr(g.iter));
    }
}

fn collect_bind_targets(targets: &[BindTarget], out: &mut Vec<SymId>) {
    for t in targets {
        if let BindTarget::Name(sym) = *t {
            out.push(sym);
        }
    }
}

fn push_block_scan_tasks(
    ast: &AstArena,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    tasks: &mut Vec<MutScanTask>,
) {
    let mut all_binders = Vec::new();
    let mut per_stmt: Vec<(Vec<ExprId>, Vec<SymId>)> = Vec::with_capacity(stmts.len());
    for &sid in stmts {
        let (mut exprs, mut binders) = (Vec::new(), Vec::new());
        collect_stmt_scan_parts(ast, sid, &mut exprs, &mut binders);
        all_binders.extend(binders.iter().copied());
        per_stmt.push((exprs, binders));
    }
    if !all_binders.is_empty() {
        tasks.push(MutScanTask::PopShadow(all_binders));
    }
    if let Some(t) = tail {
        tasks.push(MutScanTask::Expr(t));
    }
    for (exprs, binders) in per_stmt.into_iter().rev() {
        if !binders.is_empty() {
            tasks.push(MutScanTask::PushShadow(binders));
        }
        tasks.extend(exprs.into_iter().rev().map(MutScanTask::Expr));
    }
}

fn collect_stmt_scan_parts(
    ast: &AstArena,
    sid: StmtId,
    exprs: &mut Vec<ExprId>,
    binders: &mut Vec<SymId>,
) {
    match ast.stmt(sid) {
        Some(Stmt::Bind { targets, value, .. }) => {
            exprs.push(*value);
            collect_bind_targets(targets, binders);
        }
        Some(Stmt::Initial { target, value, .. }) => {
            exprs.push(*value);
            match target {
                InitTarget::Typed { name, .. } => binders.push(*name),
                InitTarget::Names(ns) => binders.extend(ns.iter().copied()),
                _ => {}
            }
        }
        Some(Stmt::IndexedDef { name, value, .. }) => {
            exprs.push(*value);
            binders.push(*name);
        }
        Some(Stmt::While(e) | Stmt::Until(e) | Stmt::Expr(e) | Stmt::Push { value: e, .. }) => {
            exprs.push(*e);
        }
        Some(Stmt::Return(es)) => exprs.extend(es.iter().copied()),
        Some(Stmt::Decl(did)) => {
            let mut cur = *did;
            while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
                cur = *decl;
            }
            match ast.decl(cur) {
                Some(Decl::Bind { targets, value, .. }) => {
                    exprs.push(*value);
                    collect_bind_targets(targets, binders);
                }
                Some(Decl::IndexedDef { name, value, .. }) => {
                    exprs.push(*value);
                    binders.push(*name);
                }
                Some(Decl::Function { name, .. }) => binders.push(*name),
                Some(Decl::Expr(e) | Decl::Push { value: e, .. }) => exprs.push(*e),
                _ => {}
            }
        }
        _ => {}
    }
}

fn collect_pat_binders(ast: &AstArena, root: PatId, out: &mut Vec<SymId>) {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        match ast.pat(pid) {
            Some(
                Pat::Name(sym)
                | Pat::Is {
                    binder: Some(sym), ..
                },
            ) => out.push(*sym),
            Some(Pat::Tuple(ps) | Pat::Or(ps)) => stack.extend(ps.iter().copied()),
            Some(Pat::List { items, rest }) => {
                out.extend(*rest);
                stack.extend(items.iter().copied());
            }
            Some(Pat::Atom {
                fields, positional, ..
            }) => {
                stack.extend(positional.iter().copied());
                push_pat_fields(fields, &mut stack, out);
            }
            Some(Pat::Ctor { fields, .. } | Pat::Record(fields)) => {
                push_pat_fields(fields, &mut stack, out);
            }
            _ => {}
        }
    }
}

fn push_pat_fields(
    fields: &[zed_syntax::ast::PatField],
    stack: &mut Vec<PatId>,
    out: &mut Vec<SymId>,
) {
    for f in fields {
        if let Some(p) = f.pat {
            stack.push(p);
        } else {
            out.push(f.name);
        }
    }
}

fn check_mut_receiver_injective(state: &mut MutScanState<'_>, call_eid: ExprId, receiver: ExprId) {
    let span = state
        .base_ctx
        .ast
        .expr_span(call_eid)
        .unwrap_or_else(Span::synthetic);
    let indices = collect_receiver_indices(state.base_ctx.ast, receiver);
    if state.base_ctx.key_params.is_empty() || indices.is_empty() {
        state.violations.push(NonInjectiveMutViolation {
            expr: call_eid,
            span,
            unindexed: true,
            reason: "mutating `*.` call does not index by the loop key".to_owned(),
        });
        return;
    }
    if state.shadow_count == 0 {
        check_indices_with_ctx(
            &state.base_ctx,
            &state.base_domains,
            call_eid,
            &indices,
            span,
            state.source,
            &mut state.violations,
        );
        return;
    }
    let masked_params: Vec<_> = state
        .base_ctx
        .key_params
        .iter()
        .copied()
        .map(|(s, d, ty)| {
            if state.shadowed.get(&s).copied().unwrap_or(0) > 0 {
                (MASKED_KEY_SYM, Some(MASKED_KEY_DEF), ty)
            } else {
                (s, d, ty)
            }
        })
        .collect();
    let sub_ctx = WitnessContext {
        ast: state.base_ctx.ast,
        resolved: state.base_ctx.resolved,
        interner: state.base_ctx.interner,
        arena: state.base_ctx.arena,
        key_params: masked_params,
        value_param: None,
        injective_fns: state.base_ctx.injective_fns.clone(),
        unique_fields: state.base_ctx.unique_fields.clone(),
    };
    check_indices_with_ctx(
        &sub_ctx,
        &state.base_domains,
        call_eid,
        &indices,
        span,
        state.source,
        &mut state.violations,
    );
}

fn check_indices_with_ctx(
    ctx: &WitnessContext<'_>,
    domains: &[KeyDomain],
    call_eid: ExprId,
    indices: &[ExprId],
    span: Span,
    source: Option<&str>,
    violations: &mut Vec<NonInjectiveMutViolation>,
) {
    if indices.len() == 1 {
        match check_key_map_expr(ctx, indices[0], span, source) {
            KeyMapCheckResult::Certified(_) => {}
            KeyMapCheckResult::Collision { diag, .. } | KeyMapCheckResult::Refused { diag, .. } => {
                violations.push(NonInjectiveMutViolation {
                    expr: call_eid,
                    span,
                    unindexed: false,
                    reason: diag.headline,
                });
            }
        }
        return;
    }
    let key_exprs: Vec<KeyExpr> = indices
        .iter()
        .map(|&idx_eid| extract_key_expr(ctx, idx_eid).0)
        .collect();
    let tuple_expr = KeyExpr::Tuple(key_exprs);
    match check_injective(&tuple_expr, domains) {
        InjectivityOutcome::Proven(_) => {}
        InjectivityOutcome::Collision(col) => {
            violations.push(NonInjectiveMutViolation {
                expr: call_eid,
                span,
                unindexed: false,
                reason: col.reason,
            });
        }
        InjectivityOutcome::Refused(refusal) => {
            violations.push(NonInjectiveMutViolation {
                expr: call_eid,
                span,
                unindexed: false,
                reason: refusal.reason,
            });
        }
    }
}

fn collect_receiver_indices(arena: &AstArena, mut receiver: ExprId) -> Vec<ExprId> {
    let mut rev = Vec::new();
    loop {
        match arena.expr(receiver) {
            Some(Expr::Index {
                receiver: inner,
                index,
            }) => {
                rev.push(*index);
                receiver = *inner;
            }
            Some(
                Expr::Field {
                    receiver: inner, ..
                }
                | Expr::SafeField {
                    receiver: inner, ..
                },
            ) => receiver = *inner,
            _ => break,
        }
    }
    rev.reverse();
    rev
}
