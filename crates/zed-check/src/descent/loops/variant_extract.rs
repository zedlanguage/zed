//! Step-local substitution and conditional-branch primed-update extraction for
//! [`super::variant`] (`R5-03/ddg-static-gen-b`, `F-10`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BindTarget, Expr, ExprId, InitTarget, Stmt, StmtId, is_primed_name,
};

use super::variant_linear::{
    LinearExpr, ParseSyms, StepVal, VarKey, cond_fingerprint, parse_step_val,
};
use super::{LoopMeta, expr_is_int};
use crate::env::TypeEnv;
use crate::ports_consume::collect_pat_binders;

pub(super) const MAX_SYNC_PATHS: usize = 32;

/// Canonical condition fingerprint synchronizing updates conditioned on identical AST tests.
pub(super) type CondKey = String;

#[derive(Clone, Debug)]
pub(super) struct GuardedVal {
    pub(super) conds: Vec<(CondKey, bool)>,
    pub(super) val: StepVal,
}

pub(super) fn collect_carry_forward_vars(ast: &AstArena, meta: &LoopMeta) -> FastHashSet<SymId> {
    let mut out = FastHashSet::default();
    for init in &meta.summary.initials {
        if let Some(Stmt::Initial {
            target,
            carry_forward: true,
            ..
        }) = ast.stmt(init.stmt)
        {
            match target {
                InitTarget::Typed { name, .. } => {
                    out.insert(*name);
                }
                InitTarget::Names(ns) => out.extend(ns.iter().copied()),
                InitTarget::FrameBoundary { .. } | InitTarget::Indexed { .. } => {}
            }
        }
    }
    out
}

struct UpdateMeta<'a> {
    env: &'a TypeEnv,
    meta: &'a LoopMeta,
    gen_set: FastHashSet<SymId>,
    total_updates: FastHashMap<SymId, usize>,
    has_non_bind: FastHashSet<SymId>,
}

impl<'a> UpdateMeta<'a> {
    fn parse_syms(&self) -> ParseSyms<'a> {
        ParseSyms {
            variant_syms: &self.meta.variant_syms,
            bound_locals: &self.meta.bound_locals,
        }
    }
}

pub(super) fn extract_var_updates(
    env: &TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    top_stmts: &[StmtId],
    meta: &LoopMeta,
    carry_set: &FastHashSet<SymId>,
) -> FastHashMap<SymId, Vec<GuardedVal>> {
    let mut total_updates: FastHashMap<SymId, usize> = FastHashMap::default();
    let mut has_non_bind: FastHashSet<SymId> = FastHashSet::default();
    for u in &meta.summary.gen_updates {
        if let Some(base) = u.base_sym {
            *total_updates.entry(base).or_insert(0) += 1;
            if !matches!(u.kind, zed_syntax::ast::GenVarUpdateKind::PrimedBind) {
                has_non_bind.insert(base);
            }
        }
    }
    let um = UpdateMeta {
        env,
        meta,
        gen_set: meta.summary.gen_vars.iter().copied().collect(),
        total_updates,
        has_non_bind,
    };
    let mut step_env: FastHashMap<SymId, StepVal> = FastHashMap::default();
    let mut out: FastHashMap<SymId, Vec<GuardedVal>> = FastHashMap::default();
    let mut if_count = 0usize;
    let mut if_snap: Option<(ExprId, FastHashMap<SymId, StepVal>)> = None;

    for &sid in top_stmts {
        step_top_stmt(
            ast,
            interner,
            sid,
            &um,
            &mut step_env,
            &mut out,
            &mut if_count,
            &mut if_snap,
        );
    }

    if if_count == 1
        && let Some((root_if, if_env)) = if_snap
    {
        extract_stmt_if_updates(ast, interner, root_if, &um, &if_env, carry_set, &mut out);
    }
    out
}

#[expect(
    clippy::too_many_arguments,
    reason = "sequential top-stmt scan threads AST, interner, summary metadata, rolling step env, output map, and if snapshot"
)]
fn step_top_stmt(
    ast: &AstArena,
    interner: &Interner,
    sid: StmtId,
    um: &UpdateMeta<'_>,
    step_env: &mut FastHashMap<SymId, StepVal>,
    out: &mut FastHashMap<SymId, Vec<GuardedVal>>,
    if_count: &mut usize,
    if_snap: &mut Option<(ExprId, FastHashMap<SymId, StepVal>)>,
) {
    match ast.stmt(sid) {
        Some(Stmt::Bind { targets, value, .. }) => {
            let [BindTarget::Name(sym)] = targets.as_slice() else {
                for t in targets {
                    if let BindTarget::Name(s) = t {
                        step_env.remove(s);
                    }
                }
                return;
            };
            let syms = um.parse_syms();
            if let Some(base) = is_primed_name(interner, *sym) {
                if um.total_updates.get(&base).copied().unwrap_or(0) == 1
                    && !um.has_non_bind.contains(&base)
                    && um.meta.initialized.contains(&base)
                    && !um.meta.bound_locals.contains(&base)
                    && expr_is_int(um.env, ast, *value)
                    && let Some(branches) =
                        extract_expr_branches(ast, interner, *value, syms, step_env)
                {
                    out.insert(base, branches);
                }
            } else if !um.gen_set.contains(sym) {
                if expr_is_int(um.env, ast, *value)
                    && let Some(sv) = parse_step_val(ast, interner, *value, syms, step_env)
                {
                    step_env.insert(*sym, sv);
                } else {
                    step_env.remove(sym);
                }
            }
        }
        Some(Stmt::Expr(eid)) if matches!(ast.expr(*eid), Some(Expr::If { .. })) => {
            *if_count += 1;
            if *if_count == 1 {
                *if_snap = Some((*eid, step_env.clone()));
            }
        }
        _ => {}
    }
}

fn extract_stmt_if_updates(
    ast: &AstArena,
    interner: &Interner,
    root_if: ExprId,
    um: &UpdateMeta<'_>,
    step_env: &FastHashMap<SymId, StepVal>,
    carry_set: &FastHashSet<SymId>,
    out: &mut FastHashMap<SymId, Vec<GuardedVal>>,
) {
    let Some(paths) = collect_stmt_if_paths(ast, interner, root_if, um, step_env) else {
        return;
    };
    let mut vars_touched: FastHashSet<SymId> = FastHashSet::default();
    let mut path_writes: FastHashMap<SymId, usize> = FastHashMap::default();
    for (_, (map, writes)) in &paths {
        vars_touched.extend(map.keys().copied());
        for (&v, &cnt) in writes {
            *path_writes.entry(v).or_insert(0) += cnt;
        }
    }
    for var in vars_touched {
        if out.contains_key(&var)
            || um.has_non_bind.contains(&var)
            || um.total_updates.get(&var).copied().unwrap_or(0)
                != path_writes.get(&var).copied().unwrap_or(0)
            || !um.meta.initialized.contains(&var)
            || um.meta.bound_locals.contains(&var)
        {
            continue;
        }
        let mut branches = Vec::with_capacity(paths.len());
        let mut ok = true;
        for (conds, (map, writes)) in &paths {
            let sv = if let Some(sv) = map.get(&var) {
                sv.clone()
            } else if writes.get(&var).copied().unwrap_or(0) == 0 && carry_set.contains(&var) {
                StepVal::Linear(LinearExpr::var(VarKey::Sym(var)))
            } else {
                ok = false;
                break;
            };
            branches.push(GuardedVal {
                conds: conds.clone(),
                val: sv,
            });
        }
        if ok {
            out.insert(var, branches);
        }
    }
}

type StmtIfPath = (
    Vec<(CondKey, bool)>,
    (FastHashMap<SymId, StepVal>, FastHashMap<SymId, usize>),
);

fn collect_stmt_if_paths(
    ast: &AstArena,
    interner: &Interner,
    root_if: ExprId,
    um: &UpdateMeta<'_>,
    step_env: &FastHashMap<SymId, StepVal>,
) -> Option<Vec<StmtIfPath>> {
    let mut paths: Vec<StmtIfPath> = Vec::new();
    let mut work = vec![(root_if, Vec::<(CondKey, bool)>::new())];
    while let Some((cur, conds)) = work.pop() {
        if paths.len() >= MAX_SYNC_PATHS {
            return None;
        }
        match ast.expr(cur)? {
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let ck = cond_fingerprint(ast, interner, *cond);
                let mut tc = conds.clone();
                tc.push((ck.clone(), true));
                work.push((*then_branch, tc));
                let mut ec = conds;
                ec.push((ck, false));
                if let Some(eb) = else_branch {
                    work.push((*eb, ec));
                } else {
                    paths.push((ec, (FastHashMap::default(), FastHashMap::default())));
                }
            }
            Expr::Block { stmts, .. } => {
                if !stmts
                    .iter()
                    .any(|&sid| matches!(ast.stmt(sid), Some(Stmt::Break)))
                {
                    paths.push((
                        conds,
                        collect_block_updates(ast, interner, stmts, um, step_env),
                    ));
                }
            }
            _ => return None,
        }
    }
    (!paths.is_empty()).then_some(paths)
}

fn collect_block_updates(
    ast: &AstArena,
    interner: &Interner,
    stmts: &[StmtId],
    um: &UpdateMeta<'_>,
    step_env: &FastHashMap<SymId, StepVal>,
) -> (FastHashMap<SymId, StepVal>, FastHashMap<SymId, usize>) {
    let mut local_env = step_env.clone();
    let mut assigned = FastHashMap::default();
    let mut writes: FastHashMap<SymId, usize> = FastHashMap::default();
    let syms = um.parse_syms();
    for &sid in stmts {
        let Some(Stmt::Bind { targets, value, .. }) = ast.stmt(sid) else {
            continue;
        };
        let [BindTarget::Name(sym)] = targets.as_slice() else {
            for t in targets {
                if let BindTarget::Name(s) = t {
                    if let Some(base) = is_primed_name(interner, *s) {
                        *writes.entry(base).or_insert(0) += 1;
                        assigned.remove(&base);
                    } else {
                        local_env.remove(s);
                    }
                }
            }
            continue;
        };
        let parsed = expr_is_int(um.env, ast, *value)
            .then(|| parse_step_val(ast, interner, *value, syms, &local_env))
            .flatten();
        if let Some(base) = is_primed_name(interner, *sym) {
            *writes.entry(base).or_insert(0) += 1;
            if let Some(sv) = parsed {
                assigned.insert(base, sv);
            } else {
                assigned.remove(&base);
            }
        } else if let Some(sv) = parsed {
            local_env.insert(*sym, sv);
        } else {
            local_env.remove(sym);
        }
    }
    (assigned, writes)
}

fn extract_expr_branches(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
    syms: ParseSyms<'_>,
    step_env: &FastHashMap<SymId, StepVal>,
) -> Option<Vec<GuardedVal>> {
    let mut out = Vec::new();
    let mut work = vec![(root, Vec::<(CondKey, bool)>::new())];
    while let Some((cur, conds)) = work.pop() {
        if out.len() >= MAX_SYNC_PATHS {
            return None;
        }
        let inner = unwrap_empty_block(ast, cur)?;
        match ast.expr(inner)? {
            Expr::If {
                cond,
                then_branch,
                else_branch: Some(eb),
            } => {
                let ck = cond_fingerprint(ast, interner, *cond);
                let mut ec = conds.clone();
                ec.push((ck.clone(), false));
                work.push((*eb, ec));
                let mut tc = conds;
                tc.push((ck, true));
                work.push((*then_branch, tc));
            }
            Expr::Match { scrutinee, arms } if !arms.is_empty() => {
                let sk = cond_fingerprint(ast, interner, *scrutinee);
                for (idx, arm) in arms.iter().enumerate().rev() {
                    let mut binders = Vec::new();
                    collect_pat_binders(ast, arm.pat, &mut binders);
                    if !binders.is_empty() {
                        return None;
                    }
                    let mut ac = conds.clone();
                    ac.push((format!("match:{sk}#{idx}"), true));
                    work.push((arm.body, ac));
                }
            }
            _ => {
                let sv = parse_step_val(ast, interner, inner, syms, step_env)?;
                out.push(GuardedVal { conds, val: sv });
            }
        }
    }
    (!out.is_empty()).then_some(out)
}

fn unwrap_empty_block(ast: &AstArena, mut expr: ExprId) -> Option<ExprId> {
    while let Some(Expr::Block { stmts, tail }) = ast.expr(expr) {
        if !stmts.is_empty() {
            return None;
        }
        expr = (*tail)?;
    }
    Some(expr)
}
