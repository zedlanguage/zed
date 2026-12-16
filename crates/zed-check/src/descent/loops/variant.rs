//! Multi-variable linear combination, floor-division halving, conditional
//! branch, and explicit `@measure(e)` loop variant verifier (`design/05-02 §4.2`,
//! `R5-03/ddg-static-gen-b`, `F-10`).

use std::collections::BTreeMap;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, StmtId, UnaryOp};

use super::variant_extract::{
    CondKey, GuardedVal, MAX_SYNC_PATHS, collect_carry_forward_vars, extract_var_updates,
};
use super::variant_linear::{
    LinearExpr, ParseSyms, StepVal, VarKey, parse_linear, parse_until_linear_pair,
};
use super::{LoopMeta, TopStopKind, expr_is_int};
use crate::env::TypeEnv;

#[derive(Clone, Copy, Debug)]
enum UpdateOutcome {
    Linear,
    Log,
}

/// Synthesizes or validates a multi-variable linear/halving loop variant across
/// all non-breaking conditional paths, honoring explicit `@measure(e)` when present.
pub(super) fn verify_multi_var_loop_variant(
    env: &TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    top_stmts: &[StmtId],
    top_stops: &[(TopStopKind, ExprId)],
    meta: &LoopMeta,
    explicit_measure: Option<ExprId>,
) -> Option<bool> {
    let gen_set: FastHashSet<SymId> = meta.summary.gen_vars.iter().copied().collect();
    let carry_set = collect_carry_forward_vars(ast, meta);
    let updates_by_var = extract_var_updates(env, ast, interner, top_stmts, meta, &carry_set);
    let syms = ParseSyms {
        variant_syms: &meta.variant_syms,
        bound_locals: &meta.bound_locals,
    };
    let stop_bounds = collect_stop_bounds(env, ast, interner, top_stops, syms);
    let empty_env = FastHashMap::default();

    let candidates = if let Some(m_expr) = explicit_measure {
        let m_lin = parse_linear(ast, interner, m_expr, syms, &empty_env)?;
        build_explicit_measure_candidates(&m_lin, &stop_bounds)
    } else {
        build_stop_candidates(&stop_bounds)
    };
    for cand in &candidates {
        if let Some(is_log) = verify_candidate(cand, &gen_set, meta, &updates_by_var) {
            return Some(is_log);
        }
    }
    None
}

fn collect_stop_bounds(
    env: &TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    top_stops: &[(TopStopKind, ExprId)],
    syms: ParseSyms<'_>,
) -> Vec<LinearExpr> {
    let empty = FastHashMap::default();
    let mut out = Vec::new();
    let mut work: Vec<(ExprId, bool, bool)> = top_stops
        .iter()
        .map(|&(k, c)| {
            let is_while = matches!(k, TopStopKind::While);
            (c, is_while, !is_while)
        })
        .collect();
    while let Some((eid, pos, is_until)) = work.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Unary {
                op: UnaryOp::Not,
                operand,
            } => work.push((*operand, !pos, is_until)),
            Expr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } if pos => {
                work.push((*rhs, true, is_until));
                work.push((*lhs, true, is_until));
            }
            Expr::Binary {
                op: BinOp::Or,
                lhs,
                rhs,
            } if !pos => {
                work.push((*rhs, false, is_until));
                work.push((*lhs, false, is_until));
            }
            Expr::Binary { op, lhs, rhs } => {
                if expr_is_int(env, ast, *lhs)
                    && expr_is_int(env, ast, *rhs)
                    && let Some(b) = extract_cmp_bound(
                        ast, interner, *op, pos, is_until, *lhs, *rhs, syms, &empty,
                    )
                {
                    out.push(b);
                }
            }
            _ => {}
        }
    }
    out
}

#[expect(
    clippy::too_many_arguments,
    reason = "comparison bound extraction threads AST, interner, operator, polarity, until flag, operands, symbol sets, and env"
)]
fn extract_cmp_bound(
    ast: &AstArena,
    interner: &Interner,
    op: BinOp,
    pos: bool,
    is_until: bool,
    lhs: ExprId,
    rhs: ExprId,
    syms: ParseSyms<'_>,
    step_env: &FastHashMap<SymId, StepVal>,
) -> Option<LinearExpr> {
    let (la, ra) = if is_until {
        parse_until_linear_pair(ast, interner, lhs, rhs, syms, step_env)?
    } else {
        (
            parse_linear(ast, interner, lhs, syms, step_env)?,
            parse_linear(ast, interner, rhs, syms, step_env)?,
        )
    };
    let eff = match (op, pos) {
        (BinOp::Lt, true) | (BinOp::Ge, false) => BinOp::Lt,
        (BinOp::Le, true) | (BinOp::Gt, false) => BinOp::Le,
        (BinOp::Gt, true) | (BinOp::Le, false) => BinOp::Gt,
        (BinOp::Ge, true) | (BinOp::Lt, false) => BinOp::Ge,
        _ => return None,
    };
    let one = LinearExpr::constant(Int::one());
    Some(match eff {
        BinOp::Lt => ra.sub(&la),
        BinOp::Le => ra.sub(&la).add(&one),
        BinOp::Gt => la.sub(&ra),
        BinOp::Ge => la.sub(&ra).add(&one),
        _ => return None,
    })
}

fn build_stop_candidates(stop_bounds: &[LinearExpr]) -> Vec<LinearExpr> {
    let mut cands = stop_bounds.to_vec();
    if stop_bounds.len() >= 2 && stop_bounds.len() <= 4 {
        for i in 0..stop_bounds.len() {
            for j in (i + 1)..stop_bounds.len() {
                let (a, b) = (&stop_bounds[i], &stop_bounds[j]);
                cands.push(a.add(b));
                cands.push(a.scale(&Int::from(2)).add(b));
                cands.push(a.add(&b.scale(&Int::from(2))));
            }
        }
    }
    cands
}

fn build_explicit_measure_candidates(
    measure: &LinearExpr,
    stop_bounds: &[LinearExpr],
) -> Vec<LinearExpr> {
    let mut out = Vec::new();
    for b in build_stop_candidates(stop_bounds) {
        if b.terms == measure.terms {
            out.push(b);
        } else if !b.terms.is_empty()
            && !measure.terms.is_empty()
            && let Some(k) = positive_ratio(&measure.terms, &b.terms)
        {
            out.push(b.scale(&k));
        }
    }
    out
}

fn positive_ratio(a: &BTreeMap<VarKey, Int>, b: &BTreeMap<VarKey, Int>) -> Option<Int> {
    if a.len() != b.len() {
        return None;
    }
    let mut ratio: Option<Int> = None;
    for (k, av) in a {
        let bv = b.get(k)?;
        if bv.is_zero() {
            return None;
        }
        let q = av.div_floor(bv).ok()?;
        if q <= Int::zero() || bv.mul(&q) != *av {
            return None;
        }
        match &ratio {
            None => ratio = Some(q),
            Some(prev) if *prev == q => {}
            Some(_) => return None,
        }
    }
    ratio
}

fn verify_candidate(
    cand: &LinearExpr,
    gen_set: &FastHashSet<SymId>,
    meta: &LoopMeta,
    updates_by_var: &FastHashMap<SymId, Vec<GuardedVal>>,
) -> Option<bool> {
    let vars = cand.gen_vars_in(gen_set);
    if vars.is_empty() {
        return None;
    }
    let mut var_lists: Vec<(SymId, &[GuardedVal])> = Vec::with_capacity(vars.len());
    for &v in &vars {
        if !meta.initialized.contains(&v) || meta.bound_locals.contains(&v) {
            return None;
        }
        var_lists.push((v, updates_by_var.get(&v)?.as_slice()));
    }
    let paths = sync_paths(&var_lists)?;
    if paths.is_empty() {
        return None;
    }
    let mut all_log = true;
    for path in &paths {
        match check_path_decrease(cand, path)? {
            UpdateOutcome::Linear => all_log = false,
            UpdateOutcome::Log => {}
        }
    }
    Some(all_log)
}

type SyncPathEntry<'a> = (FastHashMap<CondKey, bool>, FastHashMap<SymId, &'a StepVal>);

fn sync_paths<'a>(
    var_lists: &[(SymId, &'a [GuardedVal])],
) -> Option<Vec<FastHashMap<SymId, &'a StepVal>>> {
    let mut active: Vec<SyncPathEntry<'a>> = vec![(FastHashMap::default(), FastHashMap::default())];
    for &(var, branches) in var_lists {
        let mut next = Vec::new();
        for (cond_map, assign) in &active {
            for br in branches {
                let mut merged = cond_map.clone();
                let mut ok = true;
                for (ck, pol) in &br.conds {
                    if let Some(&prev) = merged.get(ck) {
                        if prev != *pol {
                            ok = false;
                            break;
                        }
                    } else {
                        merged.insert(ck.clone(), *pol);
                    }
                }
                if !ok {
                    continue;
                }
                if next.len() >= MAX_SYNC_PATHS {
                    return None;
                }
                let mut next_assign = assign.clone();
                next_assign.insert(var, &br.val);
                next.push((merged, next_assign));
            }
        }
        active = next;
    }
    Some(active.into_iter().map(|(_, a)| a).collect())
}

fn check_path_decrease(
    cand: &LinearExpr,
    assign: &FastHashMap<SymId, &StepVal>,
) -> Option<UpdateOutcome> {
    let mut div_denom: Option<i64> = None;
    for k in cand.terms.keys() {
        if let VarKey::Sym(sym) = k
            && let Some(StepVal::FloorDiv { denom, .. }) = assign.get(sym)
        {
            match div_denom {
                None => div_denom = Some(*denom),
                Some(prev) if prev == *denom => {}
                Some(_) => return None,
            }
        }
    }
    match div_denom {
        None => {
            let mut next_v = LinearExpr::constant(cand.const_term.clone());
            for (k, coeff) in &cand.terms {
                match k {
                    VarKey::Sym(sym) => match assign.get(sym) {
                        Some(StepVal::Linear(l)) => next_v.add_scaled(l, coeff),
                        None => next_v.add_scaled(&LinearExpr::var(k.clone()), coeff),
                        Some(StepVal::FloorDiv { .. }) => return None,
                    },
                    VarKey::InvAtom(_) => next_v.add_scaled(&LinearExpr::var(k.clone()), coeff),
                }
            }
            let diff = next_v.sub(cand);
            (*diff.as_const()? < Int::zero()).then_some(UpdateOutcome::Linear)
        }
        Some(d) => check_floor_div_decrease(cand, assign, d),
    }
}

/// Proves `d * V' <= alpha * V + beta < d * V` for all `V >= 1`, where
/// `0 <= alpha < d` and `beta < d - alpha` (exact integer floor-div algebra).
fn check_floor_div_decrease(
    cand: &LinearExpr,
    assign: &FastHashMap<SymId, &StepVal>,
    d: i64,
) -> Option<UpdateOutcome> {
    let d_int = Int::from(d);
    let d_minus_1 = Int::from(d - 1);
    let mut upper_dv = LinearExpr::constant(cand.const_term.mul(&d_int));
    for (k, coeff) in &cand.terms {
        match k {
            VarKey::Sym(sym) => match assign.get(sym) {
                Some(StepVal::Linear(l)) => upper_dv.add_scaled(l, &coeff.mul(&d_int)),
                Some(StepVal::FloorDiv { num, offset, .. }) => {
                    upper_dv.add_scaled(offset, &coeff.mul(&d_int));
                    upper_dv.add_scaled(num, coeff);
                    if *coeff < Int::zero() {
                        let slack = coeff.neg().mul(&d_minus_1);
                        upper_dv.const_term = upper_dv.const_term.add(&slack);
                    }
                }
                None => upper_dv.add_scaled(&LinearExpr::var(k.clone()), &coeff.mul(&d_int)),
            },
            VarKey::InvAtom(_) => {
                upper_dv.add_scaled(&LinearExpr::var(k.clone()), &coeff.mul(&d_int));
            }
        }
    }
    let (k0, c0) = cand.terms.iter().next()?;
    let u0 = upper_dv.terms.get(k0).cloned().unwrap_or_else(Int::zero);
    let alpha = u0.div_floor(c0).ok()?;
    if alpha < Int::zero() || alpha >= d_int || c0.mul(&alpha) != u0 {
        return None;
    }
    let residual = upper_dv.sub(&cand.scale(&alpha));
    if let Some(beta) = residual.as_const()
        && *beta < d_int.sub(&alpha)
    {
        return Some(UpdateOutcome::Log);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lin(pairs: &[(u32, i64)], c: i64) -> LinearExpr {
        let mut terms = BTreeMap::new();
        for &(id, k) in pairs {
            terms.insert(VarKey::Sym(SymId(id)), Int::from(k));
        }
        LinearExpr {
            terms,
            const_term: Int::from(c),
        }
    }

    #[test]
    fn positive_ratio_edges() {
        let a = lin(&[(1, 2), (2, 4)], 0).terms;
        let b = lin(&[(1, 1), (2, 2)], 0).terms;
        assert_eq!(positive_ratio(&a, &b), Some(Int::from(2i64)));
        assert_eq!(positive_ratio(&a, &lin(&[(1, 1)], 0).terms), None);
        assert_eq!(positive_ratio(&a, &lin(&[(1, 1), (3, 2)], 0).terms), None);
        assert_eq!(positive_ratio(&a, &lin(&[(1, 0), (2, 2)], 0).terms), None);
        assert_eq!(positive_ratio(&a, &lin(&[(1, 1), (2, 3)], 0).terms), None);
        assert_eq!(positive_ratio(&a, &lin(&[(1, 2), (2, 2)], 0).terms), None);
    }

    #[test]
    fn check_floor_div_decrease_i64_max_and_edges() {
        // Fast O(|terms|) proof for d = i64::MAX
        let x = SymId(1);
        let y = SymId(2);
        let cand_x = lin(&[(1, 1)], 0);
        let fd_max = StepVal::FloorDiv {
            num: lin(&[(1, 1)], 0),
            denom: i64::MAX,
            offset: LinearExpr::constant(Int::zero()),
        };
        let mut assign = FastHashMap::default();
        assign.insert(x, &fd_max);
        assert!(matches!(
            check_floor_div_decrease(&cand_x, &assign, i64::MAX),
            Some(UpdateOutcome::Log)
        ));
        // Mixed Linear + FloorDiv + InvAtom + negative coeff
        let mut cand_mix = lin(&[(1, -1), (2, 1)], 0);
        cand_mix
            .terms
            .insert(VarKey::InvAtom("n".to_owned()), Int::from(1i64));
        let lin_y = StepVal::Linear(lin(&[(2, 1)], 0));
        let fd_neg = StepVal::FloorDiv {
            num: lin(&[(1, 1)], 1),
            denom: 2,
            offset: LinearExpr::constant(Int::zero()),
        };
        let mut a2 = FastHashMap::default();
        a2.insert(x, &fd_neg);
        a2.insert(y, &lin_y);
        assert!(check_floor_div_decrease(&cand_mix, &a2, 2).is_none());
        // Non-decreasing alpha >= d
        let fd_big = StepVal::FloorDiv {
            num: lin(&[(1, 2)], 0),
            denom: 2,
            offset: LinearExpr::constant(Int::zero()),
        };
        let mut a3 = FastHashMap::default();
        a3.insert(x, &fd_big);
        assert!(check_floor_div_decrease(&cand_x, &a3, 2).is_none());
        // Residual beta >= d - alpha
        let fd_stall = StepVal::FloorDiv {
            num: lin(&[(1, 1)], 2),
            denom: 2,
            offset: LinearExpr::constant(Int::zero()),
        };
        let mut a4 = FastHashMap::default();
        a4.insert(x, &fd_stall);
        assert!(check_floor_div_decrease(&cand_x, &a4, 2).is_none());
    }
}
