//! Strictly iterative AST dominating-guard & call-argument extractor feeding
//! grounded Farkas witness synthesis in [`crate::rec_effects`].

#[path = "rec_effects_witness.rs"]
mod witness;

use zed_check::TypedUnit;
use zed_domains::{Bound, Interval};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::DefId;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, UnaryOp};
use zed_types::TypeNode;
use zed_verify::{AffineMeasure, LinearIneq, LinearTerm};

use crate::ast_walk::push_expr_children;
use crate::rec_effects_affine::extract_affine_measure;
use crate::rec_effects_ast::DeclCertInfo;

pub(crate) use witness::{
    build_call_numeric_witness, build_loop_numeric_witness, build_measure_witnesses_for_call,
};

/// Extracted linear guards and call-argument models at one recursive call site.
#[derive(Clone, Debug, Default)]
pub(crate) struct CallSiteFacts {
    /// Dominating linear inequalities over caller parameters `0..param_count`.
    pub(crate) guards: Vec<LinearIneq>,
    /// Tightest lower bound `x[param] >= lb` proven at this call site.
    pub(crate) param_lbs: FastHashMap<u32, Int>,
    /// Extracted affine expression for each call argument over caller parameters.
    pub(crate) arg_affines: Vec<Option<AffineMeasure>>,
    /// Extracted constant-factor division `(src_param, divisor >= 2)` per argument.
    pub(crate) arg_divs: Vec<Option<(u32, i64)>>,
}

enum GuardWalkOp {
    Expr(ExprId),
    Enter {
        expr: ExprId,
        add_guards: Vec<LinearIneq>,
    },
    Pop {
        guard_len: usize,
        saved_lbs: Vec<(u32, Option<Int>)>,
    },
}

/// Extracts dominating linear guards and call-argument affine/division facts
/// for every `target_calls` expression inside `info.body` iteratively.
pub(crate) fn extract_callable_call_facts(
    ast: &AstArena,
    typed: &TypedUnit,
    interner: &Interner,
    def_id: DefId,
    info: &DeclCertInfo,
    target_calls: &FastHashSet<ExprId>,
) -> FastHashMap<ExprId, CallSiteFacts> {
    let mut out = FastHashMap::default();
    let mut guards = Vec::new();
    let mut param_lbs = FastHashMap::default();
    seed_param_type_bounds(typed, def_id, &mut guards, &mut param_lbs);

    let mut stack = vec![GuardWalkOp::Expr(info.body)];
    while let Some(op) = stack.pop() {
        match op {
            GuardWalkOp::Enter { expr, add_guards } => {
                enter_guarded_branch(expr, add_guards, &mut guards, &mut param_lbs, &mut stack);
            }
            GuardWalkOp::Pop {
                guard_len,
                saved_lbs,
            } => {
                guards.truncate(guard_len);
                for (var, prev) in saved_lbs.into_iter().rev() {
                    match prev {
                        Some(v) => {
                            param_lbs.insert(var, v);
                        }
                        None => {
                            param_lbs.remove(&var);
                        }
                    }
                }
            }
            GuardWalkOp::Expr(eid) => {
                if target_calls.contains(&eid) {
                    out.insert(
                        eid,
                        snapshot_call_site(ast, interner, eid, info, &guards, &param_lbs),
                    );
                }
                let Some(expr) = ast.expr(eid) else {
                    continue;
                };
                if let Expr::If {
                    cond,
                    then_branch,
                    else_branch,
                } = expr
                {
                    let (then_g, else_g) =
                        extract_cond_guards(ast, interner, *cond, info, &param_lbs);
                    if let Some(eb) = *else_branch {
                        stack.push(GuardWalkOp::Enter {
                            expr: eb,
                            add_guards: else_g,
                        });
                    }
                    stack.push(GuardWalkOp::Enter {
                        expr: *then_branch,
                        add_guards: then_g,
                    });
                    stack.push(GuardWalkOp::Expr(*cond));
                } else {
                    let mut kids = Vec::new();
                    push_expr_children(ast, eid, &mut kids);
                    for kid in kids {
                        stack.push(GuardWalkOp::Expr(kid));
                    }
                }
            }
        }
    }
    out
}

fn enter_guarded_branch(
    branch: ExprId,
    branch_guards: Vec<LinearIneq>,
    guards: &mut Vec<LinearIneq>,
    param_lbs: &mut FastHashMap<u32, Int>,
    stack: &mut Vec<GuardWalkOp>,
) {
    if branch_guards.is_empty() {
        stack.push(GuardWalkOp::Expr(branch));
        return;
    }
    let guard_len = guards.len();
    let mut saved_lbs = Vec::new();
    for g in branch_guards {
        if let [t] = g.terms.as_slice()
            && t.coeff == Int::from(-1)
        {
            let lb = g.bound.neg();
            let prev = param_lbs.get(&t.var).cloned();
            if prev.as_ref().is_none_or(|old| &lb > old) {
                saved_lbs.push((t.var, prev));
                param_lbs.insert(t.var, lb);
            }
        }
        guards.push(g);
    }
    stack.push(GuardWalkOp::Pop {
        guard_len,
        saved_lbs,
    });
    stack.push(GuardWalkOp::Expr(branch));
}

fn seed_param_type_bounds(
    typed: &TypedUnit,
    def_id: DefId,
    guards: &mut Vec<LinearIneq>,
    param_lbs: &mut FastHashMap<u32, Int>,
) {
    let Some(fn_ty) = typed.def_type(def_id) else {
        return;
    };
    let Some(TypeNode::Fn { params, .. }) = typed.arena.get(fn_ty) else {
        return;
    };
    for (idx, &pty) in params.iter().enumerate() {
        if let Some(TypeNode::Int(dom)) = typed.arena.get(pty)
            && let Interval::Range { lo, hi } = dom.interval()
        {
            let p = idx as u32;
            if let Bound::Finite(v) = lo {
                param_lbs.insert(p, v.clone());
                guards.push(LinearIneq {
                    terms: vec![LinearTerm {
                        var: p,
                        coeff: Int::from(-1),
                    }],
                    bound: v.neg(),
                });
            }
            if let Bound::Finite(v) = hi {
                guards.push(LinearIneq {
                    terms: vec![LinearTerm {
                        var: p,
                        coeff: Int::one(),
                    }],
                    bound: v.clone(),
                });
            }
        }
    }
}

fn snapshot_call_site(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    info: &DeclCertInfo,
    guards: &[LinearIneq],
    param_lbs: &FastHashMap<u32, Int>,
) -> CallSiteFacts {
    let mut arg_exprs: Vec<ExprId> = Vec::new();
    match ast.expr(eid) {
        Some(Expr::Call { args, .. }) => {
            arg_exprs.extend(args.iter().filter_map(|a| a.value));
        }
        Some(Expr::MethodCall { receiver, args, .. }) => {
            arg_exprs.push(*receiver);
            arg_exprs.extend(args.iter().filter_map(|a| a.value));
        }
        _ => {}
    }
    let arg_affines = arg_exprs
        .iter()
        .map(|&ae| extract_affine_measure(ast, interner, ae, &info.param_names, info.is_method))
        .collect();
    let arg_divs = arg_exprs
        .iter()
        .map(|&ae| extract_div_arg(ast, interner, ae, &info.param_names, info.is_method))
        .collect();
    CallSiteFacts {
        guards: guards.to_vec(),
        param_lbs: param_lbs.clone(),
        arg_affines,
        arg_divs,
    }
}

fn extract_div_arg(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    param_names: &[SymId],
    is_method: bool,
) -> Option<(u32, i64)> {
    let Expr::Binary {
        op: BinOp::Div | BinOp::IntDiv,
        lhs,
        rhs,
    } = ast.expr(eid)?
    else {
        return None;
    };
    let Expr::Name(sym) = ast.expr(*lhs)? else {
        return None;
    };
    let src = param_names.iter().position(|p| p == sym)? as u32;
    let rhs_aff = extract_affine_measure(ast, interner, *rhs, param_names, is_method)?;
    let d = rhs_aff
        .terms
        .is_empty()
        .then(|| rhs_aff.constant.as_small())??;
    (d >= 2).then_some((src, d))
}

fn extract_cond_guards(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
    info: &DeclCertInfo,
    param_lbs: &FastHashMap<u32, Int>,
) -> (Vec<LinearIneq>, Vec<LinearIneq>) {
    let mut then_out = Vec::new();
    let mut else_out = Vec::new();
    // Each item `(eid, to_then, must_hold)` records that `eid == must_hold`
    // holds in the `then` branch (`to_then == true`) or `else` branch (`false`).
    let mut work = vec![(root, false, false), (root, true, true)];
    while let Some((eid, to_then, must_hold)) = work.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Unary {
                op: UnaryOp::Not,
                operand,
            } => work.push((*operand, to_then, !must_hold)),
            Expr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } if must_hold => {
                work.push((*lhs, to_then, true));
                work.push((*rhs, to_then, true));
            }
            Expr::Binary {
                op: BinOp::Or,
                lhs,
                rhs,
            } if !must_hold => {
                work.push((*lhs, to_then, false));
                work.push((*rhs, to_then, false));
            }
            Expr::Binary { op, lhs, rhs } => {
                if let (Some(la), Some(ra)) = (
                    extract_affine_measure(ast, interner, *lhs, &info.param_names, info.is_method),
                    extract_affine_measure(ast, interner, *rhs, &info.param_names, info.is_method),
                ) {
                    let (pos_g, neg_g) = cmp_to_guards(*op, &la, &ra, param_lbs);
                    if let Some(g) = if must_hold { pos_g } else { neg_g } {
                        if to_then {
                            then_out.push(g);
                        } else {
                            else_out.push(g);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    (then_out, else_out)
}

fn cmp_to_guards(
    op: BinOp,
    lhs: &AffineMeasure,
    rhs: &AffineMeasure,
    param_lbs: &FastHashMap<u32, Int>,
) -> (Option<LinearIneq>, Option<LinearIneq>) {
    let diff = sub_measures(lhs, rhs);
    match op {
        BinOp::Lt => (
            Some(measure_le(&diff, diff.constant.neg().sub(&Int::one()))),
            Some(measure_ge(&diff, diff.constant.neg())),
        ),
        BinOp::Le => (
            Some(measure_le(&diff, diff.constant.neg())),
            Some(measure_ge(&diff, diff.constant.neg().add(&Int::one()))),
        ),
        BinOp::Gt => (
            Some(measure_ge(&diff, diff.constant.neg().add(&Int::one()))),
            Some(measure_le(&diff, diff.constant.neg())),
        ),
        BinOp::Ge => (
            Some(measure_ge(&diff, diff.constant.neg())),
            Some(measure_le(&diff, diff.constant.neg().sub(&Int::one()))),
        ),
        BinOp::Eq | BinOp::Ne => {
            if let [(var, coeff)] = diff.terms.as_slice() {
                let target = if coeff == &Int::one() {
                    Some(diff.constant.neg())
                } else if coeff == &Int::from(-1) {
                    Some(diff.constant.clone())
                } else {
                    None
                };
                let neq_ge = target.and_then(|t| {
                    param_lbs
                        .get(var)
                        .filter(|lb| **lb == t)
                        .map(|lb| LinearIneq {
                            terms: vec![LinearTerm {
                                var: *var,
                                coeff: Int::from(-1),
                            }],
                            bound: lb.add(&Int::one()).neg(),
                        })
                });
                if matches!(op, BinOp::Eq) {
                    (None, neq_ge)
                } else {
                    (neq_ge, None)
                }
            } else {
                (None, None)
            }
        }
        _ => (None, None),
    }
}

fn sub_measures(lhs: &AffineMeasure, rhs: &AffineMeasure) -> AffineMeasure {
    let mut map: FastHashMap<u32, Int> = FastHashMap::default();
    for (v, c) in &lhs.terms {
        map.insert(*v, c.clone());
    }
    for (v, c) in &rhs.terms {
        let neg = c.neg();
        let next = map.get(v).map_or_else(|| neg.clone(), |old| old.add(&neg));
        if next.is_zero() {
            map.remove(v);
        } else {
            map.insert(*v, next);
        }
    }
    let mut terms: Vec<(u32, Int)> = map.into_iter().collect();
    terms.sort_unstable_by_key(|(v, _)| *v);
    AffineMeasure {
        terms,
        constant: lhs.constant.sub(&rhs.constant),
    }
}

fn measure_le(m: &AffineMeasure, bound: Int) -> LinearIneq {
    LinearIneq {
        terms: m
            .terms
            .iter()
            .map(|(var, coeff)| LinearTerm {
                var: *var,
                coeff: coeff.clone(),
            })
            .collect(),
        bound,
    }
}

fn measure_ge(m: &AffineMeasure, min_val: Int) -> LinearIneq {
    LinearIneq {
        terms: m
            .terms
            .iter()
            .map(|(var, coeff)| LinearTerm {
                var: *var,
                coeff: coeff.neg(),
            })
            .collect(),
        bound: min_val.neg(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rec_effects_ast::scan_callable_decls;
    use zed_check::{check_unit, standard_prelude_with_collections};
    use zed_resolve::resolve_unit;
    use zed_span::FileId;
    use zed_syntax::parse_module;

    #[test]
    fn pop_restores_multiple_tightened_lower_bounds_in_reverse_order() {
        let src = "f(n: int) -> int = if n > 5 && n > 0 { 0 } else { f(n - 1) };";
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(1), src, &mut interner);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let typed = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(src),
        );
        let infos = scan_callable_decls(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        );
        let (def_id, info) = infos.into_iter().next().expect("f info");
        let mut calls = FastHashSet::default();
        for raw in 0u32.. {
            let eid = ExprId(raw);
            let Some(e) = parsed.arena.expr(eid) else {
                break;
            };
            if matches!(e, Expr::Call { .. }) {
                calls.insert(eid);
            }
        }
        let facts =
            extract_callable_call_facts(&parsed.arena, &typed, &interner, def_id, &info, &calls);
        let call_facts = facts.values().next().expect("call facts");
        assert!(
            !call_facts.param_lbs.contains_key(&0),
            "then-branch lower bound n >= 1 must not leak into else branch: {:?}",
            call_facts.param_lbs
        );
    }
}
