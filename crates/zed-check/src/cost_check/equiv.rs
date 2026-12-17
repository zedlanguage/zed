//! Structural validation of `@equivalent(inputs:, cases:)` algorithmic dispatch
//! switches (`design/04-06 §6.2`, `R6-03/cost-plan`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, BinOp, Decl, DeclId, Expr, ExprId, Stmt};

use crate::lit::eval_const_int;

use super::expr::CostExpr;
use super::{CheckedEquivalentSwitch, CostRefusal};

/// Pre-checked metadata for one unit function needed by `@equivalent` validation.
pub(super) struct EquivFnInfo {
    pub(super) name: String,
    pub(super) has_cost_annot: bool,
    pub(super) work_ub: CostExpr,
}

/// Validates all `@equivalent(...)` annotations in top-level declarations and
/// inside function bodies (both function-attached and statement/expression-attached).
#[expect(
    clippy::too_many_arguments,
    reason = "checks both top-level and body-level @equivalent switches against resolved unit functions"
)]
pub(super) fn check_unit_equivalents(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    fn_info: &FastHashMap<DefId, EquivFnInfo>,
    require_inputs: bool,
    switches: &mut Vec<CheckedEquivalentSwitch>,
    refusals: &mut Vec<CostRefusal>,
) {
    let mut pending_decls: Vec<DeclId> = top_decls.to_vec();
    while let Some(did) = pending_decls.pop() {
        let mut annots: Vec<&Annot> = Vec::new();
        let mut cur = did;
        while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(cur) {
            annots.extend(a.iter());
            cur = *decl;
        }
        let equiv_annot = annots
            .iter()
            .copied()
            .find(|a| interner.resolve(a.name) == Some("equivalent"));
        match ast.decl(cur) {
            Some(Decl::Function { body, .. } | Decl::Method { body, .. }) => {
                if let Some(ea) = equiv_annot {
                    validate_equiv_site(
                        ast,
                        interner,
                        resolved,
                        fn_info,
                        ea,
                        *body,
                        require_inputs,
                        switches,
                        refusals,
                    );
                }
                collect_nested_decls(ast, *body, &mut pending_decls);
            }
            Some(Decl::Expr(e) | Decl::Bind { value: e, .. }) => {
                if let Some(ea) = equiv_annot {
                    validate_equiv_site(
                        ast,
                        interner,
                        resolved,
                        fn_info,
                        ea,
                        *e,
                        require_inputs,
                        switches,
                        refusals,
                    );
                }
                collect_nested_decls(ast, *e, &mut pending_decls);
            }
            _ => {
                if let Some(ea) = equiv_annot {
                    refusals.push(CostRefusal::EquivalentInvalid {
                        span: ea.span,
                        detail:
                            "`@equivalent` must annotate a function or `if s < t { f(x) } else { \
                            g(x) }` switch"
                                .to_owned(),
                    });
                }
            }
        }
    }
}

fn collect_nested_decls(ast: &AstArena, root: ExprId, out: &mut Vec<DeclId>) {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else { continue };
        match expr {
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(*t);
                }
                for &sid in stmts {
                    if let Some(Stmt::Decl(d)) = ast.stmt(sid) {
                        out.push(*d);
                    }
                }
            }
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => {
                stack.push(*then_branch);
                if let Some(e) = else_branch {
                    stack.push(*e);
                }
            }
            _ => {}
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "validates @equivalent args, threshold condition, branch calls, and derived cost"
)]
fn validate_equiv_site(
    ast: &AstArena,
    interner: &Interner,
    resolved: &ResolvedUnit,
    fn_info: &FastHashMap<DefId, EquivFnInfo>,
    annot: &Annot,
    body: ExprId,
    require_inputs: bool,
    switches: &mut Vec<CheckedEquivalentSwitch>,
    refusals: &mut Vec<CostRefusal>,
) {
    let Some((has_inputs, explicit_cases)) = parse_equiv_args(ast, interner, annot, refusals)
    else {
        return;
    };
    let target = peel_single_block(ast, body);
    let Some(Expr::If {
        cond,
        then_branch,
        else_branch: Some(else_b),
    }) = ast.expr(target)
    else {
        refusals.push(CostRefusal::EquivalentInvalid {
            span: annot.span,
            detail: "`@equivalent` requires `if s < t { f(x) } else { g(x) }`".to_owned(),
        });
        return;
    };
    if crate::intrinsics::is_target_intrinsic_cond_expr(ast, interner, *cond) {
        if require_inputs && !has_inputs {
            refusals.push(CostRefusal::EquivalentInvalid {
                span: annot.span,
                detail: "`@equivalent` requires `inputs: <generator>` under `--strict` or \
                    `@cost(#required);`"
                    .to_owned(),
            });
        }
        return;
    }
    let Some(threshold) = parse_size_threshold(ast, interner, *cond) else {
        refusals.push(CostRefusal::EquivalentInvalid {
            span: ast.expr_span(*cond).unwrap_or(annot.span),
            detail:
                "`@equivalent` condition must compare a size expression against a compile-time \
                constant `t >= 1` (`s < t` or `s <= t`)"
                    .to_owned(),
        });
        return;
    };
    validate_equiv_branches(
        ast,
        resolved,
        fn_info,
        annot.span,
        *then_branch,
        *else_b,
        threshold,
        has_inputs,
        explicit_cases,
        require_inputs,
        switches,
        refusals,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "validates @equivalent then/else callees, matching args, @cost presence, and inputs requirement"
)]
fn validate_equiv_branches(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    fn_info: &FastHashMap<DefId, EquivFnInfo>,
    span: Span,
    then_branch: ExprId,
    else_branch: ExprId,
    threshold: u64,
    has_inputs: bool,
    explicit_cases: usize,
    require_inputs: bool,
    switches: &mut Vec<CheckedEquivalentSwitch>,
    refusals: &mut Vec<CostRefusal>,
) {
    let Some((def_a, args_a)) = extract_branch_call(ast, resolved, then_branch) else {
        return push_equiv_err(
            refusals,
            span,
            "`@equivalent` then-branch must call a single named function",
        );
    };
    let Some((def_b, args_b)) = extract_branch_call(ast, resolved, else_branch) else {
        return push_equiv_err(
            refusals,
            span,
            "`@equivalent` else-branch must call a single named function",
        );
    };
    if def_a == def_b {
        return push_equiv_err(
            refusals,
            span,
            "`@equivalent` branches must call two distinct algorithms `f != g`",
        );
    }
    if !args_match(&args_a, &args_b) {
        return push_equiv_err(
            refusals,
            span,
            "`@equivalent` branches must pass identical arguments to `f` and `g`",
        );
    }
    let (Some(info_a), Some(info_b)) = (fn_info.get(&def_a), fn_info.get(&def_b)) else {
        return push_equiv_err(
            refusals,
            span,
            "`@equivalent` branch callees must be defined in the current compilation unit",
        );
    };
    if !info_a.has_cost_annot || !info_b.has_cost_annot {
        return push_equiv_err(
            refusals,
            span,
            &format!(
                "`@equivalent` requires `@cost(...)` declarations on both `{}` and `{}`",
                info_a.name, info_b.name
            ),
        );
    }
    if !has_inputs {
        if require_inputs {
            return push_equiv_err(
                refusals,
                span,
                "`@equivalent` requires `inputs: <generator>` under `--strict` or `@cost(#required);`",
            );
        }
        refusals.push(CostRefusal::EquivalentMissingInputsWarning { span });
    }
    switches.push(CheckedEquivalentSwitch {
        span,
        then_fn: info_a.name.clone(),
        else_fn: info_b.name.clone(),
        threshold,
        has_inputs,
        explicit_cases,
        derived_work_ub: info_a.work_ub.max_join(&info_b.work_ub),
    });
}

fn push_equiv_err(refusals: &mut Vec<CostRefusal>, span: Span, msg: &str) {
    refusals.push(CostRefusal::EquivalentInvalid {
        span,
        detail: msg.to_owned(),
    });
}

fn parse_equiv_args(
    ast: &AstArena,
    interner: &Interner,
    annot: &Annot,
    refusals: &mut Vec<CostRefusal>,
) -> Option<(bool, usize)> {
    let mut has_inputs = false;
    let mut cases = 0usize;
    for arg in &annot.args {
        let lbl = arg.label.and_then(|s| interner.resolve(s));
        match lbl {
            Some("inputs") => {
                if arg.value.is_none() {
                    push_equiv_err(
                        refusals,
                        arg.span,
                        "`@equivalent` `inputs:` requires a generator expression",
                    );
                    return None;
                }
                has_inputs = true;
            }
            Some("cases") => {
                let Some(val) = arg.value else {
                    push_equiv_err(
                        refusals,
                        arg.span,
                        "`@equivalent` `cases:` requires an array literal",
                    );
                    return None;
                };
                if let Some(Expr::Array(xs)) = ast.expr(val) {
                    cases = xs.len();
                } else {
                    push_equiv_err(
                        refusals,
                        arg.span,
                        "`@equivalent` `cases:` must be an array literal `[...]`",
                    );
                    return None;
                }
            }
            other => {
                let name = other.unwrap_or("<positional>");
                push_equiv_err(
                    refusals,
                    arg.span,
                    &format!(
                        "unknown `@equivalent` parameter `{name}` (expected `inputs:` or `cases:`)"
                    ),
                );
                return None;
            }
        }
    }
    Some((has_inputs, cases))
}

fn peel_single_block(ast: &AstArena, mut eid: ExprId) -> ExprId {
    while let Some(Expr::Block {
        stmts,
        tail: Some(t),
    }) = ast.expr(eid)
    {
        if stmts.is_empty() {
            eid = *t;
        } else {
            break;
        }
    }
    eid
}

fn parse_size_threshold(ast: &AstArena, interner: &Interner, cond: ExprId) -> Option<u64> {
    let Some(Expr::Binary { op, lhs, rhs }) = ast.expr(cond) else {
        return None;
    };
    if !matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
        return None;
    }
    let (size_side, const_side) = if eval_const_int(ast, interner, *rhs).is_some() {
        (*lhs, *rhs)
    } else if eval_const_int(ast, interner, *lhs).is_some() {
        (*rhs, *lhs)
    } else {
        return None;
    };
    if !is_size_expr_shape(ast, size_side) {
        return None;
    }
    let iv = eval_const_int(ast, interner, const_side)?;
    if iv < Int::one() {
        return None;
    }
    iv.to_u64()
}

fn is_size_expr_shape(ast: &AstArena, eid: ExprId) -> bool {
    matches!(
        ast.expr(eid),
        Some(Expr::Name(_) | Expr::ReadFacet { .. } | Expr::Field { .. } | Expr::Index { .. })
    )
}

fn extract_branch_call(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    branch: ExprId,
) -> Option<(DefId, Vec<Option<SymId>>)> {
    let inner = peel_single_block(ast, branch);
    let Some(Expr::Call { callee, args }) = ast.expr(inner) else {
        return None;
    };
    let Some(Resolution::Single(def_id)) = resolved.expr_resolution(*callee) else {
        return None;
    };
    let arg_syms = args
        .iter()
        .map(|a| {
            a.value.and_then(|v| match ast.expr(v) {
                Some(Expr::Name(s)) => Some(*s),
                _ => None,
            })
        })
        .collect();
    Some((*def_id, arg_syms))
}

fn args_match(a: &[Option<SymId>], b: &[Option<SymId>]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.is_some() && x == y)
}

pub(super) fn unit_has_equiv_annot(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> bool {
    for &did in top_decls {
        let mut cur = did;
        while let Some(Decl::Annotated { annots, decl }) = ast.decl(cur) {
            if annots
                .iter()
                .any(|a| interner.resolve(a.name) == Some("equivalent"))
            {
                return true;
            }
            cur = *decl;
        }
        if let Some(Decl::Function { body, .. } | Decl::Method { body, .. }) = ast.decl(cur)
            && expr_has_equiv_annot(ast, *body, interner)
        {
            return true;
        }
    }
    false
}

fn expr_has_equiv_annot(ast: &AstArena, root: ExprId, interner: &Interner) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(Expr::Block { stmts, tail }) = ast.expr(eid) else {
            continue;
        };
        if let Some(t) = tail {
            stack.push(*t);
        }
        for &sid in stmts {
            if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
                let mut cur = *did;
                while let Some(Decl::Annotated { annots, decl }) = ast.decl(cur) {
                    if annots
                        .iter()
                        .any(|a| interner.resolve(a.name) == Some("equivalent"))
                    {
                        return true;
                    }
                    cur = *decl;
                }
            }
        }
    }
    false
}
