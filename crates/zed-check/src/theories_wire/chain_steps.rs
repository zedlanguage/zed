//! Step-level parser for `#chain(claims: [...], steps: [...])` and
//! `#reflect("normalizer")` proof blocks (`R7-03b/theories`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};

use crate::theories::{
    ChainDerivation, ChainLinkKind, ChainRelation, ChainStep, TheoryError, TheoryExpr, TheoryPath,
    TheoryPathStep, TheoryRegistry, TheoryRewriteDir, expr_digest,
};

use super::chain_parse::{
    extract_array_items, extract_string_text, extract_sym_or_string_sym, find_arg, find_named_arg,
    unwrap_proof_tail,
};
use super::lower::ast_expr_to_theory_expr;

pub(super) enum ParsedProofBlock {
    Chain {
        derivation: ChainDerivation,
    },
    Reflect {
        normalizer: SymId,
        theory_name: Option<String>,
        span: Span,
    },
}

pub(super) fn parse_proof_block(
    ast: &AstArena,
    root: ExprId,
    registry: &TheoryRegistry,
    zero_arity_ops: &FastHashSet<SymId>,
    interner: &Interner,
) -> Result<Option<ParsedProofBlock>, TheoryError> {
    let Some(target) = unwrap_proof_tail(ast, root) else {
        return Ok(None);
    };
    let span = ast.expr_span(target).unwrap_or_else(Span::synthetic);
    let Some(Expr::Call { callee, args }) = ast.expr(target) else {
        return Ok(None);
    };
    let Some(Expr::Atom(tag)) = ast.expr(*callee) else {
        return Ok(None);
    };
    match interner.resolve(*tag) {
        Some("chain") => parse_chain_call(ast, args, registry, zero_arity_ops, interner, span)
            .map(|derivation| Some(ParsedProofBlock::Chain { derivation })),
        Some("reflect") => parse_reflect_call(ast, args, interner, span).map(Some),
        _ => Ok(None),
    }
}

fn parse_reflect_call(
    ast: &AstArena,
    args: &[CallArg],
    interner: &Interner,
    span: Span,
) -> Result<ParsedProofBlock, TheoryError> {
    let ne = find_arg(args, interner, "normalizer", 0)
        .ok_or_else(|| chain_err(0, "`#reflect` requires a normalizer name argument", span))?;
    let normalizer = extract_sym_or_string_sym(ast, ne, interner).ok_or_else(|| {
        chain_err(
            0,
            "`#reflect` normalizer must be an identifier or string",
            span,
        )
    })?;
    let theory_name = find_named_arg(args, interner, "theory")
        .and_then(|e| extract_string_text(ast, e, interner));
    Ok(ParsedProofBlock::Reflect {
        normalizer,
        theory_name,
        span,
    })
}

fn parse_chain_call(
    ast: &AstArena,
    args: &[CallArg],
    registry: &TheoryRegistry,
    zero_arity_ops: &FastHashSet<SymId>,
    interner: &Interner,
    span: Span,
) -> Result<ChainDerivation, TheoryError> {
    let theory = match find_named_arg(args, interner, "theory")
        .and_then(|e| extract_string_text(ast, e, interner))
    {
        Some(tname) => Some(
            interner
                .get(&tname)
                .and_then(|s| registry.lookup_by_name(s))
                .ok_or_else(|| {
                    chain_err(
                        0,
                        &format!("`#chain` references unregistered theory `{tname}`"),
                        span,
                    )
                })?,
        ),
        None => None,
    };
    let claims_eid = find_arg(args, interner, "claims", 0)
        .ok_or_else(|| chain_err(0, "`#chain` requires `claims: [...]`", span))?;
    let steps_eid = find_arg(args, interner, "steps", 1)
        .ok_or_else(|| chain_err(0, "`#chain` requires `steps: [...]`", span))?;
    let claim_exprs = extract_array_items(ast, claims_eid)
        .ok_or_else(|| chain_err(0, "`#chain` `claims` must be an array literal", span))?;
    let step_exprs = extract_array_items(ast, steps_eid)
        .ok_or_else(|| chain_err(0, "`#chain` `steps` must be an array literal", span))?;

    let mut claims = Vec::with_capacity(claim_exprs.len());
    for (idx, &ce) in claim_exprs.iter().enumerate() {
        let te = ast_expr_to_theory_expr(ast, ce, zero_arity_ops, interner).ok_or_else(|| {
            chain_err(
                idx,
                &format!("cannot lower `#chain` claim #{idx}"),
                ast.expr_span(ce).unwrap_or(span),
            )
        })?;
        claims.push(te);
    }
    let mut hypotheses = Vec::new();
    if let Some(hyps_eid) = find_named_arg(args, interner, "hyps")
        && let Some(items) = extract_array_items(ast, hyps_eid)
    {
        for &he in items {
            if let Some(te) = ast_expr_to_theory_expr(ast, he, zero_arity_ops, interner) {
                hypotheses.push(te);
            }
        }
    }
    let mut steps = Vec::with_capacity(step_exprs.len());
    for (idx, &se) in step_exprs.iter().enumerate() {
        steps.push(parse_chain_step(
            ast,
            se,
            idx,
            claims.get(idx),
            claims.get(idx + 1),
            zero_arity_ops,
            interner,
        )?);
    }
    Ok(ChainDerivation {
        theory,
        hypotheses,
        claims,
        steps,
        span,
    })
}

fn parse_chain_step(
    ast: &AstArena,
    eid: ExprId,
    idx: usize,
    lhs: Option<&TheoryExpr>,
    rhs: Option<&TheoryExpr>,
    zero_arity_ops: &FastHashSet<SymId>,
    interner: &Interner,
) -> Result<ChainStep, TheoryError> {
    let span = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    if let Some(Expr::Atom(tag)) = ast.expr(eid) {
        let justification = match interner.resolve(*tag) {
            Some("refl") => ChainLinkKind::Reflexivity,
            Some("hyp") => ChainLinkKind::Hypothesis,
            Some("sym") => ChainLinkKind::SymmetryHyp,
            other => {
                return Err(chain_err(
                    idx,
                    &format!("unknown bare `#chain` step `#{}`", other.unwrap_or("_")),
                    span,
                ));
            }
        };
        return Ok(ChainStep {
            relation: ChainRelation::Eq,
            justification,
            span,
        });
    }
    let Some(Expr::Call { callee, args }) = ast.expr(eid) else {
        return Err(chain_err(
            idx,
            "`#chain` step must be a proof atom constructor",
            span,
        ));
    };
    let Some(Expr::Atom(tag)) = ast.expr(*callee) else {
        return Err(chain_err(idx, "`#chain` step callee must be an atom", span));
    };
    let relation = parse_step_relation(ast, args, interner).unwrap_or(ChainRelation::Eq);
    let justification = match interner.resolve(*tag) {
        Some("refl") => ChainLinkKind::Reflexivity,
        Some("hyp") => ChainLinkKind::Hypothesis,
        Some("sym") => ChainLinkKind::SymmetryHyp,
        Some("use") => parse_use_step(ast, args, idx, zero_arity_ops, interner, span)?,
        Some("rewrite") => parse_rewrite_step(ast, args, idx, zero_arity_ops, interner, span)?,
        Some("reflect") => parse_reflect_step(ast, args, idx, relation, lhs, rhs, interner, span)?,
        Some("assume") => ChainLinkKind::Assume {
            why: find_arg(args, interner, "why", 0)
                .and_then(|e| extract_string_text(ast, e, interner))
                .unwrap_or_default(),
        },
        other => {
            return Err(chain_err(
                idx,
                &format!("unknown `#chain` step `#{}`", other.unwrap_or("_")),
                span,
            ));
        }
    };
    Ok(ChainStep {
        relation,
        justification,
        span,
    })
}

fn parse_use_step(
    ast: &AstArena,
    args: &[CallArg],
    idx: usize,
    zero_arity_ops: &FastHashSet<SymId>,
    interner: &Interner,
    span: Span,
) -> Result<ChainLinkKind, TheoryError> {
    let re = find_arg(args, interner, "rule", 0)
        .ok_or_else(|| chain_err(idx, "`#use` requires a law name", span))?;
    let law_name = extract_sym_or_string_sym(ast, re, interner)
        .ok_or_else(|| chain_err(idx, "`#use` law name not found in scope", span))?;
    let mut inst = Vec::new();
    if let Some(arr) =
        find_named_arg(args, interner, "args").and_then(|e| extract_array_items(ast, e))
    {
        for &it in arr {
            inst.push(
                ast_expr_to_theory_expr(ast, it, zero_arity_ops, interner)
                    .ok_or_else(|| chain_err(idx, "invalid `#use` arg", span))?,
            );
        }
    } else {
        for arg in args.iter().skip(1) {
            if arg
                .label
                .and_then(|s| interner.resolve(s))
                .is_some_and(|l| l == "rel" || l == "rule")
            {
                continue;
            }
            if let Some(v) = arg.value {
                inst.push(
                    ast_expr_to_theory_expr(ast, v, zero_arity_ops, interner)
                        .ok_or_else(|| chain_err(idx, "invalid `#use` arg", span))?,
                );
            }
        }
    }
    Ok(ChainLinkKind::LawUse {
        law_name,
        args: inst,
    })
}

fn parse_rewrite_step(
    ast: &AstArena,
    args: &[CallArg],
    idx: usize,
    zero_arity_ops: &FastHashSet<SymId>,
    interner: &Interner,
    span: Span,
) -> Result<ChainLinkKind, TheoryError> {
    let re = find_arg(args, interner, "rule", 0)
        .ok_or_else(|| chain_err(idx, "`#rewrite` requires a law name", span))?;
    let law_name = extract_sym_or_string_sym(ast, re, interner)
        .ok_or_else(|| chain_err(idx, "`#rewrite` law name not found", span))?;
    let direction = match find_named_arg(args, interner, "dir").and_then(|e| ast.expr(e)) {
        Some(Expr::Atom(s)) if interner.resolve(*s) == Some("rtl") => TheoryRewriteDir::RightToLeft,
        _ => TheoryRewriteDir::LeftToRight,
    };
    let rewrite_rhs = matches!(
        find_named_arg(args, interner, "rhs").and_then(|e| ast.expr(e)),
        Some(Expr::Bool(true))
    );
    let at = parse_theory_path(ast, find_named_arg(args, interner, "at"), interner);
    let mut bindings = Vec::new();
    if let Some(be) = find_named_arg(args, interner, "bindings")
        && let Some(Expr::Record(fields)) = ast.expr(be)
    {
        for f in fields {
            if let Some(v) = f.value
                && let Some(te) = ast_expr_to_theory_expr(ast, v, zero_arity_ops, interner)
            {
                bindings.push((f.name, te));
            }
        }
    }
    Ok(ChainLinkKind::LawRewrite {
        law_name,
        direction,
        at,
        rewrite_rhs,
        bindings,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "parses #reflect step and hashes its link formula"
)]
fn parse_reflect_step(
    ast: &AstArena,
    args: &[CallArg],
    idx: usize,
    relation: ChainRelation,
    lhs: Option<&TheoryExpr>,
    rhs: Option<&TheoryExpr>,
    interner: &Interner,
    span: Span,
) -> Result<ChainLinkKind, TheoryError> {
    let ne = find_arg(args, interner, "normalizer", 0)
        .ok_or_else(|| chain_err(idx, "`#reflect` step requires a normalizer name", span))?;
    let normalizer = extract_sym_or_string_sym(ast, ne, interner)
        .ok_or_else(|| chain_err(idx, "`#reflect` normalizer not found", span))?;
    let (Some(l), Some(r)) = (lhs, rhs) else {
        return Err(chain_err(
            idx,
            "`#reflect` step missing endpoint claims",
            span,
        ));
    };
    let link_expr = TheoryExpr::binary(relation.to_bin_op(), l.clone(), r.clone());
    Ok(ChainLinkKind::ReflectHint {
        normalizer,
        formula_digest: expr_digest(&link_expr, interner),
    })
}

fn parse_step_relation(
    ast: &AstArena,
    args: &[CallArg],
    interner: &Interner,
) -> Option<ChainRelation> {
    let Expr::Atom(s) = ast.expr(find_named_arg(args, interner, "rel")?)? else {
        return None;
    };
    match interner.resolve(*s) {
        Some("eq") => Some(ChainRelation::Eq),
        Some("le") => Some(ChainRelation::Le),
        Some("lt") => Some(ChainRelation::Lt),
        Some("ge") => Some(ChainRelation::Ge),
        Some("gt") => Some(ChainRelation::Gt),
        Some("implies") => Some(ChainRelation::Implies),
        _ => None,
    }
}

fn parse_theory_path(ast: &AstArena, eid: Option<ExprId>, interner: &Interner) -> TheoryPath {
    let Some(items) = eid.and_then(|e| extract_array_items(ast, e)) else {
        return TheoryPath::default();
    };
    let mut steps = Vec::with_capacity(items.len());
    for &it in items {
        if let Some(Expr::Atom(s)) = ast.expr(it) {
            match interner.resolve(*s) {
                Some("lhs") => steps.push(TheoryPathStep::BinaryLhs),
                Some("rhs") => steps.push(TheoryPathStep::BinaryRhs),
                Some("arg0") => steps.push(TheoryPathStep::CallArg(0)),
                Some("arg1") => steps.push(TheoryPathStep::CallArg(1)),
                Some("arg2") => steps.push(TheoryPathStep::CallArg(2)),
                Some("unary") => steps.push(TheoryPathStep::UnaryArg),
                _ => {}
            }
        }
    }
    TheoryPath(steps)
}

fn chain_err(step: usize, msg: &str, span: Span) -> TheoryError {
    TheoryError::ChainInvalidStep {
        step,
        detail: msg.to_owned(),
        span,
    }
}
