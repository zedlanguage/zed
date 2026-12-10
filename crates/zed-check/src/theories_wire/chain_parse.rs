//! Surface `#chain(...)` and `#reflect(...)` proof-block dispatch and Layer-2
//! chain verification wiring (`R7-03b/theories`, `design/04-06 §4.1–§4.2`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Decl, DeclId, Expr, ExprId};

use crate::env::TypedUnit;
use crate::theories::{
    ChainDerivation, TheoryError, TheoryEvidenceGrade, TheoryExpr, TheoryLaw,
    verify_chain_derivation,
};

use super::chain_steps::{ParsedProofBlock, parse_proof_block};
use super::lower::ast_expr_to_theory_expr;
use super::{TheoriesWireSummary, WiredChainEntry, WiredReflectGoal, peel_decl_annots};

/// Returns `true` iff `root` is a block or call containing `#chain(...)` or
/// `#reflect(...)`, used by `obligations::check` to defer discharge to
/// `theories_wire` / `decides_wire`.
#[must_use]
pub fn expr_has_chain_or_reflect(ast: &AstArena, root: ExprId, interner: &Interner) -> bool {
    let chain_sym = interner.get("chain");
    let reflect_sym = interner.get("reflect");
    if chain_sym.is_none() && reflect_sym.is_none() {
        return false;
    }
    let Some(target) = unwrap_proof_tail(ast, root) else {
        return false;
    };
    matches!(
        ast.expr(target),
        Some(Expr::Call { callee, .. })
            if matches!(
                ast.expr(*callee),
                Some(Expr::Atom(tag)) if Some(*tag) == chain_sym || Some(*tag) == reflect_sym
            )
    )
}

pub(super) fn unwrap_proof_tail(ast: &AstArena, mut cur: ExprId) -> Option<ExprId> {
    loop {
        match ast.expr(cur)? {
            Expr::Annotated { expr, .. } => cur = *expr,
            Expr::Block { stmts, tail } if stmts.is_empty() => cur = (*tail)?,
            _ => return Some(cur),
        }
    }
}

pub(super) fn check_unit_chains_and_reflects(
    summary: &mut TheoriesWireSummary,
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    zero_arity_ops: &FastHashSet<SymId>,
    ambient_laws: &[(TheoryLaw, TheoryEvidenceGrade)],
    interner: &Interner,
) {
    let mut ambient_map: FastHashMap<SymId, (TheoryLaw, TheoryEvidenceGrade)> =
        FastHashMap::with_capacity_and_hasher(ambient_laws.len(), Default::default());
    for (law, grade) in ambient_laws {
        ambient_map.insert(law.name, (law.clone(), *grade));
    }
    for &raw_id in top_decls {
        let (_, inner_id) = peel_decl_annots(ast, raw_id);
        let (owner_name, law_body, proof_eid) = match ast.decl(inner_id) {
            Some(Decl::Law {
                name,
                body,
                proof: Some(p),
                ..
            }) => (
                interner.resolve(*name).unwrap_or("law").to_owned(),
                Some(*body),
                *p,
            ),
            Some(Decl::Proof { name, body, .. }) => (
                name.and_then(|s| interner.resolve(s))
                    .unwrap_or("proof")
                    .to_owned(),
                None,
                *body,
            ),
            _ => continue,
        };
        let parsed =
            match parse_proof_block(ast, proof_eid, &summary.registry, zero_arity_ops, interner) {
                Ok(Some(p)) => p,
                Ok(None) => continue,
                Err(err) => {
                    typed.diags.push(err.to_diag());
                    continue;
                }
            };
        match parsed {
            ParsedProofBlock::Chain { derivation } => {
                verify_and_record_chain(
                    summary,
                    typed,
                    ast,
                    owner_name,
                    law_body,
                    derivation,
                    zero_arity_ops,
                    &ambient_map,
                    interner,
                );
            }
            ParsedProofBlock::Reflect {
                normalizer,
                theory_name,
                span,
            } => record_reflect_goal(
                summary,
                typed,
                ast,
                owner_name,
                law_body,
                normalizer,
                theory_name,
                zero_arity_ops,
                interner,
                span,
            ),
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "verifies one #chain derivation and checks its endpoints against the enclosing law"
)]
fn verify_and_record_chain(
    summary: &mut TheoriesWireSummary,
    typed: &mut TypedUnit,
    ast: &AstArena,
    owner_name: String,
    law_body: Option<ExprId>,
    derivation: ChainDerivation,
    zero_arity_ops: &FastHashSet<SymId>,
    ambient_map: &FastHashMap<SymId, (TheoryLaw, TheoryEvidenceGrade)>,
    interner: &Interner,
) {
    let span = derivation.span;
    let verified =
        match verify_chain_derivation(&summary.registry, ambient_map, &derivation, false, interner)
        {
            Ok(v) => v,
            Err(err) => {
                typed.diags.push(err.to_diag());
                return;
            }
        };
    if let Some(body_eid) = law_body
        && let Some(expected) = ast_expr_to_theory_expr(ast, body_eid, zero_arity_ops, interner)
    {
        let established = TheoryExpr::binary(
            verified.summary_relation.to_bin_op(),
            verified.start.clone(),
            verified.end.clone(),
        );
        if established != expected {
            typed.diags.push(
                TheoryError::ChainInvalidStep {
                    step: derivation.steps.len().saturating_sub(1),
                    detail: format!(
                        "`#chain` endpoints do not match declared law `{owner_name}` proposition"
                    ),
                    span,
                }
                .to_diag(),
            );
            return;
        }
    }
    let extra_laws = verified
        .cited_laws
        .iter()
        .filter_map(|sym| ambient_map.get(sym).cloned())
        .collect();
    summary.chains.push(WiredChainEntry {
        owner_name,
        theory_id: derivation.theory,
        derivation,
        verified,
        extra_laws,
    });
}

#[expect(
    clippy::too_many_arguments,
    reason = "records one #reflect obligation goal for post-mix decides_wire execution"
)]
fn record_reflect_goal(
    summary: &mut TheoriesWireSummary,
    typed: &mut TypedUnit,
    ast: &AstArena,
    owner_name: String,
    law_body: Option<ExprId>,
    normalizer_name: SymId,
    theory_name: Option<String>,
    zero_arity_ops: &FastHashSet<SymId>,
    interner: &Interner,
    span: Span,
) {
    let goal = law_body.and_then(|b| ast_expr_to_theory_expr(ast, b, zero_arity_ops, interner));
    match goal {
        Some(g) => summary.reflect_goals.push(WiredReflectGoal {
            owner_name,
            normalizer_name,
            theory_name,
            goal: g,
            span,
        }),
        None => typed.diags.push(
            TheoryError::ChainInvalidStep {
                step: 0,
                detail: "`#reflect` requires a law proposition expressible in theory IR".to_owned(),
                span,
            }
            .to_diag(),
        ),
    }
}

pub(super) fn find_named_arg(args: &[CallArg], interner: &Interner, label: &str) -> Option<ExprId> {
    args.iter()
        .find(|a| a.label.and_then(|s| interner.resolve(s)) == Some(label))
        .and_then(|a| a.value)
}

pub(super) fn find_arg(
    args: &[CallArg],
    interner: &Interner,
    label: &str,
    pos: usize,
) -> Option<ExprId> {
    find_named_arg(args, interner, label).or_else(|| {
        args.get(pos)
            .filter(|a| a.label.is_none())
            .and_then(|a| a.value)
    })
}

pub(super) fn extract_array_items(ast: &AstArena, eid: ExprId) -> Option<&[ExprId]> {
    match ast.expr(eid)? {
        Expr::Array(items) => Some(items.as_slice()),
        _ => None,
    }
}

pub(super) fn extract_string_text(
    ast: &AstArena,
    eid: ExprId,
    interner: &Interner,
) -> Option<String> {
    match ast.expr(eid)? {
        Expr::String(sym) => {
            let raw = interner.resolve(*sym)?;
            Some(
                raw.strip_prefix('"')
                    .and_then(|s| s.strip_suffix('"'))
                    .unwrap_or(raw)
                    .to_owned(),
            )
        }
        Expr::Name(sym) => interner.resolve(*sym).map(str::to_owned),
        _ => None,
    }
}

pub(super) fn extract_sym_or_string_sym(
    ast: &AstArena,
    eid: ExprId,
    interner: &Interner,
) -> Option<SymId> {
    match ast.expr(eid)? {
        Expr::Name(s) | Expr::Atom(s) => Some(*s),
        Expr::String(sym) => {
            let raw = interner.resolve(*sym)?;
            let unquoted = raw
                .strip_prefix('"')
                .and_then(|s| s.strip_suffix('"'))
                .unwrap_or(raw);
            interner.get(unquoted)
        }
        _ => None,
    }
}
