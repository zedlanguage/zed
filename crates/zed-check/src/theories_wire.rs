//! Production wiring of algebraic `@theory`/`@model` conformance checking,
//! `#chain` equational/ordered derivation verification, and `@decides` metadata
//! extraction into `check_unit`, `compile_unit_interleaved`, and `compile_source`
//! (`R7-03b/theories`, `design/04-01 §8`, `design/04-06 §4`).
//!
//! Includes a strict `O(1)` zero-allocation fast path when a compilation unit
//! contains none of `theory`, `model`, `chain`, `decides`, or `reflect`.

#![forbid(unsafe_code)]

mod chain_parse;
mod chain_steps;
mod lower;
mod models;
mod poly;

use zed_hash::{Digest, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, Decl, DeclId, Expr, InterfaceMember, Type as AstType, TypeId as AstTypeId,
};
use zed_types::TypeArena;

use crate::env::TypedUnit;
use crate::theories::{
    ArrowRequirement, ChainDerivation, ConformanceReport, TheoryDecl, TheoryEvidenceGrade,
    TheoryExpr, TheoryId, TheoryLaw, TheoryLawKind, TheoryOpSpec, TheoryRegistry, VerifiedChain,
};

pub use self::chain_parse::expr_has_chain_or_reflect;
use self::chain_parse::{
    check_unit_chains_and_reflects, extract_string_text, find_arg, find_named_arg,
};
use self::lower::{ast_expr_to_theory_expr, classify_theory_law_kind, peel_implication_premises};
use self::models::check_unit_models;

/// Verified concrete model conformance record exported on [`TheoriesWireSummary`].
#[derive(Clone, Debug)]
pub struct WiredModelEntry {
    /// Concrete model name.
    pub model_name: SymId,
    /// Target theory name.
    pub theory_name: SymId,
    /// Registered theory handle.
    pub theory_id: TheoryId,
    /// Private model implementation digest (never enters caller proof cache keys).
    pub impl_digest: Digest,
    /// Verified conformance report carrying interface-pinned `CallerProofBoundary`.
    pub report: ConformanceReport,
    /// Declaration span.
    pub span: Span,
}

/// Verified `#chain` derivation record exported for Layer-3 `ProofKernel` replay.
#[derive(Clone, Debug)]
pub struct WiredChainEntry {
    /// Owning `law` or `proof` name.
    pub owner_name: String,
    /// Optional theory handle whose axioms were in scope.
    pub theory_id: Option<TheoryId>,
    /// Original parsed `#chain` derivation.
    pub derivation: ChainDerivation,
    /// Layer-2 verified chain summary.
    pub verified: VerifiedChain,
    /// Ambient proved laws available during Layer-3 replay.
    pub extra_laws: Vec<(TheoryLaw, TheoryEvidenceGrade)>,
}

/// Strategy requested by a surface `@decides(...)` annotation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WiredDecidesStrategy {
    /// Kernel-native polynomial identity reflection (`ReflectProc::NormalizedPolyEq`).
    PolyEq,
    /// Witness-producing associative (+ optional identity) monoid normalizer.
    MonoidFlatten,
    /// Witness-producing AC commutative-monoid sort normalizer.
    CommMonoidSort,
}

/// Surface `@decides(...)` normalizer declaration extracted for Layer-3 staging.
#[derive(Clone, Debug)]
pub struct WiredDecidesDecl {
    /// Resolved function definition handle.
    pub def_id: DefId,
    /// Normalizer function name.
    pub name: SymId,
    /// Target theory name referenced by `@decides(theory: "...")`.
    pub theory_name: String,
    /// Normalizer strategy (`#poly_eq`, `#monoid_flatten`, `#comm_monoid_sort`).
    pub strategy: WiredDecidesStrategy,
    /// Optional binary operation name for monoid strategies.
    pub op_name: Option<String>,
    /// Optional 0-arity identity constant name for monoid strategies.
    pub identity_name: Option<String>,
    /// Declaration span.
    pub span: Span,
}

/// Surface `#reflect(...)` obligation goal awaiting post-`mix` `@decides` replay.
#[derive(Clone, Debug)]
pub struct WiredReflectGoal {
    /// Owning `law` or `proof` name.
    pub owner_name: String,
    /// Target `@decides` normalizer name.
    pub normalizer_name: SymId,
    /// Optional explicit theory name (`theory: "..."`).
    pub theory_name: Option<String>,
    /// Target proposition lowered to [`TheoryExpr`].
    pub goal: TheoryExpr,
    /// Source span of `#reflect(...)`.
    pub span: Span,
}

/// Complete checked algebraic theory, model, `#chain`, and `@decides` summary
/// attached to [`TypedUnit::theories`].
#[derive(Clone, Debug, Default)]
pub struct TheoriesWireSummary {
    /// Validated theory registry holding all `@theory` interfaces in this unit.
    pub registry: TheoryRegistry,
    /// Registered `(theory_name, theory_id, interface_digest)` tuples in decl order.
    pub theories: Vec<(SymId, TheoryId, Digest)>,
    /// Verified `@model(...)` conformance reports.
    pub models: Vec<WiredModelEntry>,
    /// Layer-2 verified `#chain` derivations ready for Layer-3 `ProofKernel` replay.
    pub chains: Vec<WiredChainEntry>,
    /// Parsed `@decides(...)` declarations ready for Layer-3 post-`mix` registration.
    pub decides_decls: Vec<WiredDecidesDecl>,
    /// Parsed `#reflect(...)` proof goals awaiting Layer-3 post-`mix` execution.
    pub reflect_goals: Vec<WiredReflectGoal>,
}

/// Runs algebraic `@theory` registration, `@model` conformance checking,
/// `#chain` derivation verification, and `@decides`/`#reflect` collection over
/// a checked unit, appending all diagnostics fail-closed to `typed.diags`.
pub fn check_unit_theories(
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) {
    if interner.get("theory").is_none()
        && interner.get("model").is_none()
        && interner.get("chain").is_none()
        && interner.get("decides").is_none()
        && interner.get("reflect").is_none()
    {
        return;
    }

    let mut summary = TheoriesWireSummary::default();
    let zero_arity_ops =
        collect_and_register_theories(&mut summary, typed, ast, top_decls, interner);
    let ambient_laws = collect_ambient_proved_laws(ast, top_decls, &zero_arity_ops, interner);
    check_unit_models(
        &mut summary,
        typed,
        ast,
        top_decls,
        &zero_arity_ops,
        interner,
    );
    check_unit_chains_and_reflects(
        &mut summary,
        typed,
        ast,
        top_decls,
        &zero_arity_ops,
        &ambient_laws,
        interner,
    );
    collect_decides_decls(&mut summary, ast, top_decls, resolved, interner);

    if !summary.theories.is_empty()
        || !summary.models.is_empty()
        || !summary.chains.is_empty()
        || !summary.decides_decls.is_empty()
        || !summary.reflect_goals.is_empty()
    {
        typed.theories = Some(Box::new(summary));
    }
}

pub(super) fn peel_decl_annots(ast: &AstArena, mut id: DeclId) -> (Vec<&Annot>, DeclId) {
    let mut out = Vec::new();
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(id) {
        out.extend(annots.iter());
        id = *decl;
    }
    (out, id)
}

pub(super) fn lower_op_arrows(
    ast: &AstArena,
    arena: &TypeArena,
    ty_id: AstTypeId,
) -> (u16, Vec<ArrowRequirement>) {
    match ast.ty(ty_id) {
        Some(AstType::Arrow { params, .. }) => {
            let arity = u16::try_from(params.len()).unwrap_or(u16::MAX);
            (
                arity,
                vec![ArrowRequirement {
                    param_types: vec![arena.any; params.len()],
                    guard: None,
                    ret_type: arena.any,
                    is_failure_arrow: false,
                }],
            )
        }
        _ => (
            0,
            vec![ArrowRequirement {
                param_types: Vec::new(),
                guard: None,
                ret_type: arena.any,
                is_failure_arrow: false,
            }],
        ),
    }
}

fn collect_and_register_theories(
    summary: &mut TheoriesWireSummary,
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> FastHashSet<SymId> {
    let mut zero_arity_ops = FastHashSet::default();
    let mut batch: Vec<(TheoryDecl, Vec<SymId>)> = Vec::new();

    for &raw_id in top_decls {
        let (annots, inner_id) = peel_decl_annots(ast, raw_id);
        if !annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some("theory"))
        {
            continue;
        }
        let Some(Decl::Interface {
            name,
            type_params,
            members,
            ..
        }) = ast.decl(inner_id)
        else {
            continue;
        };
        let span = ast.decl_span(inner_id).unwrap_or_else(Span::synthetic);
        let tps = type_params.iter().map(|tp| tp.name).collect();
        let entry = lower_theory_interface(
            ast,
            &typed.arena,
            *name,
            tps,
            members,
            span,
            &mut zero_arity_ops,
            interner,
        );
        batch.push(entry);
    }

    if batch.is_empty() {
        return zero_arity_ops;
    }
    let names: Vec<SymId> = batch.iter().map(|(d, _)| d.name).collect();
    match summary
        .registry
        .register_batch_with_imports(batch, &typed.arena, interner)
    {
        Ok(ids) => {
            for (name, tid) in names.into_iter().zip(ids) {
                if let Some(dig) = summary.registry.interface_digest(tid) {
                    summary.theories.push((name, tid, dig));
                }
            }
        }
        Err(errs) => {
            for err in errs {
                typed.diags.push(err.to_diag());
            }
        }
    }
    zero_arity_ops
}

#[expect(
    clippy::too_many_arguments,
    reason = "lowers one @theory interface declaration into a TheoryDecl and base-import list"
)]
fn lower_theory_interface(
    ast: &AstArena,
    arena: &TypeArena,
    name: SymId,
    type_params: Vec<SymId>,
    members: &[InterfaceMember],
    span: Span,
    zero_arity_ops: &mut FastHashSet<SymId>,
    interner: &Interner,
) -> (TheoryDecl, Vec<SymId>) {
    let mut base_names = Vec::new();
    let mut ops = Vec::new();
    let mut laws = Vec::new();
    for m in members {
        match m {
            InterfaceMember::Import { path, .. } => {
                if let [target] = path.as_slice() {
                    base_names.push(*target);
                }
            }
            InterfaceMember::Field {
                name: fname,
                ty,
                span: fspan,
            } => {
                let (arity, arrows) = lower_op_arrows(ast, arena, *ty);
                if arity == 0 {
                    zero_arity_ops.insert(*fname);
                }
                ops.push(TheoryOpSpec {
                    name: *fname,
                    arity,
                    arrows,
                    referenced_ops: Vec::new(),
                    span: *fspan,
                });
            }
            InterfaceMember::Law { .. } => {}
        }
    }
    for m in members {
        if let InterfaceMember::Law {
            name: lname,
            params,
            body,
            span: lspan,
        } = m
            && let Some(expr) = ast_expr_to_theory_expr(ast, *body, zero_arity_ops, interner)
        {
            let binders: Vec<SymId> = params.iter().map(|p| p.name).collect();
            let (premises, conclusion) = peel_implication_premises(expr);
            let kind = classify_theory_law_kind(&binders, &premises, &conclusion);
            laws.push(TheoryLaw {
                name: *lname,
                kind,
                binders,
                premises,
                conclusion,
                span: *lspan,
            });
        }
    }
    (
        TheoryDecl {
            name,
            type_params,
            imports: Vec::new(),
            ops,
            erased_predicates: Vec::new(),
            laws,
            span,
        },
        base_names,
    )
}

fn collect_ambient_proved_laws(
    ast: &AstArena,
    top_decls: &[DeclId],
    zero_arity_ops: &FastHashSet<SymId>,
    interner: &Interner,
) -> Vec<(TheoryLaw, TheoryEvidenceGrade)> {
    let mut out = Vec::new();
    for &raw_id in top_decls {
        let (_, inner_id) = peel_decl_annots(ast, raw_id);
        let Some(Decl::Law {
            name,
            params,
            body,
            proof,
            ..
        }) = ast.decl(inner_id)
        else {
            continue;
        };
        if proof.is_some_and(|p| expr_has_chain_or_reflect(ast, p, interner)) {
            continue;
        }
        let span = ast.decl_span(inner_id).unwrap_or_else(Span::synthetic);
        if let Some(expr) = ast_expr_to_theory_expr(ast, *body, zero_arity_ops, interner) {
            let binders: Vec<SymId> = params.iter().map(|p| p.name).collect();
            let (premises, conclusion) = peel_implication_premises(expr);
            out.push((
                TheoryLaw {
                    name: *name,
                    kind: TheoryLawKind::Custom,
                    binders,
                    premises,
                    conclusion,
                    span,
                },
                TheoryEvidenceGrade::Proved,
            ));
        }
    }
    out
}

fn collect_decides_decls(
    summary: &mut TheoriesWireSummary,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) {
    for &raw_id in top_decls {
        let (annots, inner_id) = peel_decl_annots(ast, raw_id);
        let Some(annot) = annots
            .iter()
            .copied()
            .find(|a| interner.resolve(a.name) == Some("decides"))
        else {
            continue;
        };
        let Some(Decl::Function { name, .. }) = ast.decl(inner_id) else {
            continue;
        };
        let Some(def_id) = (match resolved.decl_def(inner_id) {
            Some(id) => Some(id),
            None => resolved.decl_def(raw_id),
        }) else {
            continue;
        };
        let theory_name = find_arg(&annot.args, interner, "theory", 0)
            .and_then(|e| extract_string_text(ast, e, interner))
            .unwrap_or_default();
        let strategy =
            match find_named_arg(&annot.args, interner, "strategy").and_then(|e| ast.expr(e)) {
                Some(Expr::Atom(s)) if interner.resolve(*s) == Some("monoid_flatten") => {
                    WiredDecidesStrategy::MonoidFlatten
                }
                Some(Expr::Atom(s)) if interner.resolve(*s) == Some("comm_monoid_sort") => {
                    WiredDecidesStrategy::CommMonoidSort
                }
                _ => WiredDecidesStrategy::PolyEq,
            };
        summary.decides_decls.push(WiredDecidesDecl {
            def_id,
            name: *name,
            theory_name,
            strategy,
            op_name: find_named_arg(&annot.args, interner, "op")
                .and_then(|e| extract_string_text(ast, e, interner)),
            identity_name: find_named_arg(&annot.args, interner, "identity")
                .and_then(|e| extract_string_text(ast, e, interner)),
            span: annot.span,
        });
    }
}

#[cfg(test)]
#[path = "theories_wire_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "theories_wire/cov_final_tests.rs"]
mod cov_final_tests;

#[cfg(test)]
#[path = "theories_wire/cov_final_lower_tests.rs"]
mod cov_final_lower_tests;
