//! Concrete `@model(TheoryName, ...)` operation extraction, carrier-axiom
//! checking, and [`crate::theories::TheoryRegistry::check_model_conformance`]
//! wiring (`R7-03b/theories`, `design/04-01 §8.1`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, BindTarget, Decl, DeclId, Expr, ExprId, StructField};
use zed_types::{TypeArena, TypeId};

use crate::env::TypedUnit;
use crate::theories::{
    ArrowRequirement, CarrierAxiomStatus, ModelDecl, ModelLawProof, ModelOpImpl,
    TheoryEvidenceGrade, TheoryLawKind, expr_digest,
};

use super::chain_parse::{extract_sym_or_string_sym, find_arg, find_named_arg};
use super::lower::{ModelOpBody, ast_expr_to_theory_expr};
use super::poly::{ModelLawDischarge, verify_model_law_concrete};
use super::{TheoriesWireSummary, WiredModelEntry, lower_op_arrows, peel_decl_annots};

pub(super) fn check_unit_models(
    summary: &mut TheoriesWireSummary,
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    zero_arity_ops: &FastHashSet<SymId>,
    interner: &Interner,
) {
    for &raw_id in top_decls {
        let (annots, inner_id) = peel_decl_annots(ast, raw_id);
        let Some(annot) = annots
            .iter()
            .copied()
            .find(|a| interner.resolve(a.name) == Some("model"))
        else {
            continue;
        };
        check_single_model(
            summary,
            typed,
            ast,
            inner_id,
            annot,
            zero_arity_ops,
            interner,
        );
    }
}

fn check_single_model(
    summary: &mut TheoriesWireSummary,
    typed: &mut TypedUnit,
    ast: &AstArena,
    inner_id: DeclId,
    annot: &Annot,
    zero_arity_ops: &FastHashSet<SymId>,
    interner: &Interner,
) {
    let span = ast.decl_span(inner_id).unwrap_or(annot.span);
    let Some((theory_sym, theory_id, expanded)) =
        resolve_model_target(summary, typed, ast, annot, interner)
    else {
        return;
    };
    let Some((model_name, ops, op_bodies, impl_digest)) =
        extract_model_ops(ast, &typed.arena, inner_id, zero_arity_ops, interner)
    else {
        return;
    };
    let explicit_carrier = find_named_arg(&annot.args, interner, "carrier")
        .and_then(|e| extract_sym_or_string_sym(ast, e, interner));
    let inferred_carrier = infer_model_carrier_sym(ast, inner_id, interner);
    let carrier_sym = explicit_carrier.or(inferred_carrier).unwrap_or(theory_sym);
    let carrier_name = if explicit_carrier.is_some() || inferred_carrier.is_some() {
        interner.resolve(carrier_sym).unwrap_or("unknown")
    } else {
        "unknown"
    };
    let model_decl = ModelDecl {
        name: model_name,
        carrier_ty: resolve_carrier_type(&typed.arena, carrier_name),
        carrier_name: carrier_sym,
        carrier_axioms: check_carrier_status(carrier_name, &expanded.laws),
        impl_digest,
        ops,
        erased_preds: Vec::new(),
        law_proofs: build_model_law_proofs(
            &expanded.laws,
            &op_bodies,
            carrier_name,
            interner,
            span,
        ),
        span,
    };
    match summary
        .registry
        .check_model_conformance(theory_id, &model_decl, &typed.arena, interner)
    {
        Ok(report) => summary.models.push(WiredModelEntry {
            model_name,
            theory_name: theory_sym,
            theory_id,
            impl_digest,
            report,
            span,
        }),
        Err(errs) => errs.into_iter().for_each(|e| typed.diags.push(e.to_diag())),
    }
}

fn resolve_model_target(
    summary: &TheoriesWireSummary,
    typed: &mut TypedUnit,
    ast: &AstArena,
    annot: &Annot,
    interner: &Interner,
) -> Option<(
    SymId,
    crate::theories::TheoryId,
    crate::theories::ExpandedTheory,
)> {
    let Some(theory_arg) = find_arg(&annot.args, interner, "theory", 0) else {
        typed.diags.push(DiagDoc::error(
            crate::theories::E_THEORY_UNKNOWN_BASE,
            annot.span,
            "`@model` requires a target theory name argument",
        ));
        return None;
    };
    let Some(theory_sym) = extract_sym_or_string_sym(ast, theory_arg, interner) else {
        typed.diags.push(DiagDoc::error(
            crate::theories::E_THEORY_UNKNOWN_BASE,
            annot.span,
            "`@model` references an unknown theory name",
        ));
        return None;
    };
    let Some(theory_id) = summary.registry.lookup_by_name(theory_sym) else {
        let tname = interner.resolve(theory_sym).unwrap_or("_");
        typed.diags.push(DiagDoc::error(
            crate::theories::E_THEORY_UNKNOWN_BASE,
            annot.span,
            format!("`@model` targets unregistered theory `{tname}`"),
        ));
        return None;
    };
    Some((
        theory_sym,
        theory_id,
        summary.registry.expanded(theory_id)?.clone(),
    ))
}

fn build_model_law_proofs(
    laws: &[crate::theories::TheoryLaw],
    op_bodies: &FastHashMap<SymId, ModelOpBody>,
    carrier_name: &str,
    interner: &Interner,
    span: Span,
) -> Vec<ModelLawProof> {
    laws.iter()
        .map(|law| {
            let (grade, is_refuted, counterexample, witness_digest) =
                match verify_model_law_concrete(law, op_bodies, carrier_name, interner) {
                    ModelLawDischarge::Proved(d) => (TheoryEvidenceGrade::Proved, false, None, d),
                    ModelLawDischarge::CheckedExhaustive(d) => {
                        (TheoryEvidenceGrade::CheckedExhaustive, false, None, d)
                    }
                    ModelLawDischarge::Refuted(w) => {
                        (TheoryEvidenceGrade::Unknown, true, Some(w), Digest::ZERO)
                    }
                    ModelLawDischarge::Open => {
                        (TheoryEvidenceGrade::Unknown, false, None, Digest::ZERO)
                    }
                };
            ModelLawProof {
                law_name: law.name,
                grade,
                waiver_reason: None,
                is_refuted,
                counterexample,
                witness_digest,
                span,
            }
        })
        .collect()
}

fn check_carrier_status(
    carrier_name: &str,
    laws: &[crate::theories::TheoryLaw],
) -> Vec<CarrierAxiomStatus> {
    if matches!(carrier_name, "f64" | "f32" | "f16" | "bf16")
        && laws.iter().any(|l| {
            matches!(
                l.kind,
                TheoryLawKind::Associative(_)
                    | TheoryLawKind::Distributive { .. }
                    | TheoryLawKind::Inverse { .. }
            )
        })
    {
        vec![CarrierAxiomStatus::Refuted {
            property: "assoc".to_owned(),
            witness: "(1e16 + 1.0) - 1e16 != 1e16 + (1.0 - 1e16)".to_owned(),
        }]
    } else {
        vec![CarrierAxiomStatus::Valid]
    }
}

fn resolve_carrier_type(arena: &TypeArena, name: &str) -> TypeId {
    match name {
        "int" | "i64" | "i32" | "u64" | "u32" => arena.int_ty,
        "f64" | "f32" | "f16" | "bf16" | "reals" => arena.f64_ty,
        "bool" => arena.bool_ty,
        "rat" => arena.rat_ty,
        _ => arena.any,
    }
}

fn infer_model_carrier_sym(ast: &AstArena, decl_id: DeclId, interner: &Interner) -> Option<SymId> {
    match ast.decl(decl_id)? {
        Decl::Struct { fields, .. } => fields.iter().find_map(|f| match f {
            StructField::Typed { ty, .. } => first_carrier_sym_in_ty(ast, *ty, interner),
            _ => None,
        }),
        Decl::Bind { value, .. } => {
            let Expr::Record(fields) = ast.expr(*value)? else {
                return None;
            };
            fields.iter().find_map(|f| {
                let Expr::Lambda { params, .. } = ast.expr(f.value?)? else {
                    return None;
                };
                params
                    .iter()
                    .find_map(|p| first_carrier_sym_in_ty(ast, p.ty?, interner))
            })
        }
        _ => None,
    }
}

fn first_carrier_sym_in_ty(
    ast: &AstArena,
    ty_id: zed_syntax::ast::TypeId,
    interner: &Interner,
) -> Option<SymId> {
    let mut stack = vec![ty_id];
    while let Some(id) = stack.pop() {
        let Some(ty) = ast.ty(id) else { continue };
        match ty {
            zed_syntax::ast::Type::Name(path) => {
                if let Some(&name) = path.last()
                    && matches!(
                        interner.resolve(name),
                        Some(
                            "f64"
                                | "f32"
                                | "f16"
                                | "bf16"
                                | "int"
                                | "i64"
                                | "i32"
                                | "u64"
                                | "u32"
                                | "rat"
                                | "bool"
                                | "reals"
                        )
                    )
                {
                    return Some(name);
                }
            }
            zed_syntax::ast::Type::Range { base, .. } | zed_syntax::ast::Type::Array(base) => {
                stack.push(*base);
            }
            zed_syntax::ast::Type::Arrow { params, ret, .. } => {
                stack.push(*ret);
                stack.extend(params.iter().rev().map(|p| p.ty));
            }
            zed_syntax::ast::Type::Tuple(elems)
            | zed_syntax::ast::Type::Or(elems)
            | zed_syntax::ast::Type::And(elems) => {
                stack.extend(elems.iter().rev().copied());
            }
            _ => {}
        }
    }
    None
}

type ExtractedModelOps = (
    SymId,
    Vec<ModelOpImpl>,
    FastHashMap<SymId, ModelOpBody>,
    Digest,
);

fn extract_model_ops(
    ast: &AstArena,
    arena: &TypeArena,
    decl_id: DeclId,
    zero_arity_ops: &FastHashSet<SymId>,
    interner: &Interner,
) -> Option<ExtractedModelOps> {
    let mut op_impls = Vec::new();
    let mut op_bodies = FastHashMap::default();
    let mut hasher = Hasher::new(Domain::Cert);
    hasher.write_str("zed.check.theories_wire.model_impl.v1");
    let model_name = match ast.decl(decl_id)? {
        Decl::Struct { name, fields, .. } => {
            hasher.write_str(interner.resolve(*name).unwrap_or("_"));
            collect_struct_model_ops(
                ast,
                arena,
                fields,
                zero_arity_ops,
                interner,
                &mut hasher,
                &mut op_impls,
                &mut op_bodies,
            );
            *name
        }
        Decl::Bind { targets, value, .. } => {
            let Some(BindTarget::Name(bname)) = targets.first().copied() else {
                return None;
            };
            hasher.write_str(interner.resolve(bname).unwrap_or("_"));
            collect_record_model_ops(
                ast,
                arena,
                *value,
                zero_arity_ops,
                interner,
                &mut hasher,
                &mut op_impls,
                &mut op_bodies,
            );
            bname
        }
        _ => return None,
    };
    Some((model_name, op_impls, op_bodies, hasher.finish()))
}

#[expect(
    clippy::too_many_arguments,
    reason = "collects struct model fields and hashes their bodies into the model impl digest"
)]
fn collect_struct_model_ops(
    ast: &AstArena,
    arena: &TypeArena,
    fields: &[StructField],
    zero_arity_ops: &FastHashSet<SymId>,
    interner: &Interner,
    hasher: &mut Hasher,
    op_impls: &mut Vec<ModelOpImpl>,
    op_bodies: &mut FastHashMap<SymId, ModelOpBody>,
) {
    for field in fields {
        if let StructField::Typed {
            name: fname,
            ty,
            default,
            span: fspan,
            ..
        } = field
        {
            let (_, arrows) = lower_op_arrows(ast, arena, *ty);
            let body_digest =
                extract_op_body(ast, *fname, *default, zero_arity_ops, interner, op_bodies);
            hasher.write_str(interner.resolve(*fname).unwrap_or("_"));
            hasher.write_digest(body_digest);
            op_impls.push(ModelOpImpl {
                name: *fname,
                arrows,
                via_ufcs: false,
                impl_digest: body_digest,
                span: *fspan,
            });
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "collects record model fields and hashes their bodies into the model impl digest"
)]
fn collect_record_model_ops(
    ast: &AstArena,
    arena: &TypeArena,
    value: ExprId,
    zero_arity_ops: &FastHashSet<SymId>,
    interner: &Interner,
    hasher: &mut Hasher,
    op_impls: &mut Vec<ModelOpImpl>,
    op_bodies: &mut FastHashMap<SymId, ModelOpBody>,
) {
    let Some(Expr::Record(fields)) = ast.expr(value) else {
        return;
    };
    for f in fields {
        let body_digest =
            extract_op_body(ast, f.name, f.value, zero_arity_ops, interner, op_bodies);
        let arity = op_bodies.get(&f.name).map_or(0, |b| b.params.len());
        let arrows = vec![ArrowRequirement {
            param_types: vec![arena.any; arity],
            guard: None,
            ret_type: arena.any,
            is_failure_arrow: false,
        }];
        hasher.write_str(interner.resolve(f.name).unwrap_or("_"));
        hasher.write_digest(body_digest);
        op_impls.push(ModelOpImpl {
            name: f.name,
            arrows,
            via_ufcs: false,
            impl_digest: body_digest,
            span: f.span,
        });
    }
}

fn extract_op_body(
    ast: &AstArena,
    op_name: SymId,
    expr_opt: Option<ExprId>,
    zero_arity_ops: &FastHashSet<SymId>,
    interner: &Interner,
    out: &mut FastHashMap<SymId, ModelOpBody>,
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.check.theories_wire.op_body.v1");
    h.write_str(interner.resolve(op_name).unwrap_or("_"));
    let Some(eid) = expr_opt else {
        return h.finish();
    };
    let (params, body_eid) = match ast.expr(eid) {
        Some(Expr::Lambda { params, body }) => {
            (params.iter().map(|p| p.name).collect::<Vec<_>>(), *body)
        }
        _ => (Vec::new(), eid),
    };
    if let Some(body) = ast_expr_to_theory_expr(ast, body_eid, zero_arity_ops, interner) {
        h.write_digest(expr_digest(&body, interner));
        out.insert(op_name, ModelOpBody { params, body });
    }
    h.finish()
}
