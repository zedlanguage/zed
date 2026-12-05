//! Structural `interface` contracts, field default refinement validation, and
//! provider-model conformance checking (`design/04-01 §4.2.7`, `design/04-02 §1.2.3`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::{FacetArg, FacetId, TypeArena};

use super::E_INTERFACE_CONTRACT_VIOLATION;
use super::normalize::RefinedType;
use super::opaque::{ImplicationStore, OpaqueAtomId};
use super::predicate::{WhereExpr, validate_refinement_later};
use super::subtype::check_refined_subtype;

/// Contract for one member field of a structural `interface`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InterfaceFieldContract {
    /// Semantic field name.
    pub name: SymId,
    /// Required refined field type.
    pub ty: RefinedType,
    /// Required attached facts `(facet_id, expected_arg)`.
    pub required_facets: Vec<(FacetId, FacetArg)>,
    /// Optional default value's inferred refined type (checked against `ty`).
    pub default_ty: Option<RefinedType>,
    /// Optional default value's carried facts (checked against `required_facets`).
    pub default_facets: Vec<(FacetId, FacetArg)>,
    /// Optional written `where` predicate attached to this field (validated for forward refs).
    pub field_pred: Option<WhereExpr>,
    /// Whether this field is an `@erased` ghost specification member.
    pub is_erased: bool,
    /// Declaration source span.
    pub span: Span,
}

/// Complete structural `interface` contract with fields and `where` invariants.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InterfaceContract {
    /// Interface name.
    pub name: SymId,
    /// Declaration-order field contracts.
    pub fields: Vec<InterfaceFieldContract>,
    /// Named interface-level `where` invariants identified by canonical [`OpaqueAtomId`].
    pub invariants: Vec<(String, OpaqueAtomId)>,
    /// Declaration span.
    pub span: Span,
}

/// One member supplied by a concrete struct or duck-typed provider model.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProviderField {
    /// Member name.
    pub name: SymId,
    /// Provider member's refined type.
    pub ty: RefinedType,
    /// Facts statically carried on the provider member.
    pub facets: Vec<(FacetId, FacetArg)>,
    /// `true` if satisfied by an in-scope UFCS function `m(v)` (`design/04-01 §4.2.7`).
    pub via_ufcs_function: bool,
    /// Member source span.
    pub span: Span,
}

/// Concrete provider model checked against an [`InterfaceContract`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProviderModel {
    /// Provider type or model name.
    pub name: SymId,
    /// Members exposed by the provider (fields or UFCS functions).
    pub fields: Vec<ProviderField>,
    /// Opaque invariants proved or attached for this provider model.
    pub satisfied_invariants: Vec<OpaqueAtomId>,
    /// Binding/check-site span.
    pub span: Span,
}

/// Validates every field default and field-predicate scope order inside `contract`
/// (`design/04-01 §4.2.2`, `design/04-02 §1.2.3`).
pub fn validate_interface_defaults(
    arena: &TypeArena,
    interner: &Interner,
    store: &ImplicationStore,
    contract: &InterfaceContract,
) -> Result<(), Vec<DiagDoc>> {
    let mut diags = Vec::new();
    let iface_name = interner.resolve(contract.name).unwrap_or("_");
    let mut seen_fields: FastHashSet<SymId> = FastHashSet::default();
    let mut later_counts: FastHashMap<SymId, usize> = FastHashMap::default();
    for field in &contract.fields {
        *later_counts.entry(field.name).or_insert(0) += 1;
    }
    for field in &contract.fields {
        if let Some(cnt) = later_counts.get_mut(&field.name) {
            if *cnt <= 1 {
                later_counts.remove(&field.name);
            } else {
                *cnt -= 1;
            }
        }
        let fname = interner.resolve(field.name).unwrap_or("_");
        if !seen_fields.insert(field.name) {
            diags.push(DiagDoc::error(
                E_INTERFACE_CONTRACT_VIOLATION,
                field.span,
                format!("duplicate interface field `{fname}` in `{iface_name}`"),
            ));
            continue;
        }
        if let Some(ref pred) = field.field_pred
            && let Err(d) = validate_refinement_later(
                pred,
                field.name,
                |sym| later_counts.contains_key(&sym) && !seen_fields.contains(&sym),
                interner,
                field.span,
            )
        {
            diags.push(*d);
        }
        if let Some(ref def_ty) = field.default_ty {
            if let Err(fail) =
                check_refined_subtype(arena, interner, store, def_ty, &field.ty, field.span)
            {
                diags.push(
                    DiagDoc::error(
                        E_INTERFACE_CONTRACT_VIOLATION,
                        field.span,
                        format!(
                            "default for interface field `{iface_name}.{fname}` violates its refined type"
                        ),
                    )
                    .with_note(fail.diag.headline),
                );
            }
            check_required_facets(
                iface_name,
                fname,
                "default",
                &field.required_facets,
                &field.default_facets,
                field.span,
                &mut diags,
            );
        }
    }
    if diags.is_empty() { Ok(()) } else { Err(diags) }
}

/// Checks whether `provider` satisfies every field type, required facet, and
/// `where` invariant declared by `contract` (`design/04-01 §4.2.7`).
pub fn check_provider_conformance(
    arena: &TypeArena,
    interner: &Interner,
    store: &ImplicationStore,
    contract: &InterfaceContract,
    provider: &ProviderModel,
) -> Result<(), Vec<DiagDoc>> {
    let mut diags = Vec::new();
    let iface_name = interner.resolve(contract.name).unwrap_or("_");
    let prov_name = interner.resolve(provider.name).unwrap_or("_");
    let prov_map: FastHashMap<SymId, &ProviderField> =
        provider.fields.iter().map(|f| (f.name, f)).collect();
    for req in &contract.fields {
        let fname = interner.resolve(req.name).unwrap_or("_");
        let Some(got) = prov_map.get(&req.name) else {
            diags.push(
                DiagDoc::error(
                    E_INTERFACE_CONTRACT_VIOLATION,
                    provider.span,
                    format!(
                        "provider `{prov_name}` is missing required member `{fname}` of interface `{iface_name}`"
                    ),
                )
                .with_note("supply a matching record field or an in-scope UFCS function taking this value"),
            );
            continue;
        };
        if let Err(fail) = check_refined_subtype(arena, interner, store, &got.ty, &req.ty, got.span)
        {
            diags.push(
                DiagDoc::error(
                    E_INTERFACE_CONTRACT_VIOLATION,
                    got.span,
                    format!(
                        "provider `{prov_name}.{fname}` does not satisfy refined contract of `{iface_name}.{fname}`"
                    ),
                )
                .with_note(fail.diag.headline),
            );
        }
        check_required_facets(
            iface_name,
            fname,
            prov_name,
            &req.required_facets,
            &got.facets,
            got.span,
            &mut diags,
        );
    }
    for (inv_name, inv_id) in &contract.invariants {
        if !store.implies(&provider.satisfied_invariants, *inv_id) {
            diags.push(
                DiagDoc::error(
                    E_INTERFACE_CONTRACT_VIOLATION,
                    provider.span,
                    format!(
                        "provider `{prov_name}` does not establish interface invariant `{inv_name}` ({inv_id}) of `{iface_name}`"
                    ),
                )
                .with_note("satisfy the invariant via refined field types, a runtime guard / `.refine(...)`, or an optional `proof { ... }`"),
            );
        }
    }
    if diags.is_empty() { Ok(()) } else { Err(diags) }
}

fn check_required_facets(
    iface_name: &str,
    field_name: &str,
    subject: &str,
    required: &[(FacetId, FacetArg)],
    provided: &[(FacetId, FacetArg)],
    span: Span,
    diags: &mut Vec<DiagDoc>,
) {
    for (req_id, req_arg) in required {
        let matched = provided
            .iter()
            .any(|(fid, arg)| fid == req_id && arg == req_arg);
        if !matched {
            diags.push(DiagDoc::error(
                E_INTERFACE_CONTRACT_VIOLATION,
                span,
                format!(
                    "{subject} for `{iface_name}.{field_name}` is missing required facet `{req_id}({req_arg})`"
                ),
            ));
        }
    }
}
