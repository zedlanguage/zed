//! Structural `interface` contracts, field default refinement validation, and
//! provider-model conformance checking (`design/04-01 §4.2.7`, `design/04-02 §1.2.3`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{BinOp, Expr, ExprId, UnaryOp};
use zed_types::{FacetArg, FacetId, TypeArena};

use crate::infer::CheckInputs;
use crate::lit::{eval_const_int, unescape_string_lit};

use super::normalize::RefinedType;
use super::opaque::{ImplicationStore, OpaqueAtomId};
use super::predicate::{WhereExpr, validate_refinement_later};
use super::subtype::check_refined_subtype;
use super::{E_INTERFACE_CONTRACT_VIOLATION, WhereClauseCheck};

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

#[derive(Clone)]
enum ConstVal {
    Bool(bool),
    Int(Int),
    Str(String),
}

enum ConstPredStep {
    Eval(ExprId),
    Not,
    Neg,
    And,
    Or,
    Bin(BinOp),
    Method(SymId, usize),
    Field(SymId),
}

pub(super) fn eval_const_where_clause(
    inputs: &CheckInputs<'_>,
    clause: &WhereClauseCheck,
    val_expr: ExprId,
) -> Option<bool> {
    let binder = clause.binder?;
    let bound_val = eval_const_atom(inputs, val_expr)?;
    let mut work = vec![ConstPredStep::Eval(clause.pred_expr)];
    let mut vals: Vec<ConstVal> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            ConstPredStep::Eval(eid) => {
                step_const_pred_eval(inputs, binder, &bound_val, eid, &mut work, &mut vals)?;
            }
            ConstPredStep::Not => {
                let b = matches!(vals.pop(), Some(ConstVal::Bool(true)));
                vals.push(ConstVal::Bool(!b));
            }
            ConstPredStep::Neg => {
                let Some(ConstVal::Int(n)) = vals.pop() else {
                    return None;
                };
                vals.push(ConstVal::Int(n.neg()));
            }
            ConstPredStep::And | ConstPredStep::Or => {
                let r = matches!(vals.pop(), Some(ConstVal::Bool(true)));
                let l = matches!(vals.pop(), Some(ConstVal::Bool(true)));
                vals.push(ConstVal::Bool(if matches!(step, ConstPredStep::And) {
                    l && r
                } else {
                    l || r
                }));
            }
            ConstPredStep::Bin(op) => {
                let r = vals.pop().unwrap_or(ConstVal::Bool(false));
                let l = vals.pop().unwrap_or(ConstVal::Bool(false));
                vals.push(eval_const_bin(op, l, r)?);
            }
            ConstPredStep::Method(m, argc) => {
                let start = vals.len().saturating_sub(argc + 1);
                let mut parts: Vec<ConstVal> = vals.drain(start..).collect();
                let recv = parts.remove(0);
                vals.push(eval_const_method(
                    inputs.interner.resolve(m).unwrap_or(""),
                    recv,
                    &parts,
                )?);
            }
            ConstPredStep::Field(f) => {
                let recv = vals.pop().unwrap_or(ConstVal::Bool(false));
                match (inputs.interner.resolve(f).unwrap_or(""), recv) {
                    ("len", ConstVal::Str(s)) => {
                        vals.push(ConstVal::Int(Int::from(
                            u64::try_from(s.len()).unwrap_or(u64::MAX),
                        )));
                    }
                    _ => return None,
                }
            }
        }
    }
    Some(matches!(vals.pop(), Some(ConstVal::Bool(true))))
}

fn step_const_pred_eval(
    inputs: &CheckInputs<'_>,
    binder: SymId,
    bound_val: &ConstVal,
    eid: ExprId,
    work: &mut Vec<ConstPredStep>,
    vals: &mut Vec<ConstVal>,
) -> Option<()> {
    match inputs.ast.expr(eid)? {
        Expr::Name(s) if *s == binder => vals.push(bound_val.clone()),
        Expr::Bool(b) => vals.push(ConstVal::Bool(*b)),
        Expr::Int(_) => vals.push(ConstVal::Int(eval_const_int(
            inputs.ast,
            inputs.interner,
            eid,
        )?)),
        Expr::String(s) => vals.push(ConstVal::Str(
            inputs.interner.resolve(*s).and_then(unescape_string_lit)?,
        )),
        Expr::Unary {
            op: UnaryOp::Not,
            operand,
        } => {
            work.push(ConstPredStep::Not);
            work.push(ConstPredStep::Eval(*operand));
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => {
            work.push(ConstPredStep::Neg);
            work.push(ConstPredStep::Eval(*operand));
        }
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            work.push(ConstPredStep::And);
            work.push(ConstPredStep::Eval(*rhs));
            work.push(ConstPredStep::Eval(*lhs));
        }
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => {
            work.push(ConstPredStep::Or);
            work.push(ConstPredStep::Eval(*rhs));
            work.push(ConstPredStep::Eval(*lhs));
        }
        Expr::Binary { op, lhs, rhs } => {
            work.push(ConstPredStep::Bin(*op));
            work.push(ConstPredStep::Eval(*rhs));
            work.push(ConstPredStep::Eval(*lhs));
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            let arg_ids: Option<Vec<ExprId>> = args.iter().map(|a| a.value).collect();
            let arg_ids = arg_ids?;
            work.push(ConstPredStep::Method(*method, arg_ids.len()));
            for a in arg_ids.into_iter().rev() {
                work.push(ConstPredStep::Eval(a));
            }
            work.push(ConstPredStep::Eval(*receiver));
        }
        Expr::Field { receiver, field } => {
            work.push(ConstPredStep::Field(*field));
            work.push(ConstPredStep::Eval(*receiver));
        }
        _ => return None,
    }
    Some(())
}

fn eval_const_atom(inputs: &CheckInputs<'_>, mut expr: ExprId) -> Option<ConstVal> {
    loop {
        match inputs.ast.expr(expr)? {
            Expr::String(s) => {
                return inputs
                    .interner
                    .resolve(*s)
                    .and_then(unescape_string_lit)
                    .map(ConstVal::Str);
            }
            Expr::Int(_)
            | Expr::Unary {
                op: UnaryOp::Neg, ..
            } => {
                return Some(ConstVal::Int(eval_const_int(
                    inputs.ast,
                    inputs.interner,
                    expr,
                )?));
            }
            Expr::Bool(b) => return Some(ConstVal::Bool(*b)),
            Expr::Annotated { expr: inner, .. }
            | Expr::Block {
                tail: Some(inner), ..
            } => expr = *inner,
            _ => return None,
        }
    }
}

fn eval_const_bin(op: BinOp, l: ConstVal, r: ConstVal) -> Option<ConstVal> {
    match (l, r) {
        (ConstVal::Str(a), ConstVal::Str(b)) => match op {
            BinOp::Eq => Some(ConstVal::Bool(a == b)),
            BinOp::Ne => Some(ConstVal::Bool(a != b)),
            _ => None,
        },
        (ConstVal::Int(a), ConstVal::Int(b)) => match op {
            BinOp::Eq => Some(ConstVal::Bool(a == b)),
            BinOp::Ne => Some(ConstVal::Bool(a != b)),
            BinOp::Lt => Some(ConstVal::Bool(a < b)),
            BinOp::Le => Some(ConstVal::Bool(a <= b)),
            BinOp::Gt => Some(ConstVal::Bool(a > b)),
            BinOp::Ge => Some(ConstVal::Bool(a >= b)),
            BinOp::Add => Some(ConstVal::Int(a.add(&b))),
            BinOp::Sub => Some(ConstVal::Int(a.sub(&b))),
            BinOp::Mul => Some(ConstVal::Int(a.mul(&b))),
            BinOp::Mod => a.rem_euclid(&b).ok().map(ConstVal::Int),
            BinOp::IntDiv => a.div_floor(&b).ok().map(ConstVal::Int),
            _ => None,
        },
        _ => None,
    }
}

fn eval_const_method(name: &str, recv: ConstVal, args: &[ConstVal]) -> Option<ConstVal> {
    match (name, recv, args) {
        ("contains", ConstVal::Str(s), [ConstVal::Str(needle)]) => {
            Some(ConstVal::Bool(s.contains(needle.as_str())))
        }
        ("startsWith", ConstVal::Str(s), [ConstVal::Str(p)]) => {
            Some(ConstVal::Bool(s.starts_with(p.as_str())))
        }
        ("endsWith", ConstVal::Str(s), [ConstVal::Str(p)]) => {
            Some(ConstVal::Bool(s.ends_with(p.as_str())))
        }
        ("isEmpty", ConstVal::Str(s), []) => Some(ConstVal::Bool(s.is_empty())),
        _ => None,
    }
}
