//! Failure-atom bubbling (`else #atom -> handler`), atom pattern extraction,
//! exhaustiveness checking, and subtype expectation verification with verified
//! surface repairs.

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_resolve::{Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, ExprId, Pat, PatId};
use zed_types::{
    TypeArena, TypeId, TypeNode, atom_tags, extract_atoms, is_subtype, without_atom_tag,
    without_atoms,
};

use crate::diag::{
    E_RETURN_TYPE_MISMATCH, E_TYPE_MISMATCH, MismatchDiag, UnhandledFailureDiag,
    W_UNREACHABLE_HANDLER, refusal_diag, type_mismatch_diag, unhandled_failure_diag,
};
use crate::env::TypeEnv;
use crate::repairs::{
    DivZeroOrigin, FailureRepairRequest, synthesize_failure_repairs, synthesize_mismatch_repairs,
};

/// Classification of what failure atoms an `else` arm pattern catches.
#[derive(Clone, Debug)]
pub enum ElsePatKind {
    /// Catches every remaining failure atom (`else fallback`, `else _ -> ...`, `else x -> ...`).
    CatchAll {
        /// Optional variable bound to the caught atom type.
        binder: Option<(PatId, SymId)>,
    },
    /// Catches one or more concrete atom tags (`#divByZero`, `(#a | #b)`, `#err(msg)`).
    Tags {
        /// Handled atom tags in source order.
        tags: Vec<SymId>,
        /// Optional positional payload binder `(pat_id, tag)` for `#tag(x)`.
        payload_binders: Vec<(PatId, SymId)>,
    },
}

/// Inspects an `else` arm's optional pattern and returns the tags/binders it handles.
#[must_use]
pub fn classify_else_pat(ast: &AstArena, pat: Option<PatId>) -> ElsePatKind {
    let Some(root) = pat else {
        return ElsePatKind::CatchAll { binder: None };
    };
    let mut tags = Vec::new();
    let mut payload_binders = Vec::new();
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(node) = ast.pat(pid) else {
            continue;
        };
        match node {
            Pat::Wild => return ElsePatKind::CatchAll { binder: None },
            Pat::Name(sym) => {
                return ElsePatKind::CatchAll {
                    binder: Some((pid, *sym)),
                };
            }
            Pat::Atom {
                name,
                positional,
                fields,
            } => {
                tags.push(*name);
                for &p in positional {
                    payload_binders.push((p, *name));
                }
                for f in fields {
                    if let Some(sub) = f.pat {
                        payload_binders.push((sub, *name));
                    }
                }
            }
            Pat::Or(items) => {
                for &item in items.iter().rev() {
                    stack.push(item);
                }
            }
            _ => return ElsePatKind::CatchAll { binder: None },
        }
    }
    ElsePatKind::Tags {
        tags,
        payload_binders,
    }
}

/// Applies an `else` arm pattern against `remaining_atoms`, binding any pattern
/// variables into `env` (inside a branch transaction) and returning the
/// remaining unhandled atoms after this arm.
pub fn apply_else_arm_pat(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    remaining_atoms: TypeId,
    pat: Option<PatId>,
    arm_span: Span,
) -> TypeId {
    match classify_else_pat(ast, pat) {
        ElsePatKind::CatchAll { binder } => {
            if remaining_atoms == env.arena.never {
                env.push_diag(DiagDoc::warning(
                    W_UNREACHABLE_HANDLER,
                    arm_span,
                    "unreachable `else` handler: expression cannot produce any failure atom",
                ));
            }
            if let Some((pid, sym)) = binder
                && let Some(Resolution::Single(def_id)) = resolved.pat_resolution(pid)
            {
                env.set_def_type(*def_id, remaining_atoms);
                env.bind_scope_sym(sym, *def_id);
            }
            env.arena.never
        }
        ElsePatKind::Tags {
            tags,
            payload_binders,
        } => {
            let mut next_remaining = remaining_atoms;
            let mut matched_any = false;
            let present_tags = atom_tags(&env.arena, remaining_atoms);
            for &tag in &tags {
                let tag_ty = env.arena.atom(tag);
                let tag_present = present_tags.contains(&tag)
                    || remaining_atoms == env.arena.any_atom
                    || is_subtype(&env.arena, tag_ty, remaining_atoms).unwrap_or(false);
                if tag_present {
                    matched_any = true;
                }
                next_remaining = without_atom_tag(&mut env.arena, next_remaining, tag);
            }
            if !matched_any && remaining_atoms != env.arena.never {
                let names: Vec<String> = tags
                    .iter()
                    .map(|&s| format!("#{}", interner.resolve(s).unwrap_or("?")))
                    .collect();
                env.push_diag(DiagDoc::warning(
                    W_UNREACHABLE_HANDLER,
                    arm_span,
                    format!(
                        "`else` handler for {} does not match any failure atom of this expression",
                        names.join(" | ")
                    ),
                ));
            } else if remaining_atoms == env.arena.never {
                env.push_diag(DiagDoc::warning(
                    W_UNREACHABLE_HANDLER,
                    arm_span,
                    "unreachable `else` handler: expression cannot produce any failure atom",
                ));
            }
            for (pid, tag) in payload_binders {
                let payload_ty = extract_payload_for_tag(&mut env.arena, remaining_atoms, tag);
                bind_pat_type(env, ast, resolved, pid, payload_ty);
            }
            next_remaining
        }
    }
}

/// Extracts the union of all payload types carried by `#tag(...)` inside `ty`.
#[must_use]
pub fn extract_payload_for_tag(arena: &mut TypeArena, ty: TypeId, target: SymId) -> TypeId {
    let mut parts = Vec::new();
    let mut stack = vec![ty];
    while let Some(id) = stack.pop() {
        match arena.get(id) {
            Some(TypeNode::AtomPayload { tag, payload }) if *tag == target => {
                parts.push(*payload);
            }
            Some(TypeNode::Union(items)) => stack.extend(items.iter().copied()),
            Some(TypeNode::Diff(lhs, _)) => stack.push(*lhs),
            _ => {}
        }
    }
    if parts.is_empty() {
        arena.any
    } else {
        arena.union(parts)
    }
}

/// Binds variable names inside a simple pattern (`Pat::Name`, `Pat::Tuple`, `Pat::Is`)
/// to `ty` in `env`.
pub fn bind_pat_type(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    root: PatId,
    root_ty: TypeId,
) {
    let mut stack = vec![(root, root_ty)];
    while let Some((pid, ty)) = stack.pop() {
        let Some(pat) = ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(sym) => {
                if let Some(Resolution::Single(def_id)) = resolved.pat_resolution(pid) {
                    env.set_def_type(*def_id, ty);
                    env.bind_scope_sym(*sym, *def_id);
                }
            }
            Pat::Tuple(items) => {
                let elem_tys = match env.arena.get(ty) {
                    Some(TypeNode::Tuple(ts)) => Some(ts.to_vec()),
                    _ => None,
                };
                for (i, &sub) in items.iter().enumerate().rev() {
                    let sub_ty = elem_tys
                        .as_ref()
                        .and_then(|v| v.get(i).copied())
                        .unwrap_or(env.arena.any);
                    stack.push((sub, sub_ty));
                }
            }
            Pat::Atom {
                name,
                positional,
                fields,
            } => {
                let payload_ty = extract_payload_for_tag(&mut env.arena, ty, *name);
                for &sub in positional.iter().rev() {
                    stack.push((sub, payload_ty));
                }
                for f in fields.iter().rev() {
                    if let Some(sub) = f.pat {
                        stack.push((sub, payload_ty));
                    }
                }
            }
            Pat::Or(items) => {
                for &sub in items.iter().rev() {
                    stack.push((sub, ty));
                }
            }
            Pat::Is { .. } => {
                if let Some(Resolution::Single(def_id)) = resolved.pat_resolution(pid) {
                    env.set_def_type(*def_id, ty);
                }
            }
            _ => {}
        }
    }
}

/// Expectation context passed when verifying `found <: expected` so diagnostics
/// carry exact source spans, return-type labels, and verified repairs.
#[derive(Clone, Copy, Debug)]
pub struct CheckExpectation<'a> {
    /// Expected semantic type.
    pub expected: TypeId,
    /// Expression handle being checked (used to look up division provenance).
    pub expr_id: Option<ExprId>,
    /// Primary source span of the failing expression.
    pub span: Span,
    /// Optional span of the type annotation that supplied `expected`.
    pub annot_span: Option<Span>,
    /// Human-readable context phrase (`"return value"`, `"binding initializer"`, etc.).
    pub context: &'a str,
    /// True when verifying a function/method return value.
    pub is_return: bool,
}

/// Verifies `found <: exp.expected`, emitting either an `E_UNHANDLED_FAILURE`
/// (when only unhandled failure atoms violate `expected`) or `E_TYPE_MISMATCH` /
/// `E_RETURN_TYPE_MISMATCH`, complete with verified [`zed_diag::RepairOption`]s.
pub fn check_subtype_with_repairs(
    env: &mut TypeEnv,
    interner: &Interner,
    source: Option<&str>,
    found: TypeId,
    exp: CheckExpectation<'_>,
) -> bool {
    match is_subtype(&env.arena, found, exp.expected) {
        Ok(true) => true,
        Err(refusal) => {
            env.push_diag(refusal_diag(exp.span, &refusal));
            false
        }
        Ok(false) => {
            emit_subtype_failure(env, interner, source, found, exp);
            false
        }
    }
}

fn emit_subtype_failure(
    env: &mut TypeEnv,
    interner: &Interner,
    source: Option<&str>,
    found: TypeId,
    exp: CheckExpectation<'_>,
) {
    let found_atoms = extract_atoms(&mut env.arena, found);
    let exp_atoms = extract_atoms(&mut env.arena, exp.expected);
    let escaped = env.arena.diff(found_atoms, exp_atoms);
    let escaped_tags = atom_tags(&env.arena, escaped);
    let non_atom_found = without_atoms(&mut env.arena, found);
    let non_atom_ok = is_subtype(&env.arena, non_atom_found, exp.expected).unwrap_or(false);

    if !escaped_tags.is_empty() && non_atom_ok {
        let div_origin: Option<DivZeroOrigin> = exp
            .expr_id
            .and_then(|id| env.div_origins.get(&id.0).copied());
        let repairs = synthesize_failure_repairs(
            &env.arena,
            interner,
            FailureRepairRequest {
                source,
                expr_span: exp.span,
                expected: exp.expected,
                unhandled_tags: &escaped_tags,
                ret_annot_span: exp.annot_span,
                div_origin,
            },
        );
        let diag = unhandled_failure_diag(
            &env.arena,
            interner,
            UnhandledFailureDiag {
                span: exp.span,
                expected: exp.expected,
                found,
                unhandled_tags: &escaped_tags,
                expected_span: exp.annot_span,
                repairs,
            },
        );
        env.push_diag(diag);
        return;
    }

    let repairs = synthesize_mismatch_repairs(
        &mut env.arena,
        interner,
        source,
        exp.annot_span,
        exp.expected,
        found,
    );
    let code = if exp.is_return {
        E_RETURN_TYPE_MISMATCH
    } else {
        E_TYPE_MISMATCH
    };
    let diag = type_mismatch_diag(
        &env.arena,
        interner,
        MismatchDiag {
            code,
            span: exp.span,
            expected: exp.expected,
            found,
            context: exp.context,
            expected_span: exp.annot_span,
            repairs,
        },
    );
    env.push_diag(diag);
}
