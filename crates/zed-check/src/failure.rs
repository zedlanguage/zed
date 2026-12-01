//! Failure-atom bubbling (`else #atom -> handler`), atom pattern extraction,
//! exhaustiveness checking, and subtype expectation verification with verified
//! surface repairs.

use zed_diag::{DiagDoc, RepairSafety};
use zed_intern::{Interner, SymId};
use zed_resolve::{Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, ExprId, Pat, PatId};
use zed_types::{
    TypeArena, TypeId, TypeNode, atom_tags, extract_atoms, is_disjoint, is_subtype,
    project_tuple_elem, without_atom_tag, without_atoms,
};

use crate::diag::{
    E_INVALID_ELSE_PAT, E_RETURN_TYPE_MISMATCH, E_TYPE_MISMATCH, MismatchDiag,
    UnhandledFailureDiag, W_UNREACHABLE_HANDLER, refusal_diag, type_mismatch_diag,
    unhandled_failure_diag,
};
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::repairs::{
    DivZeroOrigin, FailureRepairRequest, synthesize_failure_repairs,
    synthesize_mismatch_repairs_with_safety,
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
    /// Unsupported non-atom pattern after `else` (e.g. `else 0 -> ...`, `else (a, b) -> ...`).
    Invalid {
        /// Source span of the unsupported pattern.
        span: Span,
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
                if !fields.is_empty() || tags.contains(name) {
                    return ElsePatKind::Invalid {
                        span: ast.pat_span(pid).unwrap_or_else(Span::synthetic),
                    };
                }
                tags.push(*name);
                for &p in positional {
                    payload_binders.push((p, *name));
                }
            }
            Pat::Or(items) => {
                for &item in items.iter().rev() {
                    stack.push(item);
                }
            }
            _ => {
                return ElsePatKind::Invalid {
                    span: ast.pat_span(pid).unwrap_or_else(Span::synthetic),
                };
            }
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
                warn_unreachable_else(env, arm_span);
            }
            if let Some((pid, sym)) = binder
                && let Some(Resolution::Single(def_id)) = resolved.pat_resolution(pid)
            {
                env.set_def_type(*def_id, remaining_atoms);
                env.bind_scope_sym(sym, *def_id);
            }
            env.arena.never
        }
        ElsePatKind::Invalid { span } => {
            push_else_pat_err(env, span, MSG_UNSUPPORTED_ELSE);
            remaining_atoms
        }
        ElsePatKind::Tags {
            tags,
            payload_binders,
        } => apply_else_tag_arm(
            env,
            ast,
            resolved,
            interner,
            remaining_atoms,
            &tags,
            &payload_binders,
            arm_span,
        ),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "tag-arm checker validates irrefutability, updates remaining atoms, and binds projected payload variables"
)]
fn apply_else_tag_arm(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    remaining_atoms: TypeId,
    tags: &[SymId],
    payload_binders: &[(PatId, SymId)],
    arm_span: Span,
) -> TypeId {
    let mut next_remaining = remaining_atoms;
    let mut matched_any = false;
    let present_tags = atom_tags(&env.arena, remaining_atoms);
    for &tag in tags {
        let tag_ty = env.arena.atom(tag);
        let tag_present = present_tags.contains(&tag)
            || remaining_atoms == env.arena.any_atom
            || is_subtype(&env.arena, tag_ty, remaining_atoms).unwrap_or(false);
        if tag_present {
            matched_any = true;
        }
        let matching: Vec<PatId> = payload_binders
            .iter()
            .filter_map(|&(pid, t)| (t == tag).then_some(pid))
            .collect();
        let payload_ty = extract_payload_for_tag(&mut env.arena, remaining_atoms, tag);
        let irrefutable = check_else_payload_irrefutable(
            env,
            ast,
            &matching,
            (remaining_atoms, tag_ty, payload_ty),
            arm_span,
        );
        if irrefutable {
            next_remaining = without_atom_tag(&mut env.arena, next_remaining, tag);
        }
        if matching.len() == 1 {
            bind_pat_type(env, ast, resolved, matching[0], payload_ty);
        } else {
            for (i, &pid) in matching.iter().enumerate() {
                let elem_ty = project_tuple_elem(&mut env.arena, payload_ty, matching.len(), i);
                bind_pat_type(env, ast, resolved, pid, elem_ty);
            }
        }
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
        warn_unreachable_else(env, arm_span);
    }
    next_remaining
}

const MSG_UNSUPPORTED_ELSE: &str =
    "unsupported pattern in `else` handler: expected `#tag`, `#tag(x, ...)`, `|`, `_`, or a binder";
const MSG_BARE_ELSE_PAYLOAD: &str = "payload binder in `else` handler cannot match a bare payloadless atom; bind the atom and use `match`";
const MSG_REFUTABLE_ELSE_PAYLOAD: &str =
    "refutable payload pattern is not allowed in `else` handler; bind the payload and use `match`";

fn warn_unreachable_else(env: &mut TypeEnv, span: Span) {
    env.push_diag(DiagDoc::warning(
        W_UNREACHABLE_HANDLER,
        span,
        "unreachable `else` handler: expression cannot produce any failure atom",
    ));
}

fn push_else_pat_err(env: &mut TypeEnv, span: Span, msg: &str) {
    env.push_diag(DiagDoc::error(E_INVALID_ELSE_PAT, span, msg));
}

fn check_else_tuple_arity(
    env: &mut TypeEnv,
    ty: TypeId,
    items: &[PatId],
    span: Span,
    work: &mut Vec<(PatId, TypeId)>,
) -> bool {
    let shape = env.arena.tuple(vec![env.arena.any; items.len()]);
    if is_subtype(&env.arena, ty, shape) != Ok(true) {
        push_else_pat_err(env, span, MSG_REFUTABLE_ELSE_PAYLOAD);
        return false;
    }
    for (i, &sub) in items.iter().enumerate().rev() {
        let elem_ty = project_tuple_elem(&mut env.arena, ty, items.len(), i);
        work.push((sub, elem_ty));
    }
    true
}

fn check_else_payload_irrefutable(
    env: &mut TypeEnv,
    ast: &AstArena,
    matching: &[PatId],
    tys: (TypeId, TypeId, TypeId),
    arm_span: Span,
) -> bool {
    if matching.is_empty() {
        return true;
    }
    let (remaining_atoms, bare_tag_ty, payload_ty) = tys;
    if is_disjoint(&env.arena, remaining_atoms, bare_tag_ty) != Ok(true) {
        push_else_pat_err(env, arm_span, MSG_BARE_ELSE_PAYLOAD);
        return false;
    }
    let mut work: Vec<(PatId, TypeId)> = Vec::with_capacity(matching.len());
    if matching.len() == 1 {
        work.push((matching[0], payload_ty));
    } else if !check_else_tuple_arity(env, payload_ty, matching, arm_span, &mut work) {
        return false;
    }
    let mut ok = true;
    while let Some((pid, ty)) = work.pop() {
        let sp = ast.pat_span(pid).unwrap_or(arm_span);
        match ast.pat(pid) {
            Some(Pat::Wild | Pat::Name(_)) => {}
            Some(Pat::Tuple(items)) => {
                if !check_else_tuple_arity(env, ty, items, sp, &mut work) {
                    ok = false;
                }
            }
            _ => {
                push_else_pat_err(env, sp, MSG_REFUTABLE_ELSE_PAYLOAD);
                ok = false;
            }
        }
    }
    ok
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
                for (i, &sub) in items.iter().enumerate().rev() {
                    let sub_ty = project_tuple_elem(&mut env.arena, ty, items.len(), i);
                    stack.push((sub, sub_ty));
                }
            }
            Pat::Atom {
                name,
                positional,
                fields,
            } => {
                let payload_ty = extract_payload_for_tag(&mut env.arena, ty, *name);
                if positional.len() == 1 {
                    stack.push((positional[0], payload_ty));
                } else {
                    let arity = positional.len();
                    for (i, &sub) in positional.iter().enumerate().rev() {
                        let elem_ty = project_tuple_elem(&mut env.arena, payload_ty, arity, i);
                        stack.push((sub, elem_ty));
                    }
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
            push_constrained_diag(env, interner, refusal_diag(exp.span, &refusal));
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
        push_constrained_diag(env, interner, diag);
        return;
    }

    let safety = if exp.is_return {
        RepairSafety::ApiChanging
    } else {
        RepairSafety::LocalControlOrFallback
    };
    let repairs = synthesize_mismatch_repairs_with_safety(
        &mut env.arena,
        interner,
        source,
        exp.annot_span,
        exp.expected,
        found,
        safety,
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
    push_constrained_diag(env, interner, diag);
}
