//! Semantic checking for `interface`, `law`, `proof`, `struct` laws, and
//! callable `proof { ... }` trailers (`design/03-03`, `design/04-06 §1–§4`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{Decl, DeclId, ExprId, InterfaceMember, Param, PushTarget};
use zed_types::{TypeId, extract_atoms, is_subtype, without_atoms};

use crate::diag::{E_CONTRACT_NOT_BOOL, E_DUPLICATE_FIELD, MismatchDiag, type_mismatch_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::{CheckInputs, CheckMode, FnContext, check_expr_iter};
use crate::obligations::E_OBLIGATION_UNHANDLED_ATOM;
use crate::ty_lower::lower_type;

/// Iteratively lowers every top-level `Decl::Interface` in dependency-first
/// order (`O(V + E)` cycle-safe DFS) so forward `import` chains resolve cleanly.
pub(crate) fn lower_all_interfaces(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
) {
    let mut by_name: FastHashMap<SymId, DeclId> = FastHashMap::default();
    let mut iface_ids: Vec<DeclId> = Vec::new();
    for &raw_id in top_decls {
        let mut id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(id) {
            id = *decl;
        }
        if let Some(Decl::Interface { name, .. }) = inputs.ast.decl(id) {
            by_name.insert(*name, id);
            iface_ids.push(id);
        }
    }
    let mut visiting: FastHashSet<DeclId> = FastHashSet::default();
    let mut done: FastHashSet<DeclId> = FastHashSet::default();
    let mut stack: Vec<(DeclId, bool)> = Vec::new();
    for root in iface_ids {
        if done.contains(&root) {
            continue;
        }
        stack.push((root, false));
        while let Some((id, expanded)) = stack.pop() {
            let Some(Decl::Interface { name, members, .. }) = inputs.ast.decl(id) else {
                continue;
            };
            if expanded {
                visiting.remove(&id);
                if done.insert(id) {
                    register_and_lower_interface(env, inputs, id, *name, members);
                }
                continue;
            }
            if done.contains(&id) || !visiting.insert(id) {
                continue;
            }
            stack.push((id, true));
            for member in members.iter().rev() {
                if let InterfaceMember::Import { path, .. } = member
                    && let [target] = path.as_slice()
                    && let Some(&dep) = by_name.get(target)
                    && !done.contains(&dep)
                    && !visiting.contains(&dep)
                {
                    stack.push((dep, false));
                }
            }
        }
    }
}

/// Registers and lowers a `Decl::Interface` into an open structural record type
/// so interface names resolve in type annotations and structural subtyping.
pub(crate) fn register_and_lower_interface(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
    name: SymId,
    members: &[InterfaceMember],
) {
    if let Some(def_id) = inputs.resolved.decl_def(decl_id)
        && env.lowered_aliases.contains_key(&def_id)
    {
        return;
    }
    crate::contracts::members::register(env, inputs, decl_id);
    let mut fields: Vec<(SymId, TypeId)> = Vec::new();
    let mut seen_fields: FastHashSet<SymId> = FastHashSet::default();
    let mut seen_laws: FastHashSet<SymId> = FastHashSet::default();
    for member in members {
        match member {
            InterfaceMember::Field {
                name: fname,
                ty,
                span,
            } => {
                if !seen_fields.insert(*fname) {
                    let text = inputs.interner.resolve(*fname).unwrap_or("_");
                    push_constrained_diag(
                        env,
                        inputs.interner,
                        DiagDoc::error(
                            E_DUPLICATE_FIELD,
                            *span,
                            format!("duplicate field `{text}` in interface"),
                        ),
                    );
                    continue;
                }
                let lowered = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, *ty);
                fields.push((*fname, lowered));
            }
            InterfaceMember::Law {
                name: lname, span, ..
            } => {
                if !seen_laws.insert(*lname) {
                    let text = inputs.interner.resolve(*lname).unwrap_or("_");
                    push_constrained_diag(
                        env,
                        inputs.interner,
                        DiagDoc::error(
                            E_DUPLICATE_FIELD,
                            *span,
                            format!("duplicate law `{text}` in interface"),
                        ),
                    );
                }
            }
            InterfaceMember::Import { path, .. } => {
                import_interface_fields(env, path, &mut seen_fields, &mut fields);
            }
        }
    }
    let iface_ty = env.arena.record(fields);
    if let Some(def_id) = inputs.resolved.decl_def(decl_id) {
        env.type_alias_by_name.insert(name, def_id);
        env.lowered_aliases.insert(def_id, iface_ty);
        env.set_def_type(def_id, iface_ty);
    }
}

fn import_interface_fields(
    env: &TypeEnv,
    path: &[SymId],
    seen_fields: &mut FastHashSet<SymId>,
    fields: &mut Vec<(SymId, TypeId)>,
) {
    let [target] = path else {
        return;
    };
    let target_ty = env
        .type_alias_by_name
        .get(target)
        .and_then(|d| env.lowered_aliases.get(d).copied())
        .or_else(|| {
            env.struct_by_name
                .get(target)
                .and_then(|d| env.struct_defs.get(d))
                .map(|s| s.record_ty)
        });
    if let Some(ty) = target_ty
        && let Some(zed_types::TypeNode::Record(rec)) = env.arena.get(ty)
    {
        for f in &rec.fields {
            if seen_fields.insert(f.name) {
                fields.push((f.name, f.ty));
            }
        }
    }
}

/// Checks top-level `interface`, `law`, and `proof` declarations once across
/// both `check_unit` and `zed-stage::compile_unit_interleaved`.
pub(crate) fn check_unit_spec_decls(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
) {
    for &raw_id in top_decls {
        let mut id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(id) {
            id = *decl;
        }
        if let Some(decl @ (Decl::Interface { .. } | Decl::Law { .. } | Decl::Proof { .. })) =
            inputs.ast.decl(id)
        {
            check_spec_decl(env, inputs, id, decl);
        }
    }
}

/// Checks `Decl::Interface`, `Decl::Law`, and `Decl::Proof` bodies and obligations.
pub(crate) fn check_spec_decl(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
    decl: &Decl,
) {
    match decl {
        Decl::Interface { members, .. } => {
            let mark = env.begin_tx();
            for member in members {
                if let InterfaceMember::Field { name, ty, span } = member
                    && let Some(fdef) = env.binder_def(*name, *span)
                {
                    let fty = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, *ty);
                    env.set_def_type(fdef, fty);
                    env.bind_scope_sym(*name, fdef);
                }
            }
            for (fname, fty_ast, mspan) in inputs.ast.interface_imported_field_bindings(members) {
                if let Some(fdef) = env.binder_def(fname, mspan) {
                    let fty =
                        lower_type(env, inputs.ast, inputs.resolved, inputs.interner, fty_ast);
                    env.set_def_type(fdef, fty);
                    env.bind_scope_sym(fname, fdef);
                }
            }
            let prev_iface = env.blocks.in_interface_law;
            env.blocks.in_interface_law = true;
            for member in members {
                if let InterfaceMember::Law {
                    name,
                    params,
                    body,
                    span,
                } = member
                {
                    check_law_body(env, inputs, *name, params, *body, None, *span);
                }
            }
            env.blocks.in_interface_law = prev_iface;
            env.rollback_branch_narrowings(mark);
        }
        Decl::Law {
            name,
            params,
            body,
            proof,
            ..
        } => {
            let span = inputs
                .ast
                .decl_span(decl_id)
                .unwrap_or_else(Span::synthetic);
            check_law_body(env, inputs, *name, params, *body, *proof, span);
        }
        Decl::Proof { params, body, .. } => {
            let mark = env.begin_tx();
            bind_spec_params(env, inputs, params);
            let _ = check_expr_iter(env, inputs, *body, CheckMode::Synth, FnContext::default());
            env.rollback_branch_narrowings(mark);
        }
        _ => {}
    }
}

/// Type-checks `law` entries attached to a `Decl::Struct` (`syntax.peg:90`).
pub(crate) fn check_struct_laws(env: &mut TypeEnv, inputs: &CheckInputs<'_>, decl_id: DeclId) {
    for law in inputs.ast.struct_laws(decl_id) {
        check_law_body(env, inputs, law.name, &law.params, law.body, None, law.span);
    }
}

fn check_law_body(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    name: SymId,
    params: &[Param],
    body: ExprId,
    proof: Option<ExprId>,
    decl_span: Span,
) {
    let mark = env.begin_tx();
    bind_spec_params(env, inputs, params);
    let body_ty = check_expr_iter(env, inputs, body, CheckMode::Synth, FnContext::default());
    let body_span = inputs.ast.expr_span(body).unwrap_or(decl_span);
    let law_name = inputs.interner.resolve(name).unwrap_or("_");
    let atoms = extract_atoms(&mut env.arena, body_ty);
    if atoms != env.arena.never {
        push_constrained_diag(
            env,
            inputs.interner,
            DiagDoc::error(
                E_OBLIGATION_UNHANDLED_ATOM,
                body_span,
                format!("`law {law_name}` body cannot contain unhandled failure atoms"),
            ),
        );
    }
    let pure = without_atoms(&mut env.arena, body_ty);
    if !is_subtype(&env.arena, pure, env.arena.bool_ty).unwrap_or(false) {
        let ctx_msg = format!("`law {law_name}` body must have type `bool`");
        let diag = type_mismatch_diag(
            &env.arena,
            inputs.interner,
            MismatchDiag {
                code: E_CONTRACT_NOT_BOOL,
                span: body_span,
                expected: env.arena.bool_ty,
                found: pure,
                context: &ctx_msg,
                expected_span: None,
                repairs: Vec::new(),
            },
        );
        push_constrained_diag(env, inputs.interner, diag);
    }
    if let Some(p_expr) = proof {
        let _ = check_expr_iter(env, inputs, p_expr, CheckMode::Synth, FnContext::default());
    }
    env.rollback_branch_narrowings(mark);
}

fn bind_spec_params(env: &mut TypeEnv, inputs: &CheckInputs<'_>, params: &[Param]) {
    for p in params {
        let pty = p.ty.map_or(env.arena.any, |tid| {
            lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid)
        });
        if let Some(pdef) = env.binder_def(p.name, p.span) {
            env.set_def_type(pdef, pty);
            env.bind_scope_sym(p.name, pdef);
        }
        if let Some(def_expr) = p.default {
            let _ = check_expr_iter(
                env,
                inputs,
                def_expr,
                CheckMode::Check(pty),
                FnContext::default(),
            );
        }
    }
}

/// Schedules type-checking steps for a `Stmt::Emit` statement.
pub(crate) fn exec_emit_stmt(
    target: Option<&PushTarget>,
    value: ExprId,
    work: &mut Vec<crate::infer::Step>,
) {
    work.push(crate::infer::Step::PopDiscard);
    crate::infer_step::push_synth_rev(&[value], work);
    if let Some(t) = target {
        for &k in t.keys.iter().rev() {
            work.push(crate::infer::Step::PopDiscard);
            crate::infer_step::push_synth_rev(&[k], work);
        }
    }
}

/// Registers (when `Decl::Interface`) and checks a block-local specification declaration.
pub(crate) fn exec_local_spec_decl(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
    decl: &Decl,
) {
    if let Decl::Interface { name, members, .. } = decl {
        register_and_lower_interface(env, inputs, decl_id, *name, members);
    }
    check_spec_decl(env, inputs, decl_id, decl);
}

/// Schedules type-checking steps for block-local callable `proof { ... }` trailers.
pub(crate) fn push_local_proof_steps(proofs: &[ExprId], work: &mut Vec<crate::infer::Step>) {
    for &id in proofs.iter().rev() {
        work.extend([
            crate::infer::Step::PopDiscard,
            crate::infer::Step::EnterExpr {
                id,
                mode: CheckMode::Synth,
            },
        ]);
    }
}

/// Lowers surface callable parameter annotations into [`crate::env::ParamSig`] entries.
pub(crate) fn lower_params(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    params: &[Param],
) -> Vec<crate::env::ParamSig> {
    params
        .iter()
        .map(|p| crate::env::ParamSig {
            name: p.name,
            ty: p.ty.map_or(env.arena.any, |tid| {
                lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid)
            }),
            has_default: p.default.is_some(),
            span: p.span,
        })
        .collect()
}

pub(super) fn check_contract_annot(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    annot: &zed_syntax::ast::Annot,
    fn_ctx: FnContext,
) {
    let name = inputs.interner.resolve(annot.name).unwrap_or("");
    if !matches!(name, "checked" | "ensure" | "invariant") {
        return;
    }
    for expr_id in annot.args.iter().filter_map(|a| a.value) {
        let pred_ty = check_expr_iter(env, inputs, expr_id, CheckMode::Synth, fn_ctx);
        let pure = zed_types::without_atoms(&mut env.arena, pred_ty);
        if !zed_types::is_subtype(&env.arena, pure, env.arena.bool_ty).unwrap_or(false) {
            let ctx_msg = format!("`@{name}` contract predicate must be `bool`");
            let sp = inputs.ast.expr_span(expr_id).unwrap_or(annot.span);
            let d = crate::diag::type_mismatch_diag(
                &env.arena,
                inputs.interner,
                crate::diag::MismatchDiag {
                    code: crate::diag::E_CONTRACT_NOT_BOOL,
                    span: sp,
                    expected: env.arena.bool_ty,
                    found: pure,
                    context: &ctx_msg,
                    expected_span: None,
                    repairs: Vec::new(),
                },
            );
            crate::diag_constraints::push_constrained_diag(env, inputs.interner, d);
        }
    }
    if matches!(name, "ensure" | "invariant") && annot.args.is_empty() {
        let d = zed_diag::DiagDoc::error(
            crate::diag::E_TYPE_MISMATCH,
            annot.span,
            format!("`@{name}` requires a boolean predicate argument"),
        );
        crate::diag_constraints::push_constrained_diag(env, inputs.interner, d);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "callable contract verification threads env, inputs, annotations, body span, fn context, and inferred return type"
)]
pub(super) fn check_callable_contracts(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    annots: &[zed_syntax::ast::Annot],
    body: ExprId,
    decl_span: Span,
    fn_ctx: FnContext,
    body_ty: TypeId,
    has_declared_ret: bool,
) {
    for annot in annots {
        check_contract_annot(env, inputs, annot, fn_ctx);
        if inputs.interner.resolve(annot.name) == Some("checked") {
            let escaped = zed_types::extract_atoms(&mut env.arena, body_ty);
            if escaped != env.arena.never && !has_declared_ret {
                let expected = zed_types::without_atoms(&mut env.arena, body_ty);
                let exp = crate::failure::CheckExpectation {
                    expected,
                    expr_id: Some(body),
                    span: inputs.ast.expr_span(body).unwrap_or(decl_span),
                    annot_span: None,
                    context: "`@checked` function has unhandled failure",
                    is_return: true,
                };
                let _ = crate::failure::check_subtype_with_repairs(
                    env,
                    inputs.interner,
                    inputs.source,
                    body_ty,
                    exp,
                );
            }
        }
    }
}
