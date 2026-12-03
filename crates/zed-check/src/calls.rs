//! Type-directed overload and UFCS call resolution backed by transactional
//! [`crate::tx::TrialTx`] matching, positional/label validation, specificity
//! ordering, and prelude domain transfer specialization.

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_resolve::lookup::ChainSlice;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId};
use zed_types::{TypeId, TypeNode, has_atoms, is_subtype, without_atoms};

use crate::calls_builtin::{
    try_check_builtin_callee, try_check_builtin_method, try_prelude_len_shortcut,
};
use crate::calls_match::{format_arg_list, resolve_indirect_call};
use crate::diag::{
    E_ARITY_MISMATCH, E_NOT_CALLABLE, E_TYPE_MISMATCH, MismatchDiag, no_matching_overload_diag,
    type_mismatch_diag,
};
use crate::diag_constraints::push_constrained_diag;
use crate::env::{FnSig, TypeEnv};
use crate::infer::CheckInputs;
use crate::record_ctor::check_struct_ctor_call;
use crate::ufcs::{collect_matching_candidates, resolve_overload_set};
use crate::ufcs_buckets::{BucketCacheKey, narrow_chain_for_arg0};

/// Summarized argument passed into call resolution (after evaluating non-lambda args).
#[derive(Clone, Copy, Debug)]
pub struct ResolvedCallArg {
    /// Optional label written at the call site.
    pub label: Option<SymId>,
    /// Synthesized type of the argument (non-atom part + atoms).
    pub ty: TypeId,
    /// Argument source span.
    pub span: Span,
}

/// Call-site metadata packed to keep call resolution signatures compact.
#[derive(Clone, Copy, Debug)]
pub struct CallSite {
    /// Call/UFCS/infix expression handle.
    pub call_id: ExprId,
    /// Optional callee expression handle (present for `Expr::Call`).
    pub callee_expr: Option<ExprId>,
    /// Optional synthesized callee type (for indirect function calls).
    pub callee_ty: Option<TypeId>,
    /// Display name of the callee or method.
    pub callee_name: SymId,
    /// Source span of the call expression.
    pub span: Span,
}

/// Resolves a direct call `callee(args...)`, UFCS call `recv.method(args...)`,
/// or infix call `lhs ~op~ rhs` against `resolved` and `env`.
pub fn resolve_call(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    site: CallSite,
    args: &[ResolvedCallArg],
) -> TypeId {
    let inputs = CheckInputs {
        ast,
        resolved,
        interner,
        source: None,
    };
    resolve_call_with_source(env, &inputs, site, args)
}

/// Resolves a call, struct constructor, UFCS method call, or infix call with
/// access to raw source text for verified repair synthesis.
pub(crate) fn resolve_call_with_source(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    args: &[ResolvedCallArg],
) -> TypeId {
    if let Some(ce) = site.callee_expr
        && let Some(Expr::Atom(tag)) = inputs.ast.expr(ce)
    {
        return synth_atom_ctor(env, *tag, args);
    }

    if let Some(struct_def) = resolve_struct_ctor_def(env, inputs, site.callee_expr) {
        return check_struct_ctor_call(env, inputs, site.call_id, struct_def, args, site.span);
    }

    if let Some(ty) = try_check_builtin_callee(env, inputs, site, args) {
        return ty;
    }

    if let Some(ty) = try_resolve_direct_call(env, inputs, site, args) {
        return ty;
    }

    if site.callee_expr.is_none()
        && let Some(ty) = crate::rec_fold::try_check_rec_fold_or_map(env, inputs, site, args)
    {
        return ty;
    }

    if site.callee_expr.is_none()
        && let Some(ty) = try_check_builtin_method(env, inputs, site, args)
    {
        return ty;
    }

    if let Some(cty) = site.callee_ty {
        return resolve_indirect_call(
            env,
            inputs.interner,
            site.call_id,
            cty,
            site.callee_name,
            args,
            site.span,
        );
    }

    let name = inputs.interner.resolve(site.callee_name).unwrap_or("?");
    push_constrained_diag(
        env,
        inputs.interner,
        DiagDoc::error(
            E_NOT_CALLABLE,
            site.span,
            format!("cannot call non-function `{name}`"),
        ),
    );
    env.arena.never
}

fn try_resolve_direct_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    match inputs.resolved.expr_resolution(site.call_id) {
        Some(Resolution::Single(def_id)) if env.fn_sigs.contains_key(def_id) => {
            if let Some(ty) = try_prelude_len_shortcut(env, inputs, site, *def_id, args) {
                return Some(ty);
            }
            return Some(resolve_overload_set(
                env,
                inputs.interner,
                inputs.source,
                site,
                None,
                std::slice::from_ref(def_id),
                args,
            ));
        }
        Some(Resolution::Overload(set_id)) => {
            if let Some((first, second)) = inputs.resolved.overload_chains(*set_id)
                && (!first.1.is_empty() || second.is_some_and(|(_, s)| !s.is_empty()))
            {
                return Some(resolve_overload_chains(
                    env, inputs, site, *set_id, first, second, args,
                ));
            }
        }
        Some(Resolution::Ufcs {
            candidates: set_id, ..
        }) => {
            let candidates = inputs.resolved.overload_candidates(*set_id);
            if candidates.iter().any(|d| env.fn_sigs.contains_key(d)) {
                if let Some(first) = candidates.single()
                    && let Some(ty) = try_prelude_len_shortcut(env, inputs, site, first, args)
                {
                    return Some(ty);
                }
                if let Some((first, second)) = inputs.resolved.overload_chains(*set_id) {
                    return Some(resolve_overload_chains(
                        env, inputs, site, *set_id, first, second, args,
                    ));
                }
            }
        }
        _ => {}
    }
    if site.callee_expr.is_none()
        && let Some(ufcs) = env.ufcs_by_name.get(&site.callee_name).cloned()
        && !ufcs.is_empty()
    {
        return Some(resolve_overload_set(
            env,
            inputs.interner,
            inputs.source,
            site,
            Some(BucketCacheKey::UfcsName(site.callee_name)),
            &ufcs,
            args,
        ));
    }
    None
}

/// Resolves a direct call against an explicit `OverloadSetId` (used for
/// overload-alias calls `g = f; g(args...)` so labels, defaults, specificity,
/// atom bubbling, `selected_call`, and diagnostics match direct `f(args...)`).
pub(crate) fn resolve_overload_set_by_id(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    set_id: zed_resolve::OverloadSetId,
    args: &[ResolvedCallArg],
) -> TypeId {
    if let Some((first, second)) = inputs.resolved.overload_chains(set_id) {
        return resolve_overload_chains(env, inputs, site, set_id, first, second, args);
    }
    env.arena.never
}

fn resolve_overload_chains(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    set_id: zed_resolve::OverloadSetId,
    first: ChainSlice<'_>,
    second: Option<ChainSlice<'_>>,
    args: &[ResolvedCallArg],
) -> TypeId {
    let Some(second) = second else {
        let len = u32::try_from(first.1.len()).unwrap_or(u32::MAX);
        return resolve_overload_set(
            env,
            inputs.interner,
            inputs.source,
            site,
            Some(BucketCacheKey::Chain(first.0, len)),
            first.1,
            args,
        );
    };
    if let Some(narrowed) = narrow_two_chains(env, inputs.interner, first, second, args) {
        return resolve_overload_set(
            env,
            inputs.interner,
            inputs.source,
            site,
            None,
            &narrowed,
            args,
        );
    }
    let view = inputs.resolved.overload_candidates(set_id);
    view.with_slice(|slice| {
        resolve_overload_set(env, inputs.interner, inputs.source, site, None, slice, args)
    })
}

fn narrow_two_chains(
    env: &mut TypeEnv,
    interner: &Interner,
    first: ChainSlice<'_>,
    second: ChainSlice<'_>,
    args: &[ResolvedCallArg],
) -> Option<Vec<DefId>> {
    let first_arg = args.first()?;
    if first_arg.label.is_some() {
        return None;
    }
    let mut out = Vec::new();
    let ok = narrow_chain_for_arg0(env, first.0, first.1, first_arg.ty, &mut out)
        && narrow_chain_for_arg0(env, second.0, second.1, first_arg.ty, &mut out);
    if !ok {
        return None;
    }
    out.sort_unstable();
    out.dedup();
    if !collect_matching_candidates(env, interner, &out, args)
        .0
        .is_empty()
    {
        return Some(out);
    }
    if !args.iter().any(|a| has_atoms(&env.arena, a.ty)) {
        return None;
    }
    let pure0 = without_atoms(&mut env.arena, first_arg.ty);
    if pure0 == env.arena.never {
        return None;
    }
    if pure0 != first_arg.ty {
        if !(narrow_chain_for_arg0(env, first.0, first.1, pure0, &mut out)
            && narrow_chain_for_arg0(env, second.0, second.1, pure0, &mut out))
        {
            return None;
        }
        out.sort_unstable();
        out.dedup();
    }
    let pure_args: Vec<ResolvedCallArg> = args
        .iter()
        .map(|a| ResolvedCallArg {
            label: a.label,
            ty: without_atoms(&mut env.arena, a.ty),
            span: a.span,
        })
        .collect();
    (!collect_matching_candidates(env, interner, &out, &pure_args)
        .0
        .is_empty())
    .then_some(out)
}

/// Returns the target `struct` [`DefId`] if `callee_expr` refers to a known
/// structural `struct` constructor.
pub(crate) fn resolve_struct_ctor_def(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    callee_expr: Option<ExprId>,
) -> Option<DefId> {
    let ce = callee_expr?;
    if let Some(Resolution::Single(def_id)) = inputs.resolved.expr_resolution(ce)
        && env.struct_defs.contains_key(def_id)
    {
        return Some(*def_id);
    }
    None
}

fn synth_atom_ctor(env: &mut TypeEnv, tag: SymId, args: &[ResolvedCallArg]) -> TypeId {
    let payload_tys: Vec<TypeId> = args.iter().map(|a| a.ty).collect();
    match payload_tys.as_slice() {
        [] => env.arena.atom(tag),
        [only] => env.arena.atom_payload(tag, *only),
        _ => {
            let tup = env.arena.tuple(payload_tys);
            env.arena.atom_payload(tag, tup)
        }
    }
}

pub(crate) fn emit_no_match_diag(
    env: &mut TypeEnv,
    interner: &Interner,
    site: CallSite,
    candidates: &[DefId],
    pure_args: &[ResolvedCallArg],
    failures: Vec<(Span, String)>,
) {
    if candidates.len() == 1
        && let Some(sig) = env.fn_sigs.get(&candidates[0]).cloned()
    {
        if pure_args.len() > sig.params.len()
            || pure_args.len() < sig.params.iter().filter(|p| !p.has_default).count()
        {
            let name = interner.resolve(site.callee_name).unwrap_or("?");
            push_constrained_diag(
                env,
                interner,
                DiagDoc::error(
                    E_ARITY_MISMATCH,
                    site.span,
                    format!(
                        "`{name}` expects {} argument(s), found {}",
                        sig.params.len(),
                        pure_args.len()
                    ),
                ),
            );
            return;
        }
        if let Ok(slots) = assign_arg_slots(interner, &sig, pure_args) {
            for (slot_idx, arg_opt) in slots.into_iter().enumerate() {
                let Some(arg_idx) = arg_opt else {
                    continue;
                };
                let arg = pure_args[arg_idx];
                let param = &sig.params[slot_idx];
                if !is_subtype(&env.arena, arg.ty, param.ty).unwrap_or(false) {
                    let d = type_mismatch_diag(
                        &env.arena,
                        interner,
                        MismatchDiag {
                            code: E_TYPE_MISMATCH,
                            span: arg.span,
                            expected: param.ty,
                            found: arg.ty,
                            context: "call argument type mismatch",
                            expected_span: Some(param.span),
                            repairs: Vec::new(),
                        },
                    );
                    push_constrained_diag(env, interner, d);
                    return;
                }
            }
        }
    }
    let name = interner.resolve(site.callee_name).unwrap_or("?");
    let arg_s = format_arg_list(&env.arena, interner, pure_args);
    push_constrained_diag(
        env,
        interner,
        no_matching_overload_diag(site.span, name, &arg_s, failures),
    );
}

pub(crate) fn assign_arg_slots(
    interner: &Interner,
    sig: &FnSig,
    args: &[ResolvedCallArg],
) -> Result<Vec<Option<usize>>, String> {
    let mut assigned: Vec<Option<usize>> = vec![None; sig.params.len()];
    let mut next_pos = 0usize;

    for (arg_idx, arg) in args.iter().enumerate() {
        let slot = if let Some(label) = arg.label {
            let Some(idx) = sig.params.iter().position(|p| p.name == label) else {
                let lname = interner.resolve(label).unwrap_or("?");
                return Err(format!("candidate has no parameter named `{lname}`"));
            };
            if sig.params[idx].positional {
                let lname = interner.resolve(label).unwrap_or("?");
                return Err(format!(
                    "parameter `{lname}` is positional-only and cannot be passed by label"
                ));
            }
            idx
        } else {
            while next_pos < assigned.len() && assigned[next_pos].is_some() {
                next_pos += 1;
            }
            if next_pos >= sig.params.len() {
                return Err(format!(
                    "expected at most {} argument(s), found {}",
                    sig.params.len(),
                    args.len()
                ));
            }
            let idx = next_pos;
            next_pos += 1;
            idx
        };
        if assigned[slot].is_some() {
            return Err(format!("parameter #{} supplied more than once", slot + 1));
        }
        assigned[slot] = Some(arg_idx);
    }
    Ok(assigned)
}

/// Returns expected parameter types for bidirectional lambda argument checking
/// when a call has a single unambiguous candidate or known arrow callee.
#[must_use]
pub fn expected_call_param_types(
    env: &TypeEnv,
    resolved: &ResolvedUnit,
    call_id: ExprId,
    callee_ty: Option<TypeId>,
    arg_count: usize,
) -> Option<Vec<TypeId>> {
    match resolved.expr_resolution(call_id) {
        Some(Resolution::Single(def_id)) => {
            if let Some(sig) = env.fn_sigs.get(def_id)
                && sig.params.len() == arg_count
            {
                return Some(sig.params.iter().map(|p| p.ty).collect());
            }
        }
        Some(Resolution::Ufcs {
            candidates: set_id, ..
        }) => {
            let candidates = resolved.overload_candidates(*set_id);
            if let Some(first) = candidates.single()
                && let Some(sig) = env.fn_sigs.get(&first)
                && sig.params.len() == arg_count + 1
            {
                return Some(sig.params.iter().skip(1).map(|p| p.ty).collect());
            }
        }
        _ => {}
    }
    if let Some(cty) = callee_ty
        && let Some(TypeNode::Fn { params, .. }) =
            env.arena.get(crate::rec::peel_mu_head(&env.arena, cty))
        && params.len() == arg_count
    {
        return Some(params.to_vec());
    }
    None
}
