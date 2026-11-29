//! Type-directed overload and UFCS call resolution backed by transactional
//! [`crate::tx::TrialTx`] matching, positional/label validation, specificity
//! ordering, and prelude domain transfer specialization.

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId};
use zed_types::{
    TypeArena, TypeId, TypeNode, extract_atoms, format_type, is_subtype, without_atoms,
};

use crate::calls_match::{
    format_arg_list, format_sig, pick_most_specific, refine_prelude_return, resolve_indirect_call,
};
use crate::diag::{
    E_ARITY_MISMATCH, E_NOT_CALLABLE, E_TYPE_MISMATCH, MismatchDiag, ambiguous_call_diag,
    no_matching_overload_diag, type_mismatch_diag,
};
use crate::env::{FnSig, TypeEnv};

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
    if let Some(ce) = site.callee_expr
        && let Some(Expr::Atom(tag)) = ast.expr(ce)
    {
        return synth_atom_ctor(env, *tag, args);
    }

    let candidates: Vec<DefId> = match resolved.expr_resolution(site.call_id) {
        Some(Resolution::Single(def_id)) => {
            if env.fn_sigs.contains_key(def_id) {
                vec![*def_id]
            } else {
                Vec::new()
            }
        }
        Some(Resolution::Overload(set_id)) => resolved
            .overload_set(*set_id)
            .map(|s| s.candidates.clone())
            .unwrap_or_default(),
        Some(Resolution::Ufcs { candidates, .. }) => candidates.clone(),
        _ => Vec::new(),
    };

    if !candidates.is_empty() {
        return resolve_overload_candidates(env, interner, site, &candidates, args);
    }

    if let Some(cty) = site.callee_ty {
        return resolve_indirect_call(env, interner, cty, site.callee_name, args, site.span);
    }

    let name = interner.resolve(site.callee_name).unwrap_or("?");
    env.push_diag(DiagDoc::error(
        E_NOT_CALLABLE,
        site.span,
        format!("cannot call non-function `{name}`"),
    ));
    env.arena.never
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

fn resolve_overload_candidates(
    env: &mut TypeEnv,
    interner: &Interner,
    site: CallSite,
    candidates: &[DefId],
    args: &[ResolvedCallArg],
) -> TypeId {
    let mut pure_args = Vec::with_capacity(args.len());
    let mut bubbled_atoms = Vec::new();
    for a in args {
        let atoms = extract_atoms(&mut env.arena, a.ty);
        if atoms != env.arena.never {
            bubbled_atoms.push(atoms);
        }
        let pure = without_atoms(&mut env.arena, a.ty);
        pure_args.push(ResolvedCallArg {
            label: a.label,
            ty: pure,
            span: a.span,
        });
    }
    let bubbled = env.arena.union(bubbled_atoms);

    let mut matched: Vec<FnSig> = Vec::new();
    let mut failures: Vec<(Span, String)> = Vec::new();

    for &cand_id in candidates {
        let Some(sig) = env.fn_sigs.get(&cand_id).cloned() else {
            continue;
        };
        let mark = env.begin_tx();
        match match_candidate_args(&env.arena, interner, &sig, &pure_args) {
            Ok(()) => {
                env.rollback_tx(mark);
                matched.push(sig);
            }
            Err(reason) => {
                env.rollback_tx(mark);
                failures.push((sig.span, reason));
            }
        }
    }

    let chosen = match matched.len() {
        0 => {
            emit_no_match_diag(env, interner, site, candidates, &pure_args, failures);
            return bubbled;
        }
        1 => matched.swap_remove(0),
        _ => match pick_most_specific(&env.arena, &matched) {
            Some(best) => best,
            None => {
                let name = interner.resolve(site.callee_name).unwrap_or("?");
                let arg_s = format_arg_list(&env.arena, interner, &pure_args);
                let match_info: Vec<(Span, String)> = matched
                    .iter()
                    .map(|s| (s.span, format_sig(&env.arena, interner, s)))
                    .collect();
                env.push_diag(ambiguous_call_diag(site.span, name, &arg_s, match_info));
                return env.arena.never;
            }
        },
    };

    env.set_selected_call(site.call_id, chosen.def_id);
    let ret = refine_prelude_return(env, interner, &chosen, &pure_args);
    if bubbled == env.arena.never {
        ret
    } else {
        env.arena.union([ret, bubbled])
    }
}

fn emit_no_match_diag(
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
            env.push_diag(DiagDoc::error(
                E_ARITY_MISMATCH,
                site.span,
                format!(
                    "`{name}` expects {} argument(s), found {}",
                    sig.params.len(),
                    pure_args.len()
                ),
            ));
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
                    env.push_diag(d);
                    return;
                }
            }
        }
    }
    let name = interner.resolve(site.callee_name).unwrap_or("?");
    let arg_s = format_arg_list(&env.arena, interner, pure_args);
    env.push_diag(no_matching_overload_diag(site.span, name, &arg_s, failures));
}

fn assign_arg_slots(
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

fn match_candidate_args(
    arena: &TypeArena,
    interner: &Interner,
    sig: &FnSig,
    args: &[ResolvedCallArg],
) -> Result<(), String> {
    let assigned = assign_arg_slots(interner, sig, args)?;
    for (idx, (param, got)) in sig.params.iter().zip(assigned.iter()).enumerate() {
        match got {
            Some(arg_idx) => {
                let arg_ty = args[*arg_idx].ty;
                if !is_subtype(arena, arg_ty, param.ty).unwrap_or(false) {
                    return Err(format!(
                        "argument #{} has type `{}`, expected `{}`",
                        idx + 1,
                        format_type(arena, interner, arg_ty),
                        format_type(arena, interner, param.ty),
                    ));
                }
            }
            None if param.has_default => {}
            None => {
                let pname = interner.resolve(param.name).unwrap_or("?");
                return Err(format!("missing required argument `{pname}`"));
            }
        }
    }
    Ok(())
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
        Some(Resolution::Ufcs { candidates, .. }) if candidates.len() == 1 => {
            if let Some(sig) = env.fn_sigs.get(&candidates[0])
                && sig.params.len() == arg_count + 1
            {
                return Some(sig.params.iter().skip(1).map(|p| p.ty).collect());
            }
        }
        _ => {}
    }
    if let Some(cty) = callee_ty
        && let Some(TypeNode::Fn { params, .. }) = env.arena.get(cty)
        && params.len() == arg_count
    {
        return Some(params.to_vec());
    }
    None
}
