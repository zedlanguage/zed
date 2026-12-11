//! Receiver-filtered UFCS parameter expectation lookup and trailing-default
//! prefix-arrow helpers for multi-arm overload value disambiguation
//! (`R1-07b/lower-expr`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_resolve::{DefId, OverloadSetId, Resolution, ResolvedUnit};
use zed_syntax::ast::{CallArg, ExprId};
use zed_types::{TypeArena, TypeId, is_disjoint, is_subtype};

use crate::calls::expected_call_param_types;
use crate::env::{FnSig, TypeEnv};

/// Per-unit top-level `Decl::Bind` overload-alias index cached once on
/// [`TypeEnv::overload_buckets`] under [`super::BucketCacheKey::TopAliasTable`].
pub(crate) struct TopOverloadAliases {
    /// Maps single-name top-level `Decl::Bind` RHS `ExprId` -> `(DefId, has_type_annotation)`.
    pub(crate) rhs_to_def: FastHashMap<ExprId, (DefId, bool)>,
    /// Maps top-level multi-arm overload alias `DefId` -> target `OverloadSetId`.
    pub(crate) aliases: FastHashMap<DefId, OverloadSetId>,
}

pub(crate) fn record_trailing_arity(
    env: &mut TypeEnv,
    chosen: DefId,
    arity: usize,
    insert: impl FnOnce(&mut TypeEnv, u32),
) {
    if env
        .fn_sigs
        .get(&chosen)
        .is_some_and(|s| s.params.len() > arity)
        && let Ok(k) = u32::try_from(arity)
    {
        insert(env, k);
    }
}

/// Appends disjoint prefix arrows `(p_0, ..., p_{k-1}) -> ret` for trailing
/// defaulted parameters of `sig` so value-position overload checks can select
/// a unique arm whose omitted trailing parameters have defaults.
pub(crate) fn push_disjoint_default_prefix_arrows(
    arena: &mut TypeArena,
    sig: &FnSig,
    all: &[FnSig],
    ret: TypeId,
    out: &mut Vec<TypeId>,
) {
    let mut k = sig.params.len();
    while k > 0 && sig.params[k - 1].has_default {
        k -= 1;
        let overlaps_other = all.iter().any(|o| {
            o.def_id != sig.def_id
                && o.params.len() == k
                && (0..k)
                    .all(|j| !is_disjoint(arena, sig.params[j].ty, o.params[j].ty).unwrap_or(false))
        });
        if !overlaps_other {
            let ps: Vec<TypeId> = sig.params[..k].iter().map(|p| p.ty).collect();
            out.push(arena.func(ps, ret));
        }
    }
}

fn match_ufcs_sig_by_recv(
    env: &mut TypeEnv,
    resolved: &ResolvedUnit,
    set_id: OverloadSetId,
    recv_ty: Option<TypeId>,
) -> Option<DefId> {
    let cands = resolved.overload_candidates(set_id);
    if let Some(d) = cands.single() {
        return env.fn_sigs.contains_key(&d).then_some(d);
    }
    let rty = recv_ty?;
    let mut narrowed = Vec::new();
    let use_narrowed = if let Some((first, second)) = resolved.overload_chains(set_id) {
        let ok1 = super::narrow_chain_for_arg0(env, first.0, first.1, rty, &mut narrowed);
        let ok2 =
            second.is_none_or(|s| super::narrow_chain_for_arg0(env, s.0, s.1, rty, &mut narrowed));
        if ok1 && ok2 {
            narrowed.sort_unstable();
            narrowed.dedup();
            true
        } else {
            false
        }
    } else {
        false
    };
    let mut hit = None;
    let check_def = |hit: &mut Option<DefId>, d: DefId| -> bool {
        if let Some(s) = env.fn_sigs.get(&d)
            && s.params
                .first()
                .is_some_and(|p0| is_subtype(&env.arena, rty, p0.ty).unwrap_or(false))
        {
            if hit.is_some() {
                return false;
            }
            *hit = Some(d);
        }
        true
    };
    if use_narrowed {
        for d in narrowed {
            if !check_def(&mut hit, d) {
                return None;
            }
        }
    } else {
        for &d in resolved.overload_candidates(set_id) {
            if !check_def(&mut hit, d) {
                return None;
            }
        }
    }
    hit
}

/// Computes expected parameter types for method/UFCS arguments, filtering
/// overloaded candidates by `recv_ty` when available.
pub(crate) fn expected_method_arg_types(
    env: &mut TypeEnv,
    resolved: &ResolvedUnit,
    call_id: ExprId,
    recv_ty: Option<TypeId>,
    args: &[CallArg],
) -> Option<Vec<TypeId>> {
    expected_arg_types_inner(env, resolved, call_id, None, recv_ty, args, true)
}

fn expected_arg_types_inner(
    env: &mut TypeEnv,
    resolved: &ResolvedUnit,
    call_id: ExprId,
    callee_ty: Option<TypeId>,
    recv_ty: Option<TypeId>,
    args: &[CallArg],
    is_method: bool,
) -> Option<Vec<TypeId>> {
    if args.is_empty() {
        return None;
    }
    if is_method || args.iter().any(|a| a.label.is_some()) {
        let sig_def = match resolved.expr_resolution(call_id) {
            Some(Resolution::Single(d)) => env.fn_sigs.contains_key(d).then_some(*d),
            Some(Resolution::Ufcs { candidates, .. }) => {
                match_ufcs_sig_by_recv(env, resolved, *candidates, recv_ty)
            }
            _ => None,
        };
        if let Some(def_id) = sig_def
            && let Some(sig) = env.fn_sigs.get(&def_id)
        {
            let params = sig.params.get(usize::from(is_method)..)?;
            return Some(crate::arrow_names::dispatch::match_labeled_sig_arg_types(
                params,
                args,
                env.arena.any,
            ));
        }
    }
    expected_call_param_types(env, resolved, call_id, callee_ty, args.len())
}

/// Computes expected parameter types for call arguments without a receiver type.
pub(crate) fn expected_call_arg_types_labeled(
    env: &mut TypeEnv,
    resolved: &ResolvedUnit,
    call_id: ExprId,
    callee_ty: Option<TypeId>,
    args: &[CallArg],
    is_method: bool,
) -> Option<Vec<TypeId>> {
    expected_arg_types_inner(env, resolved, call_id, callee_ty, None, args, is_method)
}
