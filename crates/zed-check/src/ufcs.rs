//! Unified UFCS resolution, infix call precedence guard with verified closed
//! repairs, and 2-phase atom-aware set-theoretic overload selection
//! (`R2-01` `ufcs-overload`).

use zed_diag::RepairOption;
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::{
    SubtypeChecker, TypeArena, TypeId, TypeNode, extract_atoms, format_type, has_atoms, is_subtype,
    without_atoms,
};

use crate::atom_bubble::{AtomBubblePolicy, split_arg_atoms_checked};
use crate::atom_split_policy::bubble_on_refusal;
use crate::calls::{CallSite, ResolvedCallArg, assign_arg_slots, emit_no_match_diag};
use crate::calls_match::{format_arg_list, format_sig, refine_prelude_return};
use crate::diag::ambiguous_call_diag_with_repairs;
use crate::env::{FnSig, TypeEnv};
use crate::infer::CheckInputs;
use crate::repairs::push_verified;
use crate::ufcs_buckets::{BucketCacheKey, OverloadBuckets};

/// Matched overload candidate paired with the parameter types matched to each
/// supplied call argument.
pub(crate) struct MatchedCandidate {
    pub(crate) sig: FnSig,
    pub(crate) arg_param_tys: Vec<TypeId>,
}

/// Builds the deterministic `SymId -> Vec<DefId>` UFCS/overload index from all
/// registered callable signatures in `env.fn_sigs`.
pub fn index_ufcs_candidates(env: &mut TypeEnv) {
    env.ufcs_by_name.clear();
    let mut entries: Vec<(SymId, DefId)> = env
        .fn_sigs
        .values()
        .map(|sig| (sig.name, sig.def_id))
        .collect();
    entries.sort_unstable_by_key(|&(sym, def)| (sym, def));
    entries.dedup();
    for (sym, def) in entries {
        env.ufcs_by_name.entry(sym).or_default().push(def);
    }
}

/// Attempts zero-argument UFCS resolution (`recv.name` -> `name(recv)`) when
/// `recv` does not guarantee a structural field named `method_name`.
pub(crate) fn try_zero_arg_ufcs(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    expr_id: ExprId,
    method_name: SymId,
    recv_ty: TypeId,
    recv_span: Span,
    span: Span,
) -> Option<TypeId> {
    let all_defs = env.ufcs_by_name.get(&method_name)?.clone();
    let unary_defs: Vec<DefId> = all_defs
        .into_iter()
        .filter(|def_id| {
            env.fn_sigs.get(def_id).is_some_and(|sig| {
                !sig.params.is_empty() && sig.params.iter().skip(1).all(|p| p.has_default)
            })
        })
        .collect();
    if unary_defs.is_empty() {
        return None;
    }

    let recv_arg = [ResolvedCallArg {
        label: None,
        ty: recv_ty,
        span: recv_span,
    }];
    let pure_recv = without_atoms(&mut env.arena, recv_ty);
    let recv_is_record = matches!(env.arena.get(pure_recv), Some(TypeNode::Record(_)));
    let all_prelude = unary_defs
        .iter()
        .all(|d| env.fn_sigs.get(d).is_some_and(|s| s.is_prelude));

    if recv_is_record && all_prelude {
        let mut checker = SubtypeChecker::new(&env.arena);
        let any_match = unary_defs.iter().any(|d| {
            env.fn_sigs.get(d).is_some_and(|sig| {
                checker
                    .is_subtype(pure_recv, sig.params[0].ty)
                    .unwrap_or(false)
            })
        });
        if !any_match {
            return None;
        }
    }

    let site = CallSite {
        call_id: expr_id,
        callee_expr: None,
        callee_ty: None,
        callee_name: method_name,
        span,
    };
    Some(resolve_overload_set(
        env,
        inputs.interner,
        inputs.source,
        site,
        None,
        &unary_defs,
        &recv_arg,
    ))
}

/// Unified 2-phase atom-aware set-theoretic overload resolver.
///
/// Phase 1 matches raw arguments (so atom-handling overloads win without
/// bubbling). Phase 2 strips loose atoms, matches pure arguments, and unions
/// bubbled atoms back onto the winning return type.
pub(crate) fn resolve_overload_set(
    env: &mut TypeEnv,
    interner: &Interner,
    source: Option<&str>,
    site: CallSite,
    bucket_key: Option<BucketCacheKey>,
    candidates: &[DefId],
    args: &[ResolvedCallArg],
) -> TypeId {
    if !crate::arrow_names::slots::validate_call_arg_order(env, interner, args) {
        return env.arena.never;
    }
    let any_atoms = args.iter().any(|a| has_atoms(&env.arena, a.ty));
    if !any_atoms {
        let Some(matched) =
            match_or_diagnose_candidates(env, interner, site, bucket_key, candidates, args)
        else {
            return env.arena.never;
        };
        return finalize_overload_selection(env, interner, source, site, args, None, matched);
    }

    let narrowed_raw = narrow_candidates_via_buckets(env, bucket_key, candidates, args);
    let raw_cands: &[DefId] = narrowed_raw.as_deref().unwrap_or(candidates);
    let (raw_matches, _) = collect_matching_candidates(env, interner, raw_cands, args);
    if !raw_matches.is_empty() {
        return finalize_overload_selection(env, interner, source, site, args, None, raw_matches);
    }

    let mut pure_args = Vec::with_capacity(args.len());
    let mut fallback_atoms = Vec::new();
    for a in args {
        let atoms = extract_atoms(&mut env.arena, a.ty);
        if atoms != env.arena.never {
            fallback_atoms.push(atoms);
        }
        pure_args.push(ResolvedCallArg {
            label: a.label,
            ty: without_atoms(&mut env.arena, a.ty),
            span: a.span,
        });
    }

    let Some(matched) =
        match_or_diagnose_candidates(env, interner, site, bucket_key, candidates, &pure_args)
    else {
        return env.arena.union(fallback_atoms);
    };
    finalize_overload_selection(env, interner, source, site, &pure_args, Some(args), matched)
}

fn match_or_diagnose_candidates(
    env: &mut TypeEnv,
    interner: &Interner,
    site: CallSite,
    bucket_key: Option<BucketCacheKey>,
    candidates: &[DefId],
    args: &[ResolvedCallArg],
) -> Option<Vec<MatchedCandidate>> {
    let narrowed_buf = narrow_candidates_via_buckets(env, bucket_key, candidates, args);
    let active_cands: &[DefId] = narrowed_buf.as_deref().unwrap_or(candidates);
    let (matched, failures) = collect_matching_candidates(env, interner, active_cands, args);
    if matched.is_empty() {
        let diag_failures = if narrowed_buf.is_some() {
            collect_matching_candidates(env, interner, candidates, args).1
        } else {
            failures
        };
        emit_no_match_diag(env, interner, site, candidates, args, diag_failures);
        env.set_call_arg_bubbles(site.call_id, Vec::new());
        return None;
    }
    Some(matched)
}

fn narrow_candidates_via_buckets(
    env: &mut TypeEnv,
    bucket_key: Option<BucketCacheKey>,
    candidates: &[DefId],
    args: &[ResolvedCallArg],
) -> Option<Vec<DefId>> {
    let key = bucket_key?;
    let first_arg = args.first()?;
    if first_arg.label.is_some() {
        return None;
    }
    let needs_build = env
        .overload_buckets
        .get(&key)
        .is_none_or(|b| !b.matches_candidates(candidates));
    if needs_build {
        let built = OverloadBuckets::build(env, candidates);
        env.overload_buckets.insert(key, built);
    }
    env.overload_buckets
        .get(&key)?
        .collect_for_arg0(&env.arena, first_arg.ty)
}

pub(crate) fn collect_matching_candidates(
    env: &TypeEnv,
    interner: &Interner,
    candidates: &[DefId],
    args: &[ResolvedCallArg],
) -> (Vec<MatchedCandidate>, Vec<(Span, String)>) {
    let mut checker = SubtypeChecker::new(&env.arena);
    let mut matched = Vec::new();
    let mut failures = Vec::new();

    for &def_id in candidates {
        let Some(sig) = env.fn_sigs.get(&def_id) else {
            continue;
        };
        match match_candidate_with_checker(&mut checker, &env.arena, interner, sig, args) {
            Ok(arg_param_tys) => matched.push(MatchedCandidate {
                sig: sig.clone(),
                arg_param_tys,
            }),
            Err(reason) => failures.push((sig.span, reason)),
        }
    }
    (matched, failures)
}

fn match_candidate_with_checker(
    checker: &mut SubtypeChecker<'_>,
    arena: &TypeArena,
    interner: &Interner,
    sig: &FnSig,
    args: &[ResolvedCallArg],
) -> Result<Vec<TypeId>, String> {
    let assigned = assign_arg_slots(interner, sig, args)?;
    let mut arg_param_tys = vec![arena.any; args.len()];
    for (slot_idx, (param, got)) in sig.params.iter().zip(assigned.iter()).enumerate() {
        match got {
            Some(arg_idx) => {
                let arg_ty = args[*arg_idx].ty;
                if !checker.is_subtype(arg_ty, param.ty).unwrap_or(false) {
                    return Err(format!(
                        "argument #{} has type `{}`, expected `{}`",
                        slot_idx + 1,
                        format_type(arena, interner, arg_ty),
                        format_type(arena, interner, param.ty),
                    ));
                }
                // Prelude `Utf8String` acts as exact `Utf8String(Utf8String)` when given
                // a `Utf8String` argument (preserving exact overload ambiguity & specificity)
                // while retaining the wider scalar union for `int`/`f64`/`f32`/`bool` casts.
                let effective_param_ty = if sig.is_prelude
                    && interner.resolve(sig.name) == Some("Utf8String")
                    && checker.is_subtype(arg_ty, arena.str_ty).unwrap_or(false)
                {
                    arena.str_ty
                } else {
                    param.ty
                };
                arg_param_tys[*arg_idx] = effective_param_ty;
            }
            None if param.has_default => {}
            None => {
                let pname = interner.resolve(param.name).unwrap_or("?");
                return Err(format!("missing required argument `{pname}`"));
            }
        }
    }
    Ok(arg_param_tys)
}

fn finalize_overload_selection(
    env: &mut TypeEnv,
    interner: &Interner,
    source: Option<&str>,
    site: CallSite,
    effective_args: &[ResolvedCallArg],
    raw_args: Option<&[ResolvedCallArg]>,
    mut matched: Vec<MatchedCandidate>,
) -> TypeId {
    let chosen = if matched.len() == 1 {
        matched.swap_remove(0).sig
    } else {
        let mut checker = SubtypeChecker::new(&env.arena);
        if let Some(best_idx) = pick_unique_minimum(&mut checker, &matched) {
            matched.swap_remove(best_idx).sig
        } else {
            emit_ambiguous_overload_diag(env, interner, source, site, effective_args, &matched);
            env.set_call_arg_bubbles(site.call_id, Vec::new());
            return env.arena.never;
        }
    };

    env.set_selected_call(site.call_id, chosen.def_id);
    let ret = refine_prelude_return(env, interner, &chosen, effective_args);
    crate::member_res::record_selected_call_member(
        env,
        site.call_id,
        site.callee_expr.is_none(),
        &chosen,
        ret,
    );
    let Some(raw) = raw_args else {
        env.set_call_arg_bubbles(site.call_id, Vec::new());
        return ret;
    };
    let (bubbles, bubbled) = compute_call_arg_bubbles(env, interner, &chosen, raw);
    env.set_call_arg_bubbles(site.call_id, bubbles);
    if bubbled == env.arena.never {
        ret
    } else {
        env.arena.union([ret, bubbled])
    }
}

pub(crate) fn compute_call_arg_bubbles(
    env: &mut TypeEnv,
    interner: &Interner,
    sig: &FnSig,
    raw_args: &[ResolvedCallArg],
) -> (Vec<AtomBubblePolicy>, TypeId) {
    let Ok(assigned) = assign_arg_slots(interner, sig, raw_args) else {
        return (Vec::new(), env.arena.never);
    };
    let mut bubbles = Vec::with_capacity(sig.params.len());
    let mut bubbled_atoms = Vec::new();
    for (param, got) in sig.params.iter().zip(assigned.iter()) {
        let Some(&arg_idx) = got.as_ref() else {
            bubbles.push(AtomBubblePolicy::None);
            continue;
        };
        let raw_arg = &raw_args[arg_idx];
        let split_res = match is_subtype(&env.arena, raw_arg.ty, param.ty) {
            Ok(true) => Ok(None),
            Ok(false) => split_arg_atoms_checked(&mut env.arena, raw_arg.ty, param.ty),
            Err(refusal) => Err(refusal),
        };
        let (disallowed, policy) = match split_res {
            Ok(Some((_, dis, pol))) => (dis, pol),
            Ok(None) => (env.arena.never, AtomBubblePolicy::None),
            Err(refusal) => bubble_on_refusal(env, raw_arg.span, raw_arg.ty, &refusal),
        };
        if disallowed != env.arena.never {
            bubbled_atoms.push(disallowed);
        }
        bubbles.push(policy);
    }
    let bubbled = env.arena.union(bubbled_atoms);
    (bubbles, bubbled)
}

fn pick_unique_minimum(
    checker: &mut SubtypeChecker<'_>,
    matched: &[MatchedCandidate],
) -> Option<usize> {
    let mut best_idx: Option<usize> = None;
    for (i, a) in matched.iter().enumerate() {
        let beats_all = matched
            .iter()
            .enumerate()
            .all(|(j, b)| i == j || is_strictly_more_specific(checker, a, b));
        if beats_all {
            if best_idx.is_some() {
                return None;
            }
            best_idx = Some(i);
        }
    }
    best_idx
}

fn is_strictly_more_specific(
    checker: &mut SubtypeChecker<'_>,
    a: &MatchedCandidate,
    b: &MatchedCandidate,
) -> bool {
    if a.arg_param_tys.len() != b.arg_param_tys.len() {
        return false;
    }
    let mut any_strict = false;
    for (&ta, &tb) in a.arg_param_tys.iter().zip(b.arg_param_tys.iter()) {
        if !checker.is_subtype(ta, tb).unwrap_or(false) {
            return false;
        }
        if !checker.is_subtype(tb, ta).unwrap_or(false) {
            any_strict = true;
        }
    }
    if any_strict {
        return true;
    }
    a.sig.params.len() < b.sig.params.len()
}

fn emit_ambiguous_overload_diag(
    env: &mut TypeEnv,
    interner: &Interner,
    source: Option<&str>,
    site: CallSite,
    args: &[ResolvedCallArg],
    matched: &[MatchedCandidate],
) {
    let mut checker = SubtypeChecker::new(&env.arena);
    let mut minimal: Vec<&MatchedCandidate> = matched
        .iter()
        .enumerate()
        .filter(|&(i, cand)| {
            !matched
                .iter()
                .enumerate()
                .any(|(j, other)| i != j && is_strictly_more_specific(&mut checker, other, cand))
        })
        .map(|(_, c)| c)
        .collect();
    if minimal.is_empty() {
        minimal.extend(matched.iter());
    }

    if crate::arrow_names::sites::try_emit_ambiguous_overload_by_names(
        env, interner, source, site, args, &minimal,
    ) {
        return;
    }

    let mut match_info: Vec<(Span, String)> = minimal
        .iter()
        .map(|c| (c.sig.span, format_sig(&env.arena, interner, &c.sig)))
        .collect();
    match_info.sort_by(|a, b| (a.0.start, a.0.end, &a.1).cmp(&(b.0.start, b.0.end, &b.1)));

    let name = interner.resolve(site.callee_name).unwrap_or("?");
    let arg_s = format_arg_list(&env.arena, interner, args);
    let repairs = build_disambiguation_repairs(env, interner, source, name, &minimal);
    env.push_diag(ambiguous_call_diag_with_repairs(
        site.span, name, &arg_s, match_info, repairs,
    ));
}

/// Synthesizes a verified closed repair inserting a disambiguating overload
/// stub for the domain intersection of two incomparable minimal candidates.
pub(crate) fn build_disambiguation_repairs(
    env: &mut TypeEnv,
    interner: &Interner,
    source: Option<&str>,
    name: &str,
    minimal: &[&MatchedCandidate],
) -> Vec<RepairOption> {
    let mut repairs = Vec::new();
    let [first, second, ..] = minimal else {
        return repairs;
    };
    if first.sig.params.len() != second.sig.params.len() {
        return repairs;
    }
    let last_span = minimal
        .iter()
        .map(|c| c.sig.span)
        .max_by_key(|sp| (sp.end, sp.start))
        .unwrap_or(first.sig.span);

    let mut param_parts = Vec::with_capacity(first.sig.params.len());
    for (p1, p2) in first.sig.params.iter().zip(second.sig.params.iter()) {
        let meet = env.arena.inter([p1.ty, p2.ty]);
        let pname = interner.resolve(p1.name).unwrap_or("x");
        let pty_s = format_type(&env.arena, interner, meet);
        param_parts.push(format!("{pname}: {pty_s}"));
    }
    let ret_s = format_type(&env.arena, interner, first.sig.ret_ty);
    let stub = format!("\n{name}({}) -> {ret_s} = ...;", param_parts.join(", "));
    let insert_sp = Span::new(last_span.file, last_span.end, last_span.end);
    let opt = RepairOption::single(
        insert_sp,
        stub,
        format!(
            "add disambiguating overload `{name}({})`",
            param_parts.join(", ")
        ),
    )
    .with_safety(zed_diag::RepairSafety::ApiChanging);
    push_verified(&mut repairs, opt, source, last_span);
    repairs
}
