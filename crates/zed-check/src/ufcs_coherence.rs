//! `O(N log N)` bucketed & interval-sweep declaration-site overload coherence
//! checker (`E_OVERLOAD_OVERLAP`) for [`crate::ufcs`].
//!
//! Enforces disjointness, covering specialization for incomparable overlaps,
//! cross-arity default-parameter overlap detection, reordered named-parameter
//! overlap detection, and strict-subtype codomain coherence (`ret(sub) <: ret(sup)`).

use zed_diag::{DiagDoc, Label};
use zed_domains::Bound;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_types::{Carrier, SubtypeChecker, TypeArena, TypeId, TypeNode, format_type};

use crate::calls_match::format_sig;
use crate::diag::E_OVERLOAD_OVERLAP;
use crate::env::{FnSig, TypeEnv};
use crate::infer::CheckInputs;
use crate::ufcs::{MatchedCandidate, build_disambiguation_repairs};
use crate::ufcs_buckets::{ParamBucket, classify_param_bucket};

/// Checks declaration-site overload coherence per lexical scope using
/// `O(N log N)` singleton/carrier bucketing and `Int` interval sweep-lines.
pub fn check_unit_overload_coherence(env: &mut TypeEnv, inputs: &CheckInputs<'_>) {
    let mut groups: FastHashMap<(Option<u32>, SymId), Vec<FnSig>> = FastHashMap::default();
    for sig in env.fn_sigs.values().filter(|s| !s.is_prelude) {
        let scope = inputs
            .resolved
            .def(sig.def_id)
            .filter(|i| !i.is_top)
            .map(|i| i.scope.0);
        groups
            .entry((scope, sig.name))
            .or_default()
            .push(sig.clone());
    }

    let mut keys: Vec<(Option<u32>, SymId)> = groups.keys().copied().collect();
    keys.sort_unstable();
    for key in keys {
        if let Some(mut sigs) = groups.remove(&key)
            && sigs.len() >= 2
        {
            sigs.sort_by_key(|s| (s.span.start, s.span.end, s.def_id));
            check_overload_group(env, inputs, &sigs);
        }
    }
}

fn check_overload_group(env: &mut TypeEnv, inputs: &CheckInputs<'_>, sigs: &[FnSig]) {
    let mut reported: FastHashSet<(usize, usize)> = FastHashSet::default();
    let first_tys: Vec<Option<TypeId>> = sigs
        .iter()
        .map(|s| s.params.first().filter(|p| !p.has_default).map(|p| p.ty))
        .collect();
    let pos_pairs = collect_candidate_pairs(&env.arena, &first_tys);
    for (i, j) in pos_pairs {
        check_positional_pair(env, inputs, sigs, i, j, &mut reported);
    }
    check_reordered_named_overloads(env, inputs, sigs, &mut reported);
}

fn collect_candidate_pairs(arena: &TypeArena, key_tys: &[Option<TypeId>]) -> Vec<(usize, usize)> {
    let mut buckets: FastHashMap<ParamBucket, Vec<usize>> = FastHashMap::default();
    let mut int_entries: Vec<(usize, Bound, Bound)> = Vec::new();
    let mut wide_indices: Vec<usize> = Vec::new();

    for (idx, &opt_ty) in key_tys.iter().enumerate() {
        let Some(ty) = opt_ty else {
            wide_indices.push(idx);
            continue;
        };
        let key = classify_param_bucket(arena, ty);
        match key {
            ParamBucket::Wide => wide_indices.push(idx),
            ParamBucket::IntLit(_) | ParamBucket::SingleCarrier(Carrier::Int) => {
                let (lo, hi) = int_interval_bounds(arena, ty);
                int_entries.push((idx, lo, hi));
            }
            other => buckets.entry(other).or_default().push(idx),
        }
    }

    let mut pairs: Vec<(usize, usize)> = Vec::new();
    sweep_int_pairs(&mut int_entries, &wide_indices, &mut pairs);
    for (key, idxs) in &buckets {
        for a in 0..idxs.len() {
            for b in (a + 1)..idxs.len() {
                pairs.push(ordered_pair(idxs[a], idxs[b]));
            }
        }
        if let Some(carrier) = key.parent_carrier()
            && let Some(carrier_idxs) = buckets.get(&ParamBucket::SingleCarrier(carrier))
        {
            for &i in idxs {
                for &c in carrier_idxs {
                    pairs.push(ordered_pair(i, c));
                }
            }
        }
        for &i in idxs {
            for &w in &wide_indices {
                pairs.push(ordered_pair(i, w));
            }
        }
    }
    for a in 0..wide_indices.len() {
        for b in (a + 1)..wide_indices.len() {
            pairs.push(ordered_pair(wide_indices[a], wide_indices[b]));
        }
    }
    pairs.sort_unstable();
    pairs.dedup();
    pairs
}

fn int_interval_bounds(arena: &TypeArena, ty: TypeId) -> (Bound, Bound) {
    if let Some(TypeNode::Int(dom)) = arena.get(ty)
        && let zed_domains::Interval::Range { lo, hi } = dom.interval()
    {
        return (lo.clone(), hi.clone());
    }
    (Bound::NegInf, Bound::PosInf)
}

fn sweep_int_pairs(
    entries: &mut [(usize, Bound, Bound)],
    wide_indices: &[usize],
    pairs: &mut Vec<(usize, usize)>,
) {
    entries.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| a.2.cmp(&b.2)));
    let mut active: Vec<(usize, Bound)> = Vec::new();
    for (idx, lo, hi) in entries.iter() {
        active.retain(|(_, prev_hi)| *prev_hi >= *lo);
        for &(prev_idx, _) in &active {
            pairs.push(ordered_pair(prev_idx, *idx));
        }
        for &w in wide_indices {
            pairs.push(ordered_pair(*idx, w));
        }
        active.push((*idx, hi.clone()));
    }
}

const fn ordered_pair(a: usize, b: usize) -> (usize, usize) {
    if a < b { (a, b) } else { (b, a) }
}

fn min_arity(sig: &FnSig) -> usize {
    sig.params.iter().filter(|p| !p.has_default).count()
}

fn check_positional_pair(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    sigs: &[FnSig],
    i: usize,
    j: usize,
    reported: &mut FastHashSet<(usize, usize)>,
) {
    let (sa, sb) = (&sigs[i], &sigs[j]);
    let lo_k = min_arity(sa).max(min_arity(sb));
    let hi_k = sa.params.len().min(sb.params.len());
    if lo_k > hi_k {
        return;
    }
    let (mut a_sub_b, mut b_sub_a) = (true, true);
    for k in 0..=hi_k {
        if k > 0 {
            let mut checker = SubtypeChecker::new(&env.arena);
            if !step_param_prefix(
                &mut checker,
                sa.params[k - 1].ty,
                sb.params[k - 1].ty,
                &mut a_sub_b,
                &mut b_sub_a,
            ) {
                return;
            }
        }
        if k < lo_k || (a_sub_b ^ b_sub_a) {
            continue;
        }
        let identical = a_sub_b && b_sub_a;
        if identical && sa.params.len() != sb.params.len() {
            continue;
        }
        let pa: Vec<TypeId> = sa.params[..k].iter().map(|p| p.ty).collect();
        let pb: Vec<TypeId> = sb.params[..k].iter().map(|p| p.ty).collect();
        let (da, db) = (env.arena.tuple(pa), env.arena.tuple(pb));
        let overlap = env.arena.inter([da, db]);
        if !identical && is_covered_by_specialization(env, sigs, (i, j), (da, db), k, overlap) {
            continue;
        }
        emit_overlap_diag(env, inputs, sa, sb, identical, overlap);
        reported.insert(ordered_pair(i, j));
        return;
    }
}

fn step_param_prefix(
    checker: &mut SubtypeChecker<'_>,
    pa: TypeId,
    pb: TypeId,
    a_sub_b: &mut bool,
    b_sub_a: &mut bool,
) -> bool {
    if checker.is_empty(pa).unwrap_or(false) || checker.is_empty(pb).unwrap_or(false) {
        return false;
    }
    let ab = checker.is_subtype(pa, pb).unwrap_or(false);
    let ba = checker.is_subtype(pb, pa).unwrap_or(false);
    if !ab && !ba && checker.is_disjoint(pa, pb).unwrap_or(false) {
        return false;
    }
    *a_sub_b &= ab;
    *b_sub_a &= ba;
    true
}

fn check_reordered_named_overloads(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    sigs: &[FnSig],
    reported: &mut FastHashSet<(usize, usize)>,
) {
    let mut by_name_set: FastHashMap<Vec<SymId>, Vec<(usize, Vec<SymId>)>> = FastHashMap::default();
    for (idx, sig) in sigs.iter().enumerate() {
        if sig.params.len() < 2 || sig.params.iter().any(|p| p.positional) {
            continue;
        }
        let ordered: Vec<SymId> = sig.params.iter().map(|p| p.name).collect();
        let mut sorted = ordered.clone();
        sorted.sort_unstable();
        by_name_set
            .entry(sorted.clone())
            .or_default()
            .push((idx, ordered));

        let req_ordered: Vec<SymId> = sig
            .params
            .iter()
            .filter(|p| !p.has_default)
            .map(|p| p.name)
            .collect();
        if req_ordered.len() >= 2 && req_ordered.len() < sig.params.len() {
            let mut req_sorted = req_ordered.clone();
            req_sorted.sort_unstable();
            by_name_set
                .entry(req_sorted)
                .or_default()
                .push((idx, req_ordered));
        }
    }

    let mut keys: Vec<Vec<SymId>> = by_name_set.keys().cloned().collect();
    keys.sort_unstable();
    for sorted_names in keys {
        let Some(entries) = by_name_set.remove(&sorted_names) else {
            continue;
        };
        if entries.len() < 2 || entries.iter().all(|(_, o)| *o == entries[0].1) {
            continue;
        }
        check_named_set_group(env, inputs, sigs, &sorted_names, &entries, reported);
    }
}

fn check_named_set_group(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    sigs: &[FnSig],
    sorted_names: &[SymId],
    entries: &[(usize, Vec<SymId>)],
    reported: &mut FastHashSet<(usize, usize)>,
) {
    let aligned: Vec<Vec<TypeId>> = entries
        .iter()
        .map(|&(sig_idx, _)| {
            let sig = &sigs[sig_idx];
            sorted_names
                .iter()
                .map(|&name| {
                    sig.params
                        .iter()
                        .find(|p| p.name == name)
                        .map_or(env.arena.any, |p| p.ty)
                })
                .collect()
        })
        .collect();
    let first_tys: Vec<Option<TypeId>> = aligned.iter().map(|v| v.first().copied()).collect();
    for (a, b) in collect_candidate_pairs(&env.arena, &first_tys) {
        let (i, j) = (entries[a].0, entries[b].0);
        if i == j || entries[a].1 == entries[b].1 || reported.contains(&ordered_pair(i, j)) {
            continue;
        }
        let da = env.arena.tuple(aligned[a].clone());
        let db = env.arena.tuple(aligned[b].clone());
        if check_named_domain_pair(env, inputs, (&sigs[i], &sigs[j]), (da, db)) {
            reported.insert(ordered_pair(i, j));
        }
    }
}

fn check_named_domain_pair(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    sigs: (&FnSig, &FnSig),
    doms: (TypeId, TypeId),
) -> bool {
    let (sa, sb) = sigs;
    let (da, db) = doms;
    let (a_sub_b, b_sub_a, disjoint) = {
        let mut checker = SubtypeChecker::new(&env.arena);
        let ab = checker.is_subtype(da, db).unwrap_or(false);
        let ba = checker.is_subtype(db, da).unwrap_or(false);
        let disj = !ab && !ba && checker.is_disjoint(da, db).unwrap_or(false);
        (ab, ba, disj)
    };
    if disjoint || (a_sub_b ^ b_sub_a) {
        return false;
    }
    let overlap = env.arena.inter([da, db]);
    emit_overlap_diag(env, inputs, sa, sb, a_sub_b && b_sub_a, overlap);
    true
}

/// Builds the sound first-class intersection-arrow type for an overload set,
/// subtracting strictly-more-specific overlapping domains from any wider arrow
/// whose codomain does not contain the specialization's return type (so
/// `f(int) -> int` + `f(int[1..=10]) -> Utf8String` gets
/// `((int \ int[1..=10]) -> int) & (int[1..=10] -> Utf8String)`, rejecting
/// unsound `g: int -> int = f`).
pub(crate) fn compute_overload_set_type(
    env: &mut TypeEnv,
    candidates: &[zed_resolve::DefId],
) -> TypeId {
    let sigs: Vec<FnSig> = candidates
        .iter()
        .filter_map(|d| env.fn_sigs.get(d).cloned())
        .collect();
    if sigs.is_empty() {
        return env.arena.any;
    }
    let all_same_ret = sigs.iter().all(|s| s.ret_ty == sigs[0].ret_ty);
    if all_same_ret || sigs.len() == 1 {
        let arm_tys: Vec<TypeId> = sigs
            .iter()
            .map(|s| {
                let ps: Vec<TypeId> = s.params.iter().map(|p| p.ty).collect();
                env.arena.func(ps, s.ret_ty)
            })
            .collect();
        return env.arena.inter(arm_tys);
    }

    let (mut sub_param0, mut extra_rets) = collect_overload_narrowings(&mut env.arena, &sigs);
    let mut arm_tys = Vec::with_capacity(sigs.len());
    for (i, si) in sigs.iter().enumerate() {
        let mut ps: Vec<TypeId> = si.params.iter().map(|p| p.ty).collect();
        if !sub_param0[i].is_empty() {
            let excluded = env.arena.union(std::mem::take(&mut sub_param0[i]));
            ps[0] = env.arena.diff(ps[0], excluded);
        }
        let ret = if extra_rets[i].is_empty() {
            si.ret_ty
        } else {
            let mut rets = std::mem::take(&mut extra_rets[i]);
            rets.push(si.ret_ty);
            env.arena.union(rets)
        };
        arm_tys.push(env.arena.func(ps, ret));
    }
    env.arena.inter(arm_tys)
}

fn collect_overload_narrowings(
    arena: &mut TypeArena,
    sigs: &[FnSig],
) -> (Vec<Vec<TypeId>>, Vec<Vec<TypeId>>) {
    let first_tys: Vec<Option<TypeId>> = sigs
        .iter()
        .map(|s| s.params.first().filter(|p| !p.has_default).map(|p| p.ty))
        .collect();
    let dom_tys: Vec<TypeId> = sigs
        .iter()
        .map(|s| {
            let ps: Vec<TypeId> = s.params.iter().map(|p| p.ty).collect();
            arena.tuple(ps)
        })
        .collect();
    let mut sub_param0: Vec<Vec<TypeId>> = vec![Vec::new(); sigs.len()];
    let mut extra_rets: Vec<Vec<TypeId>> = vec![Vec::new(); sigs.len()];
    let pairs = collect_candidate_pairs(arena, &first_tys);
    let mut checker = SubtypeChecker::new(arena);
    for (i, j) in pairs {
        if sigs[i].params.len() != sigs[j].params.len() {
            continue;
        }
        let i_sub_j = checker.is_subtype(dom_tys[i], dom_tys[j]).unwrap_or(false);
        let j_sub_i = checker.is_subtype(dom_tys[j], dom_tys[i]).unwrap_or(false);
        if !(i_sub_j ^ j_sub_i) {
            continue;
        }
        let (sub_idx, sup_idx) = if i_sub_j { (i, j) } else { (j, i) };
        if !checker
            .is_subtype(sigs[sub_idx].ret_ty, sigs[sup_idx].ret_ty)
            .unwrap_or(false)
        {
            if sigs[sup_idx].params.len() == 1 {
                sub_param0[sup_idx].push(sigs[sub_idx].params[0].ty);
            } else {
                extra_rets[sup_idx].push(sigs[sub_idx].ret_ty);
            }
        }
    }
    (sub_param0, extra_rets)
}

fn emit_overlap_diag(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    sa: &FnSig,
    sb: &FnSig,
    identical: bool,
    overlap: TypeId,
) {
    let name = inputs.interner.resolve(sa.name).unwrap_or("?");
    let witness_s = format_type(&env.arena, inputs.interner, overlap);
    let sig_a = format_sig(&env.arena, inputs.interner, sa);
    let sig_b = format_sig(&env.arena, inputs.interner, sb);
    let msg = if identical {
        format!("duplicate overload `{sig_a}` has identical domain to `{sig_b}`")
    } else {
        format!(
            "overlapping incomparable overloads `{sig_a}` and `{sig_b}` on `{witness_s}` without a disambiguating specialization"
        )
    };
    let mut diag = DiagDoc::error(E_OVERLOAD_OVERLAP, sb.span, msg);
    diag.labels.push(Label::secondary(
        sa.span,
        format!("conflicts with earlier overload `{sig_a}`"),
    ));
    if !identical && sa.params.len() == sb.params.len() {
        let ma = MatchedCandidate {
            sig: sa.clone(),
            arg_param_tys: sa.params.iter().map(|p| p.ty).collect(),
        };
        let mb = MatchedCandidate {
            sig: sb.clone(),
            arg_param_tys: sb.params.iter().map(|p| p.ty).collect(),
        };
        diag.repairs =
            build_disambiguation_repairs(env, inputs.interner, inputs.source, name, &[&ma, &mb]);
    }
    env.push_diag(diag);
}

fn is_covered_by_specialization(
    env: &mut TypeEnv,
    sigs: &[FnSig],
    pair: (usize, usize),
    doms: (TypeId, TypeId),
    arity: usize,
    overlap: TypeId,
) -> bool {
    let (i, j) = pair;
    let (da, db) = doms;
    let cand_doms: Vec<TypeId> = sigs
        .iter()
        .enumerate()
        .filter(|&(k, sk)| k != i && k != j && min_arity(sk) <= arity && arity <= sk.params.len())
        .map(|(_, sk)| {
            let ps: Vec<TypeId> = sk.params[..arity].iter().map(|p| p.ty).collect();
            env.arena.tuple(ps)
        })
        .collect();
    let mut specs: Vec<TypeId> = Vec::new();
    {
        let mut checker = SubtypeChecker::new(&env.arena);
        for dk in cand_doms {
            if checker.is_subtype(dk, da).unwrap_or(false)
                && checker.is_subtype(dk, db).unwrap_or(false)
            {
                specs.push(dk);
            }
        }
    }
    if specs.is_empty() {
        return false;
    }
    let union_specs = env.arena.union(specs);
    let mut checker = SubtypeChecker::new(&env.arena);
    checker.is_subtype(overlap, union_specs).unwrap_or(false)
}
