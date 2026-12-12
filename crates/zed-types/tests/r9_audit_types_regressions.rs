//! Adversarial audit regression suite for `crates/zed-types/src/` (T1–T8).
//!
//! Covers:
//! - T2 (`coll_lookup.rs`): single-pass `normalize_dnf` record lookup, refusal
//!   fail-closed fallback, cofinite/mixed/payload atom keys, and DAG memoization
//!   on deep alternating `Union`/`Inter` graphs.
//! - T3 (`record_ops.rs`): guaranteed-field precheck + intersected union updates,
//!   open-record union arm skip in batch updates, DAG memoization on
//!   `record_field_type`/`record_with_fields`/`record_fields`, and full
//!   narrowed union/inter/closed-record edge cases.
//! - T4 (`union_project.rs`, `union_witness_compound.rs`): DAG memoization on
//!   `project_tuple_elem`/`project_atom_payload`/`project_record_field` and
//!   `FastHashSet` dedup in compound witness expansion.
//! - T5 (`mu.rs`, `mu_check.rs`, `mu_analysis.rs`): DAG-memoized carrier
//!   inference, deep `Mu` validation (`validate_mu`), and fold-eligibility
//!   reachability memoization (`is_fold_eligible`).
//! - T6 (`int_set_cong.rs`, `int_set_index.rs`): modulus-0 singleton congruence
//!   not misclassified as divisor chain (no double-counting with `neg_finite`),
//!   and bounded sub-span re-querying across multiple disjoint coarser hits.
//! - T7 (`coll_rules.rs`): strictly iterative `is_finite_collection` on deeply
//!   nested `Inter`/`Diff`/`AtomPayload` chains + multi-clause DNF.
//! - T8 (`arena_ops.rs`): associative finite-run coalescing in `emit_int_union`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_domains::{Bound, Congruence, FiniteSet, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_types::int_set::int_diff_is_empty;
use zed_types::{
    LookupOutcome, MissAtomKind, TypeArena, TypeId, TypeNode, classify_lookup, find_witness,
    is_equiv, is_finite_collection, is_fold_eligible, is_subtype, project_atom_payload,
    project_record_field, project_tuple_elem, record_field_type, record_fields, record_with_field,
    record_with_fields, validate_mu,
};

type TestRes = Result<(), Box<dyn Error>>;

fn lit(arena: &mut TypeArena, v: i64) -> TypeId {
    arena.int_singleton(Int::from(v))
}

fn closed_iv(lo: i64, hi: i64) -> Interval {
    Interval::closed(Bound::Finite(Int::from(lo)), Bound::Finite(Int::from(hi)))
}

fn int_range(arena: &mut TypeArena, lo: i64, hi: i64) -> TypeId {
    arena.int_interval(closed_iv(lo, hi))
}

fn dom_interval(lo: i64, hi: i64) -> Result<IntDomain, Box<dyn Error>> {
    IntDomain::reduce(closed_iv(lo, hi), Congruence::top(), None)
        .ok_or_else(|| "non-empty interval domain".into())
}

fn dom_bounded_cong(lo: i64, hi: i64, modulus: i64, rem: i64) -> Result<IntDomain, Box<dyn Error>> {
    IntDomain::reduce(
        closed_iv(lo, hi),
        Congruence::new(Int::from(modulus), Int::from(rem)),
        None,
    )
    .ok_or_else(|| "non-empty bounded congruence".into())
}

fn build_alternating_dag(arena: &mut TypeArena, base: TypeId, depth: usize) -> TypeId {
    let any = arena.any;
    let mut cur = base;
    for i in 0..depth {
        let other = if i % 2 == 0 {
            lit(arena, i as i64)
        } else {
            any
        };
        cur = if i % 2 == 0 {
            arena.union([cur, other])
        } else {
            arena.inter([cur, other])
        };
    }
    cur
}

#[test]
fn t2_coll_lookup_record_keys_cofinite_payload_and_dag_memo() {
    let mut interner = Interner::new();
    let a = interner.intern("a");
    let b = interner.intern("b");
    let c = interner.intern("c");
    let d = interner.intern("d");
    let mut arena = TypeArena::new();
    let (int_ty, str_ty, never, any) = (arena.int_ty, arena.str_ty, arena.never, arena.any);

    let closed = arena.closed_record([(a, int_ty), (b, str_ty)]);
    let open = arena.record([(a, int_ty), (b, str_ty)]);
    let ka = arena.atom(a);
    let kb = arena.atom(b);
    let kc = arena.atom(c);
    let kd = arena.atom(d);

    let ka_payload = arena.atom_payload(a, int_ty);
    assert_eq!(
        classify_lookup(&mut arena, closed, ka_payload),
        LookupOutcome::AlwaysMiss
    );
    assert_eq!(
        classify_lookup(&mut arena, open, ka_payload),
        LookupOutcome::Total(any)
    );

    let not_a = arena.diff(arena.any_atom, ka);
    assert_eq!(
        classify_lookup(&mut arena, closed, not_a),
        LookupOutcome::Fallible {
            val: str_ty,
            miss: MissAtomKind::NotFound,
        }
    );
    assert_eq!(
        classify_lookup(&mut arena, open, not_a),
        LookupOutcome::Total(any)
    );

    let kab = arena.union([ka, kb]);
    let not_ab = arena.diff(arena.any_atom, kab);
    assert_eq!(
        classify_lookup(&mut arena, closed, not_ab),
        LookupOutcome::AlwaysMiss
    );

    let a_or_int = arena.union([ka, int_ty]);
    assert_eq!(
        classify_lookup(&mut arena, closed, a_or_int),
        LookupOutcome::Fallible {
            val: int_ty,
            miss: MissAtomKind::NotFound,
        }
    );
    assert_eq!(
        classify_lookup(&mut arena, closed, int_ty),
        LookupOutcome::AlwaysMiss
    );
    assert_eq!(
        classify_lookup(&mut arena, closed, never),
        LookupOutcome::Total(never)
    );

    let mut big_key = ka;
    for i in 0..32 {
        let s1 = lit(&mut arena, i);
        let s2 = lit(&mut arena, i + 100);
        let t1 = arena.tuple([s1, s2]);
        let t2 = arena.tuple([s2, s1]);
        let u = arena.union([t1, t2]);
        let arr = arena.array(u);
        let rhs = arena.union([ka, kb, kc, kd, arr]);
        big_key = arena.inter([big_key, rhs]);
    }
    let out = classify_lookup(&mut arena, closed, big_key);
    assert_ne!(
        out,
        LookupOutcome::AlwaysMiss,
        "key_ty containing #a must never be dropped"
    );

    let dag = build_alternating_dag(&mut arena, closed, 32);
    let dag_out = classify_lookup(&mut arena, dag, ka);
    assert_ne!(dag_out, LookupOutcome::Total(never));

    let m = arena.map(int_ty, str_ty);
    let m_dag = build_alternating_dag(&mut arena, m, 24);
    assert_ne!(
        classify_lookup(&mut arena, m_dag, int_ty),
        LookupOutcome::AlwaysMiss
    );
}

#[test]
fn t3_record_ops_intersected_union_batch_update_and_dag_memo() -> TestRes {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let a = interner.intern("a");
    let z = interner.intern("z");
    let mut arena = TypeArena::new();
    let (int_ty, str_ty, bool_ty, f64_ty, never) = (
        arena.int_ty,
        arena.str_ty,
        arena.bool_ty,
        arena.f64_ty,
        arena.never,
    );

    let one = lit(&mut arena, 1);
    let two = lit(&mut arena, 2);
    let r1 = arena.record([(x, int_ty), (a, one)]);
    let r2 = arena.record([(x, int_ty), (a, two)]);
    let union_r = arena.union([r1, r2]);
    let ry = arena.record([(y, str_ty)]);
    let inter_r = arena.inter([union_r, ry]);

    let updated_ty = record_with_fields(&mut arena, inter_r, &[(x, bool_ty), (y, f64_ty)])
        .ok_or("expected Some for valid intersected union record batch update")?;
    assert_ne!(updated_ty, never);
    assert_eq!(record_field_type(&mut arena, updated_ty, x), Some(bool_ty));
    assert_eq!(record_field_type(&mut arena, updated_ty, y), Some(f64_ty));
    let one_or_two = arena.union([one, two]);
    let got_a = record_field_type(&mut arena, updated_ty, a).ok_or("missing field a")?;
    assert!(
        is_equiv(&arena, got_a, one_or_two)?,
        "field `a: 1 | 2` must be preserved across batch update"
    );

    assert_eq!(
        record_with_fields(&mut arena, inter_r, &[(x, bool_ty), (z, int_ty)]),
        None
    );

    let asym_l = arena.record([(x, int_ty), (y, bool_ty)]);
    let asym_r = arena.record([(x, int_ty)]);
    let asym_u = arena.union([asym_l, asym_r]);
    let r_yb = arena.record([(y, bool_ty)]);
    let asym_i = arena.inter([asym_u, r_yb]);
    let asym_upd = record_with_field(&mut arena, asym_i, y, str_ty)
        .ok_or("expected asymmetric open-record intersection update to succeed")?;
    assert_eq!(record_field_type(&mut arena, asym_upd, y), Some(str_ty));
    assert_eq!(record_field_type(&mut arena, asym_upd, x), Some(int_ty));

    let closed_x = arena.closed_record([(x, int_ty)]);
    assert_eq!(record_with_field(&mut arena, closed_x, z, str_ty), None);

    // Real diamond Union/Inter DAG (depth 20 -> >1M paths without memo!) so every
    // shared sub-node hits `memo.get(&id)` in record_field_type, record_fields, and record_with_fields!
    let base = arena.record([(x, int_ty), (y, str_ty)]);
    let mut dag = base;
    for i in 0..20 {
        let la = lit(&mut arena, i * 2);
        let lb = lit(&mut arena, i * 2 + 1);
        let ra = arena.record([(x, int_ty), (y, str_ty), (z, la)]);
        let rb = arena.record([(x, int_ty), (y, str_ty), (z, lb)]);
        let u1 = arena.union([dag, ra]);
        let u2 = arena.union([dag, rb]);
        dag = arena.inter([u1, u2]);
    }
    assert_eq!(record_field_type(&mut arena, dag, x), Some(int_ty));
    assert!(record_fields(&mut arena, dag).is_some());
    assert!(record_with_field(&mut arena, dag, x, bool_ty).is_some());

    // Exercise post-precheck `enter_with_node` branches inside `Inter([Union(...), rec])`:
    // 1. `Inter([Union([r_xy, int_ty]), r_xy])` passes guaranteed-field precheck, then hits
    //    `_ => vals.push(None)` and `FinishUnion` `None => ok = false`!
    let r_xy = arena.record([(x, int_ty), (y, bool_ty)]);
    let u_mixed = arena.union([r_xy, int_ty]);
    assert_eq!(record_with_field(&mut arena, u_mixed, x, str_ty), None);
    let i_mixed_u = arena.inter([u_mixed, r_xy]);
    assert!(record_with_field(&mut arena, i_mixed_u, x, str_ty).is_some());

    // 2. Closed record arms inside `Inter([Union([closed, r_xy]), rec])` hit both
    //    `Ordering::Greater` (`!rec.open`) and trailing `j < sorted_updates.len()` (`!rec.open`)!
    let closed_y_only = arena.closed_record([(y, bool_ty)]);
    let closed_x_only = arena.closed_record([(x, int_ty)]);
    let rx_only = arena.record([(x, int_ty)]);
    let ry_only = arena.record([(y, bool_ty)]);
    let u_cy_rxy = arena.union([closed_y_only, r_xy]);
    let i_cy = arena.inter([u_cy_rxy, rx_only]);
    assert!(record_with_field(&mut arena, i_cy, x, str_ty).is_some());
    let u_cx_rxy = arena.union([closed_x_only, r_xy]);
    let i_cx = arena.inter([u_cx_rxy, ry_only]);
    assert!(record_with_field(&mut arena, i_cx, y, str_ty).is_some());

    let diff_rec = arena.diff(r_xy, closed_x_only);
    assert!(record_with_field(&mut arena, diff_rec, x, str_ty).is_some());
    Ok(())
}

#[test]
fn t3_record_ops_narrowed_union_inter_closed_and_edge_cases() -> TestRes {
    let mut arena = TypeArena::new();
    let (x, y, z) = (
        zed_intern::SymId(1),
        zed_intern::SymId(2),
        zed_intern::SymId(3),
    );
    let (it, bt, st) = (arena.int_ty, arena.bool_ty, arena.str_ty);
    let (rx, ry) = (arena.record([(x, it)]), arena.record([(y, bt)]));
    let r_xy = arena.record([(x, it), (y, it)]);
    let r_xz = arena.record([(x, it), (z, bt)]);
    let zero = arena.int_singleton(Int::zero());
    let one = arena.int_singleton(Int::one());
    let r0 = arena.record([(x, zero)]);
    let neg_x0 = arena.neg(r0);
    let union_r = arena.union([r_xy, r_xz]);
    let narrowed = arena.inter([union_r, neg_x0]);
    let upd = record_with_fields(&mut arena, narrowed, &[(x, one)]);
    assert_eq!(
        upd.and_then(|t| record_field_type(&mut arena, t, x)),
        Some(one)
    );
    assert_eq!(
        record_fields(&mut arena, narrowed).map(|v| v.len()),
        Some(1)
    );
    assert_eq!(record_with_fields(&mut arena, r_xy, &[]), Some(r_xy));
    assert_eq!(
        record_with_fields(&mut arena, r_xy, &[(x, one), (z, bt)]),
        None
    );
    let inter_direct = arena.inter([rx, ry]);
    let bi = record_with_fields(&mut arena, inter_direct, &[(x, one), (y, bt)]);
    assert_eq!(
        bi.and_then(|t| record_field_type(&mut arena, t, x)),
        Some(one)
    );
    assert_eq!(
        bi.and_then(|t| record_field_type(&mut arena, t, y)),
        Some(bt)
    );
    let r_a = arena.record([(x, it), (y, bt)]);
    let r_b = arena.record([(x, one), (z, st)]);
    let ua = arena.union([r_a, r_xy]);
    let ub = arena.union([r_b, r_xz]);
    let i_ab = arena.inter([ua, ub]);
    let i_ba = arena.inter([ub, ua]);
    assert!(record_fields(&mut arena, i_ab).is_some());
    assert!(record_fields(&mut arena, i_ba).is_some());
    let closed_x = arena.closed_record([(x, it)]);
    let closed_xy = arena.closed_record([(x, it), (y, bt)]);
    assert_eq!(arena.inter([closed_x, r_b]), arena.never);
    let i_c = arena.inter([closed_xy, rx]);
    assert!(record_fields(&mut arena, i_c).is_some());
    let closed_upd = record_with_fields(&mut arena, closed_xy, &[(x, st)]).ok_or("closed_upd")?;
    assert_eq!(record_field_type(&mut arena, closed_upd, x), Some(st));
    assert!(matches!(
        arena.get(closed_upd),
        Some(TypeNode::Record(r)) if !r.open
    ));
    let u_yx = arena.union([ry, r_xy]);
    assert_eq!(record_fields(&mut arena, u_yx).map(|v| v.len()), Some(1));
    let ny = arena.neg(ry);
    let only_neg = arena.inter([neg_x0, ny]);
    assert_eq!(record_with_fields(&mut arena, only_neg, &[(x, one)]), None);
    let ax = arena.atom(x);
    let u_ax = arena.union([ax]);
    assert_eq!(record_with_fields(&mut arena, u_ax, &[(x, one)]), None);
    let u_mix = arena.union([r_xy, it]);
    assert_eq!(record_fields(&mut arena, u_mix), None);
    let i_mix = arena.inter([it, neg_x0]);
    assert_eq!(record_field_type(&mut arena, i_mix, x), None);

    // Recursive record (`mu X. { x: int, y: X }`) unfolds transparently!
    let var0 = arena.mu_var(0);
    let mu_body = arena.record([(x, it), (y, var0)]);
    let mu_rec = arena.mu(None, mu_body)?;
    assert_eq!(record_field_type(&mut arena, mu_rec, x), Some(it));
    assert_eq!(record_field_type(&mut arena, mu_rec, y), Some(mu_rec));
    assert!(record_fields(&mut arena, mu_rec).is_some());
    let mu_upd = record_with_field(&mut arena, mu_rec, x, st).ok_or("mu_upd")?;
    assert_eq!(record_field_type(&mut arena, mu_upd, x), Some(st));

    let mut a2 = TypeArena::new();
    let (it2, bt2) = (a2.int_ty, a2.bool_ty);
    let ry_first = a2.record([(y, bt2)]);
    let cy_first = a2.closed_record([(y, bt2)]);
    let rxy_first = a2.record([(x, it2), (y, bt2)]);
    let rx_after = a2.record([(x, it2)]);
    assert_eq!(a2.inter([ry_first, rxy_first]), rxy_first);
    assert_eq!(a2.inter([cy_first, rxy_first]), a2.never);
    assert_eq!(a2.inter([rxy_first, rx_after]), rxy_first);
    Ok(())
}

#[test]
fn t4_union_project_dag_memo_and_compound_witness_dedup() -> TestRes {
    let mut interner = Interner::new();
    let tag = interner.intern("ok");
    let f = interner.intern("f");
    let mut arena = TypeArena::new();
    let (int_ty, str_ty, bool_ty, f64_ty) =
        (arena.int_ty, arena.str_ty, arena.bool_ty, arena.f64_ty);

    let tup = arena.tuple([int_ty, str_ty]);
    let tup_dag = build_alternating_dag(&mut arena, tup, 32);
    assert_eq!(project_tuple_elem(&mut arena, tup_dag, 2, 0), int_ty);
    assert_eq!(project_tuple_elem(&mut arena, tup_dag, 2, 1), str_ty);

    let ap = arena.atom_payload(tag, bool_ty);
    let ap_dag = build_alternating_dag(&mut arena, ap, 32);
    assert_eq!(project_atom_payload(&mut arena, ap_dag, tag), bool_ty);

    let rec = arena.record([(f, f64_ty)]);
    let rec_dag = build_alternating_dag(&mut arena, rec, 32);
    assert_eq!(project_record_field(&mut arena, rec_dag, f), f64_ty);

    let mut elems = Vec::new();
    for i in 0..64 {
        let a_ty = lit(&mut arena, i % 8);
        let b_ty = lit(&mut arena, i % 4);
        elems.push(arena.tuple([a_ty, b_ty]));
    }
    let big_u = arena.union(elems);
    let z = lit(&mut arena, 0);
    let covered = arena.tuple([z, z]);
    let resid = arena.diff(big_u, covered);
    let w = find_witness(&mut arena, &interner, resid)?;
    assert!(w.is_some());
    Ok(())
}

#[test]
fn t5_mu_carrier_validate_and_fold_eligibility_dag_memo() -> TestRes {
    let mut arena = TypeArena::new();
    let (int_ty, any) = (arena.int_ty, arena.any);

    let var0 = arena.mu_var(0);
    let leaf = arena.tuple([int_ty, var0]);
    let any_tup2 = arena.tuple([any, any]);
    let mut body = leaf;
    for i in 0..32 {
        let li = lit(&mut arena, i);
        let other = arena.tuple([li, var0]);
        body = if i % 2 == 0 {
            arena.union([body, other])
        } else {
            arena.inter([body, any_tup2])
        };
    }
    let nil = arena.tuple([]);
    let inhabited_body = arena.union([nil, body]);
    validate_mu(&arena, inhabited_body)?;
    let mu_dag = arena.mu(None, inhabited_body)?;
    // `Inter` prevents fold eligibility, while DAG carrier computation + validation succeed in O(V).
    assert!(!is_fold_eligible(&arena, mu_dag));

    let mut chain = arena.mu_var(0);
    for _ in 0..500 {
        chain = arena.tuple([int_ty, chain]);
    }
    let deep_body = arena.union([nil, chain]);
    validate_mu(&arena, deep_body)?;
    let deep_mu = arena.mu(None, deep_body)?;
    assert!(is_fold_eligible(&arena, deep_mu));

    let outer_ref = arena.mu_var(1);
    let inner_var0 = arena.mu_var(0);
    let inner_pair = arena.tuple([outer_ref, inner_var0]);
    let inner_body = arena.union([nil, inner_pair]);
    let inner_mu = arena.mu(None, inner_body)?;
    let outer_body = arena.union([nil, inner_mu]);
    validate_mu(&arena, outer_body)?;
    let outer_mu = arena.mu(None, outer_body)?;
    assert!(is_fold_eligible(&arena, outer_mu));

    // Open Mu containing `MuVar(2)` (`free_depth == 3 > max_depth + 1`) inside a `Set`,
    // nested `Mu`, shared tuple DAG, and both positive & negative bound-var reachability:
    // exercises EVERY branch of `reaches_bound_var_memo` in `mu_analysis.rs`!
    let v2 = arena.mu_var(2);
    let v3 = arena.mu_var(3);
    let v0 = arena.mu_var(0);
    let pos_rec_arm = arena.tuple([int_ty, v0]);
    let shared_free = arena.tuple([int_ty, v2]);
    let nested_pair = arena.tuple([v3, v0]);
    let nested_mu_body = arena.union([nil, nested_pair]);
    let nested_mu_open = arena.mu(None, nested_mu_body)?;
    let pair_no_hit = arena.tuple([shared_free, shared_free]);
    let set_no_hit = arena.set(pair_no_hit);
    let pair_sets = arena.tuple([set_no_hit, set_no_hit]);
    let body_no_hit = arena.union([nil, pos_rec_arm, pair_sets]);
    let mu_no_hit = arena.mu(None, body_no_hit)?;
    assert!(is_fold_eligible(&arena, mu_no_hit));

    // Now include `MuVar(0)` alongside `MuVar(2)` and `nested_mu_open` inside a `Set`:
    // `free_depth == 3 > 1` forces full traversal, hitting `fd <= d + 1`, `Mu`, `MuVar`, and returning false!
    let mixed_tup = arena.tuple([shared_free, nested_mu_open, v0]);
    let set_hit = arena.set(mixed_tup);
    let body_hit = arena.union([nil, pos_rec_arm, set_hit]);
    let mu_hit = arena.mu(None, body_hit)?;
    assert!(!is_fold_eligible(&arena, mu_hit));
    Ok(())
}

#[test]
fn t6_int_set_modulus_zero_singleton_and_disjoint_subspan_requery() -> TestRes {
    // Regression 1: modulus == 0 singleton congruence alongside FiniteSet([4])
    // MUST NOT double-count 4 and falsely declare [4, 5] empty!
    let pos = [dom_interval(4, 5)?];
    let cong4 = IntDomain::reduce(Interval::top(), Congruence::singleton(Int::from(4)), None)
        .ok_or("singleton cong 4")?;
    let fin4 = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::singleton(Int::from(4))),
    )
    .ok_or("fin 4")?;
    assert!(
        !int_diff_is_empty(&pos, &[cong4.clone(), fin4])?,
        "5 is uncovered: singleton modulus-0 congruence + finite set must not double-count 4"
    );

    let cong5 = IntDomain::reduce(Interval::top(), Congruence::singleton(Int::from(5)), None)
        .ok_or("singleton cong 5")?;
    assert!(int_diff_is_empty(&pos, &[cong4, cong5])?);

    // Regression 2: bounded coarser hits splitting [0, 9] leaving sub-span [4, 5],
    // covered by bounded finer congruences b3 & b4!
    let pos_big = [dom_interval(0, 9)?];
    let b1 = dom_interval(0, 3)?;
    let b2 = dom_interval(6, 9)?;
    let b3 = dom_bounded_cong(4, 5, 2, 0)?;
    let b4 = dom_bounded_cong(4, 5, 2, 1)?;
    assert!(int_diff_is_empty(
        &pos_big,
        &[b1.clone(), b2.clone(), b3.clone(), b4]
    )?);
    assert!(!int_diff_is_empty(&pos_big, &[b1, b2, b3])?);
    Ok(())
}

#[test]
fn t7_coll_rules_iterative_is_finite_collection_deep_nesting() {
    let mut interner = Interner::new();
    let tag = interner.intern("box");
    let mut arena = TypeArena::new();
    let (bool_ty, int_ty) = (arena.bool_ty, arena.int_ty);

    let base_arr = arena.array(bool_ty);
    let mut cur_fin = base_arr;
    for i in 0..400 {
        let ap = arena.atom_payload(tag, cur_fin);
        let extra = lit(&mut arena, i);
        let u = arena.union([ap, extra]);
        cur_fin = arena.diff(u, extra);
    }
    assert!(is_finite_collection(&arena, cur_fin));

    let base_inf_morph = arena.morphism(int_ty, bool_ty, false);
    let mut cur_inf = base_inf_morph;
    for i in 0..400 {
        let ap = arena.atom_payload(tag, cur_inf);
        let extra = lit(&mut arena, i);
        let u = arena.union([ap, extra]);
        cur_inf = arena.diff(u, extra);
    }
    assert!(!is_finite_collection(&arena, cur_inf));

    let finite_arr = arena.array(bool_ty);
    let fin_set = arena.set(bool_ty);
    let fin_map = arena.map(int_ty, bool_ty);
    let fin_range = arena.finite_range(int_ty);
    let fin_u = arena.union([finite_arr, fin_set, fin_map, fin_range]);
    assert!(is_finite_collection(&arena, fin_u));

    let inf_range = arena.range(int_ty);
    let mixed = arena.union([fin_u, inf_range]);
    assert!(!is_finite_collection(&arena, mixed));

    let stripped = arena.diff(mixed, inf_range);
    assert!(is_finite_collection(&arena, stripped));
}

#[test]
fn t8_arena_ops_emit_int_union_associative_coalescing() -> TestRes {
    let mut arena = TypeArena::new();

    let s05 = int_range(&mut arena, 0, 5);
    let s810 = int_range(&mut arena, 8, 10);
    let l6 = lit(&mut arena, 6);
    let l7 = lit(&mut arena, 7);
    let l_neg1 = lit(&mut arena, -1);
    let l_neg2 = lit(&mut arena, -2);

    let u_flat = arena.union([s05, l6, l7]);
    let u_step1 = arena.union([s05, l6]);
    let u_nested = arena.union([u_step1, l7]);
    let expected_07 = int_range(&mut arena, 0, 7);
    assert_eq!(u_flat, expected_07);
    assert_eq!(u_nested, expected_07);

    let u_left = arena.union([l_neg1, l_neg2, s05]);
    let expected_m25 = int_range(&mut arena, -2, 5);
    assert_eq!(u_left, expected_m25);

    let u_bridge = arena.union([s810, l7, s05, l6]);
    let expected_010 = int_range(&mut arena, 0, 10);
    assert_eq!(u_bridge, expected_010);

    let l100 = lit(&mut arena, 100);
    let l200 = lit(&mut arena, 200);
    let u_gap = arena.union([s05, l100, l200, l6]);
    let s06 = int_range(&mut arena, 0, 6);
    let expected_gap = arena.union([s06, l100, l200]);
    assert_eq!(u_gap, expected_gap);
    assert!(is_subtype(&arena, l100, u_gap)?);
    let l50 = lit(&mut arena, 50);
    assert!(!is_subtype(&arena, l50, u_gap)?);
    Ok(())
}
