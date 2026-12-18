//! Core-0 Hardware-PMU scaling, heap-reduction, semantic equivalence, and
//! fail-closed negative-control suite for `zed-types` and `zed-domains` (§6.1).

#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, WorkMetric,
    black_box, check_scaling, check_scaling_allocating,
};
use zed_domains::{Bound, Congruence, FiniteSet, FloatInterval64, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_types::{
    Dnf, FloatDomain, FloatSet, IntSet, SubtypeChecker, TypeArena, TypeId, TypeNode,
    normalize_diff_dnf, normalize_dnf,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn iv_i64(lo: i64, hi: i64) -> Interval {
    Interval::closed(Bound::Finite(Int::from(lo)), Bound::Finite(Int::from(hi)))
}

fn int_dom_range(lo: i64, hi: i64) -> IntDomain {
    let dom = IntDomain::reduce(iv_i64(lo, hi), Congruence::top(), None);
    assert!(dom.is_some(), "non-empty range");
    dom.unwrap_or_else(IntDomain::top)
}

fn int_dom_finite(vals: impl IntoIterator<Item = i64>) -> IntDomain {
    let set = FiniteSet::from_elements(vals.into_iter().map(Int::from));
    let dom = IntDomain::reduce(Interval::top(), Congruence::top(), Some(set));
    assert!(dom.is_some(), "non-empty finite");
    dom.unwrap_or_else(IntDomain::top)
}

fn f64_dom(lo: f64, hi: f64, may_nan: bool) -> FloatDomain {
    FloatDomain::F64(FloatInterval64::closed(
        CanonF64::new(lo),
        CanonF64::new(hi),
        may_nan,
    ))
}

fn f64_set(lo: f64, hi: f64, may_nan: bool) -> FloatSet {
    let fd = f64_dom(lo, hi, may_nan);
    FloatSet {
        ranges: fd.key_range().into_iter().collect(),
        may_nan: fd.may_nan(),
    }
}

fn assert_pure_int_eq(a: &IntSet, b: &IntSet) {
    assert!(
        matches!((a, b), (IntSet::Pure(x), IntSet::Pure(y)) if x == y),
        "expected equal Pure IntSets"
    );
}

fn print_report(rep: &zed_benchkit::ScalingReport) {
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.metric
    );
}

#[test]
fn semantic_equivalence_domains_and_types_fast_paths() {
    // 1. FiniteSet identity, empty, disjoint, subset, and overlapping algebra.
    let empty: FiniteSet<Int> = FiniteSet::empty();
    let a = FiniteSet::from_elements([0, 2, 4, 6, 8].into_iter().map(Int::from));
    let b = FiniteSet::from_elements([10, 12, 14, 16].into_iter().map(Int::from));
    let c = FiniteSet::from_elements([4, 6, 8, 10].into_iter().map(Int::from));
    assert!(empty.is_subset_of(&a));
    assert!(!a.is_subset_of(&empty));
    assert!(a.is_subset_of(&a));
    assert!(!a.is_subset_of(&b));
    assert!(!b.is_subset_of(&a));
    assert_eq!(a.union(&empty), a);
    assert_eq!(empty.union(&a), a);
    assert_eq!(a.union(&a), a);
    assert_eq!(a.union(&b).len(), 9);
    assert_eq!(b.union(&a).len(), 9);
    assert_eq!(a.union(&c).len(), 6);
    assert!(a.intersect(&empty).is_empty());
    assert!(empty.intersect(&a).is_empty());
    assert!(a.intersect(&b).is_empty());
    assert!(b.intersect(&a).is_empty());
    assert_eq!(a.intersect(&a), a);
    assert_eq!(a.intersect(&c).len(), 3);
    assert!(empty.diff(&a).is_empty());
    assert_eq!(a.diff(&empty), a);
    assert_eq!(a.diff(&b), a);
    assert_eq!(b.diff(&a), b);
    assert!(a.diff(&a).is_empty());
    assert_eq!(a.diff(&c).len(), 2);

    // 2. Congruence join fast paths (identity, coprime, same residue, general).
    let c_even = Congruence::new(Int::from(2), Int::zero());
    let c_odd = Congruence::new(Int::from(2), Int::one());
    let c_mod3 = Congruence::new(Int::from(3), Int::from(2));
    let c_mod6_2 = Congruence::new(Int::from(6), Int::from(2));
    let c_mod4_2 = Congruence::new(Int::from(4), Int::from(2));
    assert_eq!(c_even.join(&c_even), c_even);
    assert_eq!(c_even.join(&c_odd), Congruence::top());
    assert_eq!(c_even.join(&c_mod3), Congruence::top());
    assert_eq!(c_mod6_2.join(&c_mod4_2), c_even);

    // 3. IntDomain join/meet fast paths (identity, top absorption, disjoint finite).
    let d1 = int_dom_finite([2, 4, 6]);
    let d2 = int_dom_finite([10, 12, 14]);
    let d3 = int_dom_finite([4, 6, 8]);
    let d_top = IntDomain::top();
    assert_eq!(d1.join(&d1), d1);
    assert_eq!(d1.join(&d_top), d_top);
    assert_eq!(d_top.join(&d1), d_top);
    assert_eq!(d1.meet(&d1, 256).expect("ok"), Some(d1.clone()));
    assert_eq!(d1.meet(&d2, 256).expect("ok"), None);
    let m13 = d1.meet(&d3, 256).expect("ok").expect("non-empty");
    assert_eq!(m13.finite_set().map(FiniteSet::len), Some(2));

    // 4. IntSet & FloatSet union/inter fast paths.
    let is1 = IntSet::from_domain(&int_dom_finite([0, 1, 2, 5, 6, 10]));
    let is2 = IntSet::from_domain(&int_dom_finite([2, 3, 4, 10, 11]));
    let is_u = is1.clone().union(is2.clone());
    assert_pure_int_eq(&IntSet::union_many([is1.clone(), is2.clone()]), &is_u);
    assert_pure_int_eq(&IntSet::union_many([is1.clone()]), &is1);
    let is_i = is1.inter(is2).expect("pure inter");
    assert!(!is_i.is_syntactically_empty());

    let fs1 = f64_set(0.0, 2.0, false);
    let fs2 = f64_set(5.0, 7.0, false);
    let fs3 = f64_set(1.0, 6.0, false);
    assert!(fs1.inter(&fs2).is_empty());
    assert_eq!(fs1.inter(&fs1), fs1);
    assert_eq!(fs1.clone().union(fs1.clone()), fs1);
    assert_eq!(fs1.clone().union(fs2.clone()).ranges.len(), 2);
    assert_eq!(fs2.clone().union(fs1.clone()).ranges.len(), 2);
    assert_eq!(fs1.clone().union(fs2.clone()).inter(&fs3).ranges.len(), 2);

    // 5. SubtypeChecker + DNF normalization equivalence on mixed types.
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let tag_ok = interner.intern("ok");
    let tag_err = interner.intern("err");
    let t_i1 = arena.int_domain(int_dom_range(0, 10));
    let t_i2 = arena.int_domain(int_dom_range(20, 30));
    let t_i_wide = arena.int_domain(int_dom_range(0, 40));
    let t_u = arena.union([t_i1, t_i2]);
    let t_f1 = arena.float(f64_dom(0.0, 1.0, false));
    let t_f2 = arena.float(f64_dom(2.0, 3.0, false));
    let t_ok = arena.atom_payload(tag_ok, t_i1);
    let t_err = arena.atom_payload(tag_err, t_i2);
    let mut checker = SubtypeChecker::new(&arena);
    assert!(checker.is_subtype(t_u, t_i_wide).expect("ok"));
    assert!(!checker.is_subtype(t_i_wide, t_u).expect("ok"));
    assert!(checker.is_disjoint(t_i1, t_i2).expect("ok"));
    assert!(!checker.is_disjoint(t_i1, t_i_wide).expect("ok"));
    assert!(checker.is_disjoint(t_f1, t_f2).expect("ok"));
    assert!(checker.is_disjoint(t_ok, t_err).expect("ok"));

    let d_leaf = normalize_dnf(&arena, t_i1).expect("dnf");
    let d_u = normalize_dnf(&arena, t_u).expect("dnf");
    let d_diff = normalize_diff_dnf(&arena, t_u, t_i1).expect("diff");
    assert_pure_int_eq(
        &d_leaf.union(normalize_dnf(&arena, t_i2).expect("dnf")).int,
        &d_u.int,
    );
    assert_pure_int_eq(&d_diff.int, &normalize_dnf(&arena, t_i2).expect("dnf").int);
    let d_inter =
        Dnf::inter_many([d_u, normalize_dnf(&arena, t_i_wide).expect("dnf")]).expect("ok");
    assert_pure_int_eq(&d_inter.int, &normalize_dnf(&arena, t_u).expect("dnf").int);
}

#[test]
fn types_domains_pmu_scaling_and_negative_controls() -> Result<(), Box<dyn std::error::Error>> {
    // 1. SubtypeChecker session batch: mixed subtype & disjoint queries (scratch reuse).
    let sub_rep = check_scaling_allocating(
        "subtype_checker_session_256_to_2048",
        256,
        5,
        |n| {
            let mut arena = TypeArena::new();
            let mut queries: Vec<(TypeId, TypeId)> = Vec::with_capacity(n);
            for i in 0..n as i64 {
                let lo = i * 10;
                let t1 = arena.int_domain(int_dom_range(lo, lo + 3));
                let t2 = arena.int_domain(int_dom_range(lo + 6, lo + 9));
                let tu = arena.union([t1, t2]);
                let tw = arena.int_domain(int_dom_range(lo, lo + 9));
                queries.push((tu, tw));
            }
            (arena, queries)
        },
        |(arena, queries)| {
            let mut checker = SubtypeChecker::new(arena);
            let mut ok = 0usize;
            for &(sub, sup) in queries {
                if checker.is_subtype(sub, sup).unwrap_or(false) {
                    ok += 1;
                }
            }
            black_box(ok)
        },
    )?;
    print_report(&sub_rep);
    assert_eq!(sub_rep.metric, WorkMetric::RetiredInstructions);
    sub_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    sub_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(sub_rep.work_ratio <= PREFERRED_RATIO);

    // 2. DNF normalization on shallow & union/diff types + Dnf::union / Dnf::inter_many.
    let dnf_rep = check_scaling_allocating(
        "dnf_normalize_shallow_and_union_256_to_2048",
        256,
        5,
        |n| {
            let mut arena = TypeArena::new();
            let mut pairs: Vec<(TypeId, TypeId, TypeId)> = Vec::with_capacity(n);
            for i in 0..n as i64 {
                let lo = i * 8;
                let a = arena.int_domain(int_dom_range(lo, lo + 2));
                let b = arena.int_domain(int_dom_range(lo + 5, lo + 7));
                let u = arena.union([a, b]);
                pairs.push((a, b, u));
            }
            (arena, pairs)
        },
        |(arena, pairs)| {
            let mut total = 0usize;
            for &(a, b, u) in pairs {
                let da = normalize_dnf(arena, a).expect("ok");
                let db = normalize_dnf(arena, b).expect("ok");
                let du = da.union(db);
                let dd = normalize_diff_dnf(arena, u, a).expect("ok");
                let di = Dnf::inter_many([du, dd]).expect("ok");
                if !di.int.is_syntactically_empty() {
                    total += 1;
                }
            }
            black_box(total)
        },
    )?;
    print_report(&dnf_rep);
    assert_eq!(dnf_rep.metric, WorkMetric::RetiredInstructions);
    dnf_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    dnf_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(dnf_rep.work_ratio <= PREFERRED_RATIO);

    // 3. IntSet from sorted FiniteSet + FloatSet union/inter merges.
    let scalar_rep = check_scaling_allocating(
        "intset_floatset_merge_inter_256_to_2048",
        256,
        5,
        |n| {
            let vals_a: Vec<i64> = (0..n as i64).map(|i| i * 2).collect();
            let vals_b: Vec<i64> = (0..n as i64).map(|i| i * 2 + 1).collect();
            let dom_a = int_dom_finite(vals_a);
            let dom_b = int_dom_finite(vals_b);
            let mut fsets = Vec::with_capacity(n);
            for i in 0..n {
                let base = (i as f64) * 10.0;
                let f1 = f64_set(base, base + 2.0, false);
                let f2 = f64_set(base + 4.0, base + 6.0, false);
                fsets.push((f1, f2));
            }
            (dom_a, dom_b, fsets)
        },
        |(dom_a, dom_b, fsets)| {
            let sa = IntSet::from_domain(dom_a);
            let sb = IntSet::from_domain(dom_b);
            let su = IntSet::union_many([sa, sb]);
            let mut hits = usize::from(!su.is_syntactically_empty());
            for (f1, f2) in fsets {
                let u = f1.clone().union(f2.clone());
                let empty_i = f1.inter(f2);
                hits += u.ranges.len() + empty_i.ranges.len();
            }
            black_box(hits)
        },
    )?;
    print_report(&scalar_rep);
    assert_eq!(scalar_rep.metric, WorkMetric::RetiredInstructions);
    scalar_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    scalar_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(scalar_rep.work_ratio <= PREFERRED_RATIO);

    // 4. Domains batch: Congruence::join (coprime + same residue) & IntDomain::join/meet.
    let dom_rep = check_scaling(
        "domains_congruence_intdomain_join_meet_512_to_4096",
        512,
        5,
        |n| {
            (0..n as i64)
                .map(|i| {
                    let c1 = Congruence::new(Int::from(3), Int::from(i % 3));
                    let c2 = Congruence::new(Int::from(5), Int::from(i % 5));
                    let c3 = Congruence::new(Int::from(6), Int::from(i % 6));
                    let d1 = int_dom_range(i * 4, i * 4 + 2);
                    let d2 = int_dom_range(i * 4 + 10, i * 4 + 12);
                    (c1, c2, c3, d1, d2)
                })
                .collect::<Vec<_>>()
        },
        |items| {
            let mut acc = 0usize;
            for (c1, c2, c3, d1, d2) in items {
                let jc1 = c1.join(c2);
                let jc2 = c1.join(c3);
                let jd = d1.join(d1);
                let md = d1.meet(d2, 256).ok().flatten();
                if jc1.is_top() && !jc2.modulus.is_negative() && md.is_none() && jd == *d1 {
                    acc += 1;
                }
            }
            black_box(acc)
        },
    )?;
    print_report(&dom_rep);
    assert_eq!(dom_rep.metric, WorkMetric::RetiredInstructions);
    dom_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    dom_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(dom_rep.work_ratio <= PREFERRED_RATIO);

    // 5. O(1) zero-alloc disjoint/subset fast paths on large n-element sets (1024 -> 8192).
    let o1_rep = check_scaling(
        "o1_disjoint_finiteset_and_subtype_1024_to_8192",
        1024,
        5,
        |n| {
            let a = FiniteSet::from_elements((0..n as i64).map(Int::from));
            let b = FiniteSet::from_elements((0..n as i64).map(|i| Int::from(i + 100_000)));
            let mut arena = TypeArena::new();
            let ta = arena.int_domain(
                IntDomain::reduce(Interval::top(), Congruence::top(), Some(a.clone()))
                    .expect("non-empty"),
            );
            let tb = arena.int_domain(
                IntDomain::reduce(Interval::top(), Congruence::top(), Some(b.clone()))
                    .expect("non-empty"),
            );
            (a, b, arena, ta, tb)
        },
        |(a, b, arena, ta, tb)| {
            let mut checker = SubtypeChecker::new(arena);
            let mut acc = 0usize;
            for _ in 0..256 {
                if !a.is_subset_of(b) && a.intersect(b).is_empty() {
                    acc += 1;
                }
                if checker.is_disjoint(*ta, *tb).unwrap_or(false) {
                    acc += 1;
                }
            }
            black_box(acc)
        },
    )?;
    print_report(&o1_rep);
    assert_eq!(o1_rep.metric, WorkMetric::RetiredInstructions);
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // 6. All 3 fail-closed negative controls (with LCG in neg_sub).
    // 6a. Quadratic O(n^2) must fail with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_rejected",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 6b. Sublinear O(log n) with LCG must fail Linear expectation (WorkBelowMinimum).
    let neg_sub = check_scaling(
        "neg_ctrl_sublinear_lcg_rejected",
        1024,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |arr| {
            let mut st = 0x9e37_79b9_7f4a_7c15u64;
            let mut hits = 0usize;
            for _ in 0..64 {
                st = st.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                let target = st % (arr.len() as u64);
                if arr.binary_search(&target).is_ok() {
                    hits += 1;
                }
            }
            black_box(hits)
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
        Err(BenchError::WorkBelowMinimum { .. })
    ));

    // 6c. BytesExpectation fail-closed controls (ExpectZero & MustAllocate).
    let neg_alloc = check_scaling(
        "neg_ctrl_expect_zero_rejected",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_zero = check_scaling(
        "neg_ctrl_must_allocate_rejected",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        neg_zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));

    Ok(())
}

#[test]
fn dnf_eval_shallow_and_edge_coverage() {
    let mut arena = TypeArena::new();
    let i0 = arena.int_interval(iv_i64(0, 10));
    let i1 = arena.int_interval(iv_i64(5, 15));
    let diff = normalize_diff_dnf(&arena, i0, i1);
    assert!(diff.is_ok());

    let bad = arena.mu_var(0);
    let u_bad_lhs = arena.intern(TypeNode::Union(Box::new([bad, arena.int_ty])));
    let u_bad_rhs = arena.intern(TypeNode::Union(Box::new([arena.int_ty, bad])));
    assert!(normalize_dnf(&arena, u_bad_lhs).is_err());
    assert!(normalize_dnf(&arena, u_bad_rhs).is_err());
    assert!(normalize_diff_dnf(&arena, bad, arena.int_ty).is_err());
    assert!(normalize_diff_dnf(&arena, arena.int_ty, bad).is_err());

    let missing = TypeId(999_999);
    let u_miss = arena.intern(TypeNode::Union(Box::new([
        missing,
        arena.int_ty,
        arena.bool_ty,
    ])));
    assert!(normalize_dnf(&arena, u_miss).is_ok());
    assert!(normalize_diff_dnf(&arena, u_miss, arena.bool_ty).is_ok());
}
