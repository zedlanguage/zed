//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks, mathematical soundness
//! checks, canonical type hash identity proofs, and fail-closed negative
//! controls for `crates/zed-types` and `crates/zed-domains` lattice fast paths.

#![forbid(unsafe_code)]

use std::collections::hash_map::DefaultHasher;
use std::error::Error;
use std::hash::{Hash, Hasher};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh, keep,
};
use zed_domains::{Bound, Congruence, DomainProduct, FiniteSet, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::{DEFAULT_CRT_MAX_BITS, Int};
use zed_types::dnf::{FloatSet, IntSet};
use zed_types::int_set::IntSpan;
use zed_types::{TypeArena, TypeId, format_type, is_subtype};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn hash_of<T: Hash>(value: &T) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

fn log_report(report: &ScalingReport) {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
}

fn assert_linear(report: &ScalingReport) -> TestRes {
    log_report(report);
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    let cap = if cfg!(debug_assertions) {
        HARD_LIMIT_RATIO
    } else {
        PREFERRED_RATIO
    };
    assert!(
        report.work_ratio <= cap,
        "{} work_ratio {:.2}x exceeded cap {:.1}x",
        report.name,
        report.work_ratio,
        cap,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report.bytes_ratio.ok_or("expected bytes ratio")?;
    assert!(
        br <= PREFERRED_RATIO,
        "{} bytes_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        br,
        PREFERRED_RATIO,
    );
    Ok(())
}

#[test]
fn soundness_int_domain_subset_reduce_and_neg_match_oracle() -> TestRes {
    let sets: Vec<Vec<i64>> = vec![
        vec![0],
        vec![-10, -4, 2, 8, 14],
        vec![1, 2, 3, 4, 5, 6, 7],
        vec![-100, -50, 0, 50, 100],
        vec![3, 9, 15, 21, 27],
    ];
    let intervals = [
        Interval::top(),
        Interval::from_i64(-10, 20),
        Interval::from_i64(2, 14),
        Interval::from_i64(2, 2),
        Interval::from_i64(500, 600),
    ];
    let congs = [
        Congruence::top(),
        Congruence::new(Int::from(2), Int::from(0)),
        Congruence::new(Int::from(3), Int::from(0)),
        Congruence::new(Int::from(6), Int::from(2)),
        Congruence::singleton(Int::from(2)),
    ];

    for raw in &sets {
        let fs = FiniteSet::from_elements(raw.iter().copied().map(Int::from));
        let dom = IntDomain::reduce(Interval::top(), Congruence::top(), Some(fs.clone()))
            .ok_or("non-empty finite set reduced to None")?;

        // Negation fast path matches sorting oracle.
        let neg_dom = dom.neg();
        let oracle_neg = FiniteSet::from_elements(raw.iter().map(|&x| Int::from(-x)));
        assert_eq!(neg_dom.finite_set(), Some(&oracle_neg));

        for iv in &intervals {
            for cg in &congs {
                // Compare reduced finite domain against elementwise oracle.
                let reduced = IntDomain::reduce(iv.clone(), cg.clone(), Some(fs.clone()));
                let expected_elems: Vec<Int> = raw
                    .iter()
                    .copied()
                    .map(Int::from)
                    .filter(|x| iv.contains(x) && cg.contains(x))
                    .collect();
                match (&reduced, expected_elems.is_empty()) {
                    (None, true) => {}
                    (Some(got), false) => {
                        let expected_fs = FiniteSet::from_vec(expected_elems);
                        assert_eq!(got.finite_set(), Some(&expected_fs));
                        for x in expected_fs.iter() {
                            assert!(got.contains(x));
                            assert!(got.interval().contains(x));
                            assert!(got.congruence().contains(x));
                        }
                    }
                    _ => return Err("reduce mismatch vs elementwise oracle".into()),
                }

                // Compare O(1) `(Some(s1), None)` subset check against elementwise oracle.
                if let Some(target) = IntDomain::reduce(iv.clone(), cg.clone(), None)
                    && target.finite_set().is_none()
                {
                    let oracle = raw.iter().all(|&x| target.contains(&Int::from(x)));
                    assert_eq!(dom.is_subset_of(&target), oracle);
                }
            }
        }
    }
    Ok(())
}

#[test]
fn soundness_congruence_and_domain_product_fast_paths() -> TestRes {
    let top = Congruence::top();
    let even = Congruence::new(Int::from(2), Int::from(0));
    let mod6_2 = Congruence::new(Int::from(6), Int::from(2));
    let single = Congruence::singleton(Int::from(8));
    let wide = Congruence::new(Int::pow2(20), Int::from(5));

    assert!(top.contains(&Int::from(123_456)));
    assert!(even.is_subset_of(&even));
    assert!(mod6_2.is_subset_of(&even));
    assert_eq!(top.join(&even), top);
    assert_eq!(even.join(&top), top);
    assert_eq!(even.join(&even), even);
    assert_eq!(top.add(&even), top);
    assert_eq!(even.add(&top), top);

    assert_eq!(top.meet(&even, DEFAULT_CRT_MAX_BITS)?, Some(even.clone()));
    assert_eq!(even.meet(&top, DEFAULT_CRT_MAX_BITS)?, Some(even.clone()));
    assert_eq!(even.meet(&even, DEFAULT_CRT_MAX_BITS)?, Some(even.clone()));
    assert_eq!(single.meet(&even, DEFAULT_CRT_MAX_BITS)?, Some(single));
    // Overflow refusal must remain identical when `max_bits` is too small.
    assert!(top.meet(&top, 0).is_err());
    assert!(top.meet(&wide, 8).is_err());
    assert!(wide.meet(&top, 8).is_err());
    assert!(wide.meet(&wide, 8).is_err());

    // DomainProduct::reduce top fast path preserves singleton congruence tightening.
    let dp_single = DomainProduct::reduce(Interval::from_i64(7, 7), Congruence::top());
    assert_eq!(dp_single.interval, Interval::from_i64(7, 7));
    assert_eq!(dp_single.congruence, Congruence::singleton(Int::from(7)));
    let dp_range = DomainProduct::reduce(Interval::from_i64(1, 9), Congruence::top());
    assert_eq!(dp_range.interval, Interval::from_i64(1, 9));
    assert_eq!(dp_range.congruence, Congruence::top());
    Ok(())
}

#[test]
fn soundness_float_and_int_set_linear_union_and_canonical_hashes() -> TestRes {
    let a_ranges = vec![(0u64, 5), (10, 12), (20, 30), (100, 105)];
    let b_ranges = vec![(4u64, 9), (13, 15), (25, 28), (200, 210)];
    let fa = FloatSet {
        ranges: a_ranges.clone(),
        may_nan: false,
    };
    let fb = FloatSet {
        ranges: b_ranges.clone(),
        may_nan: true,
    };
    let merged = fa.clone().union(fb.clone());
    assert_eq!(
        merged,
        FloatSet {
            ranges: vec![(0, 15), (20, 30), (100, 105), (200, 210)],
            may_nan: true,
        }
    );
    assert_eq!(FloatSet::empty().union(fb.clone()), fb);
    assert_eq!(fa.clone().union(FloatSet::empty()), fa);

    let span = |lo: i64, hi: i64| IntSpan {
        lo: Bound::Finite(Int::from(lo)),
        hi: Bound::Finite(Int::from(hi)),
    };
    let ia = IntSet::Pure(vec![span(0, 5), span(10, 12), span(20, 30)]);
    let ib = IntSet::Pure(vec![span(6, 9), span(12, 15), span(40, 50)]);
    let im = ia.clone().union(ib.clone());
    match im {
        IntSet::Pure(spans) => {
            assert_eq!(spans, vec![span(0, 15), span(20, 30), span(40, 50)]);
        }
        IntSet::General(_) => return Err("expected pure IntSet".into()),
    }
    assert!(matches!(IntSet::empty().union(ib), IntSet::Pure(ref v) if v.len() == 3));
    assert!(matches!(ia.union(IntSet::empty()), IntSet::Pure(ref v) if v.len() == 3));

    // Canonical TypeId, print, and hash identity for Union, Inter, and BiMap.
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let atoms: Vec<TypeId> = (0..16)
        .map(|i| arena.atom(interner.intern(&format!("t{i}"))))
        .collect();
    let u_fwd = arena.union(atoms.iter().copied());
    let u_rev = arena.union(atoms.iter().rev().copied());
    assert_eq!(u_fwd, u_rev);
    assert_eq!(hash_of(&u_fwd), hash_of(&u_rev));
    assert_eq!(
        format_type(&arena, &interner, u_fwd),
        format_type(&arena, &interner, u_rev),
    );
    for &a in &atoms {
        assert!(is_subtype(&arena, a, u_fwd)?);
    }

    let k = arena.int_interval(Interval::from_i64(0, 10));
    let v = arena.int_interval(Interval::from_i64(100, 110));
    let bm_tot = arena.bimap(k, v, true);
    let bm_par = arena.bimap(k, v, false);
    assert!(is_subtype(&arena, bm_tot, bm_par)?);
    assert!(!is_subtype(&arena, bm_par, bm_tot)?);

    // PureIntCoverIndex zero-alloc stack DFS via interval union coverage.
    let cov_arms: Vec<TypeId> = (0..32)
        .map(|i| arena.int_interval(Interval::from_i64(i * 10, i * 10 + 12)))
        .collect();
    let cov_union = arena.union(cov_arms);
    let probe_in = arena.int_interval(Interval::from_i64(5, 315));
    let probe_out = arena.int_interval(Interval::from_i64(5, 350));
    assert!(is_subtype(&arena, probe_in, cov_union)?);
    assert!(!is_subtype(&arena, probe_out, cov_union)?);
    Ok(())
}

#[test]
fn pmu_int_domain_finite_subset_of_interval_o1_zero_alloc() -> TestRes {
    let report = check_scaling(
        "pmu_int_domain_finite_subset_o1",
        256,
        RUNS,
        |n| {
            let elems: Vec<Int> = (0..n).map(|i| Int::from((i as i64) * 2)).collect();
            let fs = FiniteSet::from_vec(elems);
            let sub = IntDomain::reduce(Interval::top(), Congruence::top(), Some(fs))
                .unwrap_or_else(IntDomain::top);
            let sup = IntDomain::reduce(
                Interval::from_i64(0, (n as i64) * 4),
                Congruence::new(Int::from(2), Int::from(0)),
                None,
            )
            .unwrap_or_else(IntDomain::top);
            (sub, sup)
        },
        |(sub, sup)| {
            let mut acc = 0u64;
            for _ in 0..2048 {
                acc = acc.wrapping_add(u64::from(sub.is_subset_of(sup)));
            }
            black_box(acc)
        },
    )?;
    log_report(&report);
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_subtype_union_inter_bimap_ologn_zero_alloc() -> TestRes {
    let report = check_scaling(
        "pmu_subtype_union_inter_bimap_zero_alloc",
        64,
        RUNS,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let atoms: Vec<TypeId> = (0..n)
                .map(|i| arena.atom(interner.intern(&format!("u{i}"))))
                .collect();
            let union_ty = arena.union(atoms.iter().copied());
            let target = atoms[n / 2];
            let k = arena.int_interval(Interval::from_i64(0, n as i64));
            let v = arena.int_interval(Interval::from_i64(10_000, 10_000 + n as i64));
            let bm_tot = arena.bimap(k, v, true);
            let bm_par = arena.bimap(k, v, false);
            let inter_ty = arena.inter([bm_tot, bm_par]);
            (arena, target, union_ty, inter_ty, bm_tot, bm_par)
        },
        |(arena, target, union_ty, inter_ty, bm_tot, bm_par)| {
            let mut acc = 0u64;
            for _ in 0..1024 {
                let a = is_subtype(arena, *target, *union_ty).unwrap_or(false);
                let b = is_subtype(arena, *inter_ty, *bm_par).unwrap_or(false);
                let c = is_subtype(arena, *bm_tot, *bm_par).unwrap_or(false);
                acc = acc
                    .wrapping_add(u64::from(a))
                    .wrapping_add(u64::from(b))
                    .wrapping_add(u64::from(c));
            }
            black_box(acc)
        },
    )?;
    log_report(&report);
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_float_and_int_set_union_scales_linearly() -> TestRes {
    let report = check_scaling_fresh(
        "pmu_float_and_int_set_union_linear",
        256,
        RUNS,
        |n| {
            let fa = FloatSet {
                ranges: (0..n)
                    .map(|i| ((i as u64) * 10, (i as u64) * 10 + 3))
                    .collect(),
                may_nan: false,
            };
            let fb = FloatSet {
                ranges: (0..n)
                    .map(|i| ((i as u64) * 10 + 5, (i as u64) * 10 + 8))
                    .collect(),
                may_nan: true,
            };
            let ia = IntSet::Pure(
                (0..n)
                    .map(|i| IntSpan {
                        lo: Bound::Finite(Int::from((i as i64) * 10)),
                        hi: Bound::Finite(Int::from((i as i64) * 10 + 3)),
                    })
                    .collect(),
            );
            let ib = IntSet::Pure(
                (0..n)
                    .map(|i| IntSpan {
                        lo: Bound::Finite(Int::from((i as i64) * 10 + 5)),
                        hi: Bound::Finite(Int::from((i as i64) * 10 + 8)),
                    })
                    .collect(),
            );
            (fa, fb, ia, ib)
        },
        |(fa, fb, ia, ib)| {
            let fm = fa.union(fb);
            let im = ia.union(ib);
            let n_int = match &im {
                IntSet::Pure(v) => v.len(),
                IntSet::General(c) => c.len(),
            };
            keep(&fm);
            keep(&im);
            black_box(fm.ranges.len() + n_int)
        },
    )?;
    assert_linear(&report)
}

#[test]
fn pmu_int_domain_reduce_and_neg_scales_linearly() -> TestRes {
    let report = check_scaling_fresh(
        "pmu_int_domain_reduce_and_neg_linear",
        256,
        RUNS,
        |n| {
            let elems: Vec<Int> = (0..n).map(|i| Int::from(i as i64)).collect();
            let fs = FiniteSet::from_vec(elems);
            let iv = Interval::from_i64((n as i64) / 8, (n as i64) * 7 / 8);
            (fs, iv)
        },
        |(fs, iv)| {
            let dom =
                IntDomain::reduce(iv, Congruence::top(), Some(fs)).unwrap_or_else(IntDomain::top);
            let neg = dom.neg();
            let len = neg.finite_set().map_or(0, FiniteSet::len);
            keep(&dom);
            keep(&neg);
            black_box(len)
        },
    )?;
    assert_linear(&report)
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_speed_pmu_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i as u64).wrapping_mul(j as u64)));
                }
            }
            keep(&acc);
            acc
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "neg_ctrl_speed_pmu_unexpected_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            let sum: u64 = v.iter().copied().sum();
            keep(&v);
            black_box(sum)
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero = check_scaling(
        "neg_ctrl_speed_pmu_zero_alloc_when_must_allocate",
        32,
        3,
        |n| n,
        |&n| black_box(n as u64),
    )?;
    assert!(zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}

#[test]
fn cov_closure_finite_set_and_payload_empty() -> Result<(), Box<dyn std::error::Error>> {
    let fs = zed_domains::FiniteSet::from_vec(vec![
        Int::from(1),
        Int::from(2),
        Int::from(3),
        Int::from(4),
    ]);
    let evens = fs.filter(|x| x == &Int::from(2) || x == &Int::from(4));
    assert_eq!(evens.len(), 2);

    let mut interner = zed_intern::Interner::new();
    let tag = interner.intern("tag_cov");
    let mut arena = TypeArena::new();
    let a_int = arena.atom_payload(tag, arena.unit);
    let a_bool = arena.atom_payload(tag, arena.bool_ty);
    let a_never = arena.atom_payload(tag, arena.never);
    let a_any = arena.atom_any_payload(tag);
    let a_or = arena.union(vec![a_int, a_bool]);
    let a_or_and_any = arena.inter(vec![a_or, a_any]);
    let a_neg_or = arena.neg(a_or);
    let a_any_diff_or = arena.inter(vec![a_any, a_neg_or]);
    assert!(zed_types::is_empty(&arena, a_never)?);
    assert!(!zed_types::is_empty(&arena, a_any)?);
    assert!(!zed_types::is_empty(&arena, a_or_and_any)?);
    assert!(!zed_types::is_empty(&arena, a_any_diff_or)?);
    assert!(is_subtype(&arena, a_never, a_or)?);
    assert!(is_subtype(&arena, a_or, a_any)?);
    Ok(())
}
