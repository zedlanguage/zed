//! Strict `O(n log n)` 1x-vs-8x scaling benchmarks for `S3-18`, `S3-25`,
//! `S3-26`, and `#448` optimizations in `zed-types` (verifying `<= 9.0x` on
//! BOTH `RetiredInstructions` and `CountingAllocator` heap bytes).

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_domains::{Congruence, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_types::int_set::int_diff_is_empty;
use zed_types::{
    MatchTracker, PatArena, PatNode, SubtypeChecker, TypeArena, atom_tags, format_type,
    normalize_dnf, without_atoms,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_scaling(report: &ScalingReport) {
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work ratio {:.2}x fell below linear minimum 4.0x",
        report.name,
        report.work_ratio
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} CountingAllocator must observe heap allocations",
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x ratio",
        report.name, PREFERRED_RATIO
    );
}

#[test]
fn zed_types_slice03_opt_scaling_suite() {
    // 1. S3-25 empty_tuple coordinate factoring: (int[0..=n-1], bool) <: (0, bool) | ... | (n-1, bool).
    let tuple_rep = check_scaling(
        "empty_tuple_deferred_factor_sort",
        256,
        3,
        |n| {
            let mut arena = TypeArena::new();
            let pos_iv = arena.int_interval(Interval::from_i64(0, (n as i64) - 1));
            let pos_tup = arena.tuple([pos_iv, arena.bool_ty]);
            let mut neg_parts = Vec::with_capacity(n);
            for i in 0..n {
                let s = arena.int_singleton(Int::from(i as i64));
                neg_parts.push(arena.tuple([s, arena.bool_ty]));
            }
            let neg_u = arena.union(neg_parts);
            (arena, pos_tup, neg_u)
        },
        |(arena, pos_tup, neg_u)| {
            let mut checker = SubtypeChecker::new(arena);
            assert!(checker.is_subtype(*pos_tup, *neg_u).unwrap());
            black_box(checker.is_empty(*pos_tup).unwrap())
        },
    )
    .unwrap();
    assert_scaling(&tuple_rep);

    // 2. S3-25 balanced pairwise DNF intersection on `n`-member compound intersections.
    let dnf_rep = check_scaling(
        "dnf_balanced_n_way_inter",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let mut parts = Vec::with_capacity(n);
            for i in 0..n {
                let f = interner.intern(&format!("f_{i}"));
                let rec = arena.record([(f, arena.int_ty)]);
                parts.push(rec);
            }
            let raw_inter = arena.intern(zed_types::TypeNode::Inter(parts.into_boxed_slice()));
            (arena, raw_inter)
        },
        |(arena, raw_inter)| {
            let dnf = normalize_dnf(arena, *raw_inter).unwrap();
            black_box(dnf)
        },
    )
    .unwrap();
    assert_scaling(&dnf_rep);

    // 3. S3-25 int_set indexed P-vs-N congruence difference.
    let int_rep = check_scaling(
        "int_set_indexed_p_vs_n_congruence_diff",
        256,
        3,
        |n| {
            let mut pos = Vec::with_capacity(n);
            let mut neg = Vec::with_capacity(n);
            let even = Congruence::new(Int::from(2), Int::zero());
            for i in 0..n {
                let lo = (i as i64) * 10;
                pos.push(
                    IntDomain::reduce(Interval::from_i64(lo, lo + 4), even.clone(), None).unwrap(),
                );
                neg.push(
                    IntDomain::reduce(Interval::from_i64(lo, lo + 6), even.clone(), None).unwrap(),
                );
            }
            (pos, neg)
        },
        |(pos, neg)| {
            let empty = int_diff_is_empty(pos, neg).unwrap();
            assert!(empty);
            black_box(empty)
        },
    )
    .unwrap();
    assert_scaling(&int_rep);

    // 4. union_tracker hash-indexed lookup across `n` rational-literal match arms
    //    (fresh arena per sample — zero `arena.clone()` inside the timed closure).
    let rat_rep = check_scaling_fresh(
        "union_tracker_rat_lit_arms",
        256,
        3,
        |n| {
            let arena = TypeArena::new();
            let mut pats = PatArena::new();
            let arm_pats: Vec<_> = (1..=n)
                .map(|i| {
                    let r = Rat::new(Int::from(i as i64), Int::from(3)).unwrap();
                    pats.alloc(PatNode::RatLit(r))
                })
                .collect();
            let scrut = arena.rat_ty;
            (arena, pats, scrut, arm_pats)
        },
        |(mut arena, pats, scrut, arm_pats)| {
            let mut tracker = MatchTracker::new(&mut arena, scrut).unwrap();
            let mut reachable = 0usize;
            for (idx, &pat) in arm_pats.iter().enumerate() {
                if tracker
                    .check_arm(&mut arena, &pats, idx, pat, false)
                    .unwrap()
                    .reachable
                {
                    reachable += 1;
                }
            }
            assert_eq!(reachable, arm_pats.len());
            black_box((arena, pats, arm_pats, tracker, reachable))
        },
    )
    .unwrap();
    assert_scaling(&rat_rep);

    // 5. S3-26 streaming cmp_doc_lex on depth-`n` nested union-of-tuples chain.
    let print_chain_rep = check_scaling(
        "print_deep_nested_union_chain",
        256,
        3,
        |n| {
            let interner = Interner::new();
            let mut arena = TypeArena::new();
            let mut cur = arena.int_singleton(Int::zero());
            for i in 1..=n {
                let k = arena.int_singleton(Int::from(i as i64));
                let left = arena.tuple([cur, k]);
                let right = arena.tuple([k, k]);
                cur = arena.union([left, right]);
            }
            (arena, interner, cur)
        },
        |(arena, interner, cur)| {
            let s = format_type(arena, interner, *cur);
            black_box(s)
        },
    )
    .unwrap();
    assert_scaling(&print_chain_rep);

    // 6. atoms repeated calls inside a growing size-`n` TypeArena (zero `arena.clone()` in closure).
    let atoms_rep = check_scaling_fresh(
        "atoms_repeated_calls_large_arena",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let mut queries = Vec::with_capacity(n);
            for i in 0..n {
                let sym = interner.intern(&format!("e_{i}"));
                let at = arena.atom(sym);
                let iv = arena.int_singleton(Int::from(i as i64));
                queries.push(arena.union([iv, at]));
            }
            (arena, queries)
        },
        |(mut arena, queries)| {
            let mut total_tags = 0usize;
            for &q in &queries {
                let stripped = without_atoms(&mut arena, q);
                total_tags += atom_tags(&arena, q).len();
                black_box(stripped);
            }
            assert_eq!(total_tags, queries.len());
            black_box((arena, queries, total_tags))
        },
    )
    .unwrap();
    assert_scaling(&atoms_rep);

    // 7. S3-09/S3-25 SweepCtx BTreeSet active set on wide span covered by `n` alternating
    //    disjoint partial-congruence blocks (even blocks 0/2 mod 4, odd blocks 0/2/4 mod 6).
    let sweep_rep = check_scaling(
        "int_set_partial_congruence_sweep_line",
        256,
        3,
        |n| {
            let pos = vec![
                IntDomain::reduce(
                    Interval::from_i64(0, (n as i64) * 20 - 1),
                    Congruence::new(Int::from(2), Int::zero()),
                    None,
                )
                .unwrap(),
            ];
            let mut neg = Vec::with_capacity(n * 5);
            for i in 0..n {
                let base = (i as i64) * 20;
                for r in [0i64, 2] {
                    neg.push(
                        IntDomain::reduce(
                            Interval::from_i64(base, base + 9),
                            Congruence::new(Int::from(4), Int::from(r)),
                            None,
                        )
                        .unwrap(),
                    );
                }
                for r in [0i64, 2, 4] {
                    neg.push(
                        IntDomain::reduce(
                            Interval::from_i64(base + 10, base + 19),
                            Congruence::new(Int::from(6), Int::from(r)),
                            None,
                        )
                        .unwrap(),
                    );
                }
            }
            (pos, neg)
        },
        |(pos, neg)| {
            let empty = int_diff_is_empty(pos, neg).unwrap();
            assert!(empty);
            black_box(empty)
        },
    )
    .unwrap();
    assert_scaling(&sweep_rep);

    // 8. dnf_scalar sorted interval sweep on n-interval A & n-interval B with congruences.
    let dnf_scalar_rep = check_scaling(
        "dnf_scalar_congruence_interval_sweep",
        256,
        3,
        |n| {
            let mut arena = TypeArena::new();
            let even = Congruence::new(Int::from(2), Int::zero());
            let mod3 = Congruence::new(Int::from(3), Int::zero());
            let mut parts_a = Vec::with_capacity(n);
            let mut parts_b = Vec::with_capacity(n);
            for i in 0..n {
                let lo = (i as i64) * 12;
                let da =
                    IntDomain::reduce(Interval::from_i64(lo, lo + 8), even.clone(), None).unwrap();
                let db = IntDomain::reduce(Interval::from_i64(lo + 2, lo + 10), mod3.clone(), None)
                    .unwrap();
                parts_a.push(arena.int_domain(da));
                parts_b.push(arena.int_domain(db));
            }
            let ua = arena.union(parts_a);
            let ub = arena.union(parts_b);
            let inter = arena.intern(zed_types::TypeNode::Inter(Box::new([ua, ub])));
            (arena, inter)
        },
        |(arena, inter)| {
            let dnf = normalize_dnf(arena, *inter).unwrap();
            black_box(dnf)
        },
    )
    .unwrap();
    assert_scaling(&dnf_scalar_rep);

    // 9. empty_map multi-morphism intersection & subtyping scaling.
    let empty_map_rep = check_scaling(
        "empty_map_multi_morphism_conj_sub",
        256,
        3,
        |n| {
            let mut arena = TypeArena::new();
            let mut conj_maps = Vec::with_capacity(n);
            for i in 0..n {
                let hi = (n as i64) * 2 + (i as i64);
                let dom = arena.int_interval(Interval::from_i64(0, hi));
                conj_maps.push(arena.map(dom, arena.int_ty));
            }
            let inter_maps = arena.inter(conj_maps);
            let tight_dom = arena.int_interval(Interval::from_i64(-1, (n as i64) * 2));
            let target = arena.map(tight_dom, arena.int_ty);
            (arena, inter_maps, target)
        },
        |(arena, inter_maps, target)| {
            let mut checker = SubtypeChecker::new(arena);
            let sub = checker.is_subtype(*inter_maps, *target).unwrap();
            assert!(sub);
            black_box(sub)
        },
    )
    .unwrap();
    assert_scaling(&empty_map_rep);

    // 10. MatchTracker with n reachable arms followed by n unreachable duplicate arms
    //     (verifying indexed covering-arm lookup stays O(n log n) with exact reporting).
    let unreach_rep = check_scaling_fresh(
        "match_tracker_many_unreachable_arms",
        256,
        3,
        |n| {
            let mut arena = TypeArena::new();
            let mut pats = PatArena::new();
            let scrut = arena.int_interval(Interval::from_i64(0, (n as i64) * 2));
            let mut arm_pats = Vec::with_capacity(n * 2);
            for i in 0..n {
                let ti = arena.int_singleton(Int::from(i as i64));
                arm_pats.push(pats.alloc(PatNode::Exact(ti)));
            }
            for i in 0..n {
                let ti = arena.int_singleton(Int::from(i as i64));
                arm_pats.push(pats.alloc(PatNode::Exact(ti)));
            }
            (arena, pats, scrut, arm_pats, n)
        },
        |(mut arena, pats, scrut, arm_pats, n)| {
            let mut tracker = MatchTracker::new(&mut arena, scrut).unwrap();
            for (idx, &pat) in arm_pats.iter().enumerate() {
                let out = tracker
                    .check_arm(&mut arena, &pats, idx, pat, false)
                    .unwrap();
                if idx < n {
                    assert!(out.reachable);
                } else {
                    assert!(!out.reachable);
                    assert_eq!(out.covering_arms, vec![idx - n]);
                }
            }
            black_box((arena, pats, arm_pats, tracker))
        },
    )
    .unwrap();
    assert_scaling(&unreach_rep);

    eprintln!(
        concat!(
            "ZED-TYPES OPT SCALING SUMMARY:\n",
            "  empty_tuple_deferred_factor_sort:      work={:.2}x ({:?}) bytes={:.2}x\n",
            "  dnf_balanced_n_way_inter:              work={:.2}x ({:?}) bytes={:.2}x\n",
            "  int_set_indexed_p_vs_n_congruence:     work={:.2}x ({:?}) bytes={:.2}x\n",
            "  union_tracker_rat_lit_arms:            work={:.2}x ({:?}) bytes={:.2}x\n",
            "  print_deep_nested_union_chain:         work={:.2}x ({:?}) bytes={:.2}x\n",
            "  atoms_repeated_calls_large_arena:      work={:.2}x ({:?}) bytes={:.2}x\n",
            "  int_set_partial_congruence_sweep_line: work={:.2}x ({:?}) bytes={:.2}x\n",
            "  dnf_scalar_congruence_interval_sweep:  work={:.2}x ({:?}) bytes={:.2}x\n",
            "  empty_map_multi_morphism_conj_sub:     work={:.2}x ({:?}) bytes={:.2}x\n",
            "  match_tracker_many_unreachable_arms:   work={:.2}x ({:?}) bytes={:.2}x",
        ),
        tuple_rep.work_ratio,
        tuple_rep.metric,
        tuple_rep.bytes_ratio.unwrap_or(0.0),
        dnf_rep.work_ratio,
        dnf_rep.metric,
        dnf_rep.bytes_ratio.unwrap_or(0.0),
        int_rep.work_ratio,
        int_rep.metric,
        int_rep.bytes_ratio.unwrap_or(0.0),
        rat_rep.work_ratio,
        rat_rep.metric,
        rat_rep.bytes_ratio.unwrap_or(0.0),
        print_chain_rep.work_ratio,
        print_chain_rep.metric,
        print_chain_rep.bytes_ratio.unwrap_or(0.0),
        atoms_rep.work_ratio,
        atoms_rep.metric,
        atoms_rep.bytes_ratio.unwrap_or(0.0),
        sweep_rep.work_ratio,
        sweep_rep.metric,
        sweep_rep.bytes_ratio.unwrap_or(0.0),
        dnf_scalar_rep.work_ratio,
        dnf_scalar_rep.metric,
        dnf_scalar_rep.bytes_ratio.unwrap_or(0.0),
        empty_map_rep.work_ratio,
        empty_map_rep.metric,
        empty_map_rep.bytes_ratio.unwrap_or(0.0),
        unreach_rep.work_ratio,
        unreach_rep.metric,
        unreach_rep.bytes_ratio.unwrap_or(0.0),
    );

    assert_quadratic_negative_control();
}

fn assert_quadratic_negative_control() {
    let res = check_scaling(
        "opt_quadratic_negative_control",
        128,
        2,
        |n| (0..n).map(|i| i as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control to fail WorkLimitExceeded, got {res:?}"
    );
}
