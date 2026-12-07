//! Strict `O(n log n)` 1x-vs-8x scaling tests for `zed-types` union narrowing,
//! `MatchTracker`, Maranget non-exponential `k`-tuple or-patterns, and witness
//! synthesis (`R2-02` `union-narrow`).
//!
//! All `Interner`, `TypeArena`, and `PatArena` fixtures are built outside the
//! measured window via [`check_scaling_fresh`].

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_domains::Interval;
use zed_intern::Interner;
use zed_num::Int;
use zed_types::{MatchTracker, PatArena, PatNode, TypeArena, format_witness, narrow_union_type};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_scaling(report: &ScalingReport) {
    eprintln!(
        "[scale] {}: work={:.2}x ({} -> {}), bytes={:?}",
        report.name, report.work_ratio, report.work_small, report.work_large, report.bytes_ratio
    );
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
fn union_narrow_o_n_log_n_scaling_suite() {
    // 1. k=64 vs 8k=512 nested tuple-of-or-patterns `((#zero|#one), ..., (#zero|#one))`:
    // proves O(k) checking + O(k) witness synthesis with zero setup inside timed closure.
    let or_tuple_rep = check_scaling_fresh(
        "nested_tuple_or_patterns_no_2_pow_k",
        64,
        3,
        |k| {
            let mut interner = Interner::new();
            let zero = interner.intern("zero");
            let one = interner.intern("one");
            let mut arena = TypeArena::new();
            let z_ty = arena.atom(zero);
            let o_ty = arena.atom(one);
            let bit = arena.union([z_ty, o_ty]);
            let scrut = arena.tuple(vec![bit; k]);

            let mut pats = PatArena::new();
            let mut full_elems = Vec::with_capacity(k);
            let mut or_nodes = Vec::with_capacity(k);
            for _ in 0..k {
                let pz = pats.alloc(PatNode::Atom {
                    name: zero,
                    payload: None,
                });
                let po = pats.alloc(PatNode::Atom {
                    name: one,
                    payload: None,
                });
                let por = pats.alloc(PatNode::Or(vec![pz, po]));
                or_nodes.push(por);
                full_elems.push(por);
            }
            let full_pat = pats.alloc(PatNode::Tuple(full_elems));
            let mut miss_elems = or_nodes[..k - 1].to_vec();
            miss_elems.push(pats.alloc(PatNode::Atom {
                name: zero,
                payload: None,
            }));
            let miss_pat = pats.alloc(PatNode::Tuple(miss_elems));
            (
                interner, arena, pats, bit, scrut, or_nodes, full_pat, miss_pat,
            )
        },
        |(interner, mut arena, pats, bit, scrut, or_nodes, full_pat, miss_pat)| {
            let mut tracker = MatchTracker::new(&mut arena, scrut).unwrap();
            let snap = tracker.snapshot(&mut arena);
            let arm = tracker
                .check_arm(&mut arena, &pats, 0, full_pat, false)
                .unwrap();
            assert!(arm.reachable);
            for &or_p in &or_nodes {
                assert!(
                    MatchTracker::check_or_alt_reachable(
                        &mut arena, &pats, &snap, full_pat, or_p, 0, bit
                    )
                    .unwrap()
                );
                assert!(
                    MatchTracker::check_or_alt_reachable(
                        &mut arena, &pats, &snap, full_pat, or_p, 1, bit
                    )
                    .unwrap()
                );
            }
            assert!(tracker.is_exhaustive(&mut arena).unwrap());

            let mut miss_tracker = MatchTracker::new(&mut arena, scrut).unwrap();
            assert!(
                miss_tracker
                    .check_arm(&mut arena, &pats, 0, miss_pat, false)
                    .unwrap()
                    .reachable
            );
            assert!(!miss_tracker.is_exhaustive(&mut arena).unwrap());
            let wits = miss_tracker
                .missing_witnesses(&mut arena, &interner, 1)
                .unwrap();
            let rendered = format_witness(&arena, &interner, &wits[0]);
            assert!(rendered.ends_with("#one)"));
            black_box((
                interner,
                arena,
                pats,
                or_nodes,
                tracker,
                miss_tracker,
                rendered,
            ))
        },
    )
    .unwrap();
    assert_scaling(&or_tuple_rep);

    // 2. n vs 8n arms over an n-variant atom union (fixture built outside timed closure).
    let atoms_rep = check_scaling_fresh(
        "match_tracker_n_atom_arms",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let mut pats = PatArena::new();
            let mut atoms = Vec::with_capacity(n);
            let mut arm_pats = Vec::with_capacity(n);
            for i in 0..n {
                let s = interner.intern(&format!("a{i}"));
                atoms.push(arena.atom(s));
                arm_pats.push(pats.alloc(PatNode::Atom {
                    name: s,
                    payload: None,
                }));
            }
            let scrut = arena.union(atoms);
            (arena, pats, scrut, arm_pats)
        },
        |(mut arena, pats, scrut, arm_pats)| {
            let mut tracker = MatchTracker::new(&mut arena, scrut).unwrap();
            for (i, &p) in arm_pats.iter().enumerate() {
                let out = tracker.check_arm(&mut arena, &pats, i, p, false).unwrap();
                assert!(out.reachable);
            }
            assert!(tracker.is_exhaustive(&mut arena).unwrap());
            black_box((arena, pats, arm_pats, tracker))
        },
    )
    .unwrap();
    assert_scaling(&atoms_rep);

    // 3. n vs 8n non-contiguous integer literal arms (`0, 2, 4, ..., 2n`, then `_`).
    let ints_rep = check_scaling_fresh(
        "match_tracker_n_noncontiguous_int_arms",
        512,
        3,
        |n| {
            let mut arena = TypeArena::new();
            let int_ty = arena.int_ty;
            let mut pats = PatArena::new();
            let mut arm_pats = Vec::with_capacity(n);
            for i in 0..n {
                let lit = arena.int_singleton(Int::from((i as i64) * 2));
                arm_pats.push(pats.alloc(PatNode::Exact(lit)));
            }
            let pwild = pats.alloc(PatNode::Wild);
            (arena, pats, int_ty, arm_pats, pwild)
        },
        |(mut arena, pats, int_ty, arm_pats, pwild)| {
            let mut tracker = MatchTracker::new(&mut arena, int_ty).unwrap();
            for (i, &p) in arm_pats.iter().enumerate() {
                assert!(
                    tracker
                        .check_arm(&mut arena, &pats, i, p, false)
                        .unwrap()
                        .reachable
                );
            }
            assert!(
                tracker
                    .check_arm(&mut arena, &pats, arm_pats.len(), pwild, false)
                    .unwrap()
                    .reachable
            );
            assert!(tracker.is_exhaustive(&mut arena).unwrap());
            black_box((arena, pats, arm_pats, tracker))
        },
    )
    .unwrap();
    assert_scaling(&ints_rep);

    // 4. n vs 8n arms over an n-variant atom-discriminated record union.
    let recs_rep = check_scaling_fresh(
        "match_tracker_n_discriminated_record_arms",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let tag = interner.intern("tag");
            let val = interner.intern("val");
            let mut arena = TypeArena::new();
            let int_ty = arena.int_ty;
            let mut pats = PatArena::new();
            let mut variants = Vec::with_capacity(n);
            let mut arm_pats = Vec::with_capacity(n);
            for i in 0..n {
                let t = interner.intern(&format!("r{i}"));
                let ta = arena.atom(t);
                variants.push(arena.record([(tag, ta), (val, int_ty)]));
                let pt = pats.alloc(PatNode::Atom {
                    name: t,
                    payload: None,
                });
                let pw = pats.alloc(PatNode::Wild);
                arm_pats.push(pats.alloc(PatNode::Record {
                    struct_ty: None,
                    fields: vec![(tag, pt), (val, pw)],
                }));
            }
            let scrut = arena.union(variants);
            (arena, pats, scrut, arm_pats)
        },
        |(mut arena, pats, scrut, arm_pats)| {
            let mut tracker = MatchTracker::new(&mut arena, scrut).unwrap();
            for (i, &pr) in arm_pats.iter().enumerate() {
                assert!(
                    tracker
                        .check_arm(&mut arena, &pats, i, pr, false)
                        .unwrap()
                        .reachable
                );
            }
            assert!(tracker.is_exhaustive(&mut arena).unwrap());
            black_box((arena, pats, arm_pats, tracker))
        },
    )
    .unwrap();
    assert_scaling(&recs_rep);

    // 5. Tagged `narrow_union_type` across `n = 64 -> 512` arms proving `ArmBuckets`
    //    eliminates the 64-arm cutoff without `O(n^2)` pairwise intersection blowup.
    let narrow_rep = check_scaling_fresh(
        "narrow_union_tagged_arm_buckets_64_to_512",
        64,
        3,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let ii = arena.tuple([arena.int_ty, arena.int_ty]);
            let iv = arena.int_interval(Interval::from_i64(0, 5));
            let iv_any = arena.tuple([iv, arena.any]);
            let mut scrut_arms = Vec::with_capacity(n);
            let mut pat_arms = Vec::with_capacity(n);
            for i in 0..n {
                let tag = interner.intern(&format!("b{i}"));
                scrut_arms.push(arena.atom_payload(tag, ii));
                pat_arms.push(arena.atom_payload(tag, iv_any));
            }
            let scrut = arena.union(scrut_arms);
            let pat = arena.union(pat_arms);
            (arena, scrut, pat)
        },
        |(mut arena, scrut, pat)| {
            let narrowed = narrow_union_type(&mut arena, scrut, pat);
            assert!(matches!(narrowed, Ok(ty) if ty != arena.never));
            black_box((arena, narrowed))
        },
    );
    assert!(
        narrow_rep.is_ok(),
        "narrow_union_tagged_arm_buckets_64_to_512 failed: {narrow_rep:?}"
    );
    if let Ok(rep) = narrow_rep {
        assert_scaling(&rep);
    }
    assert_quadratic_negative_control();
}

fn assert_quadratic_negative_control() {
    let res = check_scaling(
        "union_quadratic_negative_control",
        128,
        2,
        |n| (0..n).map(|i| i as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a ^ b);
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
