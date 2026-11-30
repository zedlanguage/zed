//! Strict `O(n log n)` 1x-vs-8x scaling tests for `zed-types` union narrowing,
//! `MatchTracker`, Maranget non-exponential `k`-tuple or-patterns, and witness
//! synthesis (`R2-02` `union-narrow`).

use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_intern::Interner;
use zed_num::Int;
use zed_types::{MatchTracker, PatArena, PatNode, TypeArena, format_witness};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_scaling(report: &ScalingReport) {
    eprintln!(
        "[scale] {}: work={:.2}x ({} -> {}), bytes={:?}",
        report.name, report.work_ratio, report.work_small, report.work_large, report.bytes_ratio
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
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
    // proves O(k) checking + O(k) witness synthesis on `((#zero|#one), ..., #zero)` with ZERO 2^k expansion!
    let or_tuple_rep = check_scaling(
        "nested_tuple_or_patterns_no_2_pow_k",
        64,
        3,
        |k| k,
        |&k| {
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

            // Also verify non-exhaustive `((#zero|#one), ..., #zero)` produces exact witness!
            let mut miss_elems = or_nodes[..k - 1].to_vec();
            miss_elems.push(pats.alloc(PatNode::Atom {
                name: zero,
                payload: None,
            }));
            let miss_pat = pats.alloc(PatNode::Tuple(miss_elems));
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
            black_box(rendered.len());
        },
    )
    .unwrap();
    assert_scaling(&or_tuple_rep);

    // 2. n vs 8n arms over an n-variant atom union.
    let atoms_rep = check_scaling(
        "match_tracker_n_atom_arms",
        128,
        3,
        |n| {
            let mut interner = Interner::new();
            let syms: Vec<_> = (0..n).map(|i| interner.intern(&format!("a{i}"))).collect();
            (interner, syms)
        },
        |(interner, syms)| {
            let mut arena = TypeArena::new();
            let atoms: Vec<_> = syms.iter().map(|&s| arena.atom(s)).collect();
            let scrut = arena.union(atoms);
            let mut pats = PatArena::new();
            let mut tracker = MatchTracker::new(&mut arena, scrut).unwrap();
            for (i, &s) in syms.iter().enumerate() {
                let p = pats.alloc(PatNode::Atom {
                    name: s,
                    payload: None,
                });
                let out = tracker.check_arm(&mut arena, &pats, i, p, false).unwrap();
                assert!(out.reachable);
            }
            assert!(tracker.is_exhaustive(&mut arena).unwrap());
            black_box(interner.len());
        },
    )
    .unwrap();
    assert_scaling(&atoms_rep);

    // 3. n vs 8n non-contiguous integer literal arms (`0, 2, 4, ..., 2n`, then `_`).
    let ints_rep = check_scaling(
        "match_tracker_n_noncontiguous_int_arms",
        512,
        3,
        |n| n,
        |&n| {
            let mut arena = TypeArena::new();
            let int_ty = arena.int_ty;
            let mut pats = PatArena::new();
            let mut tracker = MatchTracker::new(&mut arena, int_ty).unwrap();
            for i in 0..n {
                let lit = arena.int_singleton(Int::from((i as i64) * 2));
                let p = pats.alloc(PatNode::Exact(lit));
                assert!(
                    tracker
                        .check_arm(&mut arena, &pats, i, p, false)
                        .unwrap()
                        .reachable
                );
            }
            let pwild = pats.alloc(PatNode::Wild);
            assert!(
                tracker
                    .check_arm(&mut arena, &pats, n, pwild, false)
                    .unwrap()
                    .reachable
            );
            assert!(tracker.is_exhaustive(&mut arena).unwrap());
            black_box(arena.len());
        },
    )
    .unwrap();
    assert_scaling(&ints_rep);

    // 4. n vs 8n arms over an n-variant atom-discriminated record union.
    let recs_rep = check_scaling(
        "match_tracker_n_discriminated_record_arms",
        128,
        3,
        |n| {
            let mut interner = Interner::new();
            let tag = interner.intern("tag");
            let val = interner.intern("val");
            let tags: Vec<_> = (0..n).map(|i| interner.intern(&format!("r{i}"))).collect();
            (tag, val, tags)
        },
        |(tag, val, tags)| {
            let (tag, val) = (*tag, *val);
            let mut arena = TypeArena::new();
            let int_ty = arena.int_ty;
            let variants: Vec<_> = tags
                .iter()
                .map(|&t| {
                    let ta = arena.atom(t);
                    arena.record([(tag, ta), (val, int_ty)])
                })
                .collect();
            let scrut = arena.union(variants);
            let mut pats = PatArena::new();
            let mut tracker = MatchTracker::new(&mut arena, scrut).unwrap();
            for (i, &t) in tags.iter().enumerate() {
                let pt = pats.alloc(PatNode::Atom {
                    name: t,
                    payload: None,
                });
                let pw = pats.alloc(PatNode::Wild);
                let pr = pats.alloc(PatNode::Record {
                    struct_ty: None,
                    fields: vec![(tag, pt), (val, pw)],
                });
                assert!(
                    tracker
                        .check_arm(&mut arena, &pats, i, pr, false)
                        .unwrap()
                        .reachable
                );
            }
            assert!(tracker.is_exhaustive(&mut arena).unwrap());
            black_box(arena.len());
        },
    )
    .unwrap();
    assert_scaling(&recs_rep);
}
