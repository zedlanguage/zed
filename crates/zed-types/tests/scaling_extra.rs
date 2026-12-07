//! Extended `O(n log n)` 1x-vs-8x PMU scaling benchmarks for `zed-types`
//! covering shared-DAG DNF (`A3-14`), balanced 1-field open record intersection
//! (`A3-30`), `MatchTracker` (`C3-13`/`A3-19`), `find_witnesses_with_hints`
//! (`C3-13`/`A3-20`), and finite-vs-congruence `int_set` (`C3-13`/`C3-18`).

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_domains::{Congruence, FiniteSet, IntDomain, Interval};
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_types::int_set::int_diff_is_empty;
use zed_types::{
    MatchTracker, PatArena, PatNode, TypeArena, TypeRefusalKind, WitnessHints, find_witness,
    find_witnesses_with_hints, is_empty, is_subtype, normalize_dnf,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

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

fn assert_bounded_scaling(report: &ScalingReport) {
    assert!(
        report
            .assert_work(WorkExpectation::Sublinear {
                max_ratio: PREFERRED_RATIO
            })
            .is_ok(),
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report.work_ratio >= 1.5,
        "{} work ratio {:.2}x unexpectedly flat (< 1.5x)",
        report.name,
        report.work_ratio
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
fn zed_types_extended_o_n_log_n_scaling_suite() -> BenchRes {
    // 1. Shared-DAG DNF normalization (`A3-14`): A_{i+1} = A_i \ B_i, B_{i+1} = B_i \ A_i.
    let dag_rep = check_scaling(
        "shared_dag_dnf_normalization",
        128,
        3,
        |n| {
            let mut arena = TypeArena::new();
            let mut cur_a = arena.int_interval(Interval::from_i64(0, 10));
            let mut cur_b = arena.int_interval(Interval::from_i64(5, 15));
            for _ in 0..n {
                let next_a = arena.diff(cur_a, cur_b);
                let next_b = arena.diff(cur_b, cur_a);
                cur_a = next_a;
                cur_b = next_b;
            }
            (arena, cur_a)
        },
        |(arena, root)| {
            let dnf = normalize_dnf(arena, *root);
            let ok_dnf = dnf.is_ok();
            assert!(ok_dnf);
            let empty = is_empty(arena, *root);
            assert_eq!(empty, Ok(false));
            black_box((dnf, empty))
        },
    )?;
    assert_scaling(&dag_rep);

    // 2. Balanced pairwise open-record intersection (`A3-30`): n 1-field open records.
    let rec_inter_rep = check_scaling_fresh(
        "open_record_many_single_field_inter",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let recs: Vec<_> = (0..n)
                .map(|i| {
                    let sym = interner.intern(&format!("f_{i:05}"));
                    arena.record([(sym, arena.int_ty)])
                })
                .collect();
            (arena, recs)
        },
        |(mut arena, recs)| {
            let merged = arena.inter(recs);
            assert_ne!(merged, arena.never);
            black_box((arena, merged))
        },
    )?;
    assert_scaling(&rec_inter_rep);

    // 3. MatchTracker over n atoms + n int holes + final exact catch-all (`C3-13`/`A3-19`).
    let tracker_rep = check_scaling_fresh(
        "match_tracker_atoms_and_int_holes",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let mut pats = PatArena::new();
            let mut atom_tys = Vec::with_capacity(n);
            let mut atom_pats = Vec::with_capacity(n);
            for i in 0..n {
                let sym = interner.intern(&format!("k_{i:05}"));
                atom_tys.push(arena.atom(sym));
                atom_pats.push(pats.alloc(PatNode::Atom {
                    name: sym,
                    payload: None,
                }));
            }
            let int_range = arena.int_interval(Interval::from_i64(0, (n as i64) * 2));
            let int_pats: Vec<_> = (0..n)
                .map(|i| {
                    let ti = arena.int_singleton(Int::from(i as i64));
                    pats.alloc(PatNode::Exact(ti))
                })
                .collect();
            let p_wild = pats.alloc(PatNode::Wild);
            let atom_u = arena.union(atom_tys);
            (arena, pats, atom_u, atom_pats, int_range, int_pats, p_wild)
        },
        |(mut arena, pats, atom_u, atom_pats, int_range, int_pats, p_wild)| {
            let mut tr_a = MatchTracker::new(&mut arena, atom_u).ok();
            if let Some(ref mut tr) = tr_a {
                for (i, &p) in atom_pats.iter().enumerate() {
                    let o = tr.check_arm(&mut arena, &pats, i, p, false);
                    assert!(o.is_ok_and(|r| r.reachable));
                }
                assert_eq!(tr.is_exhaustive(&mut arena), Ok(true));
            }
            let mut tr_i = MatchTracker::new(&mut arena, int_range).ok();
            if let Some(ref mut tr) = tr_i {
                for (i, &p) in int_pats.iter().enumerate() {
                    let o = tr.check_arm(&mut arena, &pats, i, p, false);
                    assert!(o.is_ok_and(|r| r.reachable));
                }
                let catch = tr.check_arm(&mut arena, &pats, int_pats.len(), p_wild, false);
                assert!(catch.is_ok_and(|r| r.reachable));
                assert_eq!(tr.is_exhaustive(&mut arena), Ok(true));
            }
            black_box((arena, pats, atom_pats, int_pats, tr_a, tr_i))
        },
    )?;
    assert_scaling(&tracker_rep);

    // 4. Witness synthesis over wide excluded string/rat hints (`C3-13`/`A3-20`).
    let witness_rep = check_scaling_fresh(
        "find_witness_wide_hints",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let arena = TypeArena::new();
            let mut excl_strs = FastHashSet::default();
            for s in ["", "a", "b", "c", "x", "other"] {
                excl_strs.insert(interner.intern(s));
            }
            for i in 0..n {
                excl_strs.insert(interner.intern(&format!("s{i}")));
            }
            let excl_rats: Vec<Rat> = (0..n).map(|k| Rat::from_int(Int::from(k as u64))).collect();
            (arena, interner, excl_strs, excl_rats)
        },
        |(mut arena, interner, excl_strs, excl_rats)| {
            let hints = WitnessHints {
                excluded_strs: &excl_strs,
                excluded_rats: &excl_rats,
            };
            let str_ty = arena.str_ty;
            let rat_ty = arena.rat_ty;
            let ws = find_witnesses_with_hints(&mut arena, &interner, str_ty, &hints, 1);
            let wr = find_witnesses_with_hints(&mut arena, &interner, rat_ty, &hints, 1);
            assert!(ws.as_ref().is_ok_and(|v| v.len() == 1));
            assert!(wr.as_ref().is_ok_and(|v| v.len() == 1));
            black_box((arena, interner, excl_strs, excl_rats, ws, wr))
        },
    )?;
    assert_scaling(&witness_rep);

    // 5. Finite int set vs large-modulus congruences (`C3-13`/`C3-18`).
    let int_set_rep = check_scaling(
        "int_set_finite_vs_large_moduli",
        256,
        3,
        |n| {
            let mut arena = TypeArena::new();
            let vals: Vec<i64> = (0..n as i64).map(|i| i * 3 + (i & 1)).collect();
            let elems: Vec<Int> = vals.iter().copied().map(Int::from).collect();
            let pos = arena.int_set(FiniteSet::from_vec(elems));
            let base_mod = (n as i64) * 4 + 7;
            let mut negs = Vec::with_capacity(n);
            for (i, &v) in vals.iter().enumerate() {
                let c = Congruence::new(Int::from(base_mod + i as i64), Int::from(v));
                if let Some(dom) = IntDomain::reduce(Interval::top(), c, None) {
                    negs.push(arena.int_domain(dom));
                }
            }
            let neg = arena.union(negs);
            (arena, pos, neg)
        },
        |(arena, pos, neg)| {
            let sub = is_subtype(arena, *pos, *neg);
            assert_eq!(sub, Ok(true));
            black_box(sub)
        },
    )?;
    assert_scaling(&int_set_rep);

    // 6. Overloaded intersection of n unary arrows with distinct singleton int params
    //    and identical bool return (verifies O(n log n) fast disjointness in empty_fn_multi).
    let fn_multi_rep = check_scaling(
        "empty_fn_multi_disjoint_int_arrows",
        128,
        3,
        |n| {
            let mut arena = TypeArena::new();
            let mut arrows = Vec::with_capacity(n);
            for i in 0..n {
                let k = arena.int_singleton(Int::from(i as i64));
                arrows.push(arena.func([k], arena.bool_ty));
            }
            let inter_fn = arena.inter(arrows);
            let dom_all = arena.int_interval(Interval::from_i64(0, (n as i64) - 1));
            let target_fn = arena.func([dom_all], arena.bool_ty);
            (arena, inter_fn, target_fn)
        },
        |(arena, inter_fn, target_fn)| {
            let emp = is_empty(arena, *inter_fn);
            let sub = is_subtype(arena, *inter_fn, *target_fn);
            assert_eq!(emp, Ok(false));
            assert_eq!(sub, Ok(true));
            black_box((emp, sub))
        },
    )?;
    assert_scaling(&fn_multi_rep);

    // 7. Bounded overlapping congruences `i mod n` over `[i, i + 3n]` against n query points
    //    in `[n, 2n)` (verifies modulus-grouped sweep-line avoids O(n^2) interval-tree scan).
    let bounded_cong_rep = check_scaling(
        "int_set_bounded_overlapping_congruences",
        256,
        3,
        |n| {
            let ni = n as i64;
            let elems: Vec<Int> = (ni..(2 * ni)).map(Int::from).collect();
            let pos = vec![
                IntDomain::reduce(
                    Interval::top(),
                    Congruence::top(),
                    Some(FiniteSet::from_vec(elems)),
                )
                .unwrap(),
            ];
            let mut neg = Vec::with_capacity(n);
            for i in 0..ni {
                neg.push(
                    IntDomain::reduce(
                        Interval::from_i64(i, i + 3 * ni),
                        Congruence::new(Int::from(ni), Int::from(i)),
                        None,
                    )
                    .unwrap(),
                );
            }
            (pos, neg)
        },
        |(pos, neg)| {
            let covered = int_diff_is_empty(pos, neg).unwrap();
            assert!(covered);
            black_box(covered)
        },
    )?;
    assert_scaling(&bounded_cong_rep);

    // 8. Sparse wide-span finite set (`span_width >> m * P`) against n distinct moduli
    //    (verifies AP egcd index stepping avoids Θ(P * G) fallback).
    let wide_sparse_rep = check_scaling(
        "int_set_sparse_wide_span_moduli",
        512,
        3,
        |n| {
            let step = 1_000_000_000i64;
            let vals: Vec<i64> = (0..n as i64).map(|k| k * step + 1).collect();
            let elems: Vec<Int> = vals.iter().copied().map(Int::from).collect();
            let pos = vec![
                IntDomain::reduce(
                    Interval::top(),
                    Congruence::top(),
                    Some(FiniteSet::from_vec(elems)),
                )
                .unwrap(),
            ];
            let base_mod = (n as i64) * 2 + 1;
            let mut neg = Vec::with_capacity(n);
            for (i, &v) in vals.iter().enumerate() {
                let m = base_mod + (i as i64) * 2;
                let r = v.rem_euclid(m);
                neg.push(
                    IntDomain::reduce(
                        Interval::top(),
                        Congruence::new(Int::from(m), Int::from(r)),
                        None,
                    )
                    .unwrap(),
                );
            }
            (pos, neg)
        },
        |(pos, neg)| {
            let covered = int_diff_is_empty(pos, neg).unwrap();
            assert!(covered);
            black_box(covered)
        },
    )?;
    assert_scaling(&wide_sparse_rep);

    // 9. Exponential-blowup hypercube (`bool^d` covered at the last coordinate by `2d`
    //    overlapping boxes, `n = 100 -> 800`, `d = n.isqrt() = 10 -> 28`, cells `2d^2 = 200 -> 1568`):
    //    exercises the `MAX_COORD_BRANCHES = 256` budget refusal (`CoupledTupleCover`) within
    //    `<= 9.0x` work & heap bytes (reverting the budget cap explodes `2^9 -> 2^27` = `262,144x`).
    let box_diff_rep = check_scaling_fresh(
        "witness_synth_box_diff_growing_dim",
        100,
        3,
        |n| {
            let d = n.isqrt().max(10);
            let interner = Interner::new();
            let mut arena = TypeArena::new();
            let bool_ty = arena.bool_ty;
            let cube = arena.tuple(vec![bool_ty; d]);
            let mut cov = Vec::with_capacity(2 * d);
            for i in 0..(d - 1) {
                let mut bf = vec![bool_ty; d];
                bf[i] = arena.bool_false;
                bf[d - 1] = arena.bool_false;
                cov.push(arena.tuple(bf));
                let mut bt = vec![bool_ty; d];
                bt[i] = arena.bool_true;
                bt[d - 1] = arena.bool_true;
                cov.push(arena.tuple(bt));
            }
            let mut cross_ft = vec![bool_ty; d];
            cross_ft[d - 2] = arena.bool_false;
            cross_ft[d - 1] = arena.bool_true;
            let mut cross_tf = vec![bool_ty; d];
            cross_tf[d - 2] = arena.bool_true;
            cross_tf[d - 1] = arena.bool_false;
            cov.push(arena.tuple(cross_ft));
            cov.push(arena.tuple(cross_tf));
            let cov_u = arena.union(cov);
            let diff_ty = arena.diff(cube, cov_u);
            (arena, interner, diff_ty)
        },
        |(mut arena, interner, diff_ty)| {
            let res = find_witness(&mut arena, &interner, diff_ty);
            assert!(
                matches!(res, Err(ref e) if e.kind == TypeRefusalKind::CoupledTupleCover),
                "expected CoupledTupleCover refusal on hypercube branch budget, got {res:?}"
            );
            black_box((arena, interner, res))
        },
    )?;
    assert_bounded_scaling(&box_diff_rep);

    eprintln!(
        "ZED-TYPES EXTENDED SCALING SUMMARY:\n  shared_dag_dnf_normalization:          work={:.2}x ({:?}) bytes={:.2}x\n  open_record_many_single_field_inter:   work={:.2}x ({:?}) bytes={:.2}x\n  match_tracker_atoms_and_int_holes:     work={:.2}x ({:?}) bytes={:.2}x\n  find_witness_wide_hints:               work={:.2}x ({:?}) bytes={:.2}x\n  int_set_finite_vs_large_moduli:        work={:.2}x ({:?}) bytes={:.2}x\n  empty_fn_multi_disjoint_int_arrows:    work={:.2}x ({:?}) bytes={:.2}x\n  int_set_bounded_overlapping_congs:     work={:.2}x ({:?}) bytes={:.2}x\n  int_set_sparse_wide_span_moduli:       work={:.2}x ({:?}) bytes={:.2}x\n  witness_synth_box_diff_growing_dim:    work={:.2}x ({:?}) bytes={:.2}x",
        dag_rep.work_ratio,
        dag_rep.metric,
        dag_rep.bytes_ratio.unwrap_or(0.0),
        rec_inter_rep.work_ratio,
        rec_inter_rep.metric,
        rec_inter_rep.bytes_ratio.unwrap_or(0.0),
        tracker_rep.work_ratio,
        tracker_rep.metric,
        tracker_rep.bytes_ratio.unwrap_or(0.0),
        witness_rep.work_ratio,
        witness_rep.metric,
        witness_rep.bytes_ratio.unwrap_or(0.0),
        int_set_rep.work_ratio,
        int_set_rep.metric,
        int_set_rep.bytes_ratio.unwrap_or(0.0),
        fn_multi_rep.work_ratio,
        fn_multi_rep.metric,
        fn_multi_rep.bytes_ratio.unwrap_or(0.0),
        bounded_cong_rep.work_ratio,
        bounded_cong_rep.metric,
        bounded_cong_rep.bytes_ratio.unwrap_or(0.0),
        wide_sparse_rep.work_ratio,
        wide_sparse_rep.metric,
        wide_sparse_rep.bytes_ratio.unwrap_or(0.0),
        box_diff_rep.work_ratio,
        box_diff_rep.metric,
        box_diff_rep.bytes_ratio.unwrap_or(0.0),
    );
    assert_quadratic_negative_control();
    Ok(())
}

fn assert_quadratic_negative_control() {
    let res = check_scaling(
        "extended_quadratic_negative_control",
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
