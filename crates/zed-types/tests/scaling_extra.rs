//! Extended `O(n log n)` 1x-vs-8x PMU scaling benchmarks for `zed-types`
//! covering shared-DAG DNF (`A3-14`), balanced 1-field open record intersection
//! (`A3-30`), `MatchTracker` (`C3-13`/`A3-19`), `find_witnesses_with_hints`
//! (`C3-13`/`A3-20`), and finite-vs-congruence `int_set` (`C3-13`/`C3-18`).

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling, check_scaling_fresh,
};
use zed_domains::{Congruence, FiniteSet, IntDomain, Interval};
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_types::{
    MatchTracker, PatArena, PatNode, TypeArena, WitnessHints, find_witnesses_with_hints, is_empty,
    is_subtype, normalize_dnf,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_scaling(report: &ScalingReport) {
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report.bytes_ratio.is_some(),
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
            black_box((ok_dnf, empty.is_ok()));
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
            black_box(merged);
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
            black_box((tr_a.is_some(), tr_i.is_some()));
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
            assert!(ws.is_ok_and(|v| v.len() == 1));
            assert!(wr.is_ok_and(|v| v.len() == 1));
            black_box((str_ty, rat_ty));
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
            black_box(sub.is_ok());
        },
    )?;
    assert_scaling(&int_set_rep);

    eprintln!(
        "ZED-TYPES EXTENDED SCALING SUMMARY:\n  shared_dag_dnf_normalization:          work={:.2}x ({:?}) bytes={:.2}x\n  open_record_many_single_field_inter:   work={:.2}x ({:?}) bytes={:.2}x\n  match_tracker_atoms_and_int_holes:     work={:.2}x ({:?}) bytes={:.2}x\n  find_witness_wide_hints:               work={:.2}x ({:?}) bytes={:.2}x\n  int_set_finite_vs_large_moduli:        work={:.2}x ({:?}) bytes={:.2}x",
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
    );
    Ok(())
}
