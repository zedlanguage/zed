//! Differential rank slicing, range summaries, and key-bound slicing tests.

use std::cmp::Ordering;
use std::ops::Bound;

use zed_rt::{OrderTag, PamBudget, PamError, PamOrder, RtError, Seq, SeqError, StdOrd, SumI64};

use crate::{KeyedRow, NonCommMonoid};

#[test]
fn differential_rank_slicing_and_range_summary() {
    for n in [0usize, 1, 2, 3, 7, 16, 33, 64] {
        let data: Vec<i64> = (0..n as i64).map(|x| x * 3 + 1).collect();
        let base: Seq<i64, NonCommMonoid> =
            Seq::from_vec_checked(data.clone(), OrderTag::StrictlyAscending).unwrap();
        assert_eq!(base.check_invariants_with_order(&StdOrd), Ok(()));

        // Exhaustive cut points including out-of-bounds
        let cuts: Vec<u64> = if n <= 16 {
            (0..=(n as u64 + 2)).collect()
        } else {
            vec![
                0,
                1,
                2,
                (n / 4) as u64,
                (n / 2) as u64,
                (n - 1) as u64,
                n as u64,
                n as u64 + 5,
            ]
        };
        for &k in &cuts {
            let clamped = (k as usize).min(n);
            let t_b = base.take(k).unwrap();
            let t_o = base.share().unwrap().into_take(k).unwrap();
            let d_b = base.drop_prefix(k).unwrap();
            let d_o = base.share().unwrap().into_drop_prefix(k).unwrap();
            let (sl_b, sr_b) = base.split_at(k).unwrap();
            let (sl_o, sr_o) = base.share().unwrap().into_split_at(k).unwrap();
            for s in [&t_b, &t_o, &sl_b, &sl_o] {
                assert_eq!(s.to_vec(), data[..clamped]);
                assert_eq!(s.order(), OrderTag::StrictlyAscending);
                assert_eq!(s.check_invariants_with_order(&StdOrd), Ok(()));
            }
            for s in [&d_b, &d_o, &sr_b, &sr_o] {
                assert_eq!(s.to_vec(), data[clamped..]);
                assert_eq!(s.order(), OrderTag::StrictlyAscending);
                assert_eq!(s.check_invariants_with_order(&StdOrd), Ok(()));
            }
        }
        // Range slices & non-commutative range_summary parity
        for &lo in &cuts {
            for &hi in &cuts {
                let lo_c = (lo as usize).min(n);
                let hi_c = (hi as usize).min(n);
                let expected = if lo_c < hi_c {
                    &data[lo_c..hi_c]
                } else {
                    &[][..]
                };
                let rs_b = base.range_slice(lo, hi).unwrap();
                let rs_o = base.share().unwrap().into_range_slice(lo, hi).unwrap();
                assert_eq!(rs_b.to_vec(), expected);
                assert_eq!(rs_o.to_vec(), expected);
                assert_eq!(rs_b.check_invariants_with_order(&StdOrd), Ok(()));
                assert_eq!(rs_o.check_invariants_with_order(&StdOrd), Ok(()));
                assert_eq!(base.range_summary(lo, hi), expected);
            }
        }
        // Unique consuming take/drop/split/range_slice
        let mut budget = PamBudget::new();
        let uniq: Seq<i64, SumI64> = Seq::from_vec_with_trusted_order_budgeted(
            data.clone(),
            OrderTag::StrictlyAscending,
            &mut Some(&mut budget),
        )
        .unwrap();
        let mid = (n / 2) as u64;
        let sl = uniq
            .into_range_slice_budgeted(mid / 2, mid + 2, &mut Some(&mut budget))
            .unwrap();
        let lo_u = ((mid / 2) as usize).min(n);
        let hi_u = ((mid + 2) as usize).min(n);
        let exp = if lo_u < hi_u { &data[lo_u..hi_u] } else { &[] };
        assert_eq!(sl.to_vec(), exp);
        assert_eq!(sl.check_invariants_with_order(&StdOrd), Ok(()));
        sl.drop_budgeted(&mut budget);
        assert_eq!(budget.stats().live_nodes, 0);
    }
}

#[test]
fn key_bound_slicing_ascending_descending_and_errors() {
    let asc_data = vec![10, 20, 20, 20, 30, 40, 50];
    let asc: Seq<i64, SumI64> =
        Seq::from_vec_checked(asc_data.clone(), OrderTag::Ascending).unwrap();
    let desc_data: Vec<i64> = asc_data.iter().rev().copied().collect();
    let desc: Seq<i64, SumI64> =
        Seq::from_vec_checked(desc_data.clone(), OrderTag::Descending).unwrap();

    assert_eq!(asc.partition_point(|&v| v < 20), 1);
    assert_eq!(asc.lower_bound_by(&StdOrd, &20).unwrap(), 1);
    assert_eq!(asc.upper_bound_by(&StdOrd, &20).unwrap(), 4);
    assert_eq!(desc.lower_bound_by(&StdOrd, &20).unwrap(), 3);
    assert_eq!(desc.upper_bound_by(&StdOrd, &20).unwrap(), 6);

    let vals = [5i64, 10, 20, 25, 40, 50, 60];
    for &lo_v in &vals {
        for &hi_v in &vals {
            let lo_bounds = [
                Bound::Unbounded,
                Bound::Included(&lo_v),
                Bound::Excluded(&lo_v),
            ];
            let hi_bounds = [
                Bound::Unbounded,
                Bound::Included(&hi_v),
                Bound::Excluded(&hi_v),
            ];
            for lb in lo_bounds {
                for hb in hi_bounds {
                    let in_bounds = |x: &i64| {
                        let ok_lo = match lb {
                            Bound::Unbounded => true,
                            Bound::Included(v) => x >= v,
                            Bound::Excluded(v) => x > v,
                        };
                        let ok_hi = match hb {
                            Bound::Unbounded => true,
                            Bound::Included(v) => x <= v,
                            Bound::Excluded(v) => x < v,
                        };
                        ok_lo && ok_hi
                    };
                    let exp_asc: Vec<i64> = asc_data.iter().copied().filter(in_bounds).collect();
                    let got_asc = asc.slice_by_bounds(lb, hb).unwrap();
                    assert_eq!(got_asc.to_vec(), exp_asc);
                    assert_eq!(got_asc.order(), OrderTag::Ascending);

                    let exp_desc: Vec<i64> = desc_data.iter().copied().filter(in_bounds).collect();
                    let got_desc = desc.slice_by_bounds(lb, hb).unwrap();
                    assert_eq!(got_desc.to_vec(), exp_desc);
                    assert_eq!(got_desc.order(), OrderTag::Descending);
                }
            }
        }
    }

    // KeyOrdered ascending & descending + incompatible order rejection
    let rows: Vec<KeyedRow> = (0..12)
        .map(|i| KeyedRow {
            key: (i / 3) as i64 * 10,
            orig_rank: i,
        })
        .collect();
    let keyed_asc = Seq::<KeyedRow>::from_vec(rows)
        .unwrap()
        .sort_by_key(42, true, |r| r.key)
        .unwrap();
    let slice_k = keyed_asc
        .slice_by_key_bounds(42, Bound::Included(&10), Bound::Excluded(&30), |r, k| {
            Ok(r.key.cmp(k))
        })
        .unwrap();
    assert_eq!(
        slice_k
            .iter()
            .map(|r| (r.key, r.orig_rank))
            .collect::<Vec<_>>(),
        vec![(10, 3), (10, 4), (10, 5), (20, 6), (20, 7), (20, 8)]
    );

    // Consuming KeyOrdered descending slice
    let mut budget = PamBudget::new();
    let keyed_desc = keyed_asc
        .share()
        .unwrap()
        .sort_by_key(42, false, |r| r.key)
        .unwrap();
    let owned_k = keyed_desc
        .into_slice_by_key_bounds_budgeted(
            42,
            Bound::Included(&10),
            Bound::Included(&20),
            |r, k| Ok(r.key.cmp(k)),
            &mut Some(&mut budget),
        )
        .unwrap();
    assert_eq!(
        owned_k
            .iter()
            .map(|r| (r.key, r.orig_rank))
            .collect::<Vec<_>>(),
        vec![(20, 6), (20, 7), (20, 8), (10, 3), (10, 4), (10, 5)]
    );
    owned_k.drop_budgeted(&mut budget);
    assert_eq!(budget.stats().live_nodes, 0);

    // Reject Unordered & wrong key_id (even on empty sequences!)
    let unord = Seq::<i64>::new();
    assert!(matches!(
        unord.slice_by_bounds(Bound::Unbounded, Bound::Unbounded),
        Err(SeqError::IncompatibleOrder {
            actual: OrderTag::Unordered,
            ..
        })
    ));
    assert!(matches!(
        unord.lower_bound_by(&StdOrd, &0),
        Err(SeqError::IncompatibleOrder { .. })
    ));
    assert!(matches!(
        unord.upper_bound_by(&StdOrd, &0),
        Err(SeqError::IncompatibleOrder { .. })
    ));
    assert!(matches!(
        keyed_asc.slice_by_key_bounds(99, Bound::Unbounded, Bound::Unbounded, |r, k: &i64| Ok(r
            .key
            .cmp(k))),
        Err(SeqError::IncompatibleOrder { .. })
    ));
    // Budget cleanup on owned IncompatibleOrder error
    let owned_bad = Seq::<i64>::from_vec_budgeted(vec![3, 1, 2], &mut Some(&mut budget)).unwrap();
    assert!(matches!(
        owned_bad.into_slice_by_bounds_by_budgeted(
            &StdOrd,
            Bound::Unbounded,
            Bound::Unbounded,
            &mut Some(&mut budget)
        ),
        Err(SeqError::IncompatibleOrder { .. })
    ));
    let owned_bad_k = Seq::<i64>::from_vec_budgeted(vec![3, 1, 2], &mut Some(&mut budget)).unwrap();
    assert!(matches!(
        owned_bad_k.into_slice_by_key_bounds_budgeted(
            7,
            Bound::Unbounded,
            Bound::Unbounded,
            |v, k: &i64| Ok(v.cmp(k)),
            &mut Some(&mut budget)
        ),
        Err(SeqError::IncompatibleOrder { .. })
    ));
    assert_eq!(budget.stats().live_nodes, 0);
}

struct FailAtVal(i64);

impl PamOrder<i64> for FailAtVal {
    fn cmp_keys(&self, a: &i64, b: &i64) -> Result<Ordering, PamError> {
        if *a == self.0 || *b == self.0 {
            return Err(PamError::KeyCompare(RtError::NotHeapPtr { tag: 0 }));
        }
        Ok(a.cmp(b))
    }
}

#[test]
fn unified_i64_all_branches_and_oom_matrix() {
    let mut b = PamBudget::new();
    let bad = FailAtVal(-77);
    let empty_a: Seq<i64> = Seq::new_with_order(OrderTag::StrictlyAscending);
    let a = empty_a
        .push_back_by_budgeted(10, &StdOrd, &mut Some(&mut b))
        .unwrap()
        .push_back_by_budgeted(20, &StdOrd, &mut Some(&mut b))
        .unwrap()
        .push_front_by_budgeted(5, &StdOrd, &mut Some(&mut b))
        .unwrap();
    assert_eq!(a.order(), OrderTag::StrictlyAscending);

    // Comparator errors on Seq<i64> in push_back_by, push_front_by, concat_checked_by
    assert!(
        a.share()
            .unwrap()
            .push_back_by_budgeted(-77, &bad, &mut Some(&mut b))
            .is_err()
    );
    assert!(
        a.share()
            .unwrap()
            .push_front_by_budgeted(-77, &bad, &mut Some(&mut b))
            .is_err()
    );
    let right_ok = Seq::<i64>::from_vec_checked_by_budgeted(
        vec![30, 40],
        OrderTag::StrictlyAscending,
        &StdOrd,
        &mut Some(&mut b),
    )
    .unwrap();
    let cat_ok = Seq::concat_checked_by_budgeted(
        a.share().unwrap(),
        right_ok.share().unwrap(),
        &StdOrd,
        &mut Some(&mut b),
    )
    .unwrap();
    assert_eq!(cat_ok.order(), OrderTag::StrictlyAscending);
    let e_left =
        Seq::concat_checked_by_budgeted(Seq::<i64>::new(), cat_ok, &StdOrd, &mut Some(&mut b))
            .unwrap();
    let e_right =
        Seq::concat_checked_by_budgeted(e_left, Seq::<i64>::new(), &StdOrd, &mut Some(&mut b))
            .unwrap();
    e_right.drop_budgeted(&mut b);

    let bad_s = Seq::<i64>::from_vec_with_trusted_order_budgeted(
        vec![-77],
        OrderTag::StrictlyAscending,
        &mut Some(&mut b),
    )
    .unwrap();
    assert!(
        Seq::concat_checked_by_budgeted(a.share().unwrap(), bad_s, &bad, &mut Some(&mut b))
            .is_err()
    );

    // OOM on push_back_by_budgeted, push_front_by_budgeted, concat_checked_by_budgeted
    for cap in 0..=8u64 {
        let mut tiny = PamBudget::with_limit(cap * 48);
        if let Ok(s) = Seq::<i64>::from_vec_checked_by_budgeted(
            vec![1, 2],
            OrderTag::StrictlyAscending,
            &StdOrd,
            &mut Some(&mut tiny),
        ) {
            if let Ok(x) =
                s.share()
                    .unwrap()
                    .push_back_by_budgeted(3, &StdOrd, &mut Some(&mut tiny))
            {
                x.drop_budgeted(&mut tiny);
            }
            if let Ok(x) =
                s.share()
                    .unwrap()
                    .push_front_by_budgeted(0, &StdOrd, &mut Some(&mut tiny))
            {
                x.drop_budgeted(&mut tiny);
            }
            if let Ok(x) = Seq::concat_checked_by_budgeted(
                s.share().unwrap(),
                s.share().unwrap(),
                &StdOrd,
                &mut Some(&mut tiny),
            ) {
                x.drop_budgeted(&mut tiny);
            }
            s.drop_budgeted(&mut tiny);
        }
        assert_eq!(tiny.stats().live_nodes, 0);
    }

    // slice_by_key_bounds_budgeted Ok + Err + OOM + eq_fn error in chunk_by
    let key_tag = OrderTag::KeyOrdered {
        key_id: 21,
        ascending: true,
        strict: true,
    };
    let keyed = Seq::<i64>::from_vec_with_trusted_order_budgeted(
        vec![10, 20, 30, 40],
        key_tag,
        &mut Some(&mut b),
    )
    .unwrap();
    let kb = keyed
        .slice_by_key_bounds_budgeted(
            21,
            Bound::Included(&15),
            Bound::Included(&35),
            |v, k| Ok(v.cmp(k)),
            &mut Some(&mut b),
        )
        .unwrap();
    assert_eq!(kb.to_vec(), vec![20, 30]);
    kb.drop_budgeted(&mut b);
    assert!(
        keyed
            .slice_by_key_bounds_budgeted(
                21,
                Bound::Included(&15),
                Bound::Included(&35),
                |_, _| Err(SeqError::Pam(PamError::KeyCompare(RtError::NotHeapPtr {
                    tag: 0,
                }))),
                &mut Some(&mut b),
            )
            .is_err()
    );
    assert!(
        keyed
            .chunk_by_with_eq_budgeted(
                |v| Ok(*v),
                |_, _| Err(SeqError::Pam(PamError::KeyCompare(RtError::NotHeapPtr {
                    tag: 0,
                }))),
                &mut Some(&mut b),
            )
            .is_err()
    );
    assert!(
        keyed
            .share()
            .unwrap()
            .into_chunk_by_with_eq_budgeted(
                |_| Err::<i64, _>(SeqError::Pam(PamError::KeyCompare(RtError::NotHeapPtr {
                    tag: 0,
                }))),
                |a, b| Ok(a == b),
                &mut Some(&mut b),
            )
            .is_err()
    );
    let ok_chunks = keyed
        .chunk_by_with_eq_budgeted(|v| Ok(*v / 20), |x, y| Ok(x == y), &mut Some(&mut b))
        .unwrap();
    let sh = ok_chunks[0].share().unwrap();
    sh.drop_budgeted(&mut b);
    for c in ok_chunks {
        c.drop_budgeted(&mut b);
    }
    let _ = keyed.chunk_by_budgeted(|v| *v, &mut Some(&mut PamBudget::with_limit(0)));

    // Non-trivial sort_with_known_order (covers infallible closure) & sort_by_key OOM
    let s_unord = Seq::<i64>::from_vec(vec![4, 1, 3, 2]).unwrap();
    let s_done = s_unord
        .sort_with_known_order(OrderTag::Ascending, Ord::cmp)
        .unwrap();
    assert_eq!(s_done.to_vec(), vec![1, 2, 3, 4]);
    let mut zero_b = PamBudget::with_limit(0);
    let _ = keyed
        .share()
        .unwrap()
        .sort_by_key_report(21, false, |v| *v, &mut Some(&mut zero_b));
    let _ = keyed
        .share()
        .unwrap()
        .sort_by_key_report(99, true, |v| *v, &mut Some(&mut zero_b));

    keyed.drop_budgeted(&mut b);
    right_ok.drop_budgeted(&mut b);
    a.drop_budgeted(&mut b);
    assert_eq!(b.stats().live_nodes, 0);
}
