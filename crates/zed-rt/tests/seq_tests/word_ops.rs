//! Structural persistence ops, non-commutative monoids, and `WordOrder` tests.

use std::cmp::Ordering;
use std::ops::Bound;

use zed_rt::{
    AugMonoid, OrderTag, PamBudget, PamError, PamOrder, RtError, RtHeap, Seq, SeqError, SizeOnly,
    StdOrd, Word, WordOrder,
};

struct FailOnSentinel(i64);

impl PamOrder<Word> for FailOnSentinel {
    fn cmp_keys(&self, a: &Word, b: &Word) -> Result<Ordering, PamError> {
        if a.as_int() == Some(self.0) || b.as_int() == Some(self.0) {
            return Err(PamError::KeyCompare(RtError::NotHeapPtr { tag: a.tag() }));
        }
        Ok(a.as_int().cmp(&b.as_int()))
    }
}

/// Strictly non-commutative associative monoid (`left != right`) to prove
/// left-to-right ordering of every tree rebuild, reversal, and range summary.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct OrderedSeqMonoid;

#[derive(Clone, Debug, PartialEq, Eq)]
struct OrderedSummary {
    elems: Vec<i64>,
}

impl AugMonoid<(), i64> for OrderedSeqMonoid {
    type Summary = OrderedSummary;

    fn identity() -> Self::Summary {
        OrderedSummary { elems: Vec::new() }
    }

    fn from_entry(_key: &(), val: &i64) -> Self::Summary {
        OrderedSummary { elems: vec![*val] }
    }

    fn combine(left: &Self::Summary, right: &Self::Summary) -> Self::Summary {
        let mut out = Vec::with_capacity(left.elems.len() + right.elems.len());
        out.extend_from_slice(&left.elems);
        out.extend_from_slice(&right.elems);
        OrderedSummary { elems: out }
    }
}

#[test]
fn push_concat_filter_and_non_commutative_monoid() {
    let mut budget = PamBudget::new();
    let mut seq: Seq<i64, OrderedSeqMonoid> = Seq::new_with_order(OrderTag::StrictlyAscending);
    for v in [10, 20, 30] {
        seq = seq
            .push_back_by_budgeted(v, &StdOrd, &mut Some(&mut budget))
            .unwrap();
    }
    assert_eq!(seq.order(), OrderTag::StrictlyAscending);
    assert_eq!(seq.summary().elems, vec![10, 20, 30]);

    seq = seq
        .push_front_by_budgeted(5, &StdOrd, &mut Some(&mut budget))
        .unwrap();
    assert_eq!(seq.order(), OrderTag::StrictlyAscending);
    assert_eq!(seq.summary().elems, vec![5, 10, 20, 30]);

    // Equal boundary downgrades strict to non-strict
    seq = seq
        .push_back_by_budgeted(30, &StdOrd, &mut Some(&mut budget))
        .unwrap();
    assert_eq!(seq.order(), OrderTag::Ascending);
    seq = seq
        .push_front_by_budgeted(5, &StdOrd, &mut Some(&mut budget))
        .unwrap();
    assert_eq!(seq.order(), OrderTag::Ascending);

    // Out-of-order push degrades to Unordered
    let unord = seq
        .share()
        .unwrap()
        .push_back_by_budgeted(1, &StdOrd, &mut Some(&mut budget))
        .unwrap();
    assert_eq!(unord.order(), OrderTag::Unordered);
    assert_eq!(unord.summary().elems, vec![5, 5, 10, 20, 30, 30, 1]);
    unord.drop_budgeted(&mut budget);

    // Unchecked push_back / push_front
    let p0 = Seq::<i64>::new_with_order(OrderTag::Descending)
        .push_back(9)
        .unwrap();
    assert_eq!(p0.order(), OrderTag::Descending);
    let p1 = p0.push_back(8).unwrap();
    assert_eq!(p1.order(), OrderTag::Unordered);
    let p2 = Seq::<i64>::new_with_order(OrderTag::Ascending)
        .push_front(4)
        .unwrap();
    assert_eq!(p2.order(), OrderTag::Ascending);
    let p3 = p2.push_front(3).unwrap();
    assert_eq!(p3.order(), OrderTag::Unordered);
    assert_eq!(p3.to_vec(), vec![3, 4]);

    // Concat checked & unchecked
    let left: Seq<i64, OrderedSeqMonoid> = Seq::from_vec_checked_by_budgeted(
        vec![1, 2, 3],
        OrderTag::StrictlyAscending,
        &StdOrd,
        &mut Some(&mut budget),
    )
    .unwrap();
    let right: Seq<i64, OrderedSeqMonoid> = Seq::from_vec_checked_by_budgeted(
        vec![4, 5, 6],
        OrderTag::StrictlyAscending,
        &StdOrd,
        &mut Some(&mut budget),
    )
    .unwrap();
    let joined =
        Seq::concat_checked_by_budgeted(left, right, &StdOrd, &mut Some(&mut budget)).unwrap();
    assert_eq!(joined.order(), OrderTag::StrictlyAscending);
    assert_eq!(joined.summary().elems, vec![1, 2, 3, 4, 5, 6]);
    assert_eq!(joined.check_invariants_with_order(&StdOrd), Ok(()));

    // Empty concat fast paths
    let empty_a: Seq<i64, OrderedSeqMonoid> = Seq::new();
    let joined =
        Seq::concat_checked_by_budgeted(empty_a, joined, &StdOrd, &mut Some(&mut budget)).unwrap();
    let empty_b: Seq<i64, OrderedSeqMonoid> = Seq::new();
    let joined =
        Seq::concat_checked_by_budgeted(joined, empty_b, &StdOrd, &mut Some(&mut budget)).unwrap();
    assert_eq!(joined.len(), 6);

    // Filter preserves OrderTag and non-commutative monoid summary
    let evens = joined
        .filter_budgeted(|v| v % 2 == 0, &mut Some(&mut budget))
        .unwrap();
    assert_eq!(evens.order(), OrderTag::StrictlyAscending);
    assert_eq!(evens.summary().elems, vec![2, 4, 6]);
    assert_eq!(evens.check_invariants_with_order(&StdOrd), Ok(()));

    // Plain concat resets to Unordered
    let plain = Seq::concat(
        Seq::<i64>::from_vec(vec![1, 2]).unwrap(),
        Seq::<i64>::from_vec(vec![3]).unwrap(),
    )
    .unwrap();
    assert_eq!(plain.to_vec(), vec![1, 2, 3]);
    assert_eq!(plain.order(), OrderTag::Unordered);
    let plain_e1 = Seq::concat(Seq::<i64>::new(), plain).unwrap();
    let plain_e2 = Seq::concat(plain_e1, Seq::<i64>::new()).unwrap();
    assert_eq!(plain_e2.to_vec(), vec![1, 2, 3]);

    // Cleanly drop all budgeted sequences -> zero leaked nodes
    evens.drop_budgeted(&mut budget);
    joined.drop_budgeted(&mut budget);
    seq.drop_budgeted(&mut budget);
    assert_eq!(budget.stats().live_nodes, 0);
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn word_order_and_comparator_error_budget_safety() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let words: Vec<Word> = [30, 10, 20, 20, 10, 40]
            .into_iter()
            .map(Word::int)
            .collect();
        let ord = WordOrder::new(&heap);
        let mut budget = PamBudget::new();

        let seq: Seq<Word, SizeOnly> =
            Seq::from_vec_budgeted(words, &mut Some(&mut budget)).unwrap();
        let sorted = seq
            .sort_by_order_budgeted(&ord, OrderTag::Ascending, &mut Some(&mut budget))
            .unwrap();
        assert_eq!(sorted.order(), OrderTag::Ascending);
        assert_eq!(sorted.check_invariants_with_order(&ord), Ok(()));
        let ints: Vec<i64> = sorted.iter().map(|w| w.as_int().unwrap()).collect();
        assert_eq!(ints, vec![10, 10, 20, 20, 30, 40]);

        // Key-bound slice with WordOrder
        let lo = Word::int(15);
        let hi = Word::int(30);
        let sliced = sorted
            .slice_by_bounds_by_budgeted(
                &ord,
                Bound::Included(&lo),
                Bound::Included(&hi),
                &mut Some(&mut budget),
            )
            .unwrap();
        let sliced_ints: Vec<i64> = sliced.iter().map(|w| w.as_int().unwrap()).collect();
        assert_eq!(sliced_ints, vec![20, 20, 30]);
        sliced.drop_budgeted(&mut budget);

        // chunk_by with fallible WordOrder equality
        let chunks = sorted
            .chunk_by_with_eq_budgeted(
                |w| Ok(*w),
                |a, b| Ok(heap.cmp_words(*a, *b).map_err(PamError::KeyCompare)? == Ordering::Equal),
                &mut Some(&mut budget),
            )
            .unwrap();
        assert_eq!(chunks.len(), 4);
        assert_eq!(chunks[0].start_rank, 0);
        assert_eq!(chunks[0].len(), 2);
        assert_eq!(chunks[1].start_rank, 2);
        assert_eq!(chunks[1].len(), 2);
        assert_eq!(chunks[2].start_rank, 4);
        assert_eq!(chunks[2].len(), 1);
        assert_eq!(chunks[3].start_rank, 5);
        assert_eq!(chunks[3].len(), 1);
        for c in chunks {
            c.drop_budgeted(&mut budget);
        }

        // Comparator error propagation in owned ops leaks zero budget nodes!
        let bad_ord = FailOnSentinel(-999);
        let bad_word = Word::int(-999);
        let err_push_back = sorted.share().unwrap().push_back_by_budgeted(
            bad_word,
            &bad_ord,
            &mut Some(&mut budget),
        );
        assert!(matches!(
            err_push_back,
            Err(SeqError::Pam(PamError::KeyCompare(
                RtError::NotHeapPtr { .. }
            )))
        ));
        let err_push_front = sorted.share().unwrap().push_front_by_budgeted(
            bad_word,
            &bad_ord,
            &mut Some(&mut budget),
        );
        assert!(matches!(
            err_push_front,
            Err(SeqError::Pam(PamError::KeyCompare(
                RtError::NotHeapPtr { .. }
            )))
        ));

        let bad_seq = Seq::<Word>::from_vec_with_trusted_order_budgeted(
            vec![bad_word],
            OrderTag::Ascending,
            &mut Some(&mut budget),
        )
        .unwrap();
        let err_concat = Seq::concat_checked_by_budgeted(
            sorted.share().unwrap(),
            bad_seq,
            &bad_ord,
            &mut Some(&mut budget),
        );
        assert!(matches!(
            err_concat,
            Err(SeqError::Pam(PamError::KeyCompare(
                RtError::NotHeapPtr { .. }
            )))
        ));

        let err_slice = sorted.share().unwrap().into_slice_by_bounds_by_budgeted(
            &bad_ord,
            Bound::Included(&bad_word),
            Bound::Unbounded,
            &mut Some(&mut budget),
        );
        assert!(matches!(
            err_slice,
            Err(SeqError::Pam(PamError::KeyCompare(
                RtError::NotHeapPtr { .. }
            )))
        ));

        let err_chunk = sorted.share().unwrap().into_chunk_by_with_eq_budgeted(
            |_| {
                Err::<i64, _>(SeqError::Pam(PamError::KeyCompare(RtError::NotHeapPtr {
                    tag: 0,
                })))
            },
            |a, b| Ok(a == b),
            &mut Some(&mut budget),
        );
        assert!(err_chunk.is_err());

        sorted.drop_budgeted(&mut budget);
        assert_eq!(budget.stats().live_nodes, 0);

        // Also exercise WordOrder on real heap-allocated UTF-8 ropes
        let r_c = heap.alloc_rope_str("charlie").unwrap();
        let r_a = heap.alloc_rope_str("alpha").unwrap();
        let r_b = heap.alloc_rope_str("bravo").unwrap();
        let rope_ord = WordOrder::new(&heap);
        let rope_seq = Seq::<Word>::from_vec(vec![r_c, r_a, r_b])
            .unwrap()
            .sort_by_order(&rope_ord, OrderTag::Ascending)
            .unwrap();
        assert_eq!(rope_seq.order(), OrderTag::StrictlyAscending);
        assert_eq!(rope_seq.to_vec(), vec![r_a, r_b, r_c]);
        drop(rope_seq);
        for r in [r_a, r_b, r_c] {
            heap.dec_rc(r).unwrap();
        }
        assert_eq!(heap.stats().live_objects, 0);
    }
}
