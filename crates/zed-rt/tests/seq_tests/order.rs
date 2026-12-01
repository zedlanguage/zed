//! Order-tag lattice, constructors, accessors, iterators, and invariants.

use std::cmp::Ordering;

use zed_rt::{
    OrderTag, PamError, Seq, SeqError, SortStrategy, StdOrd, SumI64, decide_sort_strategy,
};

#[test]
fn order_tag_lattice_algebra_and_strategies() {
    let tags = [
        OrderTag::Unordered,
        OrderTag::Ascending,
        OrderTag::Descending,
        OrderTag::StrictlyAscending,
        OrderTag::StrictlyDescending,
        OrderTag::KeyOrdered {
            key_id: 7,
            ascending: true,
            strict: false,
        },
        OrderTag::KeyOrdered {
            key_id: 7,
            ascending: true,
            strict: true,
        },
        OrderTag::KeyOrdered {
            key_id: 7,
            ascending: false,
            strict: false,
        },
        OrderTag::KeyOrdered {
            key_id: 7,
            ascending: false,
            strict: true,
        },
        OrderTag::KeyOrdered {
            key_id: 9,
            ascending: true,
            strict: true,
        },
    ];
    for &t in &tags {
        assert_eq!(t.reversed().reversed(), t);
        assert_eq!(t.after_slice(), t);
        assert_eq!(t.after_filter(), t);
        assert!(t.is_compatible_with(OrderTag::Unordered));
        assert!(t.is_compatible_with(t));
        assert!(t.is_compatible_with(t.relaxed()));
        assert_eq!(t.with_strict(false), t.relaxed());
        assert_eq!(t.is_strict(), t.reversed().is_strict());
        assert_eq!(t.is_ordered(), t != OrderTag::Unordered);
        assert_eq!(t.is_ascending().is_some(), t.is_ordered());
        assert_eq!(
            t.is_element_ordered(),
            t.is_ordered() && t.key_id().is_none()
        );
        assert_eq!(decide_sort_strategy(t, t, 100), SortStrategy::ElideNoOp);
        assert_eq!(
            decide_sort_strategy(OrderTag::Unordered, t, 1),
            SortStrategy::ElideNoOp
        );
    }

    assert!(OrderTag::StrictlyAscending.is_compatible_with(OrderTag::Ascending));
    assert!(!OrderTag::Ascending.is_compatible_with(OrderTag::StrictlyAscending));
    assert!(OrderTag::StrictlyDescending.is_compatible_with(OrderTag::Descending));
    assert!(!OrderTag::Descending.is_compatible_with(OrderTag::StrictlyDescending));
    assert_eq!(OrderTag::Unordered.with_strict(true), OrderTag::Unordered);
    assert_eq!(
        OrderTag::Ascending.with_strict(true),
        OrderTag::StrictlyAscending
    );
    assert_eq!(
        OrderTag::Descending.with_strict(true),
        OrderTag::StrictlyDescending
    );
    assert_eq!(
        OrderTag::KeyOrdered {
            key_id: 7,
            ascending: true,
            strict: false,
        }
        .with_strict(true),
        OrderTag::KeyOrdered {
            key_id: 7,
            ascending: true,
            strict: true,
        }
    );

    assert_eq!(
        decide_sort_strategy(OrderTag::StrictlyDescending, OrderTag::Ascending, 10),
        SortStrategy::ReverseStrict
    );
    assert_eq!(
        decide_sort_strategy(OrderTag::Descending, OrderTag::Ascending, 10),
        SortStrategy::ReverseStableRuns
    );
    assert_eq!(
        decide_sort_strategy(OrderTag::Descending, OrderTag::StrictlyAscending, 10),
        SortStrategy::StableMergeSort
    );
    assert_eq!(
        decide_sort_strategy(
            OrderTag::KeyOrdered {
                key_id: 7,
                ascending: false,
                strict: true,
            },
            OrderTag::KeyOrdered {
                key_id: 7,
                ascending: true,
                strict: false,
            },
            10,
        ),
        SortStrategy::ReverseStrict
    );
    assert_eq!(
        decide_sort_strategy(
            OrderTag::KeyOrdered {
                key_id: 7,
                ascending: false,
                strict: false,
            },
            OrderTag::KeyOrdered {
                key_id: 9,
                ascending: true,
                strict: false,
            },
            10,
        ),
        SortStrategy::StableMergeSort
    );

    // Pair satisfaction across all variants
    assert!(OrderTag::Unordered.satisfies_pair(Ordering::Greater));
    assert!(OrderTag::Ascending.satisfies_pair(Ordering::Equal));
    assert!(!OrderTag::StrictlyAscending.satisfies_pair(Ordering::Equal));
    assert!(OrderTag::StrictlyAscending.satisfies_pair(Ordering::Less));
    assert!(OrderTag::Descending.satisfies_pair(Ordering::Equal));
    assert!(!OrderTag::StrictlyDescending.satisfies_pair(Ordering::Equal));
    assert!(OrderTag::StrictlyDescending.satisfies_pair(Ordering::Greater));

    // Concat boundary algebra
    assert_eq!(
        OrderTag::after_concat_boundary(
            OrderTag::StrictlyAscending,
            OrderTag::StrictlyAscending,
            Ordering::Less
        ),
        OrderTag::StrictlyAscending
    );
    assert_eq!(
        OrderTag::after_concat_boundary(
            OrderTag::StrictlyAscending,
            OrderTag::Ascending,
            Ordering::Less
        ),
        OrderTag::Ascending
    );
    assert_eq!(
        OrderTag::after_concat_boundary(
            OrderTag::StrictlyAscending,
            OrderTag::StrictlyAscending,
            Ordering::Equal
        ),
        OrderTag::Ascending
    );
    assert_eq!(
        OrderTag::after_concat_boundary(
            OrderTag::StrictlyAscending,
            OrderTag::StrictlyAscending,
            Ordering::Greater
        ),
        OrderTag::Unordered
    );
    assert_eq!(
        OrderTag::after_concat_boundary(
            OrderTag::StrictlyDescending,
            OrderTag::StrictlyDescending,
            Ordering::Greater
        ),
        OrderTag::StrictlyDescending
    );
    assert_eq!(
        OrderTag::after_concat_boundary(
            OrderTag::Descending,
            OrderTag::StrictlyDescending,
            Ordering::Greater
        ),
        OrderTag::Descending
    );
    assert_eq!(
        OrderTag::after_concat_boundary(
            OrderTag::StrictlyDescending,
            OrderTag::StrictlyDescending,
            Ordering::Equal
        ),
        OrderTag::Descending
    );
    assert_eq!(
        OrderTag::after_concat_boundary(
            OrderTag::StrictlyDescending,
            OrderTag::StrictlyDescending,
            Ordering::Less
        ),
        OrderTag::Unordered
    );
    let ka = OrderTag::KeyOrdered {
        key_id: 5,
        ascending: true,
        strict: true,
    };
    let kd = OrderTag::KeyOrdered {
        key_id: 5,
        ascending: false,
        strict: true,
    };
    assert_eq!(OrderTag::after_concat_boundary(ka, ka, Ordering::Less), ka);
    assert_eq!(
        OrderTag::after_concat_boundary(ka, ka, Ordering::Equal),
        ka.relaxed()
    );
    assert_eq!(
        OrderTag::after_concat_boundary(ka, ka, Ordering::Greater),
        OrderTag::Unordered
    );
    assert_eq!(
        OrderTag::after_concat_boundary(kd, kd, Ordering::Greater),
        kd
    );
    assert_eq!(
        OrderTag::after_concat_boundary(kd, kd, Ordering::Less),
        OrderTag::Unordered
    );
    assert_eq!(
        OrderTag::after_concat_boundary(ka, kd, Ordering::Less),
        OrderTag::Unordered
    );
}

#[test]
fn constructors_accessors_iterators_and_invariants() {
    let empty: Seq<i64, SumI64> = Seq::default();
    assert!(empty.is_empty());
    assert_eq!(empty.len(), 0);
    assert_eq!(empty.order(), OrderTag::Unordered);
    assert_eq!(empty.summary(), 0);
    assert!(empty.is_unique());
    assert_eq!(empty.root_refcount(), 0);
    assert_eq!(empty.first(), None);
    assert_eq!(empty.last(), None);
    assert_eq!(empty.iter().len(), 0);
    assert_eq!(empty.rev_iter().len(), 0);
    assert_eq!(empty.check_invariants(), Ok(()));
    assert_eq!(empty.check_invariants_with_order(&StdOrd), Ok(()));
    assert!(matches!(
        empty.nth(0),
        Err(SeqError::Pam(PamError::OutOfBounds { rank: 0, len: 0 }))
    ));
    assert!(format!("{empty:?}").contains("Seq"));

    let s1: Seq<i64, SumI64> = Seq::singleton(42).unwrap();
    assert_eq!(s1.len(), 1);
    assert_eq!(s1.first(), Some(&42));
    assert_eq!(s1.last(), Some(&42));
    assert_eq!(s1.nth(0).unwrap(), &42);
    assert_eq!(s1.summary(), 42);
    assert!(s1.is_unique());
    assert_eq!(s1.root_refcount(), 1);

    let s1_ord: Seq<i64> = Seq::singleton_with_order(7, OrderTag::StrictlyAscending).unwrap();
    assert_eq!(s1_ord.order(), OrderTag::StrictlyAscending);

    let checked: Seq<i64, SumI64> =
        Seq::from_vec_checked(vec![1, 2, 2, 5, 9], OrderTag::Ascending).unwrap();
    assert_eq!(checked.order(), OrderTag::Ascending);
    assert_eq!(checked.summary(), 19);
    assert_eq!(checked.verify_order(OrderTag::Unordered), Ok(()));
    assert_eq!(checked.verify_order(OrderTag::Ascending), Ok(()));
    assert_eq!(
        checked.verify_order(OrderTag::StrictlyAscending),
        Err(SeqError::OrderViolation {
            order: OrderTag::StrictlyAscending,
            rank: 2,
        })
    );
    assert_eq!(
        Seq::<i64>::from_vec_checked(vec![1, 3, 2], OrderTag::Ascending).err(),
        Some(SeqError::OrderViolation {
            order: OrderTag::Ascending,
            rank: 2,
        })
    );

    let upgraded = Seq::<i64>::from_vec(vec![10, 20, 30])
        .unwrap()
        .with_verified_order_by(OrderTag::StrictlyAscending, &StdOrd)
        .unwrap();
    assert_eq!(upgraded.order(), OrderTag::StrictlyAscending);
    assert_eq!(upgraded.check_invariants_with_order(&StdOrd), Ok(()));

    let fwd: Vec<i64> = upgraded.iter().copied().collect();
    let rev: Vec<i64> = upgraded.rev_iter().copied().collect();
    assert_eq!(fwd, vec![10, 20, 30]);
    assert_eq!(rev, vec![30, 20, 10]);
    assert_eq!(upgraded.to_vec(), vec![10, 20, 30]);

    let shared = upgraded.share().unwrap();
    assert_eq!(upgraded, shared);
    assert!(!upgraded.is_unique());
    assert_eq!(upgraded.root_refcount(), 2);
}
