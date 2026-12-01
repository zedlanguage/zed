//! Comprehensive unit tests for `id`, `arena`, `bitset`, `union_find`, and `radix`.

use zed_ds::{
    Arena, BitSet, DenseMap, DsError, Id, NodeId, UnionFind, radix_sort_by_u32, radix_sort_by_u64,
};

#[derive(Debug, PartialEq, Eq)]
struct NonClone(i32);

#[test]
fn id_arena_and_dense_map_non_clone_and_determinism() {
    assert_eq!(u32::from_u32(7).to_u32(), 7);
    assert_eq!(u32::from_u32(7).index(), 7);
    assert_eq!(NodeId::from_index(4), Some(NodeId(4)));
    assert_eq!(NodeId(4).to_string(), "n4");
    assert_eq!(<NodeId as Id>::from_u32(4), NodeId(4));
    assert_eq!(Id::to_u32(NodeId(4)), 4);

    let mut arena: Arena<NodeId, String> = Arena::with_capacity(4);
    assert!(arena.is_empty());
    let a = arena.try_push("alpha".to_owned()).unwrap();
    let b = arena.push("beta".to_owned());
    let c = arena.try_push("gamma".to_owned()).unwrap();
    assert_eq!(arena.len(), 3);
    assert!(!arena.is_empty());
    assert_eq!(arena.get(a).map(String::as_str), Some("alpha"));
    assert_eq!(arena.get(NodeId(99)), None);
    *arena.get_mut(b).unwrap() = "BETA".to_owned();
    assert_eq!(arena.as_slice(), &["alpha", "BETA", "gamma"]);
    assert_eq!(arena.values().count(), 3);

    let enumerated: Vec<(NodeId, &str)> = arena
        .iter_enumerated()
        .map(|(id, s)| (id, s.as_str()))
        .collect();
    assert_eq!(enumerated, vec![(a, "alpha"), (b, "BETA"), (c, "gamma")]);
    for (_, s) in arena.iter_enumerated_mut() {
        s.push('!');
    }
    let cloned = arena.clone();
    assert_eq!(arena, cloned);
    assert!(format!("{arena:?}").contains("alpha!"));
    assert_eq!(Arena::<NodeId, u8>::default().len(), 0);

    // DenseMap works with non-Clone values and maintains ascending-ID iteration and semantic Eq.
    let mut map: DenseMap<NodeId, NonClone> = DenseMap::with_capacity(8);
    assert!(map.is_empty());
    assert_eq!(map.insert(c, NonClone(30)), None);
    assert_eq!(map.insert(a, NonClone(10)), None);
    assert_eq!(map.insert(a, NonClone(11)), Some(NonClone(10)));
    assert_eq!(map.len(), 2);
    assert!(map.contains_key(a));
    assert!(!map.contains_key(b));
    assert_eq!(map.get(c), Some(&NonClone(30)));
    map.get_mut(c).unwrap().0 = 33;
    assert_eq!(map.get_or_insert_with(b, || NonClone(20)).0, 20);
    assert_eq!(map.get_or_insert_with(b, || NonClone(999)).0, 20);
    assert_eq!(map.keys().collect::<Vec<_>>(), vec![a, b, c]);
    assert_eq!(
        map.values().map(|v| v.0).collect::<Vec<_>>(),
        vec![11, 20, 33]
    );
    for (_, v) in map.iter_mut() {
        v.0 += 1;
    }
    assert_eq!(map.remove(c), Some(NonClone(34)));
    assert_eq!(map.remove(c), None);
    assert_eq!(map.remove(NodeId(99)), None);
    assert_eq!(map.get_or_insert_with(NodeId(9), || NonClone(99)).0, 99);
    assert_eq!(map.remove(NodeId(9)), Some(NonClone(99)));

    // A1-29: caught unwind inside `get_or_insert_with` leaves `len` uncorrupted.
    let mut unwind_map: DenseMap<NodeId, NonClone> = DenseMap::new();
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = unwind_map.get_or_insert_with(NodeId(3), || -> NonClone {
            std::panic::resume_unwind(Box::new("factory failed"));
        });
    }));
    assert!(res.is_err());
    assert_eq!(unwind_map.len(), 0);
    assert!(unwind_map.is_empty());
    assert_eq!(unwind_map.iter().count(), 0);

    let mut other: DenseMap<NodeId, NonClone> = DenseMap::default();
    other.insert(b, NonClone(21));
    other.insert(a, NonClone(12));
    assert_eq!(map, other);
    other.insert(NodeId(50), NonClone(1));
    assert_ne!(map, other);
    assert!(format!("{map:?}").contains("NonClone"));

    let mut cloned_map: DenseMap<u32, u32> = DenseMap::new();
    cloned_map.insert(2, 4);
    assert_eq!(cloned_map.clone(), cloned_map);
    map.clear();
    assert!(map.is_empty());

    assert!(
        DsError::CapacityOverflow { what: "arena" }
            .to_string()
            .contains("arena")
    );
    assert!(
        DsError::NodeOutOfBounds {
            node: NodeId(5),
            node_count: 3
        }
        .to_string()
        .contains("out of bounds")
    );
}

#[test]
fn union_find_equality_is_partition_semantic_and_bitset_clear_is_sparse() {
    // C1-03(1): `same_set` path halving must never break `a == b`.
    let mut a = UnionFind::with_len(4);
    a.union(0, 1);
    a.union(2, 3);
    a.union(0, 2);
    let mut b = a.clone();
    assert_eq!(a, b);
    assert!(b.same_set(3, 0));
    assert_eq!(a, b);

    // C1-03(2): different union orders inducing identical partitions compare equal.
    let mut uf1 = UnionFind::with_len(4);
    uf1.union(0, 1);
    uf1.union(1, 2);
    let mut uf2 = UnionFind::with_len(4);
    uf2.union(1, 2);
    uf2.union(0, 1);
    assert_eq!(uf1, uf2);

    // Distinct partitions and distinct lengths compare unequal.
    let mut uf3 = UnionFind::with_len(4);
    uf3.union(0, 1);
    uf3.union(2, 3);
    assert_ne!(uf1, uf3);
    assert_ne!(uf1, UnionFind::with_len(3));

    // A1-32: `BitSet::clear` drops logical word length so repeated clears stay O(1).
    let mut bs = BitSet::new();
    bs.insert(10_000);
    assert!(!bs.is_empty());
    bs.clear();
    assert!(bs.is_empty());
    assert_eq!(bs.count_ones(), 0);
    assert_eq!(bs, BitSet::new());
    bs.insert(3);
    assert!(bs.contains(3));
    assert!(!bs.contains(10_000));
}

#[test]
fn bitset_word_parallel_ops_and_iteration() {
    let mut a = BitSet::with_capacity(200);
    assert!(a.is_empty());
    assert_eq!(a.count_ones(), 0);
    assert_eq!(a.ones().collect::<Vec<_>>(), Vec::<usize>::new());
    assert!(!a.remove(10));

    for bit in [0, 1, 63, 64, 127, 128, 199] {
        assert!(a.insert(bit));
        assert!(!a.insert(bit));
        assert!(a.contains(bit));
    }
    assert!(!a.contains(2));
    assert!(!a.contains(1000));
    assert_eq!(a.count_ones(), 7);
    assert_eq!(
        a.ones().collect::<Vec<_>>(),
        vec![0, 1, 63, 64, 127, 128, 199]
    );

    let mut b = BitSet::new();
    for bit in [1, 64, 128, 250] {
        b.insert(bit);
    }
    assert!(!a.is_subset(&b));
    assert!(!a.is_disjoint(&b));

    let mut u = a.clone();
    assert!(u.union_with(&b));
    assert!(!u.union_with(&b));
    assert!(a.is_subset(&u));
    assert!(b.is_subset(&u));
    assert_eq!(
        u.ones().collect::<Vec<_>>(),
        vec![0, 1, 63, 64, 127, 128, 199, 250]
    );

    let mut inter = a.clone();
    assert!(inter.intersect_with(&b));
    assert!(!inter.intersect_with(&b));
    assert_eq!(inter.ones().collect::<Vec<_>>(), vec![1, 64, 128]);

    let mut diff = a.clone();
    assert!(diff.difference_with(&b));
    assert!(!diff.difference_with(&b));
    assert_eq!(diff.ones().collect::<Vec<_>>(), vec![0, 63, 127, 199]);
    assert!(diff.is_disjoint(&b));

    // Trailing zero words do not affect semantic equality.
    assert!(diff.remove(199));
    assert!(!diff.remove(199));
    let mut small = BitSet::new();
    for bit in [0, 63, 127] {
        small.insert(bit);
    }
    assert_eq!(diff, small);
    assert!(small.is_subset(&diff));

    diff.clear();
    assert!(diff.is_empty());
    assert_eq!(diff, BitSet::new());
}

#[test]
fn union_find_deterministic_roots_and_classes() {
    let mut uf = UnionFind::new();
    assert!(uf.is_empty());
    assert!(!format!("{uf:?}").is_empty());
    let x0 = uf.make_set().unwrap();
    let x1 = uf.make_set().unwrap();
    let x2 = uf.make_set().unwrap();
    assert_eq!((x0, x1, x2), (0, 1, 2));
    assert_eq!(uf.len(), 3);
    assert!(!uf.is_empty());

    // Equal-rank merge picks smaller ID deterministically regardless of arg order.
    let (r, changed) = uf.union_changed(x2, x0);
    assert_eq!((r, changed), (0, true));
    assert_eq!(uf.union_changed(x0, x2), (0, false));
    assert!(uf.same_set(x0, x2));
    assert!(!uf.same_set(x0, x1));
    assert_eq!(uf.find_immutable(x2), 0);
    // Out-of-bounds inputs never panic.
    assert_eq!(uf.find(99), 99);
    assert_eq!(uf.find_immutable(99), 99);
    assert_eq!(uf.union_changed(99, 100), (99, false));

    let mut big = UnionFind::with_len(12);
    for i in 0..5u32 {
        big.union(i, i + 1);
    }
    for i in 6..10u32 {
        big.union(i, i + 1);
    }
    // Exercise both rank_a > rank_b and rank_b > rank_a branches, plus Default.
    assert_eq!(big.union(11, 0), 0);
    assert_eq!(big.union(0, 10), 0);
    assert_eq!(big.find(10), 0);
    assert_eq!(
        big.classes(),
        vec![vec![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]
    );
    assert!(UnionFind::default().is_empty());
}

#[test]
fn radix_sort_handles_empty_uniform_non_clone_stability_and_full_64bit() {
    // Empty, single-element, and already-sorted slices (both u32 and u64).
    let mut empty32: Vec<u32> = Vec::new();
    radix_sort_by_u32(&mut empty32, |&x| x);
    let mut one32 = vec![7u32];
    radix_sort_by_u32(&mut one32, |&x| x);
    assert_eq!(one32, vec![7]);

    let mut empty64: Vec<u64> = Vec::new();
    radix_sort_by_u64(&mut empty64, |&x| x);
    let mut one64 = vec![42u64];
    radix_sort_by_u64(&mut one64, |&x| x);
    assert_eq!(one64, vec![42]);

    let mut sorted32 = vec![1u32, 2, 300, 70_000, 1_000_000];
    radix_sort_by_u32(&mut sorted32, |&x| x);
    assert_eq!(sorted32, vec![1, 2, 300, 70_000, 1_000_000]);

    let mut sorted64 = vec![1u64, 2, 300, 1 << 40, u64::MAX];
    radix_sort_by_u64(&mut sorted64, |&x| x);
    assert_eq!(sorted64, vec![1, 2, 300, 1 << 40, u64::MAX]);

    // All-equal keys skip all passes cleanly.
    let mut same32 = vec![7u32; 16];
    radix_sort_by_u32(&mut same32, |&x| x);
    assert_eq!(same32, vec![7u32; 16]);
    let mut same64 = vec![9u64; 16];
    radix_sort_by_u64(&mut same64, |&x| x);
    assert_eq!(same64, vec![9u64; 16]);

    // Stability with non-Clone payload across u32 and u64 keys (odd & even pass counts).
    let mut items32: Vec<(u32, NonClone)> = vec![
        (0x0003_0001, NonClone(0)),
        (0x0001_0002, NonClone(1)),
        (0x0003_0001, NonClone(2)),
        (0x0000_0000, NonClone(3)),
        (0xFFFF_FFFF, NonClone(4)),
        (0x0001_0002, NonClone(5)),
    ];
    let mut expected32: Vec<(u32, i32)> = items32.iter().map(|(k, v)| (*k, v.0)).collect();
    expected32.sort_by_key(|(k, _)| *k);
    radix_sort_by_u32(&mut items32, |(k, _)| *k);
    assert_eq!(
        items32.iter().map(|(k, v)| (*k, v.0)).collect::<Vec<_>>(),
        expected32
    );

    // Pseudo-random full 64-bit keys + ties checking exact stability vs std sort.
    let mut state = 0x1234_5678_9ABC_DEF0u64;
    let mut items64: Vec<(u64, NonClone)> = (0..500i32)
        .map(|i| {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let key = if i % 7 == 0 { state & 0xFF } else { state };
            (key, NonClone(i))
        })
        .collect();
    let mut expected64: Vec<(u64, i32)> = items64.iter().map(|(k, v)| (*k, v.0)).collect();
    expected64.sort_by_key(|(k, _)| *k);
    radix_sort_by_u64(&mut items64, |(k, _)| *k);
    assert_eq!(
        items64.iter().map(|(k, v)| (*k, v.0)).collect::<Vec<_>>(),
        expected64
    );

    // Odd number of non-trivial passes (only 1 byte varies -> exercises `in_scratch == true`).
    let mut odd32: Vec<u32> = (0..300u32).rev().map(|x| x & 0xFF).collect();
    let mut exp_odd32 = odd32.clone();
    exp_odd32.sort_unstable();
    radix_sort_by_u32(&mut odd32, |&x| x);
    assert_eq!(odd32, exp_odd32);

    let mut odd64: Vec<u64> = (0..300u64).rev().map(|x| x & 0xFF).collect();
    let mut exp_odd64 = odd64.clone();
    exp_odd64.sort_unstable();
    radix_sort_by_u64(&mut odd64, |&x| x);
    assert_eq!(odd64, exp_odd64);
}
