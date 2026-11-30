//! Tests for `CanonicalF64Sum` (`design/03-03 §3.4` bit-identical right-to-left
//! binary-decomposition parity), `ExactF64Sum` associative exact IEEE-754 summation,
//! and `50_000`-node iterative PAM construction, scan, and drop safety.

use zed_rt::{
    CANON_NAN_BITS, CanonicalF64Sum, ExactF64Acc, ExactF64Sum, PamBudget, PamTree, SizeOnly, SumI64,
};

/// Direct recursive `design/03-03 §3.4` binary-decomposition reference.
fn ref_reduce_tree(xs: &[f64]) -> f64 {
    fn canon(x: f64) -> f64 {
        if x.is_nan() {
            f64::from_bits(CANON_NAN_BITS)
        } else {
            x
        }
    }
    match xs.len() {
        0 => -0.0,
        1 => canon(xs[0]),
        n => {
            let p = 1usize << (usize::BITS - 1 - (n - 1).leading_zeros());
            canon(ref_reduce_tree(&xs[..p]) + ref_reduce_tree(&xs[p..]))
        }
    }
}

#[test]
fn canonical_f64_sum_bit_identical_design_03_03_parity() {
    let mut empty = CanonicalF64Sum::default();
    assert!(empty.is_empty());
    assert_eq!(empty.len(), 0);
    assert_eq!(empty.finish().to_bits(), (-0.0f64).to_bits());
    empty.push(-0.0);
    assert_eq!(empty.len(), 1);
    assert_eq!(empty.finish().to_bits(), (-0.0f64).to_bits());

    // Classic non-associative triples proving exact right-to-left binary decomposition.
    for triple in [
        [0.1_f64, 0.2, 0.3],
        [1e16, -1e16, 1.0],
        [1e16, 1.0, -1e16],
        [-0.0, -0.0, -0.0],
        [-0.0, 0.0, -0.0],
        [f64::INFINITY, 1.0, f64::NEG_INFINITY],
        [f64::from_bits(0x7ff8_0000_0000_0123), 1.0, 2.0],
    ] {
        let got = CanonicalF64Sum::reduce_slice(&triple);
        let expected = ref_reduce_tree(&triple);
        assert_eq!(got.to_bits(), expected.to_bits(), "mismatch on {triple:?}");
    }

    // Sweep EVERY length 0..=129 across mixed magnitudes & signs.
    let mut seed = 0xfeed_face_cafe_babeu64;
    let pool: Vec<f64> = (0..130)
        .map(|i| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let mant = ((seed >> 12) as f64) / ((1u64 << 52) as f64);
            let scale = 10.0_f64.powi((i % 15) - 7);
            if i % 3 == 0 {
                -mant * scale
            } else {
                mant * scale
            }
        })
        .collect();
    for len in 0..=129 {
        let slice = &pool[..len];
        let expected = ref_reduce_tree(slice);
        assert_eq!(
            CanonicalF64Sum::reduce_slice(slice).to_bits(),
            expected.to_bits()
        );
        assert_eq!(
            CanonicalF64Sum::reduce_iter(slice.iter().copied()).to_bits(),
            expected.to_bits()
        );
    }

    // Verify complete WB tree-shape independence across 3 distinct construction histories.
    let data = &pool[..77];
    let t_sorted: PamTree<i64, f64, ExactF64Sum> =
        PamTree::from_sorted(data.iter().enumerate().map(|(i, &x)| (i as i64, x))).unwrap();
    let mut t_asc: PamTree<i64, f64, ExactF64Sum> = PamTree::new();
    let mut t_desc: PamTree<i64, f64, ExactF64Sum> = PamTree::new();
    for (i, &x) in data.iter().enumerate() {
        t_asc = t_asc.insert(i as i64, x).unwrap();
    }
    for (i, &x) in data.iter().enumerate().rev() {
        t_desc = t_desc.insert(i as i64, x).unwrap();
    }
    let exp_all = ref_reduce_tree(data).to_bits();
    assert_eq!(t_sorted.canonical_f64_sum(|_, &v| v).to_bits(), exp_all);
    assert_eq!(t_asc.canonical_f64_sum(|_, &v| v).to_bits(), exp_all);
    assert_eq!(t_desc.canonical_f64_sum(|_, &v| v).to_bits(), exp_all);

    // Range canonical f64 sum & prefix scans (inclusive + exclusive)
    assert_eq!(
        t_asc.range_canonical_f64_sum(&50, &10, |_, &v| v).to_bits(),
        (-0.0f64).to_bits()
    );
    for (lo, hi) in [(0, 0), (0, 76), (5, 29), (13, 61), (40, 42)] {
        let exp = ref_reduce_tree(&data[lo..=hi]).to_bits();
        assert_eq!(
            t_asc
                .range_canonical_f64_sum(&(lo as i64), &(hi as i64), |_, &v| v)
                .to_bits(),
            exp
        );
    }
    let p_incl = t_desc
        .canonical_f64_prefix_scan_inclusive(|_, &v| v)
        .unwrap();
    let p_excl = t_desc
        .canonical_f64_prefix_scan_exclusive(|_, &v| v)
        .unwrap();
    for i in 0..data.len() {
        assert_eq!(
            p_incl.lookup(&(i as i64)).unwrap().to_bits(),
            ref_reduce_tree(&data[..=i]).to_bits()
        );
        assert_eq!(
            p_excl.lookup(&(i as i64)).unwrap().to_bits(),
            ref_reduce_tree(&data[..i]).to_bits()
        );
    }
}

#[test]
fn exact_f64_sum_associativity_and_ieee_edge_cases() {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let data: Vec<f64> = (0..64)
        .map(|i| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let m = ((seed >> 12) as f64) / ((1u64 << 52) as f64);
            let s = 10.0_f64.powi((i % 13) - 6);
            if i % 2 == 0 { m * s } else { -m * s }
        })
        .collect();
    let t_sorted: PamTree<i64, f64, ExactF64Sum> =
        PamTree::from_sorted(data.iter().enumerate().map(|(i, &x)| (i as i64, x))).unwrap();
    let mut t_asc: PamTree<i64, f64, ExactF64Sum> = PamTree::new();
    let mut t_desc: PamTree<i64, f64, ExactF64Sum> = PamTree::new();
    for (i, &x) in data.iter().enumerate() {
        t_asc = t_asc.insert(i as i64, x).unwrap();
    }
    for (i, &x) in data.iter().enumerate().rev() {
        t_desc = t_desc.insert(i as i64, x).unwrap();
    }
    assert_eq!(t_sorted.summary(), t_asc.summary());
    assert_eq!(t_asc.summary(), t_desc.summary());

    let r_sum = t_asc.range_summary(&10, &35);
    let brute_exact = data[10..=35].iter().fold(ExactF64Acc::identity(), |a, &x| {
        a.combine(&ExactF64Acc::from_f64(x))
    });
    assert_eq!(r_sum, brute_exact);

    // Exact cancellation, identity, subnormals, overflow, ties-to-even, ±inf, NaN.
    assert_eq!(
        ExactF64Acc::identity().to_f64().to_bits(),
        (-0.0f64).to_bits()
    );
    let mut cancel: PamTree<i64, f64, ExactF64Sum> = PamTree::new();
    for (k, v) in [(1, 1e16), (2, 1.0), (3, -1e16)] {
        cancel = cancel.insert(k, v).unwrap();
    }
    assert_eq!(cancel.summary().to_f64(), 1.0);

    let tiny = f64::from_bits(1);
    let sub_sum = ExactF64Acc::from_f64(tiny).combine(&ExactF64Acc::from_f64(tiny));
    assert_eq!(sub_sum.to_f64().to_bits(), 2);
    let neg_sub = ExactF64Acc::from_f64(-tiny);
    assert_eq!(sub_sum.combine(&neg_sub).to_f64().to_bits(), 1);
    assert_eq!(
        ExactF64Acc::from_f64(tiny)
            .combine(&neg_sub)
            .to_f64()
            .to_bits(),
        0.0f64.to_bits()
    );
    assert_eq!(
        ExactF64Acc::from_f64(-0.0)
            .combine(&ExactF64Acc::from_f64(-0.0))
            .to_f64()
            .to_bits(),
        (-0.0f64).to_bits()
    );
    assert_eq!(
        ExactF64Acc::from_f64(f64::MAX)
            .combine(&ExactF64Acc::from_f64(f64::MAX))
            .to_f64(),
        f64::INFINITY
    );
    assert_eq!(
        ExactF64Acc::from_f64(-f64::MAX)
            .combine(&ExactF64Acc::from_f64(-f64::MAX))
            .to_f64(),
        f64::NEG_INFINITY
    );
    assert_eq!(
        ExactF64Acc::from_f64(f64::INFINITY)
            .combine(&ExactF64Acc::from_f64(f64::NEG_INFINITY))
            .to_f64()
            .to_bits(),
        CANON_NAN_BITS
    );
    assert_eq!(
        ExactF64Acc::from_f64(f64::INFINITY)
            .combine(&ExactF64Acc::from_f64(1.0))
            .to_f64(),
        f64::INFINITY
    );
    assert_eq!(
        ExactF64Acc::from_f64(f64::NEG_INFINITY)
            .combine(&ExactF64Acc::from_f64(1.0))
            .to_f64(),
        f64::NEG_INFINITY
    );
    assert_eq!(
        ExactF64Acc::from_f64(f64::NAN)
            .combine(&ExactF64Acc::from_f64(1.0))
            .to_f64()
            .to_bits(),
        CANON_NAN_BITS
    );
    // Ties-to-even rounding carry into next exponent: (2^53 - 1) + 0.5 -> 2^53
    let max_odd = ((1u64 << 53) - 1) as f64;
    let rounded = ExactF64Acc::from_f64(max_odd).combine(&ExactF64Acc::from_f64(0.5));
    assert_eq!(rounded.to_f64(), (1u64 << 53) as f64);
    // Empty right identity
    let one = ExactF64Acc::from_f64(3.5);
    assert_eq!(one.combine(&ExactF64Acc::identity()), one);
    // Negative power-of-two exact carry
    let neg_val = ExactF64Acc::from_f64(-2.0).combine(&ExactF64Acc::from_f64(-0.25));
    assert_eq!(neg_val.to_f64(), -2.25);
}

#[test]
fn fifty_thousand_node_iterative_build_scan_and_drop() {
    const N: usize = 50_000;
    let mut budget = PamBudget::new();
    let tree: PamTree<i64, i64, SumI64> =
        PamTree::from_sorted_budgeted((0..N).map(|k| (k as i64, k as i64)), &mut Some(&mut budget))
            .unwrap();
    assert_eq!(tree.len(), N as u64);
    assert_eq!(tree.summary(), (N as i128) * ((N as i128) - 1) / 2);
    assert_eq!(tree.nth(25_000), Ok((&25_000, &25_000)));
    assert_eq!(tree.rank(&25_000), 25_000);
    assert_eq!(
        tree.range_summary(&10_000, &39_999),
        (10_000i128..40_000).sum()
    );
    assert_eq!(tree.check_invariants(), Ok(()));

    let scanned: PamTree<i64, i128, SizeOnly> = tree
        .prefix_scan_budgeted(true, &mut Some(&mut budget))
        .unwrap();
    assert_eq!(scanned.len(), N as u64);
    assert_eq!(
        scanned.lookup(&((N - 1) as i64)),
        Some(&((N as i128) * ((N as i128) - 1) / 2))
    );
    scanned.drop_budgeted(&mut budget);
    tree.drop_budgeted(&mut budget);
    assert_eq!(budget.stats().live_nodes, 0);
    assert_eq!(budget.stats().live_bytes, 0);

    // Also build 50,000 nodes by sequential ascending inserts and drop via Drop impl.
    let mut seq: PamTree<i64, i64, SizeOnly> = PamTree::new();
    for k in 0..N as i64 {
        seq = seq.insert(k, k).unwrap();
    }
    assert_eq!(seq.len(), N as u64);
    assert_eq!(seq.check_invariants(), Ok(()));
    drop(seq);
}
