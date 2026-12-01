//! Bit-identical differential parity tests verifying `zed-opt` fold executors
//! against `zed-kernel::reduce` (`CanonicalTreeFold`, `CompensatedSum`,
//! `fold_values_prim`) and `zed-rt` (`CanonicalF64Sum`, `ExactF64Acc`).

use zed_hash::SplitMix64;
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, CanonicalTreeFold, CompensatedSum, FoldPolicy as KernelPolicy, KernelError, Prim,
    Value, fold_values_prim,
};
use zed_num::{CANON_F64_NAN_BITS, CanonF64};
use zed_opt::{
    CanonicalF64Tree, CanonicalTreeReducer, Determinism, ExactF64Accumulator, FoldCarrier,
    FoldPlan, FoldPlanError, FoldPolicy, MonoidOp, NeumaierF64Tree, PolicyRequest, fold_f64,
};
use zed_rt::{CanonicalF64Sum, ExactF64Acc};

fn f64_plan(op: MonoidOp, policy: FoldPolicy) -> Result<FoldPlan, FoldPlanError> {
    let det = if policy == FoldPolicy::UnorderedAssociative {
        Determinism::Nondeterministic
    } else {
        Determinism::BitIdentical
    };
    FoldPlan::new(op, FoldCarrier::F64, PolicyRequest::Explicit(policy), det)
}

/// Recursive `design/03-03 §3.4` ground-truth oracle for binary decomposition.
fn oracle_tree_f64(xs: &[f64], op: fn(f64, f64) -> f64) -> Option<f64> {
    match xs.len() {
        0 => None,
        1 => Some(CanonF64::new(xs[0]).get()),
        n => {
            let p = (n - 1).next_power_of_two() >> 1;
            let split = if p == 0 {
                1
            } else if (n - 1).is_power_of_two() {
                n - 1
            } else {
                p
            };
            let l = oracle_tree_f64(&xs[..split], op)?;
            let r = oracle_tree_f64(&xs[split..], op)?;
            Some(CanonF64::new(op(l, r)).get())
        }
    }
}

fn kernel_fold_f64(
    prim: Prim,
    xs: &[f64],
    policy: KernelPolicy,
) -> Result<Option<f64>, KernelError> {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let vals: Vec<Value> = xs.iter().map(|&x| Value::F64(CanonF64::new(x))).collect();
    match fold_values_prim(prim, vals, None, policy, atoms)? {
        Value::F64(f) => Ok(Some(f.get())),
        Value::Atom { name, .. } => {
            assert_eq!(name, atoms.empty);
            Ok(None)
        }
        other => {
            assert!(
                matches!(other, Value::F64(_)),
                "unexpected kernel value: {other:?}"
            );
            Ok(None)
        }
    }
}

fn edge_cases() -> Vec<Vec<f64>> {
    let nan_p1 = f64::from_bits(0x7ff8_0000_0000_1234);
    let nan_neg = f64::from_bits(0xfff8_0000_0000_abcd);
    let min_sub = f64::from_bits(1);
    let max_sub = f64::from_bits((1u64 << 52) - 1);
    vec![
        vec![],
        vec![-0.0],
        vec![0.0],
        vec![-0.0, -0.0],
        vec![-0.0, 0.0],
        vec![0.0, -0.0],
        vec![1.0, -1.0],
        vec![-1.0, 1.0],
        vec![nan_p1],
        vec![1.0, nan_neg, 2.0],
        vec![nan_p1, nan_neg],
        vec![f64::INFINITY, 1.0, -1.0],
        vec![f64::NEG_INFINITY, 1.0],
        vec![f64::INFINITY, f64::NEG_INFINITY],
        vec![f64::NEG_INFINITY, f64::INFINITY, 0.0],
        vec![f64::MAX, f64::MAX],
        vec![-f64::MAX, -f64::MAX],
        vec![f64::MAX, f64::MAX, -f64::MAX, -f64::MAX],
        vec![min_sub, min_sub, -min_sub],
        vec![max_sub, min_sub, -max_sub],
        vec![f64::MIN_POSITIVE, min_sub, -f64::MIN_POSITIVE],
        vec![1e16, 1.0, -1e16],
        vec![1e16, 1.0, 1.0, -1e16],
        vec![1e100, 1.0, -1e100, 1e-100],
        vec![1e300, 1e-300, -1e300],
        // Nearest-even tie cases around 2^52 and 2^53.
        vec![(1u64 << 52) as f64, 0.5],
        vec![((1u64 << 52) + 1) as f64, 0.5],
        vec![(1u64 << 52) as f64, 0.5, min_sub],
        vec![-((1u64 << 52) as f64), -0.5, -min_sub],
    ]
}

fn gen_series(seed: u64, len: usize) -> Vec<f64> {
    let mut rng = SplitMix64::new(seed);
    (0..len)
        .map(|i| match i % 11 {
            0 => -0.0,
            1 => 0.0,
            2 => f64::from_bits(1 + (rng.next_u64() & 0xfff)),
            3 => 1e16 * if rng.next_u64() & 1 == 0 { 1.0 } else { -1.0 },
            _ => {
                let raw = rng.next_u64();
                let exp = ((raw >> 52) % 600 + 700) << 52;
                let sign = raw & (1u64 << 63);
                let frac = raw & ((1u64 << 52) - 1);
                f64::from_bits(sign | exp | frac)
            }
        })
        .collect()
}

#[test]
fn canonical_tree_f64_sum_matches_kernel_rt_and_recursive_oracle_bit_for_bit() {
    let plan = f64_plan(MonoidOp::Add, FoldPolicy::CanonicalTree).expect("plan");
    for (idx, xs) in edge_cases().into_iter().enumerate() {
        let mut tree = CanonicalF64Tree::new(|a, b| a + b);
        assert!(tree.is_empty());
        for &x in &xs {
            tree.push(x);
        }
        assert_eq!(tree.len(), xs.len() as u64);
        let opt_val = fold_f64(&plan, &xs, None).expect("fold").expect("sum");
        let rt_val = CanonicalF64Sum::reduce_slice(&xs);
        assert_eq!(
            opt_val.to_bits(),
            rt_val.to_bits(),
            "rt mismatch on edge #{idx}: {xs:?}"
        );
        if !xs.is_empty() {
            let k_val = kernel_fold_f64(Prim::Add, &xs, KernelPolicy::CanonicalTree)
                .expect("kernel")
                .expect("k");
            assert_eq!(
                opt_val.to_bits(),
                k_val.to_bits(),
                "kernel mismatch on edge #{idx}"
            );
            let oracle = oracle_tree_f64(&xs, |a, b| a + b).expect("oracle");
            assert_eq!(
                opt_val.to_bits(),
                oracle.to_bits(),
                "oracle mismatch on edge #{idx}"
            );
            assert_eq!(
                tree.finish().expect("non-empty").to_bits(),
                opt_val.to_bits()
            );
        } else {
            assert_eq!(opt_val.to_bits(), (-0.0f64).to_bits());
            assert!(tree.finish().is_none());
        }
    }

    for n in [
        1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 257,
    ] {
        let xs = gen_series(0xA11CE + n as u64, n);
        let opt_val = fold_f64(&plan, &xs, None).expect("fold").expect("sum");
        let rt_val = CanonicalF64Sum::reduce_slice(&xs);
        let k_val = kernel_fold_f64(Prim::Add, &xs, KernelPolicy::CanonicalTree)
            .expect("kernel")
            .expect("k");
        let oracle = oracle_tree_f64(&xs, |a, b| a + b).expect("oracle");
        assert_eq!(opt_val.to_bits(), rt_val.to_bits(), "rt n={n}");
        assert_eq!(opt_val.to_bits(), k_val.to_bits(), "kernel n={n}");
        assert_eq!(opt_val.to_bits(), oracle.to_bits(), "oracle n={n}");
    }
}

#[test]
fn neumaier_compensated_sum_matches_kernel_bit_for_bit_and_preserves_init_compensation() {
    let plan = f64_plan(MonoidOp::Add, FoldPolicy::CompensatedFloat).expect("plan");
    let mut empty = NeumaierF64Tree::default();
    assert!(empty.is_empty());
    assert_eq!(empty.len(), 0);
    assert!(empty.finish().is_none());
    empty.push(-0.0);
    assert_eq!(empty.len(), 1);
    assert_eq!(empty.finish().expect("one").to_bits(), (-0.0f64).to_bits());

    for (idx, xs) in edge_cases().into_iter().enumerate() {
        let opt_val = fold_f64(&plan, &xs, None).expect("fold").expect("sum");
        let k_val = kernel_fold_f64(Prim::Add, &xs, KernelPolicy::Compensated)
            .expect("kernel")
            .expect("k");
        let mut k_comp = CompensatedSum::new();
        for &x in &xs {
            k_comp.push(x);
        }
        assert_eq!(
            opt_val.to_bits(),
            k_val.to_bits(),
            "kernel edge #{idx}: {xs:?}"
        );
        if let Some(kc) = k_comp.finish() {
            assert_eq!(
                opt_val.to_bits(),
                kc.to_bits(),
                "CompensatedSum edge #{idx}"
            );
        }
        // `init = Some(-0.0)` must remain bit-identical to `init = None`.
        let with_id = fold_f64(&plan, &xs, Some(-0.0))
            .expect("fold id")
            .expect("sum");
        assert_eq!(
            with_id.to_bits(),
            opt_val.to_bits(),
            "init=-0.0 edge #{idx}"
        );
    }

    for n in [1, 3, 7, 16, 33, 65, 130, 513] {
        let xs = gen_series(0xC0FFE + n as u64, n);
        let opt_val = fold_f64(&plan, &xs, None).expect("fold").expect("sum");
        let k_val = kernel_fold_f64(Prim::Add, &xs, KernelPolicy::Compensated)
            .expect("kernel")
            .expect("k");
        assert_eq!(opt_val.to_bits(), k_val.to_bits(), "compensated n={n}");
    }

    // Non-identity seed preserves catastrophic-cancellation recovery.
    let seeded = fold_f64(&plan, &[1.0, -1e16], Some(1e16))
        .expect("seeded")
        .expect("val");
    assert_eq!(seeded.to_bits(), 1.0f64.to_bits());
    let seeded_empty = fold_f64(&plan, &[], Some(-0.0))
        .expect("empty seeded")
        .expect("val");
    assert_eq!(seeded_empty.to_bits(), (-0.0f64).to_bits());
}

#[test]
fn exact_f64_accumulator_matches_zed_rt_bit_for_bit_and_is_permutation_invariant() {
    let plan = f64_plan(MonoidOp::Add, FoldPolicy::ExactAccumulator).expect("plan");
    assert_eq!(
        ExactF64Accumulator::default(),
        ExactF64Accumulator::identity()
    );
    assert_eq!(
        ExactF64Accumulator::identity().to_f64().to_bits(),
        (-0.0f64).to_bits()
    );

    for (idx, xs) in edge_cases().into_iter().enumerate() {
        let opt_val = fold_f64(&plan, &xs, None).expect("fold").expect("sum");
        let mut rt_acc = ExactF64Acc::identity();
        let mut opt_combine = ExactF64Accumulator::identity();
        let mut opt_push = ExactF64Accumulator::identity();
        for &x in &xs {
            rt_acc = rt_acc.combine(&ExactF64Acc::from_f64(x));
            opt_combine = opt_combine.combine(&ExactF64Accumulator::from_f64(x));
            opt_push.push(x);
        }
        assert_eq!(
            opt_push, opt_combine,
            "push vs combine state on edge #{idx}: {xs:?}"
        );
        assert_eq!(
            opt_val.to_bits(),
            rt_acc.to_f64().to_bits(),
            "rt mismatch on edge #{idx}: {xs:?}"
        );

        // Reversing the input order must produce bit-identical results.
        let rev: Vec<f64> = xs.iter().rev().copied().collect();
        let opt_rev = fold_f64(&plan, &rev, None).expect("rev").expect("sum");
        assert_eq!(
            opt_rev.to_bits(),
            opt_val.to_bits(),
            "rev order edge #{idx}"
        );
    }

    // Catastrophic cancellation across 600 orders of magnitude recovers exact 1e-300!
    let extreme = fold_f64(&plan, &[1e300, 1e-300, -1e300], None)
        .expect("extreme")
        .expect("val");
    assert_eq!(extreme.to_bits(), 1e-300f64.to_bits());

    // Exact rounding parity across random permutations and arbitrary splits.
    for n in [5, 17, 64, 257] {
        let mut xs = gen_series(0xE1AC7 + n as u64, n);
        let fwd = fold_f64(&plan, &xs, None).expect("fwd").expect("sum");
        let rt_fwd = xs
            .iter()
            .fold(ExactF64Acc::identity(), |a, &x| {
                a.combine(&ExactF64Acc::from_f64(x))
            })
            .to_f64();
        assert_eq!(fwd.to_bits(), rt_fwd.to_bits(), "rt random n={n}");

        // Associative split-and-combine parity.
        let mid = n / 2;
        let left = xs[..mid]
            .iter()
            .fold(ExactF64Accumulator::identity(), |mut a, &x| {
                a.push(x);
                a
            });
        let right = xs[mid..]
            .iter()
            .fold(ExactF64Accumulator::identity(), |mut a, &x| {
                a.push(x);
                a
            });
        assert_eq!(left.combine(&right).to_f64().to_bits(), fwd.to_bits());

        // Fisher-Yates shuffle must keep bit-identical exact sum.
        let mut rng = SplitMix64::new(0x540FF1E + n as u64);
        for i in (1..xs.len()).rev() {
            let j = (rng.next_u64() as usize) % (i + 1);
            xs.swap(i, j);
        }
        let shuf = fold_f64(&plan, &xs, None).expect("shuf").expect("sum");
        assert_eq!(shuf.to_bits(), fwd.to_bits(), "shuffle n={n}");
    }
}

#[test]
fn mul_min_max_left_to_right_and_prefix_scans_match_kernel_bit_for_bit() {
    for (op, prim) in [
        (MonoidOp::Mul, Prim::Mul),
        (MonoidOp::Min, Prim::Min),
        (MonoidOp::Max, Prim::Max),
    ] {
        let plan = f64_plan(op, FoldPolicy::CanonicalTree).expect("plan");
        for (idx, xs) in edge_cases().into_iter().enumerate() {
            let opt_val = fold_f64(&plan, &xs, None).expect("fold");
            if xs.is_empty() {
                let expect = if op == MonoidOp::Mul { Some(1.0) } else { None };
                assert_eq!(opt_val.map(f64::to_bits), expect.map(f64::to_bits));
                continue;
            }
            let k_val = kernel_fold_f64(prim, &xs, KernelPolicy::CanonicalTree).expect("kernel");
            assert_eq!(
                opt_val.map(f64::to_bits),
                k_val.map(f64::to_bits),
                "{op:?} mismatch on edge #{idx}: {xs:?}"
            );
        }
    }

    // LeftToRight sequential policy with and without init (including NaN canonicalization).
    let ltr = f64_plan(MonoidOp::Add, FoldPolicy::LeftToRight).expect("ltr plan");
    assert_eq!(fold_f64(&ltr, &[], None).expect("empty"), Some(-0.0));
    let nan_sig = f64::from_bits(0x7ff8_0000_0000_9999);
    assert_eq!(
        fold_f64(&ltr, &[nan_sig], None)
            .expect("nan")
            .expect("v")
            .to_bits(),
        CANON_F64_NAN_BITS
    );
    assert_eq!(
        fold_f64(&ltr, &[1.0, -1e16], Some(1e16))
            .expect("ltr")
            .expect("v")
            .to_bits(),
        0.0f64.to_bits()
    );
    // CanonicalTree with explicit init on empty & non-empty slices.
    let tree_add = f64_plan(MonoidOp::Add, FoldPolicy::CanonicalTree).expect("tree plan");
    assert_eq!(
        fold_f64(&tree_add, &[], Some(42.0)).expect("empty init"),
        Some(42.0)
    );
    assert_eq!(
        fold_f64(&tree_add, &[2.0, 3.0], Some(10.0)).expect("init"),
        Some(15.0)
    );

    // Prefix scan parity against `zed_kernel::CanonicalTreeFold::current_prefix`.
    let xs = gen_series(0x9E71, 65);
    let mut opt_t = CanonicalTreeReducer::new();
    let mut kern_t = CanonicalTreeFold::new();
    for (i, &x) in xs.iter().enumerate() {
        let c = CanonF64::new(x);
        opt_t
            .push(c, &mut |a, b| Ok::<_, ()>(CanonF64::new(a.get() + b.get())))
            .expect("opt push");
        kern_t
            .push(Value::F64(c), &mut |a, b| match (a, b) {
                (Value::F64(x), Value::F64(y)) => Ok(Value::F64(CanonF64::new(x.get() + y.get()))),
                _ => Err(KernelError::InvalidCondition { context: "non-f64" }),
            })
            .expect("kern push");
        let op = opt_t
            .current_prefix(&mut |a, b| Ok::<_, ()>(CanonF64::new(a.get() + b.get())))
            .expect("opt prefix")
            .expect("some");
        let kp = kern_t
            .current_prefix(&mut |a, b| match (a, b) {
                (Value::F64(x), Value::F64(y)) => Ok(Value::F64(CanonF64::new(x.get() + y.get()))),
                _ => Err(KernelError::InvalidCondition { context: "non-f64" }),
            })
            .expect("kern prefix")
            .expect("some");
        if let Value::F64(kv) = kp {
            assert_eq!(op.to_bits(), kv.to_bits(), "prefix mismatch at step {i}");
        } else {
            assert_eq!(kp, Value::F64(op), "unexpected kernel prefix at step {i}");
        }
    }
}
