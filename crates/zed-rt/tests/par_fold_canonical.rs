//! Bit-identity and IEEE-754 edge-case tests for `par_fold_canonical_tree`,
//! `par_fold_map`, `par_fold_f64_canonical`, `par_fold_f64_compensated`, and
//! `par_fold_f64_exact` across `1, 2, 4, 8, 16` worker threads and all three
//! heartbeat scheduling modes (`Timed`, `DeterministicTicks`, `Manual`).

use std::time::Duration;

use zed_rt::{
    CANON_NAN_BITS, CanonicalF64Sum, ExactF64Acc, F64ReduceOp, HeartbeatConfig, HeartbeatError,
    HeartbeatMode, HeartbeatScheduler, NeumaierPair, f64_max_ieee, f64_min_ieee,
    par_fold_canonical_tree, par_fold_f64_canonical, par_fold_f64_canonical_with_init,
    par_fold_f64_compensated, par_fold_f64_compensated_with_init, par_fold_f64_exact,
    par_fold_f64_exact_acc, par_fold_map,
};

fn make_sched(workers: usize, mode: HeartbeatMode) -> Result<HeartbeatScheduler, HeartbeatError> {
    let mut cfg = HeartbeatConfig::with_workers(workers);
    cfg.mode = mode;
    HeartbeatScheduler::new(cfg)
}

/// Sequential reference canonical tree matching `design/03-03 §3.4`.
fn seq_canonical_tree<T: Clone>(slice: &[T], identity: T, combine: fn(T, T) -> T) -> T {
    if slice.is_empty() {
        return identity;
    }
    if slice.len() == 1 {
        return slice[0].clone();
    }
    let p = zed_rt::canonical_tree_split(slice.len());
    let l = seq_canonical_tree(&slice[..p], identity.clone(), combine);
    let r = seq_canonical_tree(&slice[p..], identity, combine);
    combine(l, r)
}

/// Sequential reference matching `zed-opt`'s `NeumaierF64Tree`.
fn seq_neumaier_tree(values: &[f64], init: Option<f64>) -> f64 {
    if values.is_empty() {
        return init.map_or(-0.0, |x| {
            if x.is_nan() {
                f64::from_bits(CANON_NAN_BITS)
            } else {
                x
            }
        });
    }
    let mut blocks = [NeumaierPair::from_f64(0.0); 64];
    let mut mask = 0u64;
    for &x in values {
        let mut cur = NeumaierPair::from_f64(x);
        let mut h = 0usize;
        while (mask >> h) & 1 != 0 {
            mask &= !(1u64 << h);
            cur = blocks[h].combine(cur);
            h += 1;
        }
        blocks[h] = cur;
        mask |= 1u64 << h;
    }
    let low = mask.trailing_zeros() as usize;
    mask &= mask - 1;
    let mut acc = blocks[low];
    while mask != 0 {
        let h = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        acc = blocks[h].combine(acc);
    }
    let final_pair = match init {
        Some(i) => {
            let ci = if i.is_nan() {
                f64::from_bits(CANON_NAN_BITS)
            } else {
                i
            };
            NeumaierPair::from_f64(ci).combine(acc)
        }
        None => acc,
    };
    final_pair.finish()
}

/// Builds a rich adversarial `f64` dataset mixing cancellation, subnormals,
/// signed zeros, non-associative decimal fractions, and mixed exponents.
fn adversarial_finite_f64s(n: usize) -> Vec<f64> {
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let v = match i % 11 {
            0 => 1e16,
            1 => 0.1,
            2 => 0.2,
            3 => 0.3,
            4 => -1e16,
            5 => -0.0,
            6 => 0.0,
            7 => f64::from_bits(1),
            8 => f64::from_bits(0x8000_0000_0000_0001),
            9 => 1e-12 * ((i as f64) + 1.0),
            _ => -1e-12 * ((i as f64) + 0.5),
        };
        out.push(v);
    }
    out
}

#[test]
fn canonical_tree_parenthesization_matches_across_workers_and_modes() -> Result<(), HeartbeatError>
{
    let configs = [
        (1, HeartbeatMode::DeterministicTicks { ticks_per_pulse: 1 }),
        (2, HeartbeatMode::DeterministicTicks { ticks_per_pulse: 1 }),
        (4, HeartbeatMode::DeterministicTicks { ticks_per_pulse: 2 }),
        (8, HeartbeatMode::DeterministicTicks { ticks_per_pulse: 1 }),
        (16, HeartbeatMode::DeterministicTicks { ticks_per_pulse: 1 }),
        (
            4,
            HeartbeatMode::Timed {
                interval: Duration::from_micros(5),
                check_stride: 1,
            },
        ),
        (
            4,
            HeartbeatMode::Manual {
                interval: Duration::from_micros(10),
            },
        ),
    ];

    for n in [0usize, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 33, 65, 130] {
        let items: Vec<String> = (0..n).map(|i| i.to_string()).collect();
        let expected = seq_canonical_tree(&items, "Z".to_owned(), |a, b| format!("({a}+{b})"));
        for &(workers, mode) in &configs {
            let sched = make_sched(workers, mode)?;
            if matches!(mode, HeartbeatMode::Manual { .. }) {
                sched.clock_handle().pulse_n(8);
            }
            let got = par_fold_canonical_tree(&sched, &items, "Z".to_owned(), &|a, b| {
                format!("({a}+{b})")
            });
            assert_eq!(got, expected, "n={n} workers={workers} mode={mode:?}");

            let mapped = par_fold_map(
                &sched,
                &(0..n).collect::<Vec<_>>(),
                "Z".to_owned(),
                &|&i| i.to_string(),
                &|a, b| format!("({a}+{b})"),
            );
            assert_eq!(mapped, expected, "par_fold_map mismatch n={n}");
        }
    }
    Ok(())
}

#[test]
fn f64_canonical_compensated_exact_bit_identical_across_worker_counts() -> Result<(), HeartbeatError>
{
    let worker_counts = [1usize, 2, 4, 8, 16];
    let lengths = [0usize, 1, 2, 3, 63, 64, 65, 127, 128, 129, 300, 1025];

    for &n in &lengths {
        let data = adversarial_finite_f64s(n);
        let expect_add = CanonicalF64Sum::reduce_slice(&data);
        let expect_comp = seq_neumaier_tree(&data, None);
        let mut exact_ref = ExactF64Acc::identity();
        for &v in &data {
            exact_ref = exact_ref.combine(&ExactF64Acc::from_f64(v));
        }
        let expect_exact = exact_ref.to_f64();

        let seq_sched = make_sched(1, HeartbeatMode::DeterministicTicks { ticks_per_pulse: 1 })?;
        let expect_mul = par_fold_f64_canonical(&seq_sched, &data, F64ReduceOp::Mul);
        let expect_min = par_fold_f64_canonical(&seq_sched, &data, F64ReduceOp::Min);
        let expect_max = par_fold_f64_canonical(&seq_sched, &data, F64ReduceOp::Max);

        for &w in &worker_counts {
            let sched = make_sched(w, HeartbeatMode::DeterministicTicks { ticks_per_pulse: 1 })?;
            let got_add = par_fold_f64_canonical(&sched, &data, F64ReduceOp::Add)
                .unwrap_or(f64::from_bits(0));
            assert_eq!(
                got_add.to_bits(),
                expect_add.to_bits(),
                "Add bit mismatch n={n} w={w}"
            );

            let got_mul = par_fold_f64_canonical(&sched, &data, F64ReduceOp::Mul);
            assert_eq!(
                got_mul.map(f64::to_bits),
                expect_mul.map(f64::to_bits),
                "Mul bit mismatch n={n} w={w}"
            );

            let got_min = par_fold_f64_canonical(&sched, &data, F64ReduceOp::Min);
            assert_eq!(
                got_min.map(f64::to_bits),
                expect_min.map(f64::to_bits),
                "Min bit mismatch n={n} w={w}"
            );

            let got_max = par_fold_f64_canonical(&sched, &data, F64ReduceOp::Max);
            assert_eq!(
                got_max.map(f64::to_bits),
                expect_max.map(f64::to_bits),
                "Max bit mismatch n={n} w={w}"
            );

            let got_comp = par_fold_f64_compensated(&sched, &data);
            assert_eq!(
                got_comp.to_bits(),
                expect_comp.to_bits(),
                "Compensated bit mismatch n={n} w={w}"
            );

            let got_exact = par_fold_f64_exact(&sched, &data);
            assert_eq!(
                got_exact.to_bits(),
                expect_exact.to_bits(),
                "Exact bit mismatch n={n} w={w}"
            );
        }
    }
    Ok(())
}

#[test]
fn f64_ieee_edge_cases_zeros_nans_infs_init_and_cancellation() -> Result<(), HeartbeatError> {
    let sched_timed = make_sched(
        4,
        HeartbeatMode::Timed {
            interval: Duration::from_micros(2),
            check_stride: 1,
        },
    )?;
    let sched_manual = make_sched(
        4,
        HeartbeatMode::Manual {
            interval: Duration::from_micros(10),
        },
    )?;
    sched_manual
        .clock_handle()
        .advance_by(Duration::from_micros(100));

    // Empty identities & explicit init behavior.
    assert_eq!(
        par_fold_f64_canonical(&sched_timed, &[], F64ReduceOp::Add).map(f64::to_bits),
        Some((-0.0f64).to_bits())
    );
    assert_eq!(
        par_fold_f64_canonical(&sched_timed, &[], F64ReduceOp::Mul).map(f64::to_bits),
        Some(1.0f64.to_bits())
    );
    assert_eq!(
        par_fold_f64_canonical(&sched_timed, &[], F64ReduceOp::Min),
        None
    );
    assert_eq!(
        par_fold_f64_canonical(&sched_timed, &[], F64ReduceOp::Max),
        None
    );
    assert_eq!(
        par_fold_f64_compensated(&sched_timed, &[]).to_bits(),
        (-0.0f64).to_bits()
    );
    assert_eq!(
        par_fold_f64_exact(&sched_timed, &[]).to_bits(),
        (-0.0f64).to_bits()
    );

    // Payload and signaling NaNs canonicalize identically to CANON_NAN_BITS.
    let payload_nan = f64::from_bits(0x7ff8_0000_0000_0042);
    let neg_payload_nan = f64::from_bits(0xfff8_dead_beef_0001);
    let sig_nan = f64::from_bits(0x7ff0_0000_0000_0001);

    assert_eq!(
        par_fold_f64_canonical_with_init(&sched_timed, &[], F64ReduceOp::Add, Some(payload_nan))
            .map(f64::to_bits),
        Some(CANON_NAN_BITS)
    );
    assert_eq!(
        par_fold_f64_compensated_with_init(&sched_timed, &[], Some(neg_payload_nan)).to_bits(),
        CANON_NAN_BITS
    );

    let mut with_nan = vec![1.0; 200];
    with_nan[137] = sig_nan;
    for op in [
        F64ReduceOp::Add,
        F64ReduceOp::Mul,
        F64ReduceOp::Min,
        F64ReduceOp::Max,
    ] {
        assert_eq!(
            par_fold_f64_canonical(&sched_manual, &with_nan, op).map(f64::to_bits),
            Some(CANON_NAN_BITS)
        );
    }
    assert_eq!(
        par_fold_f64_compensated(&sched_manual, &with_nan).to_bits(),
        CANON_NAN_BITS
    );
    assert_eq!(
        par_fold_f64_exact(&sched_manual, &with_nan).to_bits(),
        CANON_NAN_BITS
    );

    // IEEE 754-2019 Min/Max: -0.0 < +0.0 regardless of operand order, NaN propagates.
    assert_eq!(f64_min_ieee(-0.0, 0.0).to_bits(), (-0.0f64).to_bits());
    assert_eq!(f64_min_ieee(0.0, -0.0).to_bits(), (-0.0f64).to_bits());
    assert_eq!(f64_max_ieee(-0.0, 0.0).to_bits(), 0.0f64.to_bits());
    assert_eq!(f64_max_ieee(0.0, -0.0).to_bits(), 0.0f64.to_bits());
    assert_eq!(f64_min_ieee(1.0, payload_nan).to_bits(), CANON_NAN_BITS);
    assert_eq!(f64_max_ieee(payload_nan, 1.0).to_bits(), CANON_NAN_BITS);

    let zeros_neg = vec![-0.0f64; 150];
    assert_eq!(
        par_fold_f64_canonical(&sched_timed, &zeros_neg, F64ReduceOp::Add).map(f64::to_bits),
        Some((-0.0f64).to_bits())
    );
    assert_eq!(
        par_fold_f64_compensated(&sched_timed, &zeros_neg).to_bits(),
        (-0.0f64).to_bits()
    );
    assert_eq!(
        par_fold_f64_exact(&sched_timed, &zeros_neg).to_bits(),
        (-0.0f64).to_bits()
    );

    let mut zeros_mixed = vec![0.0f64; 150];
    zeros_mixed[99] = -0.0;
    assert_eq!(
        par_fold_f64_canonical(&sched_timed, &zeros_mixed, F64ReduceOp::Min).map(f64::to_bits),
        Some((-0.0f64).to_bits())
    );
    assert_eq!(
        par_fold_f64_canonical(&sched_timed, &zeros_mixed, F64ReduceOp::Max).map(f64::to_bits),
        Some(0.0f64.to_bits())
    );

    // +Inf + -Inf -> canonical NaN; +Inf alone -> +Inf; init combined properly.
    let infs = [f64::INFINITY, 1.0, f64::NEG_INFINITY];
    assert_eq!(
        par_fold_f64_canonical(&sched_timed, &infs, F64ReduceOp::Add).map(f64::to_bits),
        Some(CANON_NAN_BITS)
    );
    assert_eq!(
        par_fold_f64_compensated(&sched_timed, &infs).to_bits(),
        CANON_NAN_BITS
    );
    assert_eq!(
        par_fold_f64_exact(&sched_timed, &infs).to_bits(),
        CANON_NAN_BITS
    );
    assert_eq!(
        par_fold_f64_canonical_with_init(&sched_timed, &[2.0, 3.0], F64ReduceOp::Mul, Some(5.0)),
        Some(30.0)
    );

    // Catastrophic cancellation: Neumaier & Exact recover exact answer, with init.
    let mut cancel = vec![1.0f64; 128];
    cancel[0] = 1e16;
    cancel[127] = -1e16;
    assert_eq!(par_fold_f64_compensated(&sched_timed, &cancel), 126.0);
    assert_eq!(
        par_fold_f64_compensated_with_init(&sched_timed, &cancel, Some(4.0)),
        seq_neumaier_tree(&cancel, Some(4.0))
    );
    assert_eq!(par_fold_f64_exact(&sched_timed, &cancel), 126.0);
    Ok(())
}

#[test]
fn exact_f64_is_permutation_invariant_and_merges_associatively() -> Result<(), HeartbeatError> {
    let sched_1 = make_sched(1, HeartbeatMode::DeterministicTicks { ticks_per_pulse: 1 })?;
    let sched_8 = make_sched(8, HeartbeatMode::DeterministicTicks { ticks_per_pulse: 1 })?;

    let mut base = Vec::with_capacity(260);
    base.push(1e300);
    base.push(-1e300);
    base.push(1e100);
    base.push(-1e100);
    for i in 0..256 {
        base.push(if i % 2 == 0 {
            f64::from_bits(1)
        } else {
            1e-200 * ((i as f64) + 1.0)
        });
    }
    let expected = par_fold_f64_exact(&sched_1, &base);
    assert_ne!(expected, 0.0);

    // Deterministic rotations and stride permutations all produce bit-identical exact sum.
    for shift in [1usize, 7, 64, 129, 255] {
        let mut rot = base.clone();
        rot.rotate_left(shift);
        assert_eq!(
            par_fold_f64_exact(&sched_8, &rot).to_bits(),
            expected.to_bits(),
            "exact sum changed on rotation {shift}"
        );
    }
    let mut rev = base.clone();
    rev.reverse();
    assert_eq!(
        par_fold_f64_exact(&sched_8, &rev).to_bits(),
        expected.to_bits()
    );

    // Associative merge of two independent `ExactF64Acc` halves.
    let (l, r) = base.split_at(113);
    let acc_l = par_fold_f64_exact_acc(&sched_8, l);
    let acc_r = par_fold_f64_exact_acc(&sched_8, r);
    assert_eq!(acc_l.combine(&acc_r).to_f64().to_bits(), expected.to_bits());
    Ok(())
}
