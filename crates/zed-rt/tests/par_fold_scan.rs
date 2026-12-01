//! Correctness, bit-identity, non-commutative affine monoid, and left-most error
//! determinism tests for `par_scan_canonical`, `par_scan_canonical_with_total`,
//! and `try_par_scan_canonical`.

use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

use zed_rt::{
    ExactF64Acc, HeartbeatConfig, HeartbeatError, HeartbeatScheduler, ScanKind, par_scan_canonical,
    par_scan_canonical_with_total, try_par_scan_canonical,
};

fn make_sched(workers: usize, ticks: u64) -> Result<HeartbeatScheduler, HeartbeatError> {
    HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, ticks))
}

/// Affine linear-recurrence monoid `(a, b)` representing `f(s) = a * s + b`
/// under non-commutative composition `(a2, b2) o (a1, b1) = (a2*a1, a2*b1 + b2)`
/// (in left-to-right scan order: `left` applies first, then `right`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Affine(i64, i64);

impl Affine {
    const ID: Self = Self(1, 0);

    fn compose_lr(left: Self, right: Self) -> Self {
        Self(
            right.0.wrapping_mul(left.0),
            right.0.wrapping_mul(left.1).wrapping_add(right.1),
        )
    }
}

#[test]
fn par_scan_inclusive_and_exclusive_across_sizes_and_workers() -> Result<(), HeartbeatError> {
    let lengths = [
        0usize, 1, 2, 3, 63, 64, 65, 127, 128, 129, 255, 256, 257, 1000,
    ];
    let workers_list = [1usize, 2, 4, 8];

    for &n in &lengths {
        let data: Vec<i64> = (1..=(n as i64)).collect();
        let mut exp_inc = Vec::with_capacity(n);
        let mut exp_exc = Vec::with_capacity(n);
        let mut acc = 0i64;
        for &v in &data {
            exp_exc.push(acc);
            acc += v;
            exp_inc.push(acc);
        }
        let exp_total = acc;

        for &w in &workers_list {
            let sched = make_sched(w, 1)?;
            let (inc, tot_i) = par_scan_canonical_with_total(
                &sched,
                &data,
                ScanKind::Inclusive,
                &|| 0i64,
                &|&v| v,
                &|a, b| a + b,
            );
            assert_eq!(inc, exp_inc, "inclusive mismatch n={n} w={w}");
            assert_eq!(tot_i, exp_total, "inclusive total mismatch n={n} w={w}");

            let exc = par_scan_canonical(
                &sched,
                &data,
                ScanKind::Exclusive,
                &|| 0i64,
                &|&v| v,
                &|a, b| a + b,
            );
            assert_eq!(exc, exp_exc, "exclusive mismatch n={n} w={w}");
        }
    }
    Ok(())
}

#[test]
fn par_scan_non_commutative_affine_and_exact_f64_bit_identity() -> Result<(), HeartbeatError> {
    let sched_1 = make_sched(1, 1)?;
    let sched_8 = make_sched(8, 1)?;

    // Non-commutative affine recurrence s_i = a_i * s_{i-1} + b_i over 300 elements.
    let items: Vec<Affine> = (0..300)
        .map(|i| Affine(if i % 3 == 0 { 2 } else { 1 }, (i as i64) + 1))
        .collect();
    let mut exp_inc = Vec::with_capacity(items.len());
    let mut cur = Affine::ID;
    for &t in &items {
        cur = Affine::compose_lr(cur, t);
        exp_inc.push(cur);
    }
    let (got_inc, got_tot) = par_scan_canonical_with_total(
        &sched_8,
        &items,
        ScanKind::Inclusive,
        &|| Affine::ID,
        &|&a| a,
        &Affine::compose_lr,
    );
    assert_eq!(got_inc, exp_inc);
    assert_eq!(got_tot, cur);

    // ExactF64Acc prefix scan with catastrophic cancellation: bit-identical 1 vs 8 workers!
    let mut fdata = vec![1.0f64; 320];
    fdata[0] = 1e16;
    fdata[160] = -1e16;
    let scan_1 = par_scan_canonical(
        &sched_1,
        &fdata,
        ScanKind::Inclusive,
        &ExactF64Acc::identity,
        &|&v| ExactF64Acc::from_f64(v),
        &|a, b| a.combine(&b),
    );
    let scan_8 = par_scan_canonical(
        &sched_8,
        &fdata,
        ScanKind::Inclusive,
        &ExactF64Acc::identity,
        &|&v| ExactF64Acc::from_f64(v),
        &|a, b| a.combine(&b),
    );
    assert_eq!(scan_1.len(), scan_8.len());
    for (i, (a, b)) in scan_1.iter().zip(&scan_8).enumerate() {
        assert_eq!(a.to_f64().to_bits(), b.to_f64().to_bits(), "idx {i}");
    }
    assert_eq!(scan_8[319].to_f64(), 318.0);

    // Even for non-associative raw `f64` +, outputs are bit-identical across 1 vs 8 workers!
    let raw_1 = par_scan_canonical(
        &sched_1,
        &fdata,
        ScanKind::Exclusive,
        &|| -0.0f64,
        &|&v| v,
        &|a, b| a + b,
    );
    let raw_8 = par_scan_canonical(
        &sched_8,
        &fdata,
        ScanKind::Exclusive,
        &|| -0.0f64,
        &|&v| v,
        &|a, b| a + b,
    );
    for (i, (&a, &b)) in raw_1.iter().zip(&raw_8).enumerate() {
        assert_eq!(a.to_bits(), b.to_bits(), "raw f64 scan mismatch idx {i}");
    }
    Ok(())
}

#[test]
fn try_par_scan_leftmost_error_across_all_phases() -> Result<(), HeartbeatError> {
    let sched = make_sched(4, 1)?;

    // Single-block (<= 64) map and combine errors for both Inclusive & Exclusive.
    let small: Vec<i64> = (0..32).collect();
    for kind in [ScanKind::Inclusive, ScanKind::Exclusive] {
        let e_map = try_par_scan_canonical(
            &sched,
            &small,
            kind,
            &|| 0i64,
            &|&x| if x == 9 || x == 20 { Err(x) } else { Ok(x) },
            &|a, b| Ok(a + b),
        );
        assert_eq!(e_map, Err(9));

        let e_comb =
            try_par_scan_canonical(&sched, &small, kind, &|| 0i64, &|&x| Ok(x), &|a, b| {
                if b == 15 { Err(150i64) } else { Ok(a + b) }
            });
        assert_eq!(e_comb, Err(150));
    }

    // Multi-block (> 64): Phase 1 map errors (including block[0] at idx 64) + block combine error.
    let big: Vec<usize> = (0..400).collect();
    let e_p1_first = try_par_scan_canonical(
        &sched,
        &big,
        ScanKind::Inclusive,
        &|| 0usize,
        &|&x| {
            if x == 64 || x == 190 {
                Err(x)
            } else {
                Ok(1usize)
            }
        },
        &|a, b| Ok(a + b),
    );
    assert_eq!(e_p1_first, Err(64));

    let e_p1 = try_par_scan_canonical(
        &sched,
        &big,
        ScanKind::Inclusive,
        &|| 0usize,
        &|&x| match x {
            70 | 190 | 350 => Err(x),
            _ => Ok(1usize),
        },
        &|a, b| Ok(a + b),
    );
    assert_eq!(e_p1, Err(70));

    let e_p1_comb = try_par_scan_canonical(
        &sched,
        &big,
        ScanKind::Inclusive,
        &|| 0usize,
        &|_| Ok(1usize),
        &|a, b| {
            if a == 10 && b == 1 {
                Err(900usize)
            } else {
                Ok(a + b)
            }
        },
    );
    assert_eq!(e_p1_comb, Err(900));

    // Phase 2 upsweep combine error (each block sums to 64; combining 64+64 -> 128 fails!).
    let e_upsweep_l = try_par_scan_canonical(
        &sched,
        &big,
        ScanKind::Inclusive,
        &|| 0usize,
        &|_| Ok(1usize),
        &|a, b| {
            if a == 64 && b == 64 {
                Err(901usize)
            } else {
                Ok(a + b)
            }
        },
    );
    assert_eq!(e_upsweep_l, Err(901));

    // Phase 2 upsweep right-branch error propagation (7 blocks = 4 + (2 + 1) -> right combines 128 + 16).
    let e_upsweep_r = try_par_scan_canonical(
        &sched,
        &big,
        ScanKind::Inclusive,
        &|| 0usize,
        &|_| Ok(1usize),
        &|a, b| {
            if a == 128 && b == 16 {
                Err(902usize)
            } else {
                Ok(a + b)
            }
        },
    );
    assert_eq!(e_upsweep_r, Err(902));

    // Phase 2 downsweep combine error: blocks [0..4) have prefix 256, blocks [4..6) have left_total 128!
    let e_downsweep = try_par_scan_canonical(
        &sched,
        &big,
        ScanKind::Exclusive,
        &|| 0usize,
        &|_| Ok(1usize),
        &|a, b| {
            if a == 256 && b == 128 {
                Err(903usize)
            } else {
                Ok(a + b)
            }
        },
    );
    assert_eq!(e_downsweep, Err(903));

    // Phase 3 fill_one_scan_block combine error (both Inclusive & Exclusive): prefix 64 + 1!
    for kind in [ScanKind::Inclusive, ScanKind::Exclusive] {
        let e_phase3 =
            try_par_scan_canonical(&sched, &big, kind, &|| 0usize, &|_| Ok(1usize), &|a, b| {
                if a == 64 && b == 1 {
                    Err(904usize)
                } else {
                    Ok(a + b)
                }
            });
        assert_eq!(e_phase3, Err(904));
    }
    Ok(())
}

#[test]
fn blelloch_downsweep_leftmost_panic_and_error_determinism() -> Result<(), HeartbeatError> {
    // 512 elements = 8 blocks of 64. Inside right half [4..8) (prefix = 256):
    // - block 5 (left child `[4..6)`) evaluates `combine(256, 64)`,
    // - block 6 (right child `[6..8)`) evaluates `combine(256, 128)`.
    // When BOTH fail or panic, left-most block 5 (`256 + 64`) MUST win across 1/4/8 workers!
    let data = vec![1usize; 512];
    for &w in &[1usize, 4, 8] {
        let sched = make_sched(w, 1)?;

        let err_res = try_par_scan_canonical(
            &sched,
            &data,
            ScanKind::Exclusive,
            &|| 0usize,
            &|&x| Ok(x),
            &|a, b| {
                if a == 256 && b == 64 {
                    Err(5usize)
                } else if a == 256 && b == 128 {
                    Err(6usize)
                } else {
                    Ok(a + b)
                }
            },
        );
        assert_eq!(err_res, Err(5), "leftmost downsweep error failed for w={w}");

        let panic_res = catch_unwind(AssertUnwindSafe(|| {
            par_scan_canonical(
                &sched,
                &data,
                ScanKind::Exclusive,
                &|| 0usize,
                &|&x| x,
                &|a, b| {
                    if a == 256 && b == 64 {
                        resume_unwind(Box::new("panic_block_5"));
                    }
                    if a == 256 && b == 128 {
                        resume_unwind(Box::new("panic_block_6"));
                    }
                    a + b
                },
            )
        }));
        let msg = panic_res
            .err()
            .and_then(|p| p.downcast_ref::<&str>().copied())
            .unwrap_or("unexpected");
        assert_eq!(
            msg, "panic_block_5",
            "leftmost downsweep panic failed for w={w}"
        );
    }
    Ok(())
}
