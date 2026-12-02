//! Correctness, bit-identity, non-commutative affine monoid, and left-most error
//! determinism tests for `par_scan_canonical`, `par_scan_canonical_with_total`,
//! and `try_par_scan_canonical`.

use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

use zed_rt::{
    ExactF64Acc, HeartbeatConfig, HeartbeatError, HeartbeatScheduler, ScanKind,
    par_fold_canonical_tree, par_scan_canonical, par_scan_canonical_with_total,
    try_par_fold_canonical_tree, try_par_fold_map, try_par_scan_canonical,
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
            if a == 8 && b == 3 {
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

fn canonical_split_oracle(len: usize) -> usize {
    debug_assert!(len >= 2);
    let pow2 = len.next_power_of_two() >> 1;
    if pow2 == len { len >> 1 } else { pow2 }
}

fn reduce_canon_oracle<T: Clone>(slice: &[T], id: T, combine: &impl Fn(T, T) -> T) -> T {
    match slice {
        [] => id,
        [x] => x.clone(),
        _ => {
            let mid = canonical_split_oracle(slice.len());
            let l = reduce_canon_oracle(&slice[..mid], id.clone(), combine);
            let r = reduce_canon_oracle(&slice[mid..], id, combine);
            combine(l, r)
        }
    }
}

#[test]
fn canonical_tree_oracle_matches_scan_and_reduce_across_1_to_16_workers()
-> Result<(), HeartbeatError> {
    let workers_list = [1usize, 2, 4, 8, 16];

    // 1. Canonical non-associative f64 cancellation regressions: n = 4, n = 66, n = 129.
    let case_4 = vec![1e16_f64, 1.0, -1e16, 1.0];
    let mut case_66 = vec![0.0_f64; 66];
    case_66[0] = 1e16;
    case_66[64] = -1e16;
    case_66[65] = 1.0;
    let mut case_129 = vec![0.0_f64; 129];
    case_129[0] = 1e16;
    case_129[1] = 1.0;
    case_129[64] = -1e16;
    case_129[128] = 1.0;

    for (label, data) in [("n=4", &case_4), ("n=66", &case_66), ("n=129", &case_129)] {
        let exp_inc: Vec<f64> = (0..data.len())
            .map(|i| reduce_canon_oracle(&data[..=i], -0.0_f64, &|a, b| a + b))
            .collect();
        let exp_exc: Vec<f64> = (0..data.len())
            .map(|i| reduce_canon_oracle(&data[..i], -0.0_f64, &|a, b| a + b))
            .collect();
        let exp_total = reduce_canon_oracle(data, -0.0_f64, &|a, b| a + b);

        for &w in &workers_list {
            let sched = make_sched(w, 1)?;
            let reduced = par_fold_canonical_tree(&sched, data, -0.0_f64, &|a, b| a + b);
            assert_eq!(
                reduced.to_bits(),
                exp_total.to_bits(),
                "{label} reduce mismatch w={w}"
            );

            let (inc, tot_inc) = par_scan_canonical_with_total(
                &sched,
                data,
                ScanKind::Inclusive,
                &|| -0.0_f64,
                &|&v| v,
                &|a, b| a + b,
            );
            assert_eq!(
                tot_inc.to_bits(),
                exp_total.to_bits(),
                "{label} inclusive total != reduce_canon w={w}"
            );
            assert_eq!(
                inc.last().copied().unwrap_or(f64::NAN).to_bits(),
                tot_inc.to_bits(),
                "{label} inc.last() != grand_total w={w}"
            );
            for (i, (&got, &exp)) in inc.iter().zip(&exp_inc).enumerate() {
                assert_eq!(
                    got.to_bits(),
                    exp.to_bits(),
                    "{label} inclusive[{i}] mismatch w={w}: got={got:?} exp={exp:?}"
                );
            }

            let (exc, tot_exc) = par_scan_canonical_with_total(
                &sched,
                data,
                ScanKind::Exclusive,
                &|| -0.0_f64,
                &|&v| v,
                &|a, b| a + b,
            );
            assert_eq!(
                tot_exc.to_bits(),
                exp_total.to_bits(),
                "{label} exclusive total != reduce_canon w={w}"
            );
            for (i, (&got, &exp)) in exc.iter().zip(&exp_exc).enumerate() {
                assert_eq!(
                    got.to_bits(),
                    exp.to_bits(),
                    "{label} exclusive[{i}] mismatch w={w}: got={got:?} exp={exp:?}"
                );
            }
        }
    }

    // 2. Unique tree-shape parenthesization oracle + f64 special bit patterns across
    // irregular lengths and worker counts 1..=16.
    let hash_combine = |l: u64, r: u64| -> u64 {
        l.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(17)
            ^ r.wrapping_mul(0xBF58_476D_1CE4_E5B9).wrapping_add(1)
    };
    let lengths = [
        1usize, 2, 3, 5, 7, 17, 63, 64, 65, 66, 127, 128, 129, 255, 257,
    ];
    for &n in &lengths {
        let items: Vec<u64> = (0..n as u64).map(|i| i.wrapping_add(11)).collect();
        let exp_inc: Vec<u64> = (0..n)
            .map(|i| reduce_canon_oracle(&items[..=i], 0xDEAD_BEEF_u64, &hash_combine))
            .collect();
        let exp_exc: Vec<u64> = (0..n)
            .map(|i| reduce_canon_oracle(&items[..i], 0xDEAD_BEEF_u64, &hash_combine))
            .collect();
        let exp_tot = exp_inc[n - 1];

        let special_f64: Vec<f64> = (0..n)
            .map(|i| match i % 7 {
                0 => -0.0_f64,
                1 => 0.0_f64,
                2 => 1e16_f64,
                3 => 1.0_f64,
                4 => -1e16_f64,
                5 => 0.25_f64,
                _ => -0.125_f64,
            })
            .collect();
        let exp_f64_inc: Vec<u64> = (0..n)
            .map(|i| reduce_canon_oracle(&special_f64[..=i], -0.0_f64, &|a, b| a + b).to_bits())
            .collect();

        for &w in &workers_list {
            let sched = make_sched(w, 1)?;
            let (got_inc, got_tot) = par_scan_canonical_with_total(
                &sched,
                &items,
                ScanKind::Inclusive,
                &|| 0xDEAD_BEEF_u64,
                &|&x| x,
                &hash_combine,
            );
            assert_eq!(
                got_inc, exp_inc,
                "tree-shape inclusive mismatch n={n} w={w}"
            );
            assert_eq!(got_tot, exp_tot, "tree-shape total mismatch n={n} w={w}");

            let (got_exc, got_exc_tot) = par_scan_canonical_with_total(
                &sched,
                &items,
                ScanKind::Exclusive,
                &|| 0xDEAD_BEEF_u64,
                &|&x| x,
                &hash_combine,
            );
            assert_eq!(
                got_exc, exp_exc,
                "tree-shape exclusive mismatch n={n} w={w}"
            );
            assert_eq!(
                got_exc_tot, exp_tot,
                "tree-shape exc total mismatch n={n} w={w}"
            );

            let got_f64 = par_scan_canonical(
                &sched,
                &special_f64,
                ScanKind::Inclusive,
                &|| -0.0_f64,
                &|&x| x,
                &|a, b| a + b,
            );
            let got_f64_bits: Vec<u64> = got_f64.into_iter().map(f64::to_bits).collect();
            assert_eq!(got_f64_bits, exp_f64_inc, "f64 bits mismatch n={n} w={w}");
        }
    }
    Ok(())
}

#[test]
fn try_par_scan_strict_leftmost_error_precedence_across_1_to_16_workers()
-> Result<(), HeartbeatError> {
    let data: Vec<usize> = (0..256).collect();
    for &w in &[1usize, 2, 4, 8, 16] {
        let sched = make_sched(w, 1)?;
        for kind in [ScanKind::Inclusive, ScanKind::Exclusive] {
            // 1. Combine error at prefix ending index 64 (`[0..64) + [64..65)`) MUST beat
            //    map error at index 128 across every worker count.
            let combine_vs_later_map = try_par_scan_canonical(
                &sched,
                &data,
                kind,
                &|| 0usize,
                &|&idx| {
                    if idx == 128 {
                        Err(2000usize)
                    } else {
                        Ok(1usize)
                    }
                },
                &|a, b| {
                    if a == 64 && b == 1 {
                        Err(1000usize)
                    } else {
                        Ok(a + b)
                    }
                },
            );
            assert_eq!(
                combine_vs_later_map,
                Err(1000),
                "earlier combine error at idx 64 must beat map error at idx 128 (kind={kind:?}, w={w})"
            );

            // 2. Map error at index 64 MUST beat combine error at index 64 (`a==64 && b==1`)
            //    because element 64 fails before the merge at 64 can run.
            let map_at_64_vs_combine_at_64 = try_par_scan_canonical(
                &sched,
                &data,
                kind,
                &|| 0usize,
                &|&idx| {
                    if idx == 64 {
                        Err(1500usize)
                    } else {
                        Ok(1usize)
                    }
                },
                &|a, b| {
                    if a == 64 && b == 1 {
                        Err(1000usize)
                    } else {
                        Ok(a + b)
                    }
                },
            );
            assert_eq!(
                map_at_64_vs_combine_at_64,
                Err(1500),
                "map error at idx 64 must beat combine error at idx 64 (kind={kind:?}, w={w})"
            );

            // 3. Earlier combine error at idx 63 (`32 + 32`) beats both combine at 64 and map at 65.
            let combine_63_beats_all = try_par_scan_canonical(
                &sched,
                &data,
                kind,
                &|| 0usize,
                &|&idx| {
                    if idx == 65 {
                        Err(3000usize)
                    } else {
                        Ok(1usize)
                    }
                },
                &|a, b| {
                    if a == 32 && b == 32 {
                        Err(630usize)
                    } else if a == 64 && b == 1 {
                        Err(640usize)
                    } else {
                        Ok(a + b)
                    }
                },
            );
            assert_eq!(
                combine_63_beats_all,
                Err(630),
                "combine at idx 63 must beat idx 64 combine and idx 65 map (kind={kind:?}, w={w})"
            );

            // 4. Inner right-subtree combine at idx 96 (`32 + 1` in `[64..128)`) beats
            //    outer merge error at idx 96 (`64 + 33`).
            let inner_vs_outer_same_idx = try_par_scan_canonical(
                &sched,
                &data,
                kind,
                &|| 0usize,
                &|_| Ok(1usize),
                &|a, b| {
                    if a == 32 && b == 1 {
                        Err(961usize)
                    } else if a == 64 && b == 33 {
                        Err(962usize)
                    } else {
                        Ok(a + b)
                    }
                },
            );
            assert_eq!(
                inner_vs_outer_same_idx,
                Err(961),
                "inner combine error at idx 96 must beat outer merge at idx 96 (kind={kind:?}, w={w})"
            );
        }
    }

    // 5. Succeeding paths for `try_par_scan_canonical` (empty, singleton, multi-chunk,
    //    both Inclusive & Exclusive) plus `right_err == Some(0)` (`valid_r == 0` path).
    let sched = make_sched(4, 1)?;
    let empty: [i64; 0] = [];
    for kind in [ScanKind::Inclusive, ScanKind::Exclusive] {
        let (out_e, tot_e) = try_par_scan_canonical::<i64, i64, usize, _, _, _>(
            &sched,
            &empty,
            kind,
            &|| 0,
            &|&x| Ok(x),
            &|a, b| Ok(a + b),
        )
        .expect("empty try scan must succeed");
        assert!(out_e.is_empty() && tot_e == 0);

        let nums: Vec<i64> = (1..=150).collect();
        let (out_ok, tot_ok) = try_par_scan_canonical::<i64, i64, usize, _, _, _>(
            &sched,
            &nums,
            kind,
            &|| 0,
            &|&x| Ok(x),
            &|a, b| Ok(a + b),
        )
        .expect("non-empty try scan must succeed");
        assert_eq!(out_ok.len(), 150);
        assert_eq!(tot_ok, 150 * 151 / 2);
        if kind == ScanKind::Inclusive {
            assert_eq!(out_ok[149], tot_ok);
        } else {
            assert_eq!(out_ok[0], 0);
            assert_eq!(out_ok[149], tot_ok - 150);
        }
    }
    Ok(())
}

#[test]
fn left_err_strictly_precedes_speculative_right_panic_across_1_to_16_workers()
-> Result<(), HeartbeatError> {
    let pair = [0usize, 1usize];
    let big: Vec<usize> = (0..160).collect();

    for &w in &[1usize, 2, 4, 8, 16] {
        let sched = make_sched(w, 1)?;

        // 1. `[0, 1]`: 0 -> Err("left_err"), 1 -> panic!("right_boom") across `try_par_fold_map`,
        //    `try_par_fold_canonical_tree`, and `try_par_scan_canonical` (Inclusive & Exclusive).
        //    Repeated multiple times so stolen right-branch panics are reliably exercised.
        for _ in 0..8 {
            let fold_res = catch_unwind(AssertUnwindSafe(|| {
                try_par_fold_map(
                    &sched,
                    &pair,
                    0usize,
                    &|&x| {
                        if x == 0 {
                            std::thread::yield_now();
                            Err("left_err")
                        } else {
                            resume_unwind(Box::new("right_boom"))
                        }
                    },
                    &|a, b| Ok(a + b),
                )
            }));
            assert_eq!(
                fold_res.ok(),
                Some(Err("left_err")),
                "try_par_fold_map must return Err(\"left_err\"), not right panic (w={w})"
            );

            let tree_res = catch_unwind(AssertUnwindSafe(|| {
                try_par_fold_canonical_tree(&sched, &[0usize, 1, 2, 3], 0usize, &|a, b| {
                    if a == 0 && b == 1 {
                        std::thread::yield_now();
                        Err("left_tree_err")
                    } else if a == 2 && b == 3 {
                        resume_unwind(Box::new("right_tree_boom"))
                    } else {
                        Ok(a + b)
                    }
                })
            }));
            assert_eq!(
                tree_res.ok(),
                Some(Err("left_tree_err")),
                "try_par_fold_canonical_tree must return left Err before right panic (w={w})"
            );

            for kind in [ScanKind::Inclusive, ScanKind::Exclusive] {
                let scan_res = catch_unwind(AssertUnwindSafe(|| {
                    try_par_scan_canonical(
                        &sched,
                        &pair,
                        kind,
                        &|| 0usize,
                        &|&x| {
                            if x == 0 {
                                std::thread::yield_now();
                                Err("left_err")
                            } else {
                                resume_unwind(Box::new("right_boom"))
                            }
                        },
                        &|a, b| Ok(a + b),
                    )
                }));
                assert_eq!(
                    scan_res.ok(),
                    Some(Err("left_err")),
                    "try_par_scan_canonical must return left Err before right panic (kind={kind:?}, w={w})"
                );

                // Merge-phase left error (`a == 128 && b == 1` at idx 128) vs right merge panic!
                let merge_scan_res = catch_unwind(AssertUnwindSafe(|| {
                    try_par_scan_canonical(
                        &sched,
                        &big,
                        kind,
                        &|| 0usize,
                        &|_| Ok(1usize),
                        &|a, b| {
                            if a == 128 && b == 1 {
                                std::thread::yield_now();
                                Err("left_merge_err")
                            } else if a == 128 && b == 20 {
                                resume_unwind(Box::new("right_merge_boom"))
                            } else {
                                Ok(a + b)
                            }
                        },
                    )
                }));
                assert_eq!(
                    merge_scan_res.ok(),
                    Some(Err("left_merge_err")),
                    "try_par_scan_canonical merge Err must beat right merge panic (kind={kind:?}, w={w})"
                );
            }
        }

        // 2. Positive control: when left succeeds and right panics, right panic STILL unwinds!
        let right_only_panic = catch_unwind(AssertUnwindSafe(|| {
            try_par_fold_map(
                &sched,
                &pair,
                0usize,
                &|&x| -> Result<usize, &'static str> {
                    if x == 1 {
                        resume_unwind(Box::new("right_only_boom"));
                    }
                    Ok(x)
                },
                &|a, b| Ok(a + b),
            )
        }));
        assert!(
            right_only_panic.is_err(),
            "right panic must still propagate when left succeeds (w={w})"
        );

        // 3. Both panic: left panic strictly wins over right panic!
        let both_panic = catch_unwind(AssertUnwindSafe(|| {
            try_par_fold_map(
                &sched,
                &pair,
                0usize,
                &|&x| -> Result<usize, &'static str> {
                    if x == 0 {
                        resume_unwind(Box::new("left_boom"));
                    }
                    resume_unwind(Box::new("right_boom"));
                },
                &|a, b| Ok(a + b),
            )
        }));
        let msg = both_panic
            .err()
            .and_then(|p| p.downcast_ref::<&str>().copied())
            .unwrap_or("unexpected");
        assert_eq!(msg, "left_boom", "left panic must beat right panic (w={w})");
    }
    Ok(())
}
