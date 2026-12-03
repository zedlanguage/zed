//! Correctness, bit-identity, non-commutative affine monoid, and left-most error
//! determinism tests for `par_scan_canonical`, `par_scan_canonical_with_total`,
//! and `try_par_scan_canonical`.

use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};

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
            if a == 8 && b == 8 {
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

fn blelloch_oracle<T: Clone>(
    slice: &[T],
    kind: ScanKind,
    id: T,
    combine: &impl Fn(T, T) -> T,
) -> (Vec<T>, T) {
    fn up<T: Clone>(slice: &[T], lefts: &mut [T], combine: &impl Fn(T, T) -> T) -> T {
        if slice.len() <= 1 {
            return slice[0].clone();
        }
        let p = canonical_split_oracle(slice.len());
        let (sl, sr) = slice.split_at(p);
        let (nl, rest) = lefts.split_at_mut(p - 1);
        let (slot, nr) = rest.split_at_mut(1);
        let lt = up(sl, nl, combine);
        let rt = up(sr, nr, combine);
        let tot = combine(lt.clone(), rt);
        slot[0] = lt;
        tot
    }
    fn down<T: Clone>(
        lefts: &[T],
        out: &mut [T],
        pfx: Option<T>,
        id: &T,
        combine: &impl Fn(T, T) -> T,
    ) {
        if out.len() <= 1 {
            out[0] = pfx.unwrap_or_else(|| id.clone());
            return;
        }
        let p = canonical_split_oracle(out.len());
        let (ol, or) = out.split_at_mut(p);
        let (nl, rest) = lefts.split_at(p - 1);
        let rp = match pfx.clone() {
            Some(acc) => combine(acc, rest[0].clone()),
            None => rest[0].clone(),
        };
        down(nl, ol, pfx, id, combine);
        down(&rest[1..], or, Some(rp), id, combine);
    }
    if slice.is_empty() {
        return (Vec::new(), id);
    }
    let mut lefts = vec![id.clone(); slice.len().saturating_sub(1)];
    let mut out = vec![id.clone(); slice.len()];
    let tot = up(slice, &mut lefts, combine);
    down(&lefts, &mut out, None, &id, combine);
    if kind == ScanKind::Inclusive {
        out.rotate_left(1);
        out[slice.len() - 1] = tot.clone();
    }
    (out, tot)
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
        let (exp_inc, exp_total) =
            blelloch_oracle(data, ScanKind::Inclusive, -0.0_f64, &|a, b| a + b);
        let (exp_exc, _) = blelloch_oracle(data, ScanKind::Exclusive, -0.0_f64, &|a, b| a + b);
        let exp_reduce = reduce_canon_oracle(data, -0.0_f64, &|a, b| a + b);
        assert_eq!(exp_total.to_bits(), exp_reduce.to_bits(), "{label}");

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
        let (exp_inc, exp_tot) =
            blelloch_oracle(&items, ScanKind::Inclusive, 0xDEAD_BEEF_u64, &hash_combine);
        let (exp_exc, _) =
            blelloch_oracle(&items, ScanKind::Exclusive, 0xDEAD_BEEF_u64, &hash_combine);
        assert_eq!(
            exp_tot,
            reduce_canon_oracle(&items, 0xDEAD_BEEF_u64, &hash_combine),
            "grand_total must match canonical tree reduction n={n}"
        );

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
        let (exp_f64_inc_v, _) =
            blelloch_oracle(&special_f64, ScanKind::Inclusive, -0.0_f64, &|a, b| a + b);
        let exp_f64_inc: Vec<u64> = exp_f64_inc_v.into_iter().map(f64::to_bits).collect();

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
    fn assert_scan_err<M, C>(
        sched: &HeartbeatScheduler,
        sl: &[usize],
        kind: ScanKind,
        map: &M,
        combine: &C,
        want: usize,
        label: &str,
    ) where
        M: Fn(&usize) -> Result<usize, usize> + Sync,
        C: Fn(usize, usize) -> Result<usize, usize> + Sync,
    {
        let got = try_par_scan_canonical(sched, sl, kind, &|| 0usize, map, combine);
        assert_eq!(got, Err(want), "{label} (kind={kind:?})");
    }

    let data: Vec<usize> = (0..256).collect();
    for &w in &[1usize, 2, 4, 8, 16] {
        let sched = make_sched(w, 1)?;
        for kind in [ScanKind::Inclusive, ScanKind::Exclusive] {
            // 1. Combine at prefix ending idx 64 beats map error at idx 128.
            assert_scan_err(
                &sched,
                &data,
                kind,
                &|&i| if i == 128 { Err(2000) } else { Ok(1) },
                &|a, b| {
                    if a == 64 && b == 1 {
                        Err(1000)
                    } else {
                        Ok(a + b)
                    }
                },
                1000,
                "combine@64 beats map@128",
            );
            // 2. Map error at idx 64 beats combine at idx 64 (`64 + 1`).
            assert_scan_err(
                &sched,
                &data,
                kind,
                &|&i| if i == 64 { Err(1500) } else { Ok(1) },
                &|a, b| {
                    if a == 64 && b == 1 {
                        Err(1000)
                    } else {
                        Ok(a + b)
                    }
                },
                1500,
                "map@64 beats combine@64",
            );
            // 3. Combine at idx 63 (`32 + 32`) beats combine@64 and map@65.
            assert_scan_err(
                &sched,
                &data,
                kind,
                &|&i| if i == 65 { Err(3000) } else { Ok(1) },
                &|a, b| match (a, b) {
                    (32, 32) => Err(630),
                    (64, 1) => Err(640),
                    _ => Ok(a + b),
                },
                630,
                "combine@63 beats combine@64 and map@65",
            );
            // 4. Inner up-sweep combine (`16 + 16`) beats outer down-sweep (`64 + 32`).
            assert_scan_err(
                &sched,
                &data,
                kind,
                &|_| Ok(1),
                &|a, b| match (a, b) {
                    (16, 16) => Err(961),
                    (64, 32) => Err(962),
                    _ => Ok(a + b),
                },
                961,
                "inner upsweep beats outer downsweep",
            );
            // 5. Boundary `out[idx]` (`Exclusive[idx] == Inclusive[idx - 1]`) down-sweep errors
            //    MUST beat up-sweep errors at `idx` (`valid_len = idx + 1`):
            //    (a) n=4 map@3 vs combine(2, 1) at out[3] (Inclusive[2]);
            //    (b) n=4 root combine(2, 2)@3 vs combine(2, 1) at out[3];
            //    (c) n=8 map@6 vs combine(4, 2) at out[6] (Inclusive[5]).
            assert_scan_err(
                &sched,
                &[1, 1, 1, 999],
                kind,
                &|&v| if v == 999 { Err(301) } else { Ok(v) },
                &|a, b| {
                    if a == 2 && b == 1 {
                        Err(201)
                    } else {
                        Ok(a + b)
                    }
                },
                201,
                "out[3] combine beats map@3",
            );
            assert_scan_err(
                &sched,
                &[1, 1, 1, 1],
                kind,
                &|&v| Ok(v),
                &|a, b| match (a, b) {
                    (2, 1) => Err(202),
                    (2, 2) => Err(302),
                    _ => Ok(a + b),
                },
                202,
                "out[3] combine beats root combine@3",
            );
            assert_scan_err(
                &sched,
                &[0, 1, 2, 3, 4, 5, 6, 7],
                kind,
                &|&i| if i == 6 { Err(603) } else { Ok(1) },
                &|a, b| {
                    if a == 4 && b == 2 {
                        Err(503)
                    } else {
                        Ok(a + b)
                    }
                },
                503,
                "out[6] combine beats map@6",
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

                // Merge-phase left error (`a == 128 && b == 1`) vs right down-sweep panic (`128 + 16`)!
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
                            } else if a == 128 && b == 16 {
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

#[test]
fn blelloch_scan_strictly_linear_combine_counts_under_2n() -> Result<(), HeartbeatError> {
    // Prove exact O(n) Blelloch combine counts (< 2n, exact `2n - 2 - log2 n` on powers of 2)
    // across 64 -> 512 and 4096 -> 32768 and 1/2/4/8 workers for both infallible and fallible scans.
    for &w in &[1usize, 2, 4, 8] {
        let sched = make_sched(w, 1)?;
        let mut counts = Vec::new();
        for &n in &[64usize, 512, 4096, 32768] {
            let data = vec![1i64; n];
            let calls = AtomicUsize::new(0);
            let (out, tot) = par_scan_canonical_with_total(
                &sched,
                &data,
                ScanKind::Inclusive,
                &|| 0i64,
                &|&v| v,
                &|a, b| {
                    calls.fetch_add(1, Ordering::Relaxed);
                    a + b
                },
            );
            assert_eq!(tot, n as i64);
            assert_eq!(out[n - 1], n as i64);
            let c = calls.load(Ordering::Relaxed);
            let exact = 2 * n - 2 - (n.trailing_zeros() as usize);
            assert_eq!(
                c, exact,
                "Blelloch exact combine count mismatch n={n} w={w}"
            );
            assert!(c < 2 * n, "combines {c} >= 2n ({}) for n={n}", 2 * n);

            let try_calls = AtomicUsize::new(0);
            let (tout, ttot) = try_par_scan_canonical::<i64, i64, (), _, _, _>(
                &sched,
                &data,
                ScanKind::Exclusive,
                &|| 0i64,
                &|&v| Ok(v),
                &|a, b| {
                    try_calls.fetch_add(1, Ordering::Relaxed);
                    Ok(a + b)
                },
            )
            .expect("fallible Blelloch scan must succeed");
            assert_eq!(ttot, n as i64);
            assert_eq!(tout[n - 1], (n - 1) as i64);
            assert_eq!(
                try_calls.load(Ordering::Relaxed),
                exact,
                "fallible Blelloch exact combine count mismatch n={n} w={w}"
            );
            counts.push(c);
        }
        // Ratios at 8x: 64->512 is 1013/120 = 8.44x (was 12.0x Sklansky),
        // 4096->32768 is 65519/8178 = 8.01x (was 10.0x Sklansky).
        let r_small = (counts[1] as f64) / (counts[0] as f64);
        let r_large = (counts[3] as f64) / (counts[2] as f64);
        assert!(r_small < 8.5, "64->512 combine ratio {r_small:.3}x >= 8.5x");
        assert!(
            r_large < 8.05,
            "4096->32768 combine ratio {r_large:.3}x >= 8.05x"
        );
    }
    Ok(())
}
