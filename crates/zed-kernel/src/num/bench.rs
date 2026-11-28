//! The benchmark of `num`, run by `tools/run_tests.sh --bench` and left out of its default run
//! (TEST-bench-move-crates, author P178: a test that needs an unusual size is a benchmark).
//! The bounds it checks are checked on numbers of up to 30,103 digits by
//! `the_least_text_is_at_most_the_digits_written` in the tests of `num.rs`.

use super::tests::{power, text_bounds_hold};
use super::*;

/// CONST-too-large-kept-powers: `5^1300000` has 908,660 digits, and `text_size` put it above
/// 1 MiB; `text_least` must not pass the digits written nor `text_size` fall below them.
#[test]
fn five_to_the_1300000_has_text_bounds_around_its_digits() {
    let five = power(5, 1_300_000);
    assert!(five.text_least() > BigUint::from(908_600u32));
    assert!(five.text_size().1 > BigUint::from(1u32 << 20));
    text_bounds_hold(&five);
}

/// DRY-coprime-bases-one: the first `n` primes, each its own element. They are on the table
/// side of `coprime::shares_a_factor` at both sizes (asserted on the inputs: the `n`-th prime
/// is about `n ln n`, below the `n log2(n ln n)` bits of all of them), so the coprime base
/// costs O(B) word operations for `B` bits in all; factor refinement (the old zedc-int
/// `coprime_base`) tried each against every element before it, `n^2 / 2` gcds. The tree side
/// (primes past 2^24, 12.815 on 2026-11-20; past 2^20, 262144 primes are on the table side,
/// so a bench there does not measure the tree at 8 n; and chains of shared primes, 16.277) is
/// over the limit at every size that fits in 60 s; its benches are deferred to plan row
/// PERF-negated-chain-unsolved in wt/scratch/deferred-tests/PERF-negated-chain-unsolved.rs.
#[test]
fn the_coprime_base_of_the_first_primes_scales() {
    let inputs = crate::scaling::inputs(32768, |n| {
        let ps: Vec<BigUint> = (zed_numtheory::first_primes(n).into_iter())
            .map(BigUint::from)
            .collect();
        assert!(coprime::dense_values(&ps).is_some());
        ps
    });
    crate::scaling::check_order("the coprime base of the first n primes", 32768, 1, |n| {
        let cb = coprime::coprime_base(&inputs[&n]);
        assert_eq!(cb.elements.len(), n);
    });
}

/// PERF-coprime-base-wide-few: both paths of `coprime::coprime_base` on both sides of the
/// condition at `coprime::one_wide` (author decision A96). One input `x` of about `n` bits, the
/// first `k` primes to random exponents (each about `n / 2k` bits) times random odd words, and
/// the `k` primes as the other inputs, `m` bits together; the condition `m <= floor(log2 n)`
/// holds for the smaller `k`. `with_one_wide` is correct for any wide input (its proof does not
/// use the condition), so both paths run on every case, their bases are held equal, and the
/// instructions and bytes of each are printed. The switch is set by the proved bound, not by
/// these numbers. Run again for each target platform and after a change to code generation.
#[test]
fn the_one_wide_crossover_axis() {
    let mut meter = crate::scaling::Meter::new();
    let mut rng = crate::seed::Rng::new(0x5eed_c0b1);
    let primes = zed_numtheory::first_primes(10);
    for n in [1u64 << 12, 1 << 15] {
        for k in 1..=primes.len() {
            let ps = &primes[..k];
            let mut x = BigUint::one();
            for &p in ps {
                let e = n / (2 * k as u64 * BigUint::from(p).bits());
                x *= pow_uint(&BigUint::from(p), e + rng.below_u64(e / 4 + 1));
            }
            while x.bits() < n {
                x *= rng.next_u64() | 1;
            }
            let mut xs = vec![x];
            xs.extend(ps.iter().map(|&p| BigUint::from(p)));
            let m: u64 = xs[1..].iter().map(BigUint::bits).sum();
            let (mut one, mut halves) = (None, None);
            let fast = meter.work(|| one = Some(coprime::with_one_wide(&xs, 0)));
            let general = meter.work(|| halves = Some(coprime::by_halves(&xs)));
            let (mut one, _) = one.expect("run by the meter");
            let mut halves = halves.expect("run by the meter");
            one.elements.sort();
            halves.elements.sort();
            assert_eq!(one.elements, halves.elements, "n {n}, k {k}");
            println!(
                "bench ONE_WIDE n={n} k={k} m={m} one_wide_side={} one_wide={}/{} halves={}/{}",
                coprime::one_wide(&xs).is_some(),
                fast.units,
                fast.bytes,
                general.units,
                general.bytes
            );
        }
    }
}

/// PERF-coprime-base-wide-few: the word path of `coprime::coprime_base_exponents`
/// (`zed_numtheory::coprime_base_u64`, factor refinement, O(k^2) word gcds) against the general
/// path (`coprime::by_halves`) on `k` word inputs, on both sides of the measured switchover
/// `coprime::WORD_INPUTS` (author decision A96). Three families: the first `k` primes (no prime
/// shared, refinement's worst case, each tried against every element before it); products of
/// three primes drawn from the first `k` (many shared); and random words at the top bit, which
/// share little. Prints the instructions and bytes of each method and holds their bases equal.
/// The switchover is the largest `k` at which the word path is the cheaper on every family;
/// the measurements on both sides of it are at `coprime::WORD_INPUTS`. Run
/// again for each target platform and after a change to code generation.
#[test]
fn the_word_crossover_axis() {
    let mut meter = crate::scaling::Meter::new();
    let mut rng = crate::seed::Rng::new(0x5eed_c0b2);
    let primes = zed_numtheory::first_primes(512);
    // Every `k` up to 16, where the families cross, then the sizes beyond; `WORD_INPUTS` and the
    // one past it are always on the axis, so a change to the constant keeps both sides measured.
    let mut ks: Vec<usize> = (1..=16)
        .chain([24, 32, 48, 64, 96, 128, 192, 256, 384, 512])
        .collect();
    ks.extend([coprime::WORD_INPUTS, coprime::WORD_INPUTS + 1]);
    ks.sort_unstable();
    ks.dedup();
    for k in ks {
        let distinct: Vec<u64> = primes[..k].to_vec();
        let shared: Vec<u64> = (0..k)
            .map(|_| {
                (0..3)
                    .map(|_| primes[rng.below_u64(k as u64) as usize])
                    .product()
            })
            .collect();
        let wide: Vec<u64> = (0..k).map(|_| rng.next_u64() | 1 << 63).collect();
        for (family, ws) in [("distinct", distinct), ("shared", shared), ("random", wide)] {
            let xs: Vec<BigUint> = ws.iter().map(|&w| BigUint::from(w)).collect();
            let (mut by_words, mut halves) = (None, None);
            let word = meter.work(|| by_words = Some(zed_numtheory::coprime_base_u64(&ws)));
            let general = meter.work(|| halves = Some(coprime::by_halves(&xs)));
            let (mut by_words, _) = by_words.expect("run by the meter");
            let mut halves = halves.expect("run by the meter").elements;
            by_words.sort_unstable();
            halves.sort();
            let by_words: Vec<BigUint> = by_words.into_iter().map(BigUint::from).collect();
            assert_eq!(by_words, halves, "{family} k {k}");
            println!(
                "bench WORDS family={family} k={k} word_side={} words={}/{} halves={}/{}",
                k <= coprime::WORD_INPUTS,
                word.units,
                word.bytes,
                general.units,
                general.bytes
            );
        }
    }
}

/// Both methods of `coprime::shares_a_factor` on both sides of the table method's condition
/// (author decision A96): k values `1 + i * stride`, the largest about `k * stride`, so the
/// condition (largest value at most the bits of all the values) holds only for the small
/// strides. Prints the instructions and bytes of each method and holds their answers equal.
/// The switch is set by the proved bound, not by these numbers; they show the table is also
/// the cheaper method on its own side, and for how far beyond it. Run again for each target
/// platform and after a change to code generation. (Moved from zedc-presburger
/// `pncx_shared_factor_crossover_axis` by DRY-coprime-bases-one.)
#[test]
fn the_shared_factor_crossover_axis() {
    let mut meter = crate::scaling::Meter::new();
    for k in [16u32, 128, 1024, 4096] {
        for stride in [1u32, 4, 16, 64, 256, 1024] {
            let small: Vec<u32> = (0..k).map(|i| 1 + i * stride).collect();
            let xs: Vec<BigUint> = small.iter().map(|&v| BigUint::from(v)).collect();
            let top = 1 + (k - 1) * stride;
            let bits: u64 = xs.iter().map(BigUint::bits).sum();
            let (mut by_table, mut by_tree) = (Vec::new(), Vec::new());
            let table = meter.work(|| {
                by_table = zed_numtheory::shares_a_factor_by_table(&small, top);
            });
            let tree = meter.work(|| by_tree = coprime::shares_a_factor_by_tree(&xs));
            assert_eq!(by_table, by_tree);
            println!(
                "bench SHARED_FACTOR k={k} stride={stride} largest={top} bits={bits} table_side={} table={}/{} tree={}/{}",
                coprime::dense_values(&xs).is_some(),
                table.units,
                table.bytes,
                tree.units,
                tree.bytes
            );
        }
    }
}

/// The first `n` primes above 2^shift, by a sieve of the segment
/// `[2^shift, 2^shift + 40 n + 4096)`, which holds more than `n` of them (the density is about
/// 1 / 13.9 near 2^20 and 1 / 16.6 near 2^24). Each input has `shift + 1` or more bits, so
/// products and gcds are of many words.
fn primes_above(shift: u32, n: usize) -> Vec<BigUint> {
    let (lo, len) = (1usize << shift, 40 * n + 4096);
    let mut composite = vec![false; len];
    let mut p = 2;
    while p * p < lo + len {
        let first = lo.div_ceil(p) * p;
        for m in (first..lo + len).step_by(p) {
            composite[m - lo] = true;
        }
        p += 1;
    }
    let out: Vec<BigUint> = (0..len)
        .filter(|&i| !composite[i])
        .map(|i| BigUint::from(lo + i))
        .take(n)
        .collect();
    assert_eq!(out.len(), n);
    out
}

/// DRY-coprime-bases-one: `n` distinct primes past 2^24, each its own element. Until
/// PERF-negated-chain-unsolved (negchain1, 2026-11-20) Bernstein's trees (`by_halves`) answered
/// these, 12.815 (load 41 to 43). The inputs have 25 bits, at most `coprime::FACTOR_BITS`,
/// and both sizes have at least `coprime::FACTOR_INPUTS`, so `coprime_base` now factors each
/// into primes (`zed_numtheory::coprime_base_by_factoring`): a primality test each, linear in
/// `n` at a fixed width (proof in that function's comment). Measured 2026-11-20 (load 42):
/// 184,147,662 / 1,484,543,186 instructions, 8.062, bytes 8.0.
#[test]
fn the_coprime_base_of_distinct_primes_scales() {
    let inputs = crate::scaling::inputs(32768, |n| {
        let ps = primes_above(24, n);
        assert!(coprime::dense_values(&ps).is_none());
        ps
    });
    crate::scaling::check("the coprime base of n distinct primes", 32768, |n| {
        let cb = coprime::coprime_base(&inputs[&n]);
        assert_eq!(cb.elements.len(), n);
    });
}

/// DRY-coprime-bases-one: `q_i q_(i+1)` for `n + 1` primes `q_i` past 2^20, each shared by two
/// inputs. Until PERF-negated-chain-unsolved (negchain1, 2026-11-20) Bernstein's trees
/// answered these, 16.277 (primes in a row, load 41 to 43). The primes are below 2^21, so the
/// products have 41 or 42 bits, on the factoring side of `coprime::FACTOR_BITS` at both sizes
/// (with at least `coprime::FACTOR_INPUTS` inputs), linear in `n` at a fixed width (proof at
/// `zed_numtheory::coprime_base_by_factoring`); each input costs a primality test and one rho
/// split; rho takes about
/// `p^(1/4)` steps for the least prime `p`, and Brent's doubling of its batches makes that a step
/// function of `p`. Primes in a row would widen with `n` (65,537 of them past 2^20 reach about
/// 2^21), and the cost of each input with them: at 8192 and 65536 inputs that gave 9.071, with
/// the bytes at 8.0 and the instructions an input 1.134 times as many (2026-11-20, load 42), the
/// input's doing, not the method's. So both sizes take their primes from the same 65,537 primes
/// past 2^20, size `n` every `65536 / n`-th of them: the widths are spread alike at both sizes,
/// and only the count changes. Measured 2026-11-20 (load 56): 500,655,760 / 3,996,718,440
/// instructions, 7.983, bytes 8.0.
#[test]
fn the_coprime_base_of_a_chain_of_shared_primes_scales() {
    let inputs = crate::scaling::inputs(8192, |n| {
        let ps = primes_above(20, 65537);
        let step = 65536 / n;
        (0..n)
            .map(|i| &ps[i * step] * &ps[(i + 1) * step])
            .collect::<Vec<BigUint>>()
    });
    crate::scaling::check("the coprime base of n products p_i p_(i+1)", 8192, |n| {
        let cb = coprime::coprime_base(&inputs[&n]);
        assert_eq!(cb.elements.len(), n + 1);
    });
}

/// A number of `words` words from a fixed linear congruential sequence (Knuth's MMIX
/// constants, zed-hash's `Lcg64`), its top word not zero: the benches need the same inputs on
/// every run.
fn bench_number(words: usize, seed: u64) -> BigUint {
    let mut lcg = zed_hash::Lcg64::new(seed);
    let mut ds: Vec<u32> = Vec::with_capacity(2 * words);
    for _ in 0..words {
        let x = lcg.next_u64();
        ds.extend([x as u32, (x >> 32) as u32]);
    }
    if let Some(top) = ds.last_mut() {
        *top |= 1 << 31;
    }
    BigUint::from_slice(&ds)
}

/// TEST-dry-shared-units: [`rem_uint`] and [`div_floor_int`] of a number of n words by a fixed
/// one of 1024 words. The quotient is wider than the divisor, so `fast::rem` reads the
/// dividend in blocks through one `Divisor` and `fast::div_rem` takes `div_rem_blocks`: n /
/// 1024 blocks of O(M(1024)) each, linear in n for this divisor. 1024 words is past every
/// measured crossover of `rem_takes_blocks` (227 to 1878 words for quotients 256 to 2 times
/// the divisor, `fast.rs`), so both sizes take the blocks.
#[test]
fn remainders_by_a_fixed_wide_divisor_scale() {
    let n = 1 << 14;
    let d = bench_number(1024, 7);
    let di = BigInt::from(d.clone());
    let numbers = crate::scaling::inputs(n, |m| BigInt::from(bench_number(m, 3)));
    crate::scaling::check_order(
        "a number of n words mod and div one of 1024 words",
        n,
        1,
        |m| {
            let a = &numbers[&m];
            assert!(!rem_uint(a.magnitude(), &d).is_zero());
            assert!(!div_floor_int(a, &di).is_zero());
        },
    );
}

/// TEST-kernel-num-rat-units: [`Rat::rem_euclid`] and [`Rat::div_euclid`] of a negative plain
/// integer of n words by the fixed one of 1024 words of the bench above. `rem_euclid` takes
/// `rem` (one `fast::Divisor`, blocks of the dividend, O(n) for this divisor) and `euclid`
/// (`|m| - r`, O(1024) words); `div_euclid` takes `fast::div_euclid`, whose quotient is wider
/// than the divisor, so `div_rem_blocks`, O(n) for this divisor, and its memory is asked as the
/// divisor's transforms and twice the dividend's width (the arm of `div_euclid` that the unit
/// tests do not reach, at `num.rs` "`k > n`").
#[test]
fn euclidean_remainders_and_quotients_of_negative_integers_scale() {
    let n = 1 << 14;
    let m = Rat::int(BigInt::from(bench_number(1024, 7)));
    let numbers = crate::scaling::inputs(n, |w| Rat::int(-BigInt::from(bench_number(w, 3))));
    crate::scaling::check_order(
        "a negative number of n words rem_euclid and div_euclid one of 1024 words",
        n,
        1,
        |w| {
            let a = &numbers[&w];
            let r = a.rem_euclid(&m).unwrap();
            assert!(!r.is_negative() && !r.is_zero() && r < m);
            assert!(a.div_euclid(&m).unwrap().is_negative());
        },
    );
}

/// TEST-kernel-num-rat-units: the kept path of `Rat::sum`, two integers of n words times the
/// same kept power `3^(2^20)`. The common power factors out unbuilt, so the sum is the sum of
/// the two coefficients (a product by the empty power, 1, and a sum, O(n)) and `Rat::build`'s
/// test of whether 3 divides the result (one pass over its words, O(n)); nothing of
/// `3^(2^20)`, 1.66 million bits, is built.
#[test]
fn a_sum_sharing_a_kept_power_scales_with_its_coefficients() {
    let n = 1 << 14;
    let three = power(3, 1 << 20);
    let terms = crate::scaling::inputs(n, |w| {
        let [a, b] = [3u64, 5].map(|s| {
            let r = three
                .mul(&Rat::int(BigInt::from(bench_number(w, s))))
                .unwrap();
            assert!(!r.is_plain());
            r
        });
        (a, b)
    });
    crate::scaling::check_order(
        "a sum of two numbers of n words times one kept power",
        n,
        1,
        |w| {
            let (a, b) = &terms[&w];
            assert!(!a.add(b).unwrap().is_plain());
        },
    );
}

/// Item PERF-wide-odd-base-ratio-9: [`nth_root_rem_uint`] of a number of n words for `k = 3`
/// and `k = 64`, O(M(n)) for a fixed `k` (proof at `nth_root_near`), against num-bigint's
/// `nth_root`, 19.3 and 36.3 times from 4,096 to 32,768 words. The levels of the recursion
/// halve, so the work is a sum over sizes `n / 2^i`, and the levels below the kernel product's
/// transforms (num-bigint's Toom-3, about 2.76 times a doubling) grow faster than the top:
/// `T(8n) / T(n)` measured 10.09 and 10.23 at 2,048 words, 9.64 and 10.02 at 4,096, 9.30 and
/// 9.70 at 8,192, 9.26 and 9.40 at 16,384, and 9.10 and 9.17 at 32,768, where the squaring of
/// the same numbers measured 9.18 (2026-11-20, load 23 to 85). 32,768 words is the first size
/// where both meet the product's own ratio, as `O(M(n))` predicts.
#[test]
fn kth_roots_scale() {
    let n = 1 << 15;
    let numbers = crate::scaling::inputs(n, |m| bench_number(m, 13));
    for k in [3u64, 64] {
        let what = format!("the root of index {k} of a number of n words");
        crate::scaling::check_order(&what, n, 1, |m| {
            let (r, rem) = nth_root_rem_uint(&numbers[&m], k);
            assert!(!r.is_zero() && rem < numbers[&m]);
        });
    }
}

/// Ledger FAIL-roots-binomial-u32-narrowing: [`nth_root_rem_uint`] of a number of n words for
/// the index `k = n`, whose root has 64 bits, all found by the leaf of `nth_root_near`, one
/// turn a bit. Each turn is decided by bounds of 128 bits on `t^k`
/// (`zed_bignum::least_root::power_at_most`), O(log k), and the power itself is taken only
/// for the last few bits; then the remainder's power, O(M(n)). Before, every turn took the
/// power: 64 powers of up to n words. Measured 7.8 ms and 59.5 ms from 32,768 to 262,144
/// words, ratio 8.74, below the roots of index 3 and 64 above, 9.15 and 9.24 on the same run
/// (2026-11-28, one local core, test profile).
#[test]
fn a_root_of_index_n_scales() {
    let n = 1 << 15;
    let numbers = crate::scaling::inputs(n, |m| bench_number(m, 13));
    crate::scaling::check_order("the root of index n of a number of n words", n, 1, |m| {
        let (r, rem) = nth_root_rem_uint(&numbers[&m], m as u64);
        assert!(r.bits() == 64 && rem < numbers[&m]);
    });
}

/// TEST-dry-shared-units: [`rem_uint`] and [`div_rem_uint`] of a number of n words by one odd
/// word, at or below `DIV_LEAF`, so num-bigint's long division, O(n); and [`gcd_uint`] of the
/// same pair, whose odd part of 64 bits sends it to `gcd_big_u64`, one pass over the words
/// with no allocation, O(n). The half gcd itself, O(M(n) log n), and `inverse_mod_uint` and
/// the product and remainder trees, of the same order, are over the limit at every size that
/// fits in 60 s; their scaling test is deferred to plan row RADIX-nlog2-10_5
/// (`a_gcd_of_wide_numbers_scales` in wt/scratch/deferred-tests/RADIX-nlog2-10_5.rs).
#[test]
fn divisions_and_gcds_by_one_word_scale() {
    let n = 1 << 16;
    // 2^64 - 59, the largest prime below 2^64.
    let p = BigUint::from(0xFFFF_FFFF_FFFF_FFC5u64);
    let numbers = crate::scaling::inputs(n, |m| bench_number(m, 5) << 3u32);
    crate::scaling::check_order(
        "a number of n words mod, div and gcd one odd word",
        n,
        1,
        |m| {
            let a = &numbers[&m];
            let r = rem_uint(a, &p);
            assert_eq!(div_rem_uint(a, &p).1, r);
            assert!(!gcd_uint(a, &p).is_zero());
        },
    );
}

/// Plan row KERNEL-bz-short-quotient: [`div_rem_uint`] of a number of `n + 32` words by one of
/// `n` words, a quotient of at most 33 words, under `DIV_LEAF`, by `fast::div_rem_short_quotient`.
/// It went to num-bigint's division, which past 128 words in the dividend and 64 in the
/// divisor takes Burnikel and Ziegler's recursive division by those counts alone, whatever the
/// quotient's width (num-bigint 0.4.8, `div_rem_core`, src/biguint/division.rs:343-346), and
/// whose recursion copies the halves of the divisor at each level (:274-287): at 4,096 and
/// 32,768 words it allocated 1,167,976 and 12,481,320 bytes, 10.7 times, over the limit, in
/// 2,633,137 and 23,655,300 instructions, 8.98 times (2026-11-22, run h5-req15). By
/// `div_rem_short_quotient`: 152,664 and 1,206,360 bytes, 7.90 times, in 1,771,613 and
/// 14,166,260 instructions, 8.00 times (2026-11-22, run h5-req21).
#[test]
fn a_short_quotient_of_a_wide_number_scales() {
    let n = 1 << 12;
    let numbers = crate::scaling::inputs(n, |m| (bench_number(m + 32, 17), bench_number(m, 19)));
    crate::scaling::check_order(
        "a number of n + 32 words div and mod one of n words",
        n,
        1,
        |m| {
            let (a, b) = &numbers[&m];
            let (q, r) = div_rem_uint(a, b);
            assert!(q.bits() > 64 * 31 && &r < b);
        },
    );
}

/// PERF-fingerprint-montgomery: the instructions of one fingerprint of an integer of `w` words,
/// `w` in 2, 4, 8, 16 and 64, in the three forms [`Rat::fingerprint`] was measured in: the
/// residues modulo `2^61 - 1` (`M61`, what the priorities of big values read before the drawn
/// primes, one modulus), the residues modulo the two drawn primes by 128-bit division
/// (`ByDivision`), and the same in Montgomery form (`Drawn`, what `fingerprint` uses). Each
/// count is of 64 numbers of a size, made before the count. Two numbers have one fingerprint in
/// Montgomery form exactly when they have one by
/// division (the held residue is `x R mod p`, `R` a unit), which is asserted. The counts are
/// printed (`bench FINGERPRINT`) and written at `Rat::fingerprint`; run again for each target
/// platform and after a change to code generation.
#[test]
fn fingerprint_instructions() {
    let mut meter = crate::scaling::Meter::new();
    let [p1, p2] = zed_collections::priority::fingerprint_primes(cfg!(test));
    let (d1, d2) = (ByDivision(p1), ByDivision(p2));
    let (m1, m2) = (
        Drawn(Montgomery64::new(p1), p1),
        Drawn(Montgomery64::new(p2), p2),
    );
    for w in [2usize, 4, 8, 16, 64] {
        let xs: Vec<Rat> = (0..64u64)
            .map(|k| Rat::int(BigInt::from(bench_number(w, 0x5eed + k))))
            .collect();
        let (mut a, mut b, mut c) = (Vec::new(), Vec::new(), Vec::new());
        let old = meter.work(|| a = xs.iter().map(|x| x.residues_in(&M61)).collect());
        let div = meter.work(|| b = xs.iter().map(|x| x.fingerprint_in(&d1, &d2)).collect());
        let mont = meter.work(|| c = xs.iter().map(|x| x.fingerprint_in(&m1, &m2)).collect());
        for i in 0..xs.len() {
            for j in 0..xs.len() {
                assert_eq!(b[i] == b[j], c[i] == c[j], "w {w}, {i} and {j}");
            }
        }
        assert_eq!(a.len(), xs.len());
        // Time as well: a 128-bit division is one instruction of tens of cycles, so the counts
        // alone favor `ByDivision`. The least processor time of 5 trials of 100 passes over the
        // 64 numbers, in nanoseconds a fingerprint.
        let time = |f: &dyn Fn(&Rat) -> [u64; 4]| {
            let (ns, ()) = crate::scaling::least_cpu_ns(5, || {
                for _ in 0..100 {
                    for x in &xs {
                        std::hint::black_box(f(std::hint::black_box(x)));
                    }
                }
            });
            ns as f64 / 6400.0
        };
        let ns = [
            time(&|x| {
                let (neg, n, d) = x.residues_in(&M61);
                [n | u64::from(neg) << 63, d, 0, 0]
            }),
            time(&|x| x.fingerprint_in(&d1, &d2)),
            time(&|x| x.fingerprint_in(&m1, &m2)),
        ];
        println!(
            "bench FINGERPRINT words={w} m61={} division={} montgomery={} (instructions for 64) \
             ns_each m61={:.1} division={:.1} montgomery={:.1}",
            old.units, div.units, mont.units, ns[0], ns[1], ns[2]
        );
    }
}

/// DRY-bignum-crate-2026-11-26, numeric.md group 8: lower bounds on `log2 prod p^e` for `m`
/// primes near 2^40 with exponents near 2^100, at `m` and `8m`: the kernel's `room::least_log2`
/// (`f64` `log2 p` in units of 2^-32, less 32 units), the exact one, zed-numtheory
/// `log2_bounds(p, 32)` (directed rounding, proved), and zedc-int `Core::least_log2`'s
/// `e (bits(p) - 1)`. Prints the instructions of each and how far each falls below the exact
/// bound, in bits; the exact one is shared only if its cost is near the `f64` one's.
#[test]
fn log2_lower_bounds_of_products_of_powers() {
    let mut meter = crate::scaling::Meter::new();
    for m in [1usize << 10, 1 << 13] {
        let pows: Vec<(u64, BigUint)> = (0..m as u64)
            .map(|i| {
                let p = zed_numtheory::next_prime((1 << 40) + i * 1_000_003).expect("a prime");
                (p, (BigUint::one() << 100u32) + i * 7919)
            })
            .collect();
        let coef = BigInt::one();
        let f64_way = || room::least_log2(&coef, pows.iter().map(|(p, e)| (*p, e)));
        let exact_way = || {
            (pows.iter())
                .map(|(p, e)| e * zed_numtheory::log2_bounds(&BigUint::from(*p), 32).0)
                .sum::<BigUint>()
                >> 32u32
        };
        let bits_way = || {
            (pows.iter())
                .map(|(p, e)| e * (64 - p.leading_zeros() - 1))
                .sum::<BigUint>()
        };
        let (a, b, c) = (f64_way(), exact_way(), bits_way());
        assert!(a <= b && c <= b);
        let wa = meter.least(|| {}, || assert!(f64_way() <= b));
        let wb = meter.least(|| {}, || assert!(exact_way() == b));
        let wc = meter.least(|| {}, || assert!(bits_way() <= b));
        let gap = |x: &BigUint| (&b - x).bits();
        eprintln!(
            "log2 m={m}: f64 instr={} (below exact by a number of {} bits), exact instr={}, \
             bits-1 instr={} (below exact by a number of {} bits)",
            wa.units,
            gap(&a),
            wb.units,
            wc.units,
            gap(&c)
        );
    }
}

/// Two lists of `n` atoms each, sorted, half of them shared: the atoms `2^64 + i` for `i`
/// below `3n / 2` whose remainder by 3 is not 0, and not 1; every exponent 2 in the first and 3
/// in the second. `n` is a multiple of 2.
fn two_atom_lists(n: usize) -> [Vec<(BigUint, BigInt)>; 2] {
    let list = |skip, e: i32| {
        (0..3 * n / 2)
            .filter(|i| i % 3 != skip)
            .map(|i| ((BigUint::one() << 64u32) + i, BigInt::from(e)))
            .collect()
    };
    [list(0, 2), list(1, 3)]
}

/// The merges of the kept powers of `num` (DRY-sorted-intervals-2026-11-26, group 1), each 64
/// times on two lists of `n` atoms, half of them shared: the sum of the exponents
/// (`merge_atoms`, `sorted::merge_with`), the test for the atoms one lacks (`atoms_within`,
/// `sorted::merge_join`), the lesser exponents of the shared atoms (`Rat::shared_wide`,
/// `sorted::meet_with`) and the exponents side by side (`zip_pows`, `sorted::merge_join`).
/// Correctness: `tests` of `num` and `zed_collections::sorted`'s tests.
#[test]
fn the_merges_of_kept_powers_scale_with_their_atoms() {
    let inputs = crate::scaling::inputs(4096, two_atom_lists);
    crate::scaling::check_order("merge_atoms of n atoms, 64 times", 4096, 1, |n| {
        let [a, b] = &inputs[&n];
        for _ in 0..64 {
            let m = merge_atoms(std::hint::black_box(a), std::hint::black_box(b), -1);
            assert_eq!(m.len(), 3 * n / 2);
        }
    });
    crate::scaling::check_order("atoms_within of n atoms, 64 times", 4096, 1, |n| {
        let [a, _] = &inputs[&n];
        let half: Vec<(BigUint, BigInt)> = a.iter().step_by(2).cloned().collect();
        for _ in 0..64 {
            let lacked = atoms_within(std::hint::black_box(&half), std::hint::black_box(a));
            assert_eq!(lacked.map(|l| l.len()), Some(n / 2));
        }
    });
    let rat = |wide: &[(BigUint, BigInt)]| Rat {
        num: BigInt::one(),
        den: BigInt::one(),
        pows: Box::default(),
        wide: wide.into(),
        ten: None,
    };
    let rats = crate::scaling::inputs(4096, |n| two_atom_lists(n).map(|l| rat(&l)));
    crate::scaling::check_order("Rat::shared_wide of n atoms, 64 times", 4096, 1, |n| {
        let [x, y] = &rats[&n];
        for _ in 0..64 {
            let s = std::hint::black_box(x).shared_wide(std::hint::black_box(y));
            assert_eq!(s.map(|s| s.wide.len()), Some(n / 2));
        }
    });
    let pows = crate::scaling::inputs(4096, |n| {
        two_atom_lists(n).map(|l| {
            (l.into_iter())
                .map(|(q, e)| (q.iter_u64_digits().next().unwrap_or(0), e))
                .collect::<Vec<(u64, BigInt)>>()
        })
    });
    // `zip_pows` walks the two lists and allocates nothing, so only its instructions count.
    crate::scaling::check_instructions_only("zip_pows of n primes, 64 times", 4096, 1, |n| {
        let [a, b] = &pows[&n];
        for _ in 0..64 {
            let k = zip_pows(std::hint::black_box(a), std::hint::black_box(b)).count();
            assert_eq!(k, 3 * n / 2);
        }
    });
}

/// LIB-rat-round-scale: [`Rat::round_to_scale`] of `-a/b`, `a` of n words and `b` the fixed
/// number of 1024 words of the remainder benches above, to 30 places under three rules.
/// `10^30` is kept as `2^30 5^30`, so each is one product that adds exponents,
/// [`Rat::round_whole`] (a Euclidean quotient and remainder by the 1024-word `b`, the blocks
/// of `fast::div_rem_blocks`, O(n) for this divisor) and one product back, which reduces the
/// n-word quotient by `2^30 5^30`, O(n). A denominator of n words would make `Rat::new`'s
/// reduction a gcd of wide numbers, O(M(n) log n), over 60 s at 8n (the first run, at 2,048
/// and 16,384 words, ran past 60 s), whose scaling test is row RADIX-nlog2-10_5's.
#[test]
fn rounding_to_a_scale_scales() {
    let n = 1 << 14;
    let b = BigInt::from(bench_number(1024, 9));
    let xs = crate::scaling::inputs(n, |m| {
        let a = -BigInt::from(bench_number(m, 5));
        Rat::new(a, b.clone()).expect("nonzero")
    });
    let scale = BigInt::from(30);
    let rules = [Rounding::TiesEven, Rounding::Floor, Rounding::AwayFromZero];
    crate::scaling::check_order(
        "an n-by-1024-word rational rounded to 30 places",
        n,
        1,
        |m| {
            for rule in rules {
                assert!(xs[&m].round_to_scale(&scale, rule).unwrap().is_negative());
            }
        },
    );
}

/// `n` wide atoms of a valid [`Rat`] (PERF-rat-merge-normal-quadratic): each the product of two
/// distinct primes just below 2^62, so about 124 bits, no prime below 2^8, no perfect power,
/// and pairwise coprime, as the invariants of [`Rat`] ask; sorted.
fn coprime_wide_atoms(n: usize) -> Vec<BigUint> {
    let mut ps = Vec::with_capacity(2 * n);
    let mut p = (1u64 << 62) - 1;
    while ps.len() < 2 * n {
        if zed_numtheory::is_prime(p) {
            ps.push(p);
        }
        p -= 2;
    }
    let mut qs: Vec<BigUint> = (ps.chunks(2)).map(|c| BigUint::from(c[0]) * c[1]).collect();
    qs.sort();
    qs
}

/// PERF-rat-merge-normal-quadratic (XR-KEPT-form-kernel-plan D11): the product of two
/// [`Rat`]s with `n` wide atoms, by the path without a coprime base ([`Rat::merged`]: `b`'s
/// atoms are every second atom of `a`, so half of `a`'s are lacked; with `b`'s coefficient 1,
/// and 7, which is tested against the product of the lacked atoms) and by the coprime base
/// ([`Rat::normal`]: `b` holds one atom of `a` and one new one, so neither list holds the
/// other). Before the fix the first was 61.52 at 8n and the second 12.36 (2026-11-28, local,
/// debug build): the lacked atoms were multiplied in turn, then by pairs in full. The second
/// then read 538,391,187 / 5,666,335,714 instructions, ratio 10.525, in release (rb37), its
/// coprime base over all the terms; with the base over the terms that share a prime across
/// the operands ([`Rat::normal`]'s `base_across`), 127,429,139 / 1,019,222,424, ratio 7.998
/// (rb45, 2026-11-28, release).
#[test]
fn products_of_rats_with_n_wide_atoms_scale() {
    let n = 4096;
    let rat = |pows: Vec<(u64, BigInt)>, wide: Vec<(BigUint, BigInt)>| Rat {
        num: BigInt::one(),
        den: BigInt::one(),
        pows: pows.into(),
        wide: wide.into(),
        ten: None,
    };
    let inputs = crate::scaling::inputs(n, |m| {
        let qs = coprime_wide_atoms(m + 1);
        let a: Vec<(BigUint, BigInt)> = qs[..m]
            .iter()
            .map(|q| (q.clone(), BigInt::from(2)))
            .collect();
        let half = a
            .iter()
            .step_by(2)
            .map(|(q, _)| (q.clone(), BigInt::from(3)))
            .collect();
        let other = vec![
            (qs[0].clone(), BigInt::from(3)),
            (qs[m].clone(), BigInt::from(5)),
        ];
        (
            rat(Vec::new(), a),
            rat(Vec::new(), half),
            rat(Vec::new(), other),
        )
    });
    crate::scaling::check_order(
        "Rat::merged: n wide atoms times every second one",
        n,
        1,
        |m| {
            let (a, half, _) = &inputs[&m];
            let p = std::hint::black_box(a)
                .mul(std::hint::black_box(half))
                .unwrap();
            assert_eq!(p.wide.len(), m);
        },
    );
    crate::scaling::check_order(
        "Rat::merged: n wide atoms times 7 and every second",
        n,
        1,
        |m| {
            let (a, half, _) = &inputs[&m];
            let seven = Rat {
                num: BigInt::from(7),
                ..half.clone()
            };
            let p = std::hint::black_box(a)
                .mul(std::hint::black_box(&seven))
                .unwrap();
            assert_eq!((p.wide.len(), p.num.clone()), (m, BigInt::from(7)));
        },
    );
    crate::scaling::check_order("Rat::normal: n wide atoms times two, one new", n, 1, |m| {
        let (a, _, other) = &inputs[&m];
        let p = std::hint::black_box(a)
            .mul(std::hint::black_box(other))
            .unwrap();
        assert_eq!(p.wide.len(), m + 1);
    });
}

/// PERF-rat-merge-normal-quadratic: [`Rat::normal`] on `n` wide atoms and `n / 2` listed
/// primes times one atom of them and one new one. Before the fix each wide term took its
/// remainders by all the listed primes (`least_root::remainders`, one product tree of the
/// primes a term): 53.33 at 8n from 256 atoms (2026-11-28, debug build), and at 4,096 atoms
/// it did not finish in 60 s beside the benches above. Then [`trees::dividing_words`] over
/// all the terms, with no word dividing: `Z mod W` by `trees::product_mod`, a product tree's
/// cost, O(n log² n) (proof at [`trees::dividing_words`]), whose own ratio from `n` to `8n` is
/// `8 (log 8n / log n)²`, 12.5 from 4,096 and 11.8 from 16,384. So `n` is 4,096, as
/// DECIDE-dividing-words-bench-limit kept it; the limit 10.5 is not widened. Now
/// [`Rat::normal`] tests `a`'s primes against `b`'s terms only (DECIDE-rat-merge-none-hybrid,
/// option D), two atoms here, and takes the coprime base over the terms that share a prime
/// across the operands only: release counts 543,483,693 / 5,733,000,296, ratio 10.549, with
/// the base over all the terms (rb37), and 132,891,093 / 1,088,790,688, ratio 8.193, with it
/// (rb45, 2026-11-28); the tree over `n` terms is measured by
/// [`products_of_rats_with_listed_primes_beside_atoms_of_the_other_scale`].
#[test]
fn products_of_rats_with_wide_atoms_and_listed_primes_scale() {
    let n = 4096;
    let inputs = crate::scaling::inputs(n, |m| {
        let qs = coprime_wide_atoms(m + 1);
        let rat = |pows: Vec<(u64, BigInt)>, wide: Vec<(BigUint, BigInt)>| Rat {
            num: BigInt::one(),
            den: BigInt::one(),
            pows: pows.into(),
            wide: wide.into(),
            ten: None,
        };
        let a = qs[..m]
            .iter()
            .map(|q| (q.clone(), BigInt::from(2)))
            .collect();
        let primes = (zed_numtheory::first_primes(m / 2).into_iter())
            .map(|p| (p, BigInt::one()))
            .collect();
        let other = vec![
            (qs[0].clone(), BigInt::from(3)),
            (qs[m].clone(), BigInt::from(5)),
        ];
        (rat(primes, a), rat(Vec::new(), other))
    });
    crate::scaling::check_order(
        "Rat::normal: n wide atoms and n/2 primes times two",
        n,
        1,
        |m| {
            let (a, other) = &inputs[&m];
            let p = std::hint::black_box(a)
                .mul(std::hint::black_box(other))
                .unwrap();
            assert_eq!((p.wide.len(), p.pows.len()), (m + 1, m / 2));
        },
    );
}

/// PERF-rat-merge-normal-quadratic: the descent of [`trees::dividing_words`] in
/// [`Rat::normal`]: `a`'s `n / 2` listed primes, just above 2^32, each divides one of `b`'s
/// `n / 2` atoms, that prime times a distinct prime just below 2^61 (no prime below 2^8, no
/// perfect power, pairwise coprime). Each such atom leaves its prime below 2^61, a word, so
/// the product has `n` listed primes and `n` atoms. The size: the cost is a product tree's,
/// O(n log² n) (proof at [`trees::dividing_words`]), whose own ratio from `n` to `8n` is
/// `8 (log 8n / log n)²` in the limit: 12.5 from 4,096 (`8 (15/12)²`), where this case
/// measured 11.205 with the linear work around the trees (2026-11-28, debug build), and 11.8
/// from 16,384 (`8 (17/14)²`), where the trees alone (`dividing_words` on these numbers and
/// primes, no `Rat`) measured 10.900 (2026-11-28, debug build). So `n` is 16,384, in a test of
/// its own for the 20 s cap; the 10.5 limit is not widened (DECIDE-dividing-words-bench-limit).
/// With `dividing_words` building the tree of the terms only when some word divides
/// (DECIDE-rat-merge-none-hybrid), [`Rat::normal`] testing each operand's primes against the
/// other's terms only (option D; all of `b`'s atoms are tested here either way) and the
/// coprime base over the terms that share a prime across the operands, this case measured
/// 2,430,553,687 / 24,772,559,101 instructions, ratio 10.192 (rb45, 2026-11-28, release).
#[test]
fn products_of_rats_with_listed_primes_dividing_atoms_scale() {
    let n = 16384;
    let primes_from = |mut p: u64, step: i64, count: usize| {
        let mut ps = Vec::with_capacity(count);
        while ps.len() < count {
            if zed_numtheory::is_prime(p) {
                ps.push(p);
            }
            p = p.wrapping_add_signed(step);
        }
        ps
    };
    let inputs = crate::scaling::inputs(n, |m| {
        let rat = |pows: Vec<(u64, BigInt)>, wide: Vec<(BigUint, BigInt)>| Rat {
            num: BigInt::one(),
            den: BigInt::one(),
            pows: pows.into(),
            wide: wide.into(),
            ten: None,
        };
        let a = (coprime_wide_atoms(m).into_iter())
            .map(|q| (q, BigInt::from(2)))
            .collect();
        let listed = primes_from((1 << 32) + 1, 2, m / 2);
        let mut b: Vec<(BigUint, BigInt)> = (listed.iter())
            .zip(primes_from((1 << 61) - 1, -2, m / 2))
            .map(|(&p, q)| (BigUint::from(p) * q, BigInt::one()))
            .collect();
        b.sort();
        let pows = listed.into_iter().map(|p| (p, BigInt::one())).collect();
        (rat(pows, a), rat(Vec::new(), b))
    });
    crate::scaling::check_order(
        "Rat::normal: n wide atoms and n/2 primes times n/2 atoms they divide",
        n,
        1,
        |m| {
            let (a, b) = &inputs[&m];
            let p = std::hint::black_box(a)
                .mul(std::hint::black_box(b))
                .unwrap();
            assert_eq!((p.wide.len(), p.pows.len()), (m, m));
        },
    );
}

/// DECIDE-rat-merge-none-hybrid, option D: [`Rat::normal`] with `a`'s `n / 2` listed primes
/// and one atom times `b`'s `n` atoms (that atom among them), none divisible by a listed
/// prime, so the test of `a`'s primes against `b`'s terms runs [`trees::dividing_words`]
/// over `n` terms with no word dividing: `Z mod W` by `trees::product_mod`, O(n log² n)
/// (proof at [`trees::dividing_words`]), ratio bound `8 (log 8n / log n)²`, 12.5 from 4,096.
/// `n` is 4,096 by the rule of [`products_of_rats_with_wide_atoms_and_listed_primes_scale`];
/// release counts 665,676,356 / 7,029,488,054, ratio 10.560, with the coprime base over all
/// the terms (rb37), and 261,571,774 / 2,439,101,921, ratio 9.325, with it over the terms that
/// share a prime across the operands only (rb45, 2026-11-28).
#[test]
fn products_of_rats_with_listed_primes_beside_atoms_of_the_other_scale() {
    let n = 4096;
    let inputs = crate::scaling::inputs(n, |m| {
        let qs = coprime_wide_atoms(m);
        let rat = |pows: Vec<(u64, BigInt)>, wide: Vec<(BigUint, BigInt)>| Rat {
            num: BigInt::one(),
            den: BigInt::one(),
            pows: pows.into(),
            wide: wide.into(),
            ten: None,
        };
        let primes = (zed_numtheory::first_primes(m / 2).into_iter())
            .map(|p| (p, BigInt::one()))
            .collect();
        let a = rat(primes, vec![(qs[0].clone(), BigInt::from(3))]);
        let b = qs.iter().map(|q| (q.clone(), BigInt::from(2))).collect();
        (a, rat(Vec::new(), b))
    });
    crate::scaling::check_order(
        "Rat::normal: n/2 primes and one atom times n atoms",
        n,
        1,
        |m| {
            let (a, b) = &inputs[&m];
            let p = std::hint::black_box(a)
                .mul(std::hint::black_box(b))
                .unwrap();
            assert_eq!((p.wide.len(), p.pows.len()), (m, m / 2));
        },
    );
}
