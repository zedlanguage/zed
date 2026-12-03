//! Strict `O(n log n)` 1x-vs-8x scaling benchmarks for `zed-num` using
//! `zed_benchkit` (retired instructions / wall time AND allocated heap bytes).
//!
//! Rule 4 bit-width note: these scaling suites vary element count `n -> 8n`
//! while holding integer bit widths bounded (inline `i64` or fixed 80-128 bit
//! `BigInt`), isolating algorithmic complexity in `n` from multi-word
//! multiplication complexity `M(b)` in `num-bigint`.

use std::cmp::Ordering;
use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hasher};
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_num::{
    CanonF64, DEFAULT_CRT_MAX_BITS, Int, NumError, Rat, crt, crt_many, egcd, gcd, lcm_checked,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

/// Deterministic fixed-seed SplitMix64 hasher for benchmarking `Int::hash`
/// without `std`'s randomized SipHash seed variance.
#[derive(Default)]
struct DetTestHasher {
    state: u64,
}

impl Hasher for DetTestHasher {
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.state = self
                .state
                .wrapping_add(u64::from(b))
                .wrapping_mul(0x9e37_79b9_7f4a_7c15);
            self.state ^= self.state >> 30;
        }
    }

    fn finish(&self) -> u64 {
        let mut z = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

fn lcg(seed: &mut u64) -> u64 {
    *seed = seed
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    *seed
}

fn first_primes_from(start: u64, count: usize) -> Vec<u64> {
    let mut primes = Vec::with_capacity(count);
    let mut cand = start.max(2);
    while primes.len() < count {
        let mut is_prime = true;
        let mut d = 2u64;
        while d * d <= cand {
            if cand.is_multiple_of(d) {
                is_prime = false;
                break;
            }
            d += 1;
        }
        if is_prime {
            primes.push(cand);
        }
        cand += 1;
    }
    primes
}

fn assert_scaling(report: &ScalingReport) {
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred limit {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work ratio {:.2}x fell below linear min 4.0x",
        report.name,
        report.work_ratio
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} CountingAllocator must observe heap allocations",
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred limit {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x ratio",
        report.name, PREFERRED_RATIO
    );
}

#[test]
fn zed_num_o_n_log_n_scaling_suite() {
    // 1. Int arithmetic + deterministic wide Int hashing (verifies linear wide-integer hashing).
    let int_report = check_scaling_allocating(
        "int_arith_and_hash",
        2_048,
        3,
        |n| {
            let base = Int::from(1u128 << 80);
            let mut seed = 0x1234_5678_9abc_def0u64;
            let mut pairs = Vec::with_capacity(n);
            for i in 0..n {
                let a = (lcg(&mut seed) as i64) >> 20;
                let b = ((lcg(&mut seed) as i64) >> 24).max(1);
                let wide = base.add(&Int::from((i as i64) * 37 + a));
                pairs.push((Int::from(a), Int::from(b), wide));
            }
            pairs
        },
        |pairs| {
            let mut set: HashSet<Int, BuildHasherDefault<DetTestHasher>> =
                HashSet::with_capacity_and_hasher(pairs.len(), BuildHasherDefault::default());
            let mut acc = Int::zero();
            for (a, b, wide) in pairs {
                let prod = a.mul(b);
                let q = prod.div_euclid(b).unwrap();
                acc = acc.add(&q);
                set.insert(wide.clone());
            }
            (acc, set)
        },
    )
    .unwrap();
    assert_scaling(&int_report);

    // 2. Rat reduction and exact mathematical sorting.
    let rat_report = check_scaling_allocating(
        "rat_reduce_and_sort",
        2_048,
        3,
        |n| {
            let mut seed = 0x0fed_cba9_8765_4321u64;
            let mut raw = Vec::with_capacity(n);
            for _ in 0..n {
                let num = (lcg(&mut seed) as i64) >> 34;
                let den = ((lcg(&mut seed) >> 35) as i64) + 1;
                raw.push((num, den));
            }
            raw
        },
        |raw| {
            let mut rats = Vec::with_capacity(raw.len());
            for &(n, d) in raw {
                rats.push(Rat::new(Int::from(n), Int::from(d)).unwrap());
            }
            Rat::sort_slice(&mut rats);
            rats
        },
    )
    .unwrap();
    assert_scaling(&rat_report);

    // 3. CanonF64 canonicalization + totalOrder sorting.
    let f64_report = check_scaling_allocating(
        "canon_f64_sort",
        8_192,
        3,
        |n| {
            let mut seed = 0xdead_beef_cafe_babeu64;
            let mut raw = Vec::with_capacity(n);
            for i in 0..n {
                let v = match i & 31 {
                    0 => f64::NAN,
                    1 => -0.0,
                    2 => 0.0,
                    3 => f64::INFINITY,
                    4 => f64::NEG_INFINITY,
                    _ => f64::from_bits(lcg(&mut seed)),
                };
                raw.push(v);
            }
            raw
        },
        |raw| {
            let mut vals: Vec<CanonF64> = raw.iter().map(|&v| CanonF64::new(v)).collect();
            CanonF64::sort_slice(&mut vals);
            vals
        },
    )
    .unwrap();
    assert_scaling(&f64_report);

    // 4. gcd, egcd, and 3-modulus CRT batches.
    let arith_report = check_scaling_allocating(
        "gcd_and_crt_batch",
        2_048,
        3,
        |n| {
            let mut seed = 0x55aa_33cc_0f0f_f0f0u64;
            let mut items = Vec::with_capacity(n);
            for _ in 0..n {
                let a = ((lcg(&mut seed) >> 20) as i64) + 17;
                let b = ((lcg(&mut seed) >> 20) as i64) + 19;
                let r1 = (lcg(&mut seed) % 97) as i64;
                let r2 = (lcg(&mut seed) % 101) as i64;
                let r3 = (lcg(&mut seed) % 103) as i64;
                items.push((
                    Int::from(a),
                    Int::from(b),
                    Int::from(r1),
                    Int::from(r2),
                    Int::from(r3),
                ));
            }
            items
        },
        |items| {
            let m1 = Int::from(97);
            let m2 = Int::from(101);
            let m3 = Int::from(103);
            let mut out = Vec::with_capacity(items.len());
            for (a, b, r1, r2, r3) in items {
                let g = gcd(a, b);
                let (eg, _, _) = egcd(a, b);
                let solved = crt_many(
                    &[
                        (r1.clone(), m1.clone()),
                        (r2.clone(), m2.clone()),
                        (r3.clone(), m3.clone()),
                    ],
                    DEFAULT_CRT_MAX_BITS,
                )
                .unwrap();
                assert!(solved.is_some());
                out.push((g, eg, solved));
            }
            out
        },
    )
    .unwrap();
    assert_scaling(&arith_report);

    // 5. Growing congruence-list length CRT (`k = 256 -> 2048`) over `k` distinct
    //    bounded-bit-width `lcm` divisors (the real `zed-domains` congruence-intersection
    //    workload, verifying O(k log k) canonicalization + O(k) balanced-tree merge
    //    across both work and heap bytes).
    let crt_grow_report = check_scaling_allocating(
        "crt_many_growing_moduli",
        256,
        3,
        |k| {
            // 17 distinct primes (`3..=61`) whose combined product is ~76 bits (well under
            // `DEFAULT_CRT_MAX_BITS`). Their `C(17, 4) = 2380` distinct 4-prime products
            // each fit in inline `i64` (`<= 8_965_109`), keeping all `k` congruences
            // distinct after canonical deduplication and exercising the full balanced tree.
            let base_primes = first_primes_from(3, 17);
            let mut mods = Vec::with_capacity(2_380);
            for a in 0..base_primes.len() {
                for b in (a + 1)..base_primes.len() {
                    for c in (b + 1)..base_primes.len() {
                        for d in (c + 1)..base_primes.len() {
                            mods.push(
                                base_primes[a] * base_primes[b] * base_primes[c] * base_primes[d],
                            );
                        }
                    }
                }
            }
            let target = 42_424_242_123u64;
            // Coprime stride (`gcd(521, 2380) == 1`) ensures both `k = 256` and `k = 2048`
            // are strictly distinct and reach the exact same 76-bit combined `lcm`.
            (0..k)
                .map(|i| {
                    let m = mods[(i * 521) % mods.len()];
                    (Int::from(target % m), Int::from(m))
                })
                .collect::<Vec<_>>()
        },
        |congruences| {
            let solved = crt_many(congruences, DEFAULT_CRT_MAX_BITS)
                .unwrap()
                .expect("consistent bounded-lcm CRT must have a solution");
            assert_eq!(solved.0, Int::from(42_424_242_123u64));
            solved
        },
    )
    .unwrap();
    assert_scaling(&crt_grow_report);

    // 6. Wide (> 2^53) and 96-bit Rat sorting with deliberate equal-key tie runs
    //    using `check_scaling_fresh` (zero in-window `to_vec()` dilution, `A1-23`/`C1-11`).
    let rat_wide_report = check_scaling_fresh(
        "rat_wide_sort_and_ties",
        1_024,
        3,
        |n| {
            let big = Int::from(1u128 << 96);
            let mut seed = 0x7777_1234_5678_9abcu64;
            let mut vals = Vec::with_capacity(n);
            for i in 0..n {
                if (i & 1) == 0 {
                    // Equal-key tie runs of 4 wide 96-bit rationals per integer bucket
                    // (`(bucket + 1) - 1 / (2^96 + off)` all share one truncated f32 key).
                    let bucket = Int::from(((i / 8) as i64) + 1);
                    let off = ((lcg(&mut seed) & 0xffff) as i64) + 1;
                    let den = big.add(&Int::from(off));
                    let num = bucket.mul(&den).sub(&Int::one());
                    vals.push(Rat::new(num, den).unwrap());
                } else {
                    // Wide > 2^53 `(Small, Small)` rationals spanning negative/positive values.
                    let sign = if (i & 2) == 0 { 1i64 } else { -1i64 };
                    let num =
                        Int::from(sign * ((1i64 << 55) + ((lcg(&mut seed) & 0x00ff_ffff) as i64)));
                    let den = Int::from((1i64 << 54) + ((lcg(&mut seed) & 0x00ff_ffff) as i64) + 1);
                    vals.push(Rat::new(num, den).unwrap());
                }
            }
            vals
        },
        |mut rats| {
            Rat::sort_slice(&mut rats);
            rats
        },
    )
    .unwrap();
    assert_scaling(&rat_wide_report);

    // 7. S1-09: upfront O(1) bit-length pre-check in `crt` and `lcm_checked` on
    //    worst-case consecutive Fibonacci moduli `(F_b, F_{b+1})` (`b = 2048 -> 16384` bits).
    let fib_crt_report = check_scaling(
        "crt_and_lcm_oversized_fibonacci_precheck_o1",
        2_048,
        3,
        |min_bits| {
            let mut a = Int::one();
            let mut b = Int::from(2);
            while a.bit_len() < min_bits as u64 {
                let next = a.add(&b);
                a = b;
                b = next;
            }
            (a, b)
        },
        |(f1, f2)| {
            let z = Int::zero();
            let o = Int::one();
            let mut rejected = 0usize;
            for _ in 0..4_096 {
                assert_eq!(
                    crt(&z, f1, &o, f2, 1_024),
                    Err(NumError::ModulusOverflow { max_bits: 1_024 })
                );
                assert_eq!(
                    lcm_checked(f1, f2, 1_024),
                    Err(NumError::ModulusOverflow { max_bits: 1_024 })
                );
                rejected += 2;
            }
            black_box(rejected)
        },
    )
    .unwrap();
    assert!(
        fib_crt_report
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_ok(),
        "S1-09 Fibonacci pre-check must be O(1): {fib_crt_report:?}"
    );
    assert!(
        fib_crt_report
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_ok(),
        "S1-09 Fibonacci pre-check must allocate 0 bytes: {fib_crt_report:?}"
    );

    // 8. S1-23: O(1) bit-length pre-check in `Rat::cmp` (`|L - R| >= 2`) scaling
    //    operand bit-width `b = 512 -> 4096` with zero heap allocations.
    let rat_cmp_o1_report = check_scaling(
        "rat_cmp_bit_length_precheck_o1",
        512,
        3,
        |b| {
            let b16 = b as u16;
            let hi = Rat::new(
                Int::pow2(b16).add(&Int::one()),
                Int::pow2(b16 - 10).add(&Int::from(3)),
            )
            .unwrap();
            let lo = Rat::new(
                Int::pow2(b16 - 4).add(&Int::from(5)),
                Int::pow2(b16 - 10).add(&Int::from(7)),
            )
            .unwrap();
            (hi.clone(), lo.clone(), hi.neg(), lo.neg())
        },
        |(hi, lo, neg_hi, neg_lo)| {
            let mut acc = 0usize;
            for _ in 0..4_096 {
                assert_eq!(hi.cmp(lo), Ordering::Greater);
                assert_eq!(lo.cmp(hi), Ordering::Less);
                assert_eq!(neg_hi.cmp(neg_lo), Ordering::Less);
                acc += 3;
            }
            black_box(acc)
        },
    )
    .unwrap();
    assert!(
        rat_cmp_o1_report
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_ok(),
        "S1-23 Rat::cmp bit-length pre-check must be O(1): {rat_cmp_o1_report:?}"
    );
    assert!(
        rat_cmp_o1_report
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_ok(),
        "S1-23 Rat::cmp bit-length pre-check must allocate 0 bytes: {rat_cmp_o1_report:?}"
    );

    // 9a. A1-31: `((2^4096 + 1) / 1) * (1 / 1)` and `+ 0` identity fast paths scale O(n)
    //     without running `gcd`/`mul` or allocating redundant `BigInt` clones.
    let rat_id_mul_report = check_scaling_allocating(
        "rat_mul_add_identity_wide_4096b",
        128,
        3,
        |n| {
            (
                Rat::from_int(Int::pow2(4_096).add(&Int::one())),
                Rat::one(),
                Rat::zero(),
                n,
            )
        },
        |(wide, one, zero, n)| {
            let mut out = Vec::with_capacity(*n);
            for _ in 0..*n {
                out.push((wide.mul(one), wide.add(zero)));
            }
            out
        },
    )
    .unwrap();
    assert_scaling(&rat_id_mul_report);
    // Two 4096-bit `BigInt` clones (~548 B each) + `(Rat, Rat)` Vec slot (<= 96 B) = 1,168 B/pair.
    let id_bytes_per_pair = rat_id_mul_report.bytes_large / 1_024;
    assert!(
        id_bytes_per_pair <= 1_232,
        "A1-31 wide Rat::mul/add identity allocated redundant BigInts: {id_bytes_per_pair} B/pair"
    );

    // 9b. A1-31: 1024-bit coprime-denominator wide `Rat::mul` + `Rat::add` borrow without
    //     redundant operand clones or extra `div_floor_nonzero`/`gcd` allocations.
    let rat_coprime_report = check_scaling_allocating(
        "rat_coprime_wide_mul_and_add",
        256,
        3,
        |n| {
            let base = Int::pow2(1_024);
            let mut pairs = Vec::with_capacity(n);
            for i in 0..n as i64 {
                // `2^1024 ≡ 1 (mod 3)`, so `d1, d2, n1, n2` are all odd and `d1, d2 ≡ 2 (mod 3)`:
                // `gcd(d1, d2) == gcd(n1, d2) == gcd(n2, d1) == 1` for every `i`.
                let d1 = base.add(&Int::from(30 * i + 1));
                let d2 = base.add(&Int::from(30 * i + 7));
                let n1 = base.add(&Int::from(30 * i + 11));
                let n2 = base.add(&Int::from(30 * i + 13));
                pairs.push((Rat::new(n1, d1).unwrap(), Rat::new(n2, d2).unwrap()));
            }
            pairs
        },
        |pairs| {
            let mut out = Vec::with_capacity(pairs.len());
            for (a, b) in pairs {
                out.push((a.mul(b), a.add(b)));
            }
            out
        },
    )
    .unwrap();
    assert_scaling(&rat_coprime_report);
    let coprime_bytes_per_pair = rat_coprime_report.bytes_large / 2_048;
    // Actual is 2,928 B/pair. Reverting even one 1024-bit operand clone (`rat.rs:209-228`) adds
    // >= 164 B/pair, and reverting coprime `Rat::add` (`rat.rs:160-170`) adds >= 328 B/pair.
    assert!(
        coprime_bytes_per_pair <= 3_000,
        "A1-31 1024-bit coprime Rat::mul+add allocated redundant clones ({coprime_bytes_per_pair} B/pair)"
    );

    // 10a. S1-24: `Rat::sort_slice` on `(Small, Small) > 2^53` must NOT allocate `BigInt`s in
    //      `scaled_ratio_top25` (only `pairs` + `scratch` + `ordered` <= 96 B/elem).
    let rat_s24_sort_report = check_scaling_fresh(
        "rat_sort_small_gt_2p53_no_bigint_key_alloc",
        1_024,
        3,
        |n| {
            let mut seed = 0x4242_1357_2468_ace0u64;
            let mut vals = Vec::with_capacity(n);
            for i in 0..n {
                let sign = if (i & 1) == 0 { 1i64 } else { -1i64 };
                // Both `|num|` and `den` exceed `2^53` across diverse top-25-bit ratios.
                let num = Int::from(sign * ((1i64 << 54) + ((lcg(&mut seed) >> 9) as i64)));
                let den = Int::from(((1i64 << 54) + ((lcg(&mut seed) >> 10) as i64)) | 1);
                vals.push(Rat::new(num, den).unwrap());
            }
            vals
        },
        |mut rats| {
            Rat::sort_slice(&mut rats);
            rats
        },
    )
    .unwrap();
    assert_scaling(&rat_s24_sort_report);
    let sort_bytes_per_elem = rat_s24_sort_report.bytes_large / 8_192;
    assert!(
        sort_bytes_per_elem <= 72,
        "S1-24 Rat::sort_slice allocated BigInt keys ({sort_bytes_per_elem} B/elem > 72 B/elem)"
    );

    // 10b. S1-24: mixed `(Small, Big)` and `(Big, Small)` `Int::{add, sub, mul}` using
    //      64-bit `Small` operands (`|s| > u32::MAX`, so any `BigInt::from(*a)` allocates >= 8 B)
    //      must not allocate temporary `BigInt`s for the `Small` operand.
    let int_mixed_report = check_scaling_allocating(
        "int_mixed_small_big_arith_no_small_alloc",
        1_024,
        3,
        |n| {
            let big = Int::pow2(128).add(&Int::from(17));
            let smalls: Vec<Int> = (0..n as i64)
                .map(|i| Int::from((1i64 << 48) + i * 13))
                .collect();
            (big, smalls)
        },
        |(big, smalls)| {
            let mut out = Vec::with_capacity(smalls.len());
            for s in smalls {
                out.push((
                    s.add(big),
                    big.add(s),
                    s.sub(big),
                    big.sub(s),
                    s.mul(big),
                    big.mul(s),
                ));
            }
            out
        },
    )
    .unwrap();
    assert_scaling(&int_mixed_report);
    let mixed_bytes_per_six = int_mixed_report.bytes_large / 8_192;
    // Actual is 432 B/6-op (`6 * 56 B` results + `96 B` Vec slot). Reverting ANY single one of
    // the 6 `(Small, Big)`/`(Big, Small)` arms (`int.rs:167-168,181-182,195-196`) adds >= 8 B.
    assert!(
        mixed_bytes_per_six <= 436,
        "S1-24 mixed (Small, Big)/(Big, Small) arith allocated extra Small BigInt ({mixed_bytes_per_six} B/6-op)"
    );

    // 11. Negative control: deliberate O(n^2) work must be rejected by `zed-benchkit`.
    let quad_ctrl = check_scaling(
        "zed_num_quadratic_negative_control",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_ctrl, Err(BenchError::WorkLimitExceeded { .. })),
        "zed-num quadratic negative control must fail with WorkLimitExceeded, got {quad_ctrl:?}"
    );

    eprintln!(
        "SCALING SUMMARY:\n  int_arith_and_hash:      work={:.2}x ({:?}) bytes={:.2}x\n  rat_reduce_and_sort:     work={:.2}x ({:?}) bytes={:.2}x\n  rat_wide_sort_and_ties:  work={:.2}x ({:?}) bytes={:.2}x\n  canon_f64_sort:          work={:.2}x ({:?}) bytes={:.2}x\n  gcd_and_crt_batch:       work={:.2}x ({:?}) bytes={:.2}x\n  crt_many_growing_moduli: work={:.2}x ({:?}) bytes={:.2}x\n  s1_09_fib_precheck_o1:   work={:.2}x bytes={}->{}\n  s1_23_rat_cmp_o1:        work={:.2}x bytes={}->{}\n  a1_31_id_mul:            work={:.2}x bytes={:.2}x ({} B)\n  a1_31_coprime:           work={:.2}x bytes={:.2}x ({} B/op)\n  s1_24_sort_gt_2p53:      work={:.2}x bytes={:.2}x ({} B/elem)\n  s1_24_mixed_small_big:   work={:.2}x bytes={:.2}x ({} B/6-op)",
        int_report.work_ratio,
        int_report.metric,
        int_report.bytes_ratio.unwrap_or(0.0),
        rat_report.work_ratio,
        rat_report.metric,
        rat_report.bytes_ratio.unwrap_or(0.0),
        rat_wide_report.work_ratio,
        rat_wide_report.metric,
        rat_wide_report.bytes_ratio.unwrap_or(0.0),
        f64_report.work_ratio,
        f64_report.metric,
        f64_report.bytes_ratio.unwrap_or(0.0),
        arith_report.work_ratio,
        arith_report.metric,
        arith_report.bytes_ratio.unwrap_or(0.0),
        crt_grow_report.work_ratio,
        crt_grow_report.metric,
        crt_grow_report.bytes_ratio.unwrap_or(0.0),
        fib_crt_report.work_ratio,
        fib_crt_report.bytes_small,
        fib_crt_report.bytes_large,
        rat_cmp_o1_report.work_ratio,
        rat_cmp_o1_report.bytes_small,
        rat_cmp_o1_report.bytes_large,
        rat_id_mul_report.work_ratio,
        rat_id_mul_report.bytes_ratio.unwrap_or(0.0),
        id_bytes_per_pair,
        rat_coprime_report.work_ratio,
        rat_coprime_report.bytes_ratio.unwrap_or(0.0),
        coprime_bytes_per_pair,
        rat_s24_sort_report.work_ratio,
        rat_s24_sort_report.bytes_ratio.unwrap_or(0.0),
        sort_bytes_per_elem,
        int_mixed_report.work_ratio,
        int_mixed_report.bytes_ratio.unwrap_or(0.0),
        mixed_bytes_per_six,
    );
}
