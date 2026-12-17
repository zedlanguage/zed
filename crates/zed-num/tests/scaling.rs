//! Strict `O(n log n)` 1x-vs-8x scaling benchmarks for `zed-num` using
//! `zed_benchkit` (retired instructions / wall time AND allocated heap bytes).
//!
//! Rule 4 bit-width note: these scaling suites vary element count `n -> 8n`
//! while holding integer bit widths bounded (inline `i64` or fixed 80-128 bit
//! `BigInt`), isolating algorithmic complexity in `n` from multi-word
//! multiplication complexity `M(b)` in `num-bigint`.

use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hasher};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, WorkExpectation,
    check_scaling_allocating, check_scaling_fresh,
};
use zed_num::{CanonF64, DEFAULT_CRT_MAX_BITS, Int, Rat, crt_many, egcd, gcd};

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
    eprintln!(
        "SCALING SUMMARY (part 1):\n\
  int_arith_and_hash:      work={:.2}x ({:?}) bytes={:.2}x\n\
  rat_reduce_and_sort:     work={:.2}x ({:?}) bytes={:.2}x\n\
  rat_wide_sort_and_ties:  work={:.2}x ({:?}) bytes={:.2}x\n\
  canon_f64_sort:          work={:.2}x ({:?}) bytes={:.2}x\n\
  gcd_and_crt_batch:       work={:.2}x ({:?}) bytes={:.2}x\n\
  crt_many_growing_moduli: work={:.2}x ({:?}) bytes={:.2}x",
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
    );
}
