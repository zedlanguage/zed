//! Strict `O(n log n)` 1x-vs-8x scaling benchmarks for `zed-num` using
//! `zed_benchkit` (retired instructions / wall time AND allocated heap bytes).

use std::collections::HashSet;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_num::{CanonF64, DEFAULT_CRT_MAX_BITS, Int, Rat, crt_many, egcd, gcd};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn lcg(seed: &mut u64) -> u64 {
    *seed = seed
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    *seed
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
        report.bytes_ratio.is_some(),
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
    // 1. Int arithmetic + wide Int hashing (verifies linear wide-integer hashing).
    let int_report = check_scaling(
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
            let mut set = HashSet::with_capacity(pairs.len());
            let mut acc = Int::zero();
            for (a, b, wide) in pairs {
                let prod = a.mul(b);
                let q = prod.div_euclid(b).unwrap();
                acc = acc.add(&q);
                set.insert(wide.clone());
            }
            black_box((acc, set));
        },
    )
    .unwrap();
    assert_scaling(&int_report);

    // 2. Rat reduction and exact mathematical sorting.
    let rat_report = check_scaling(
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
            black_box(rats);
        },
    )
    .unwrap();
    assert_scaling(&rat_report);

    // 3. CanonF64 canonicalization + totalOrder sorting.
    let f64_report = check_scaling(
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
            black_box(vals);
        },
    )
    .unwrap();
    assert_scaling(&f64_report);

    // 4. gcd, egcd, and 3-modulus CRT batches.
    let arith_report = check_scaling(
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
                out.push((g, eg, solved));
            }
            black_box(out);
        },
    )
    .unwrap();
    assert_scaling(&arith_report);

    eprintln!(
        "SCALING SUMMARY:\n  int_arith_and_hash:  work={:.2}x ({:?}) bytes={:.2}x\n  rat_reduce_and_sort: work={:.2}x ({:?}) bytes={:.2}x\n  canon_f64_sort:      work={:.2}x ({:?}) bytes={:.2}x\n  gcd_and_crt_batch:   work={:.2}x ({:?}) bytes={:.2}x",
        int_report.work_ratio,
        int_report.metric,
        int_report.bytes_ratio.unwrap_or(0.0),
        rat_report.work_ratio,
        rat_report.metric,
        rat_report.bytes_ratio.unwrap_or(0.0),
        f64_report.work_ratio,
        f64_report.metric,
        f64_report.bytes_ratio.unwrap_or(0.0),
        arith_report.work_ratio,
        arith_report.metric,
        arith_report.bytes_ratio.unwrap_or(0.0),
    );
}
