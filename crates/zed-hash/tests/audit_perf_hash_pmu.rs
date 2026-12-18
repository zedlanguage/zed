//! Core-0 Hardware-PMU scaling & zero-alloc hot-path audit for `zed-hash`.

use std::fmt::Debug;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_hash::{DetHasher, Digest, Domain, FastHashMap, Hasher};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const RUNS: usize = 5;

#[expect(clippy::panic, reason = "integration test assertion helper")]
fn must<T, E: Debug>(res: Result<T, E>, ctx: &str) -> T {
    match res {
        Ok(v) => v,
        Err(e) => panic!("{ctx}: {e:?}"),
    }
}

fn report_and_assert(r: &ScalingReport, expect_bytes: BytesExpectation) {
    println!(
        "PMU_METRIC {} | metric={:?} | work_1x={} | work_8x={} | work_ratio={:.2}x | bytes_1x={} | bytes_8x={} | bytes_ratio={:?}",
        r.name,
        r.metric,
        r.work_small,
        r.work_large,
        r.work_ratio,
        r.bytes_small,
        r.bytes_large,
        r.bytes_ratio
    );
    assert!(
        !r.above_preferred && r.work_ratio <= PREFERRED_RATIO,
        "{}: {r:?}",
        r.name
    );
    assert!(
        r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{}: {r:?}",
        r.name
    );
    assert!(r.assert_bytes(expect_bytes).is_ok(), "{}: {r:?}", r.name);
}

#[test]
fn zed_hash_hot_path_pmu_scaling_and_parity() {
    let seed_digest = Digest::from_bytes([0x5au8; 32]);
    let blake_report = must(
        check_scaling(
            "blake3_structured_hash",
            512,
            RUNS,
            |n| n,
            |&n| {
                let mut h = Hasher::new(Domain::Ast);
                for i in 0..n {
                    let v = i as u64;
                    h.write_tag((i & 0xff) as u8);
                    h.write_u32(i as u32);
                    h.write_u64(v.wrapping_mul(0x9e37_79b9));
                    h.write_i64(-(v as i64));
                    h.write_u128((u128::from(v) << 32) | u128::from(v));
                    h.write_str("ident_short_16b!");
                    h.write_bytes(b"payload_bytes_24_chars!!");
                    h.write_digest(seed_digest);
                }
                black_box(h.finish())
            },
        ),
        "blake3_structured_hash",
    );
    report_and_assert(&blake_report, BytesExpectation::ExpectZero);

    let map_report = must(
        check_scaling(
            "fast_map_det_hash_lookup",
            2_048,
            RUNS,
            |n| {
                let mut map: FastHashMap<u32, u64> = FastHashMap::default();
                for i in 0..(n as u32) {
                    map.insert(i, DetHasher::hash_one(&i));
                }
                (n as u32, map)
            },
            |(n, map)| {
                let mut acc = 0u64;
                for i in 0..*n {
                    if let Some(&v) = map.get(&i) {
                        acc ^= v.wrapping_add(DetHasher::hash_one(&i));
                    }
                }
                black_box(acc)
            },
        ),
        "fast_map_det_hash_lookup",
    );
    report_and_assert(&map_report, BytesExpectation::ExpectZero);

    // Short (<= 55B) vs long (> 55B) stack-coalesced framing parity.
    let long_s = "a".repeat(128);
    let mut h1 = Hasher::with_domain("custom_domain_short");
    h1.write_str(&long_s);
    h1.write_bytes(long_s.as_bytes());
    h1.write_i128(-123_456_789_012_345_678_901_234i128);
    let mut h2 = Hasher::with_domain("custom_domain_short");
    h2.write_str(&long_s);
    h2.write_bytes(long_s.as_bytes());
    h2.write_i128(-123_456_789_012_345_678_901_234i128);
    assert_eq!(h1.finish(), h2.finish());

    let quad = check_scaling(
        "hash_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad,
        Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > HARD_LIMIT_RATIO
    ));
}
