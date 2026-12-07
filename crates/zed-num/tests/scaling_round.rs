//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for `Rat::allocate`
//! (`O(n log n)`) and `Rat::to_f64_rne` (`O(b)`), plus a quadratic negative control.

#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_num::{Int, Rat};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn lcg(state: &mut u64) -> u64 {
    *state = state
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    *state
}

fn build_coprime_pair(bits: usize) -> Rat {
    let base = Int::from(2)
        .pow_checked(&Int::from(bits as u64), 2_000_000)
        .unwrap_or_else(|_| Int::one());
    // 3 * (5*2^k + 11) - 5 * (3*2^k + 7) = -2 and both are odd => gcd == 1.
    let num = base.mul(&Int::from(5)).add(&Int::from(11));
    let den = base.mul(&Int::from(3)).add(&Int::from(7));
    Rat::new(num, den).unwrap_or_else(|_| Rat::one())
}

#[test]
fn allocate_n_log_n_pmu_scaling() -> Result<(), Box<dyn std::error::Error>> {
    let rep = check_scaling(
        "rat_allocate_4096_to_32768",
        4096,
        3,
        |n| {
            let mut st = 0x517cc1b727220a95_u64 ^ (n as u64);
            let weights: Vec<Int> = (0..n)
                .map(|_| Int::from((lcg(&mut st) % 10_000) + 1))
                .collect();
            let total = Rat::from_int(Int::from(1_000_007));
            (total, weights)
        },
        |(total, weights)| {
            let shares = total.allocate(black_box(weights), 2).ok().flatten();
            assert_eq!(shares.as_ref().map(Vec::len), Some(weights.len()));
            black_box(shares)
        },
    )?;
    eprintln!(
        "[scaling_round] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    Ok(())
}

#[test]
fn rat_to_f64_rne_linear_pmu_scaling() -> Result<(), Box<dyn std::error::Error>> {
    let rep = check_scaling(
        "rat_to_f64_rne_65536_to_524288_bits",
        65_536,
        3,
        build_coprime_pair,
        |r| {
            let f = black_box(r).to_f64_rne();
            assert!((f - (5.0 / 3.0)).abs() < 1e-12);
            black_box(f)
        },
    )?;
    eprintln!(
        "[scaling_round] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    Ok(())
}

#[test]
fn allocate_quadratic_negative_control() {
    let neg = check_scaling(
        "rat_allocate_quadratic_neg",
        128,
        3,
        |n| (0..n).map(|i| (i * 37 + 11) % 997).collect::<Vec<_>>(),
        |rems| {
            let mut used = vec![false; rems.len()];
            let mut picked = 0usize;
            for _ in 0..rems.len() {
                let mut best = 0usize;
                for (i, &r) in rems.iter().enumerate() {
                    if !used[i] && (used[best] || r > rems[best]) {
                        best = i;
                    }
                }
                used[best] = true;
                picked += best;
            }
            black_box(picked)
        },
    );
    assert!(matches!(neg, Err(BenchError::WorkLimitExceeded { .. })));
}
