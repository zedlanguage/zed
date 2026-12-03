//! 1x-vs-8x scaling of iterative `Drop for Value` in retired instructions and
//! allocated heap bytes (inputs are built outside the measured region).

use std::collections::BTreeMap;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_intern::SymId;
use zed_num::Int;

use zed_kernel::Value;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn deep_mixed(n: usize) -> Value {
    let tag = SymId(1);
    let mut v = Value::Int(Int::from(0));
    for i in 0..n {
        v = match i % 4 {
            0 => Value::Tuple(vec![v, Value::Unit]),
            1 => Value::Atom {
                name: tag,
                payload: vec![v],
            },
            2 => Value::Record(BTreeMap::from([(tag, v)])),
            _ => Value::Family(BTreeMap::from([(Value::Int(Int::from(0)), v)])),
        };
    }
    v
}

fn wide_family_of_pairs(n: usize) -> Value {
    Value::Family(
        (0..n)
            .map(|i| {
                let k = Value::Int(Int::from(i as i64));
                let pair = Value::Tuple(vec![Value::Tuple(vec![Value::Unit]), Value::Unit]);
                (k, pair)
            })
            .collect(),
    )
}

fn assert_report(rep: &ScalingReport, bytes_exp: BytesExpectation) {
    eprintln!(
        "[scaling] {}: work={:.2}x ({:?}, {}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.work_ratio,
        rep.metric,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
        Ok(())
    );
    assert_eq!(rep.assert_bytes(bytes_exp), Ok(()));
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeds {PREFERRED_RATIO:.1}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(bytes) = rep.bytes_ratio {
        assert!(
            bytes <= PREFERRED_RATIO,
            "{} bytes ratio {bytes:.2}x exceeds {PREFERRED_RATIO:.1}x",
            rep.name
        );
    }
}

#[test]
fn value_drop_scaling_suite() {
    let deep = check_scaling_fresh("kernel_value_drop_deep", 4_000, 3, deep_mixed, drop).unwrap();
    assert_report(&deep, BytesExpectation::MustAllocate);

    let wide = check_scaling_fresh(
        "kernel_value_drop_wide_nested",
        2_000,
        3,
        wide_family_of_pairs,
        drop,
    )
    .unwrap();
    assert_report(&wide, BytesExpectation::MustAllocate);

    // Negative control: deliberate O(n^2) work must fail the scaling harness.
    let neg = check_scaling(
        "kernel_value_drop_quadratic_neg_ctrl",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control to fail WorkLimitExceeded, got {neg:?}"
    );
}
