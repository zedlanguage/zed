//! Pinned PMU scaling of the compiled runtime. Both inputs and the JIT are prepared before sampling.
#![forbid(unsafe_code)]

#[path = "r8_selfhost_port_rt_support.rs"]
pub mod support;

use support::{JitHarness, TestRes};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, black_box,
    check_scaling,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const ENTRY: &str = "
import rt.codec_hex.{encode_hex};
import rt.heartbeat_deque.{is_power_of_two};

/// Forces materialization and returns the last byte of the encoded payload.
encode(input: [int]) -> int {
  (out, n) = encode_hex(input, []);
  out[n - 1] else #outOfBounds -> -1
}

/// Constant-work deque capacity predicate.
capacity(n: int) -> int = if is_power_of_two(n) then 1 else 0;

/// Runs the same encoder once per input byte as a quadratic negative control.
quadratic(input: [int]) -> int = loop i {
  initial .v = 0;
  while i < input.len;
  v' = v + encode(input);
}.v;

/// Package entry point.
main() -> int = 0;
";

#[test]
fn pinned_rt_codec_and_capacity_scaling() -> TestRes {
    let sh = JitHarness::compile("rt_scaling", ENTRY)?;
    let mut rt = RtContext::default();
    let small = array(&mut rt, 64)?;
    let large = array(&mut rt, 512)?;
    let small_cap = OwnedWord::int(64);
    let large_cap = OwnedWord::int(512);
    for (name, inputs) in [
        ("encode", [&small, &large]),
        ("capacity", [&small_cap, &large_cap]),
        ("quadratic", [&small, &large]),
    ] {
        let sym = sh.unit.interner.get(name).ok_or("missing entry")?;
        let index = sh
            .unit
            .residual()
            .ok_or("missing residual")?
            .residual_module
            .funcs
            .values()
            .position(|f| f.name == sym)
            .ok_or("missing residual function")?;
        let func = zed_zir::FuncId(u32::try_from(index)?);
        let run = check_scaling(
            name,
            64,
            3,
            |n| inputs[usize::from(n != 64)],
            |arg| {
                let value = sh
                    .jit
                    .call_func_owned(func, &mut rt, &[arg])
                    .expect("benchmark entry failed");
                let observed = value
                    .as_ref(&rt.heap)
                    .expect("invalid result owner")
                    .as_int()
                    .expect("integer result");
                rt.heap.release(value).expect("release benchmark result");
                black_box(observed)
            },
        );
        if name == "quadratic" {
            assert!(
                matches!(run, Err(BenchError::WorkLimitExceeded { .. })),
                "{run:?}"
            );
            continue;
        }
        let report = run?;
        eprintln!(
            "{name} {:?} work {} -> {} ({:.3}x), bytes {} -> {}",
            report.metric,
            report.work_small,
            report.work_large,
            report.work_ratio,
            report.bytes_small,
            report.bytes_large
        );
        if std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1") {
            assert_eq!(report.metric, WorkMetric::RetiredInstructions);
        }
        if name == "encode" {
            report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
            report.assert_bytes(BytesExpectation::MustAllocate)?;
            assert!(report.work_ratio <= 9.0 && report.bytes_ratio.is_some_and(|r| r <= 9.0));
            assert!(matches!(
                report.assert_bytes(BytesExpectation::ExpectZero),
                Err(BenchError::UnexpectedAllocation { .. })
            ));
        } else {
            report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
            report.assert_bytes(BytesExpectation::ExpectZero)?;
            assert!(matches!(
                report.assert_bytes(BytesExpectation::MustAllocate),
                Err(BenchError::UnexpectedZeroBytes { .. })
            ));
        }
    }
    for value in [small, large] {
        rt.heap.release(value).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

fn array(ctx: &mut RtContext, n: usize) -> support::Res<OwnedWord> {
    let values = (0..n)
        .map(|i| OwnedWord::int((i % 256) as i64))
        .collect::<Vec<_>>();
    Ok(ctx
        .heap
        .alloc_array_owned(&values.iter().collect::<Vec<_>>())?)
}

#[test]
fn extra_alloc_negative_control_fails_closed_on_bytes_limit() {
    let run = check_scaling(
        "extra_alloc_negative_control",
        64,
        3,
        |n| n,
        |&n| {
            // Super-linear byte allocation (64 -> 1024 bytes, 16x > 10.5x) with constant work.
            let cap = if n == 64 { 64 } else { 1024 };
            let buf: Vec<u8> = Vec::with_capacity(cap);
            black_box(buf.capacity())
        },
    );
    assert!(
        matches!(run, Err(BenchError::BytesLimitExceeded { .. })),
        "{run:?}"
    );
}
