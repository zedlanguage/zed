//! Pinned `1x -> 8x` hardware-PMU scaling benchmarks for Delta-Sync Shard F1 (`zed/selfhost/rt/`).
//! Includes positive O(1) zero-alloc, O(N) linear, and negative quadratic / unexpected-alloc controls.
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
import rt.codec_archive.{crc32_ieee};
import rt.pmu_port.{pmu_cap_allowed, pmu_check_leak_free, pmu_delta_bytes};
import rt.rpc_split.{rt_rpc_frame_checksum};
import rt.word_atoms.{cmp_int, ord_reverse, ord_to_int};

/// Linear O(N) IEEE CRC-32 scan over input byte buffer (`MustAllocate` linear arbitrary-precision ops).
bench_crc32(input: [int]) -> int = crc32_ieee(input);

/// Linear O(N) ZRPC v2 framed BLAKE3 checksum (`MustAllocate` linear buffer).
bench_rpc_csum(input: [int]) -> int {
  d = rt_rpc_frame_checksum(input);
  d[0] else #outOfBounds -> -1
}

/// Constant O(1) zero-allocation PMU + word-ordering predicates (`ExpectZero` `0 -> 0 B`).
bench_pmu_o1(n: int[0..]) -> int {
  d = pmu_delta_bytes(10, 10 + n);
  ok1 = if pmu_cap_allowed(true, false, false) then 1 else 0;
  ok2 = if pmu_check_leak_free(n, n) then 1 else 0;
  o = ord_to_int(ord_reverse(cmp_int(n, 256)));
  d + ok1 + ok2 + o
}

/// Negative control: quadratic O(N^2) nested CRC-32 loop (must fail work cap).
bench_quadratic(input: [int]) -> int = loop i {
  initial .acc = 0;
  while i < input.len;
  acc' = acc + crc32_ieee(input);
}.acc;

/// Package entry point.
main() -> int = 0;
";

fn lookup_func_id(sh: &JitHarness, name: &str) -> support::Res<zed_zir::FuncId> {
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
    Ok(zed_zir::FuncId(u32::try_from(index)?))
}

fn alloc_byte_array(ctx: &mut RtContext, n: usize) -> support::Res<OwnedWord> {
    let mut values = Vec::with_capacity(n);
    for i in 0..n {
        values.push(OwnedWord::int(i64::try_from(i % 256)?));
    }
    Ok(ctx
        .heap
        .alloc_array_owned(&values.iter().collect::<Vec<_>>())?)
}

#[test]
fn pinned_delta_sync_rt_scaling_and_negative_controls() -> TestRes {
    let sh = JitHarness::compile("delta_sync_rt_scaling", ENTRY)?;
    let mut rt = RtContext::default();
    let small = alloc_byte_array(&mut rt, 64)?;
    let large = alloc_byte_array(&mut rt, 512)?;
    let n_small = OwnedWord::int(64);
    let n_large = OwnedWord::int(512);
    for (name, inputs) in [
        ("bench_crc32", [&small, &large]),
        ("bench_rpc_csum", [&small, &large]),
        ("bench_pmu_o1", [&n_small, &n_large]),
        ("bench_quadratic", [&small, &large]),
    ] {
        let func = lookup_func_id(&sh, name)?;
        let run = check_scaling(
            name,
            64,
            3,
            |n| inputs[usize::from(n != 64)],
            |arg| {
                let value = sh
                    .jit
                    .call_func_owned(func, &mut rt, &[arg])
                    .expect("benchmark call failed");
                let observed = value
                    .as_ref(&rt.heap)
                    .expect("invalid result owner")
                    .as_int()
                    .expect("integer result");
                rt.heap.release(value).expect("release result");
                black_box(observed)
            },
        );
        if name == "bench_quadratic" {
            assert!(
                matches!(run, Err(BenchError::WorkLimitExceeded { .. })),
                "quadratic negative control must fail closed: {run:?}"
            );
            continue;
        }
        let report = run?;
        if std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1") {
            assert_eq!(report.metric, WorkMetric::RetiredInstructions);
        }
        match name {
            "bench_crc32" => {
                report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
                report.assert_bytes(BytesExpectation::MustAllocate)?;
                assert!(report.work_ratio <= 9.0 && report.bytes_ratio.is_some_and(|r| r <= 9.0));
            }
            "bench_rpc_csum" => {
                report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
                report.assert_bytes(BytesExpectation::MustAllocate)?;
                assert!(report.work_ratio <= 9.0 && report.bytes_ratio.is_some_and(|r| r <= 9.0));
                // Negative control: asserting ExpectZero on an allocating function MUST fail!
                assert!(
                    report.assert_bytes(BytesExpectation::ExpectZero).is_err(),
                    "ExpectZero negative control failed to reject allocating bench_rpc_csum"
                );
            }
            "bench_pmu_o1" => {
                report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
                report.assert_bytes(BytesExpectation::ExpectZero)?;
            }
            _ => unreachable!(),
        }
    }
    for value in [small, large] {
        rt.heap.release(value).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
