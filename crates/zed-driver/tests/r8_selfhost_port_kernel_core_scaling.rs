//! Pinned hardware-PMU `1x -> 8x` scaling verification for the pure-Zed `zed/selfhost/kernel`
//! core port. All inputs and pre-built persistent structures are constructed outside timed closures.
#![forbid(unsafe_code)]

#[path = "port_kernel_core/support.rs"]
pub mod support;

use support::{JitHarness, Res, TestRes};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, black_box,
    check_scaling,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const SCALING_ENTRY: &str = "
import kernel.interval_set.{
  kernel_intervals_contains, kernel_intervals_total_len, kernel_intervals_union,
};
import kernel.pseq.{PSeqArena, pseq_build_from_vec, pseq_len, pseq_to_vec, pvec_arena_new};
import kernel.value_types.{ClosedI64};
import num.int.convert.{int_to_i64};

/// Pre-built persistent sequence pair for `O(1)` zero-allocation length probing.
struct PSeqHandle { arena: PSeqArena, root: int }

/// Builds `n` sorted disjoint closed intervals `[4*i, 4*i + 1]` outside measurement.
make_intervals(n: int) -> [ClosedI64] = loop i {
  initial .out: [ClosedI64] = [];
  while i < n;
  out' = out.push(ClosedI64(lo: i * 4, hi: i * 4 + 1));
}.out;

/// Builds a persistent `PVec` of length `n` outside measurement.
make_pseq(n: int) -> PSeqHandle {
  xs = loop i {
    initial .out: [int] = [];
    while i < n;
    out' = out.push(i);
  }.out;
  (arena, root) = pseq_build_from_vec(pvec_arena_new(), xs);
  PSeqHandle(arena:, root:)
}

/// Linear `O(n)` allocating workload: merges two disjoint sorted interval sets and sums total length.
interval_union_linear(ivs: [ClosedI64]) -> int {
  u = kernel_intervals_union(ivs, ivs);
  int_to_i64(kernel_intervals_total_len(u)) else #none -> -1
}

/// Linear `O(n)` allocating workload: bottom-up persistent chunk-tree build + traversal.
pseq_roundtrip_linear(xs: [int]) -> int {
  (arena, root) = pseq_build_from_vec(pvec_arena_new(), xs);
  out = pseq_to_vec(arena, root);
  out[out.len - 1] else #outOfBounds -> -1
}

/// Sublinear `O(log n)` binary-search lookup on pre-built canonical intervals.
interval_contains_log(ivs: [ClosedI64]) -> int = if kernel_intervals_contains(ivs, 252) then 1 else 0;

/// Constant `O(1)` zero-allocation length query on a pre-built persistent chunk-tree sequence.
pseq_len_o1(h: PSeqHandle) -> int = pseq_len(h.arena, h.root);

/// Quadratic `O(n^2)` negative control calling linear union `n` times to prove PMU enforcement.
interval_union_quadratic(ivs: [ClosedI64]) -> int = loop i {
  initial .acc = 0;
  while i < ivs.len;
  acc' = acc + interval_union_linear(ivs);
}.acc;

/// Unused package entry point.
main() -> int = 0;
";

fn func_id(sh: &JitHarness, name: &str) -> Res<zed_zir::FuncId> {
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

fn int_array(ctx: &mut RtContext, n: usize) -> Res<OwnedWord> {
    let values: Vec<OwnedWord> = (0..n).map(|i| OwnedWord::int(i as i64)).collect();
    Ok(ctx
        .heap
        .alloc_array_owned(&values.iter().collect::<Vec<_>>())?)
}

fn call_i64(
    sh: &JitHarness,
    func: zed_zir::FuncId,
    rt: &mut RtContext,
    arg: &OwnedWord,
    failed: &mut bool,
) -> i64 {
    let Ok(value) = sh.jit.call_func_owned(func, rt, &[arg]) else {
        *failed = true;
        return 0;
    };
    let observed = value
        .as_ref(&rt.heap)
        .ok()
        .and_then(|r| r.as_int())
        .unwrap_or_else(|| {
            *failed = true;
            0
        });
    if rt.heap.release(value).is_err() {
        *failed = true;
    }
    black_box(observed)
}

#[test]
fn pinned_kernel_core_scaling() -> TestRes {
    let sh = JitHarness::compile("kernel_core_scaling", SCALING_ENTRY)?;
    let mut rt = RtContext::default();

    // Pre-build all 1x and 8x inputs strictly outside timed closures.
    // `pseq_roundtrip_linear` uses 1024 -> 8192 (32 -> 256 leaves of chunk=32, 31 -> 255
    // branches) so discrete 1-branch startup effects at k=2 leaves do not distort the 8x ratio.
    let mk_ivs = func_id(&sh, "make_intervals")?;
    let mk_pseq = func_id(&sh, "make_pseq")?;
    let ivs_small = sh
        .jit
        .call_func_owned(mk_ivs, &mut rt, &[&OwnedWord::int(64)])?;
    let ivs_large = sh
        .jit
        .call_func_owned(mk_ivs, &mut rt, &[&OwnedWord::int(512)])?;
    let ivs_q_small = sh
        .jit
        .call_func_owned(mk_ivs, &mut rt, &[&OwnedWord::int(16)])?;
    let ivs_q_large = sh
        .jit
        .call_func_owned(mk_ivs, &mut rt, &[&OwnedWord::int(128)])?;
    let pseq_small = sh
        .jit
        .call_func_owned(mk_pseq, &mut rt, &[&OwnedWord::int(1024)])?;
    let pseq_large = sh
        .jit
        .call_func_owned(mk_pseq, &mut rt, &[&OwnedWord::int(8192)])?;
    let arr_small = int_array(&mut rt, 1024)?;
    let arr_large = int_array(&mut rt, 8192)?;

    let specs: &[(&str, usize, [&OwnedWord; 2], u8)] = &[
        ("interval_union_linear", 64, [&ivs_small, &ivs_large], 0),
        ("pseq_roundtrip_linear", 1024, [&arr_small, &arr_large], 0),
        ("interval_contains_log", 64, [&ivs_small, &ivs_large], 1),
        ("pseq_len_o1", 1024, [&pseq_small, &pseq_large], 2),
        (
            "interval_union_quadratic",
            16,
            [&ivs_q_small, &ivs_q_large],
            3,
        ),
    ];

    for &(name, small_n, inputs, kind) in specs {
        let func = func_id(&sh, name)?;
        let mut failed = false;
        let run = check_scaling(
            name,
            small_n,
            3,
            |n| inputs[usize::from(n != small_n)],
            |arg| call_i64(&sh, func, &mut rt, arg, &mut failed),
        );
        assert!(!failed, "[{name}] benchmark entry failed during sampling");
        if kind == 3 {
            assert!(
                matches!(run, Err(BenchError::WorkLimitExceeded { .. })),
                "[{name}] quadratic control did not fail with WorkLimitExceeded: {run:?}"
            );
            eprintln!("{name}: negative control caught WorkLimitExceeded as required");
            continue;
        }
        let report = run?;
        eprintln!(
            "{name} {:?} work {} -> {} ({:.3}x), bytes {} -> {} ({:?})",
            report.metric,
            report.work_small,
            report.work_large,
            report.work_ratio,
            report.bytes_small,
            report.bytes_large,
            report.bytes_ratio
        );
        if std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1") {
            assert_eq!(report.metric, WorkMetric::RetiredInstructions);
        }
        match kind {
            0 => {
                report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
                report.assert_bytes(BytesExpectation::MustAllocate)?;
                assert!(
                    report.work_ratio <= 9.0,
                    "[{name}] work ratio {:.3}x > 9.0x",
                    report.work_ratio
                );
                assert!(
                    report.bytes_ratio.is_some_and(|r| r <= 9.0),
                    "[{name}] bytes ratio {:?} > 9.0x",
                    report.bytes_ratio
                );
            }
            1 => {
                report.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
                report.assert_bytes(BytesExpectation::MustAllocate)?;
                assert!(
                    report.bytes_ratio.is_some_and(|r| r <= 2.0),
                    "[{name}] bytes ratio {:?} > 2.0x",
                    report.bytes_ratio
                );
            }
            _ => {
                report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
                report.assert_bytes(BytesExpectation::ExpectZero)?;
            }
        }
    }

    for word in [
        ivs_small,
        ivs_large,
        ivs_q_small,
        ivs_q_large,
        pseq_small,
        pseq_large,
        arr_small,
        arr_large,
    ] {
        rt.heap.release(word).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "leaked RtHeap after scaling");
    Ok(())
}
