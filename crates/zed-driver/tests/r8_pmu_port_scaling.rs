//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R8-00/pmu-port`:
//! 1. `O(1)` PMU start/stop_read + `heap_alloc_bytes` + `heap_live_objects`
//!    query overhead (`<= 1.5x`, `ExpectZero`, `0 -> 0 B`);
//! 2. `O(N)` measured compiled Zed workload through the PMU & heap port
//!    (`<= 9.0x` preferred / `< 10.5x` hard cap, `live_objects() == 0`);
//! 3. Fail-closed negative controls proving quadratic `O(n^2)` triggers
//!    `BenchError::WorkLimitExceeded` and a 1-byte allocation triggers
//!    `BenchError::UnexpectedAllocation` under `ExpectZero`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, PortCaps, RtContext, StdPortHost};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct PmuReadFixture {
    rt: RtContext,
    handle: i64,
    pre_allocated: Vec<OwnedWord>,
}

impl Drop for PmuReadFixture {
    fn drop(&mut self) {
        for w in self.pre_allocated.drain(..) {
            let _ = self.rt.heap.release(w);
        }
        let _ = self.rt.pmu_close(self.handle);
    }
}

fn setup_pmu_read_fixture(n: usize) -> PmuReadFixture {
    let caps = PortCaps::deny_all().with_pmu(true);
    let mut rt = RtContext::default().with_ports(Box::new(StdPortHost::new(caps)));
    // Populate `n` live heap objects OUTSIDE the measured region so we prove
    // `heap_alloc_bytes`, `heap_live_objects`, and PMU `start`/`stop_read` stay
    // strictly `O(1)` (`0 -> 0 B`) as live heap size scales `n -> 8n`.
    let mut pre_allocated = Vec::with_capacity(n);
    for _ in 0..n {
        if let Ok(w) = rt.heap.alloc_rope_str_owned("pmu-fixture-node") {
            pre_allocated.push(w);
        }
    }
    let handle = rt.pmu_open().unwrap_or(0);
    assert!(handle > 0, "hardware PMU open failed");
    PmuReadFixture {
        rt,
        handle,
        pre_allocated,
    }
}

#[test]
fn pmu_read_and_heap_queries_are_o1_zero_alloc() -> BenchRes {
    let rep = check_scaling(
        "r8_pmu_read_heap_query_o1",
        64,
        7,
        setup_pmu_read_fixture,
        |fx| {
            let mut b_acc = 0u64;
            let mut l_acc = 0u64;
            for _ in 0..32 {
                b_acc = b_acc.wrapping_add(fx.rt.heap_alloc_bytes().unwrap_or(0));
                l_acc = l_acc.wrapping_add(fx.rt.heap_live_objects().unwrap_or(0));
            }
            black_box((b_acc, l_acc, fx.rt.pmu.last_reading(fx.handle)))
        },
    )?;
    eprintln!(
        "r8_pmu_read_heap_query_o1: work {:.3}x ({} -> {}), bytes {} -> {} B",
        rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_small, rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // Measure `pmu_start` + `pmu_stop_read` cycle overhead directly at `n` vs `8n`
    // live heap objects with `CountingAllocator` (`0 -> 0 B`, `<= 1.5x`).
    let mut fx_small = setup_pmu_read_fixture(64);
    let mut fx_large = setup_pmu_read_fixture(64 * 8);
    let measure_cycle = |fx: &mut PmuReadFixture| -> (u64, u64) {
        let h = fx.handle;
        // Untimed warmup outside byte counter.
        if fx.rt.pmu_start(h).is_ok() {
            let _ = fx.rt.pmu_stop_read(h);
        }
        let b0 = zed_benchkit::allocated_bytes();
        let mut total_ins = 0u64;
        for _ in 0..8 {
            if fx.rt.pmu_start(h).is_ok()
                && let Ok(r) = fx.rt.pmu_stop_read(h)
            {
                total_ins = total_ins.saturating_add(r.count);
            }
        }
        let b1 = zed_benchkit::allocated_bytes();
        (black_box(total_ins), b1.saturating_sub(b0))
    };
    let (ins_s, alloc_s) = measure_cycle(&mut fx_small);
    let (ins_l, alloc_l) = measure_cycle(&mut fx_large);
    assert_eq!(alloc_s, 0, "pmu start/stop_read allocated {alloc_s} B at n");
    assert_eq!(
        alloc_l, 0,
        "pmu start/stop_read allocated {alloc_l} B at 8n"
    );
    assert!(ins_s > 0 && ins_l > 0);
    let cycle_ratio = ins_l as f64 / ins_s as f64;
    assert!(
        cycle_ratio <= 1.5,
        "PMU start/stop_read ratio {cycle_ratio:.2}x exceeded 1.5x ({ins_s} -> {ins_l})"
    );
    Ok(())
}

#[test]
fn measured_zed_workload_scales_linearly_with_negative_controls() -> BenchRes {
    let src = r#"
linear_work(n: int) -> int {
  loop i {
    initial acc = 0;
    while i < n * 64;
    acc' = acc + i;
    acc
  }
}

main() -> int = linear_work(16);
"#;
    let unit = compile_source_with_mode(
        "r8_pmu_scaling_work.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            enable_proof_opts: true,
        },
    )?;
    let fid = jit
        .func_by_name(unit.interner.get("linear_work").ok_or("missing fn")?)
        .ok_or("missing compiled fn")?;

    let rep = check_scaling(
        "r8_pmu_measured_zed_linear",
        64,
        7,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut rt = RtContext::default();
            let out = jit.call_func_owned(fid, &mut rt, &[arg]);
            let val = out
                .as_ref()
                .ok()
                .and_then(|w| w.as_ref(&rt.heap).ok())
                .and_then(|r| r.as_int());
            if let Ok(w) = out {
                let _ = rt.heap.release(w);
            }
            assert_eq!(rt.heap.live_objects(), 0);
            black_box(val)
        },
    )?;
    eprintln!(
        "r8_pmu_measured_zed_linear: work {:.3}x ({} -> {}), bytes {} -> {} B",
        rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_small, rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= 9.0,
        "work ratio {:.3}x exceeded preferred 9.0x ceiling",
        rep.work_ratio
    );

    // Negative control 1: quadratic O(n^2) loop MUST fail closed with WorkLimitExceeded.
    let quad = check_scaling(
        "r8_pmu_negative_quadratic",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            acc
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must trigger WorkLimitExceeded, got {quad:?}"
    );

    // Negative control 2: 1-byte allocation MUST fail closed under ExpectZero.
    let one_byte = check_scaling(
        "r8_pmu_negative_one_byte_alloc",
        16,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u8> = vec![(n & 0xff) as u8];
            black_box(buf[0])
        },
    )?;
    assert!(
        matches!(
            one_byte.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "1-byte allocation negative control must trigger UnexpectedAllocation"
    );
    Ok(())
}
