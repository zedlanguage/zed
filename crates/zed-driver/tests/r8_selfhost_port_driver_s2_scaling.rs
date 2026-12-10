//! Pinned hardware-PMU `1x -> 8x` scaling suite for `zed/selfhost/driver/` Shard 2
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `live_patch` reactive diff (`N = 16 -> 128`).
//! 2. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `rpc_split` wire frame encode+decode (`N = 512 -> 4096`).
//! 3. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `unit_link` import frontier scheduling (`N = 32 -> 256`).
//! 4. Constant `O(1)` (`<= 1.5x`, `ExpectZero`) codec lookup (`N = 64 -> 512`).
//! 5. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
//!    `SublinearLimitExceeded` fail closed.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_driver_s2/helpers.rs"]
mod helpers;

use std::error::Error;

use helpers::{DriverOracle, bytes_val};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, WorkMetric,
    black_box, check_scaling, check_scaling_fresh,
};
use zed_driver::kernel_to_word;
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

const LINEAR_GLUE: &str = r#"//! Linear-scaling probes for `live_patch` diff, `rpc_split` frame, and `unit_link` frontier.
import driver.tests_s2.probe_live_patch.{bench_lp_build_table, bench_lp_diff_linear};
import driver.tests_s2.probe_rpc_split.{bench_rpc_frame_roundtrip};
import driver.tests_s2.probe_unit_link.{bench_ul_frontier_linear};

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

const CODEC_O1_GLUE: &str = r#"//! Constant `O(1)` zero-allocation codec lookup probe.
import driver.tests_s2.probe_oracle.{bench_codec_lookup_o1};

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

fn alloc_bytes(rt: &mut RtContext, bytes: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    Ok(kernel_to_word(rt, &bytes_val(bytes))?)
}

fn measure(
    sh: &DriverOracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = sh.sym(fn_name)?;
    let pick = |n: usize| if n == small_n { args[0] } else { args[1] };
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep = check_scaling(label, small_n, reps, pick, |a| {
        let v = sh
            .call_sym_owned(sym, rt, a)
            .ok()
            .and_then(|out| {
                let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                let _ = rt.heap.release(out);
                iv
            })
            .unwrap_or(-1);
        assert!(v >= 0, "{fn_name} returned {v}");
        black_box(v)
    })?;
    eprintln!(
        "[r8_selfhost_port_driver_s2_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    if std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    assert!(
        rep.work_ratio < HARD_CAP,
        "{label} work {:.2}x >= {HARD_CAP}x",
        rep.work_ratio
    );
    Ok(rep)
}

fn check_linear(
    sh: &DriverOracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> BenchRes {
    let rep = measure(sh, rt, label, fn_name, small_n, args)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED,
        "{label} work {:.2}x > {PREFERRED}x",
        rep.work_ratio
    );
    if let Some(b) = rep.bytes_ratio {
        assert!(b <= PREFERRED, "{label} bytes {b:.2}x > {PREFERRED}x");
    }
    Ok(())
}

fn release_all(rt: &mut RtContext, words: Vec<OwnedWord>) -> BenchRes {
    for w in words {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_driver_s2_live_patch_rpc_and_frontier_linear() -> BenchRes {
    let sh = DriverOracle::compile(
        "s2_scaling_lin",
        LINEAR_GLUE,
        &[
            "bench_lp_build_table",
            "bench_lp_diff_linear",
            "bench_rpc_frame_roundtrip",
            "bench_ul_frontier_linear",
        ],
        true,
    )?;
    let mut rt = RtContext::default();

    // 1. Linear `live_patch` reactive diff (`N -> 8N`).
    let lp_s = if cfg!(debug_assertions) { 8 } else { 16 };
    let lp_l = lp_s * 8;
    let n_lp_s = OwnedWord::int(lp_s as i64);
    let n_lp_l = OwnedWord::int(lp_l as i64);
    let tbl_s = sh.call_owned(&mut rt, "bench_lp_build_table", &[&n_lp_s])?;
    let tbl_l = sh.call_owned(&mut rt, "bench_lp_build_table", &[&n_lp_l])?;
    check_linear(
        &sh,
        &mut rt,
        &format!("driver_s2_lp_diff_{lp_s}_to_{lp_l}"),
        "bench_lp_diff_linear",
        lp_s,
        [&[&tbl_s, &n_lp_s][..], &[&tbl_l, &n_lp_l][..]],
    )?;

    // 2. Linear `rpc_split` wire frame encode + decode (`N -> 8N`, payload dominates fixed header).
    let rpc_s = 512usize;
    let rpc_l = rpc_s * 8;
    let p_s: Vec<u8> = (0..rpc_s).map(|i| (i % 251) as u8).collect();
    let p_l: Vec<u8> = (0..rpc_l).map(|i| (i % 251) as u8).collect();
    let w_rpc_s = alloc_bytes(&mut rt, &p_s)?;
    let w_rpc_l = alloc_bytes(&mut rt, &p_l)?;
    check_linear(
        &sh,
        &mut rt,
        &format!("driver_s2_rpc_frame_{rpc_s}_to_{rpc_l}"),
        "bench_rpc_frame_roundtrip",
        rpc_s,
        [&[&w_rpc_s][..], &[&w_rpc_l][..]],
    )?;

    // 3. Linear `unit_link` import frontier scheduling (`N -> 8N`).
    let ul_s = if cfg!(debug_assertions) { 16 } else { 32 };
    let ul_l = ul_s * 8;
    let n_ul_s = OwnedWord::int(ul_s as i64);
    let n_ul_l = OwnedWord::int(ul_l as i64);
    check_linear(
        &sh,
        &mut rt,
        &format!("driver_s2_ul_frontier_{ul_s}_to_{ul_l}"),
        "bench_ul_frontier_linear",
        ul_s,
        [&[&n_ul_s][..], &[&n_ul_l][..]],
    )?;

    release_all(&mut rt, vec![tbl_s, tbl_l, w_rpc_s, w_rpc_l])
}

#[test]
fn scaling_driver_s2_codec_lookup_constant_expect_zero() -> BenchRes {
    let sh = DriverOracle::compile(
        "s2_scaling_o1",
        CODEC_O1_GLUE,
        &["bench_codec_lookup_o1"],
        true,
    )?;
    let mut rt = RtContext::default();
    let a_s = OwnedWord::int(1);
    let a_l = OwnedWord::int(2);
    let rep = measure(
        &sh,
        &mut rt,
        "driver_s2_codec_lookup_o1",
        "bench_codec_lookup_o1",
        64,
        [&[&a_s][..], &[&a_l][..]],
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_driver_s2_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_driver_s2_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "r8_driver_s2_neg_alloc",
        32,
        3,
        |n| n,
        |n| {
            let buf: Vec<u64> = (0..n).map(|i| i as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling(
        "r8_driver_s2_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| {
            let mut sum = 0_i64;
            for &x in v {
                sum = sum.wrapping_add(x);
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
