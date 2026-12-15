//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions` and
//! `CountingAllocator`) and quadratic negative control for:
//! - `DRV-7` middle-end pass certificate hashing & verification (`O(|ZIR|)`)
//! - `TOOL-02` Stage-2 == Stage-3 BLAKE3 fixpoint attestation (`O(N)`)
//! - `CHK-S-08` `@cryptosafe` §7.3 secret leak scan (`O(|AST|)`)

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport, WorkMetric,
    black_box, check_scaling,
};
use zed_driver::middle_end::pass_cert::{
    MiddleEndPassKind, certify_and_verify_middle_end_pass, verify_middle_end_pass_cert,
};
use zed_driver::pure_zed_be::fixpoint::attest_stage2_stage3_bytes;
use zed_driver::{CompileConfig, compile_source};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes: BytesExpectation) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r10_drv_tool_spec_sec73_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)?;
    assert!(
        rep.work_ratio <= HARD_LIMIT_RATIO,
        "work ratio {:.2}x > {HARD_LIMIT_RATIO:.2}x in `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= HARD_LIMIT_RATIO,
            "bytes ratio {:.2}x > {HARD_LIMIT_RATIO:.2}x in `{}`",
            br,
            rep.name
        );
    }
    Ok(())
}

fn build_cryptosafe_program(n_fns: usize) -> String {
    let mut s = String::with_capacity(n_fns * 96);
    for i in 0..n_fns {
        s.push_str(&format!(
            "@cryptosafe\nf{i}(s: int[0..=255] with taint(#secret)) -> int[0..=255] with taint(#secret) = (s div 7) + (s mod 16);\n"
        ));
    }
    s.push_str("main() -> int = 0;\n");
    s
}

#[test]
fn pmu_scaling_drv7_tool02_sec73_and_negative_control() -> BenchRes {
    // 1. DRV-7: middle-end pass certificate emission & replay scaling (1x -> 8x functions).
    let rep_cert = check_scaling(
        "drv7_middle_end_pass_cert",
        16,
        5,
        |n| {
            let mut src = String::with_capacity(n * 48);
            for i in 0..n {
                src.push_str(&format!("f{i}(x: int[0..=255]) -> int = x * 3 + {i};\n"));
            }
            src.push_str("main() -> int = f0(1);\n");
            compile_source("bench.zed", &src, CompileConfig::default()).unwrap()
        },
        |unit| {
            let m = &unit.elaborated().unwrap().module;
            let c = certify_and_verify_middle_end_pass(MiddleEndPassKind::WaveO8, m, m, 0).unwrap();
            verify_middle_end_pass_cert(&c, m, m).unwrap();
            black_box(c);
        },
    )?;
    assert_linear(&rep_cert, BytesExpectation::MustAllocate)?;

    // 2. TOOL-02: Stage-2 == Stage-3 BLAKE3 fixpoint attestation scaling (1x -> 8x bytes).
    let rep_fp = check_scaling(
        "tool02_fixpoint_attest_bytes",
        64 * 1024,
        5,
        |n| vec![0x5Au8; n],
        |buf| {
            let att = attest_stage2_stage3_bytes(buf, buf).unwrap();
            black_box(att);
        },
    )?;
    assert_linear(&rep_fp, BytesExpectation::MustAllocate)?;

    // 3. CHK-S-08: `@cryptosafe` §7.3 check scaling (1x -> 8x functions).
    let rep_sec73 = check_scaling(
        "chk_s08_cryptosafe_sec73_check",
        8,
        5,
        build_cryptosafe_program,
        |src| {
            let u = compile_source("bench.zed", src, CompileConfig::default()).unwrap();
            black_box(u.has_errors());
        },
    )?;
    assert_linear(&rep_sec73, BytesExpectation::MustAllocate)?;

    // 4. Negative control: quadratic O(N^2) workload MUST be rejected by benchkit.
    let quad = check_scaling(
        "negative_control_quadratic",
        64,
        5,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0_u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(black_box(a).wrapping_mul(black_box(b)));
                }
            }
            black_box(acc)
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(
                ratio >= HARD_LIMIT_RATIO,
                "expected >= {HARD_LIMIT_RATIO}x, got {ratio:.2}x"
            );
            eprintln!("[r10_drv_tool_spec_sec73_scaling] neg_ctrl_quadratic caught: {ratio:.2}x");
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    Ok(())
}
