//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions` and
//! `CountingAllocator`) and negative controls for Step 10C cross-target triple resolution
//! (`O(1)` `<= 1.5x`, `ExpectZero` `0 -> 0 B`) and pure-Zed 7-target zero-SDK linking
//! (`<= 9.0x` preferred, `< 10.5x` hard cap, `MustAllocate`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_driver::{
    BuildEnv, CrossLinkerSession, ReleaseTargetTriple, parse_explicit_release_triple,
    parse_release_target_triple,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = PREFERRED_RATIO;

const TRIPLE_INPUTS: [&str; 14] = [
    "x86_64-linux",
    "x86_64-unknown-linux-gnu",
    "aarch64-linux",
    "aarch64-unknown-linux-musl",
    "x86_64-macos",
    "x86_64-apple-darwin",
    "aarch64-macos",
    "aarch64-apple-darwin",
    "x86_64-windows",
    "x86_64-pc-windows-msvc",
    "aarch64-windows",
    "aarch64-pc-windows-msvc",
    "wasm32-wasi",
    "wasm32-wasip1",
];

fn assert_report(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r10_cross_target_cli_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x in `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x in `{}`",
            br,
            rep.name
        );
    }
    Ok(())
}

fn assert_negative_controls(rep_o1: &ScalingReport) -> BenchRes {
    let quad = check_scaling(
        "cross_target_neg_ctrl_quadratic",
        96,
        3,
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
            eprintln!("[r10_cross_target_cli_scaling] neg_ctrl_quadratic caught: {ratio:.2}x");
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    let alloc_rep = check_scaling(
        "cross_target_neg_ctrl_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v = vec![black_box(7u8); n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        rep_o1.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    let lin_rep = check_scaling(
        "cross_target_neg_ctrl_sublinear",
        512,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..(n as u64) {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn cross_target_triple_resolution_is_o1_zero_alloc_with_negative_controls() -> BenchRes {
    let rep_o1 = check_scaling(
        "cross_target_triple_parse_o1_1024_to_8192",
        1_024,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for rep in 0..256usize {
                let raw = TRIPLE_INPUTS[(n + rep) % TRIPLE_INPUTS.len()];
                if let Some(t) = parse_release_target_triple(black_box(raw)) {
                    let exp = parse_explicit_release_triple(black_box(raw));
                    let env = BuildEnv::for_triple(t);
                    acc = acc.wrapping_add(
                        u64::from(t.index())
                            ^ u64::from(env.target.ptr_bits)
                            ^ u64::from(exp.is_some()),
                    );
                }
            }
            black_box(acc)
        },
    )?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&rep_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;
    assert_negative_controls(&rep_o1)
}

#[test]
fn cross_target_zero_sdk_link_dispatch_scales_linearly_1x_to_8x() -> BenchRes {
    let session = CrossLinkerSession::load()?;

    // Pre-build payloads outside measured closures; measure pure zero-SDK link dispatch across
    // all 4 container families (ELF64, Mach-O 64 + SHA-256 codesign, PE32+, Wasm32 WASI).
    for (label, triple, base_n) in [
        (
            "cross_link_elf64_x64_2k_to_16k",
            ReleaseTargetTriple::X86_64Linux,
            2_048usize,
        ),
        (
            "cross_link_macho64_arm64_2k_to_16k",
            ReleaseTargetTriple::Aarch64Macos,
            2_048usize,
        ),
        (
            "cross_link_pe32plus_x64_2k_to_16k",
            ReleaseTargetTriple::X86_64Windows,
            2_048usize,
        ),
        (
            "cross_link_wasm32_wasi_2k_to_16k",
            ReleaseTargetTriple::Wasm32Wasi,
            2_048usize,
        ),
    ] {
        let rep = check_scaling(
            label,
            base_n,
            3,
            |n| (0..n).map(|i| b'a' + (i % 26) as u8).collect::<Vec<u8>>(),
            |payload| {
                let res = session.link_program(triple, payload, b"", 0, "org.zedlang.bench");
                assert!(res.is_ok(), "link_program failed for {label}");
                black_box(res.map_or(0, |b| b.len()))
            },
        )?;
        assert_report(
            &rep,
            BytesExpectation::MustAllocate,
            LINEAR_WORK_CAP,
            LINEAR_WORK_CAP,
        )?;
    }
    Ok(())
}
