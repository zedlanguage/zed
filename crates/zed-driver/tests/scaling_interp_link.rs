//! `O(n log n)` hardware-PMU `1x -> 8x` scaling benchmarks for multi-unit
//! `Expr::StringInterp` type-alias resolution and diamond-alias memoization
//! in `zed-driver`, measuring both retired CPU instructions and allocated heap
//! bytes via `zed-benchkit`, plus an explicit quadratic negative control.

#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, check_scaling_allocating,
};
use zed_driver::{
    LoadedWorkspace, PackageConfig, link_workspace_to_source, load_workspace_from_file,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn assert_scaling(report: &ScalingReport) {
    println!(
        "{}: metric={:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} CountingAllocator must observe heap allocations: {report:?}",
        report.name
    );
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work scaling exceeded preferred {:.1}x: {:.2}x ({:?}: {} -> {})",
        report.name,
        PREFERRED_RATIO,
        report.work_ratio,
        report.metric,
        report.work_small,
        report.work_large
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} byte scaling exceeded preferred {:.1}x: {:.2}x ({} -> {})",
            report.name,
            PREFERRED_RATIO,
            br,
            report.bytes_small,
            report.bytes_large
        );
    }
}

fn build_alias_interp_workspace(n: usize, diamond: bool) -> Option<LoadedWorkspace> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let root: PathBuf = std::env::temp_dir().join(format!(
        "zed_scale_interp_{}_{n}_{}_{seq}",
        if diamond { "dia" } else { "chain" },
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&root);
    assert!(fs::create_dir_all(&root).is_ok());
    assert!(fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n").is_ok());

    let mut helper = String::with_capacity(n * 32 + 512);
    let _ = writeln!(helper, "type T0 = Utf8String;");
    for i in 1..n {
        if diamond {
            let _ = writeln!(helper, "type T{i} = T{} | T{};", i - 1, i - 1);
        } else {
            let _ = writeln!(helper, "type T{i} = T{};", i - 1);
        }
    }
    let last = n - 1;
    let _ = writeln!(
        helper,
        "local Utf8String(s: T{last}) -> Utf8String = s ++ \"!\";"
    );
    for k in 0..8 {
        let _ = writeln!(
            helper,
            "f{k}(s: Utf8String) -> Utf8String = \"p{k}=${{s}}\";"
        );
    }
    assert!(fs::write(root.join("helper.zed"), helper).is_ok());

    let main_p = root.join("main.zed");
    let main_src = concat!(
        "import helper.{f0, f1, f2, f3, f4, f5, f6, f7};\n",
        "main() -> Utf8String = f0(\"a\") ++ f1(\"b\") ++ f2(\"c\") ++ f3(\"d\") ++ f4(\"e\") ++ f5(\"f\") ++ f6(\"g\") ++ f7(\"h\");\n",
    );
    assert!(fs::write(&main_p, main_src).is_ok());

    let loaded = load_workspace_from_file(&main_p, &PackageConfig::default()).ok();
    let _ = fs::remove_dir_all(&root);
    assert!(loaded.as_ref().is_some_and(|w| !w.has_errors()));
    loaded
}

#[test]
fn interp_alias_chain_and_diamond_linking_scale_linearly_1x_to_8x() -> Result<(), BenchError> {
    let chain_report = check_scaling_allocating(
        "zed_driver_interp_alias_chain_128_to_1024",
        128,
        3,
        |n| build_alias_interp_workspace(n, false),
        |loaded| {
            assert!(loaded.is_some());
            if let Some(ws) = loaded {
                let linked = link_workspace_to_source(ws);
                assert!(
                    !linked.contains("(__zed_s: Utf8String) -> Utf8String = __zed_s;"),
                    "exact chained alias overload must suppress duplicate identity shim"
                );
                linked.len()
            } else {
                0
            }
        },
    )?;
    assert_scaling(&chain_report);

    let diamond_report = check_scaling_allocating(
        "zed_driver_interp_alias_diamond_64_to_512",
        64,
        3,
        |n| build_alias_interp_workspace(n, true),
        |loaded| {
            assert!(loaded.is_some());
            if let Some(ws) = loaded {
                let linked = link_workspace_to_source(ws);
                assert!(
                    !linked.contains("(__zed_s: Utf8String) -> Utf8String = __zed_s;"),
                    "exact diamond alias overload must suppress duplicate identity shim"
                );
                linked.len()
            } else {
                0
            }
        },
    )?;
    assert_scaling(&diamond_report);

    // Explicit quadratic negative control: verifies the PMU harness rejects O(n^2) work.
    let neg = check_scaling_allocating(
        "zed_driver_interp_link_quadratic_negative_control",
        64,
        3,
        |n| (0..n).map(|i| i as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            let mut scratch = Vec::with_capacity(xs.len());
            for &a in xs {
                let mut sum = 0u64;
                for &b in xs {
                    sum = sum.wrapping_add(a.wrapping_mul(b ^ 0x9E37_79B9));
                }
                scratch.push(sum);
                acc = acc.wrapping_add(sum);
            }
            (acc, scratch.len())
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must be rejected by PMU harness, got {neg:?}"
    );
    Ok(())
}
