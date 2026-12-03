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
    ScalingReport, WorkExpectation, check_scaling_allocating,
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
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work ratio {:.2}x fell below linear minimum 4.0x: {report:?}",
        report.name,
        report.work_ratio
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
    let _ = writeln!(helper, "type T0 = Never;");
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
        "local Utf8String(_n: T{last}) -> Utf8String = \"bot\";"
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
    assert!(loaded.as_ref().is_some_and(|ws| !ws.has_errors()));
    loaded
}

fn build_n_clients_shared_helper_workspace(n: usize) -> Option<LoadedWorkspace> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let root: PathBuf = std::env::temp_dir().join(format!(
        "zed_scale_interp_clients_{n}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&root);
    assert!(fs::create_dir_all(&root).is_ok());
    assert!(fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n").is_ok());

    let mut helper = String::with_capacity(n * 24 + 256);
    for i in 0..n {
        let _ = writeln!(helper, "type Pad_{i} = int;");
    }
    let _ = writeln!(helper, "type BotAlias = Never;");
    let _ = writeln!(helper, "Utf8String(_n: BotAlias) -> Utf8String = \"bot\";");
    assert!(fs::write(root.join("helper.zed"), helper).is_ok());

    let mut main_src = String::with_capacity(n * 48 + 128);
    for i in 0..n {
        let csrc = format!(
            "import helper.{{Utf8String}};\nc{i}(s: Utf8String) -> Utf8String = \"c{i}=${{s}}\";\n"
        );
        assert!(fs::write(root.join(format!("u{i}.zed")), csrc).is_ok());
        let _ = writeln!(main_src, "import u{i}.{{c{i}}};");
    }
    let _ = writeln!(main_src, "main() -> Utf8String = {{");
    for i in 0..n {
        let _ = writeln!(main_src, "    _r{i} = c{i}(\"x\");");
    }
    let _ = writeln!(main_src, "    c0(\"ok\")\n}};");
    let main_p = root.join("main.zed");
    assert!(fs::write(&main_p, main_src).is_ok());

    let loaded = load_workspace_from_file(&main_p, &PackageConfig::default()).ok();
    let _ = fs::remove_dir_all(&root);
    assert!(loaded.as_ref().is_some_and(|ws| !ws.has_errors()));
    loaded
}

fn build_wide_k_convs_x_k_holes_workspace(k: usize) -> Option<LoadedWorkspace> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let root: PathBuf = std::env::temp_dir().join(format!(
        "zed_scale_interp_kconvs_{k}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&root);
    assert!(fs::create_dir_all(&root).is_ok());
    assert!(fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n").is_ok());

    let mut helper = String::with_capacity(k * 96 + 256);
    for i in 0..k {
        let _ = writeln!(
            helper,
            "local Utf8String(_t: #t{i}) -> Utf8String = \"v{i}\";"
        );
    }
    let _ = writeln!(helper, "run() -> Utf8String = {{");
    for i in 0..k {
        let _ = writeln!(helper, "    _h{i} = \"p{i}=${{#t{i}}}\";");
    }
    let _ = writeln!(helper, "    \"done\"\n}};");
    assert!(fs::write(root.join("helper.zed"), helper).is_ok());

    let main_p = root.join("main.zed");
    assert!(
        fs::write(
            &main_p,
            "import helper.{run};\nmain() -> Utf8String = run();\n"
        )
        .is_ok()
    );
    let loaded = load_workspace_from_file(&main_p, &PackageConfig::default()).ok();
    let _ = fs::remove_dir_all(&root);
    assert!(loaded.as_ref().is_some_and(|ws| !ws.has_errors()));
    loaded
}

#[test]
fn interp_alias_chain_and_diamond_linking_scale_linearly_1x_to_8x() -> Result<(), BenchError> {
    // Pre-verify semantic invariants OUTSIDE timed closures so zero assertion/drop noise leaks into PMU.
    let pre_chain = build_alias_interp_workspace(8, false)
        .as_ref()
        .map(link_workspace_to_source)
        .unwrap_or_default();
    assert!(
        !pre_chain.is_empty() && !pre_chain.contains("(__zed_n: #__zed_bot & !#__zed_bot)"),
        "exact chained Never alias must suppress synthesized bottom overload"
    );
    let pre_dia = build_alias_interp_workspace(8, true)
        .as_ref()
        .map(link_workspace_to_source)
        .unwrap_or_default();
    assert!(
        !pre_dia.is_empty() && !pre_dia.contains("(__zed_n: #__zed_bot & !#__zed_bot)"),
        "exact diamond Never alias must suppress synthesized bottom overload"
    );
    let pre_clients = build_n_clients_shared_helper_workspace(4)
        .as_ref()
        .map(link_workspace_to_source)
        .unwrap_or_default();
    assert!(
        !pre_clients.is_empty() && !pre_clients.contains("(__zed_n: #__zed_bot & !#__zed_bot)")
    );
    let pre_k = build_wide_k_convs_x_k_holes_workspace(4)
        .as_ref()
        .map(link_workspace_to_source)
        .unwrap_or_default();
    assert!(pre_k.contains("(__zed_n: #__zed_bot & !#__zed_bot)"));

    let chain_report = check_scaling_allocating(
        "zed_driver_interp_alias_chain_512_to_4096",
        512,
        3,
        |n| build_alias_interp_workspace(n, false),
        |ws| ws.as_ref().map(link_workspace_to_source),
    )?;
    assert_scaling(&chain_report);

    let diamond_report = check_scaling_allocating(
        "zed_driver_interp_alias_diamond_256_to_2048",
        256,
        3,
        |n| build_alias_interp_workspace(n, true),
        |ws| ws.as_ref().map(link_workspace_to_source),
    )?;
    assert_scaling(&diamond_report);

    let clients_report = check_scaling_allocating(
        "zed_driver_interp_n_clients_shared_helper_64_to_512",
        64,
        3,
        build_n_clients_shared_helper_workspace,
        |ws| ws.as_ref().map(link_workspace_to_source),
    )?;
    assert_scaling(&clients_report);

    let wide_k_report = check_scaling_allocating(
        "zed_driver_interp_wide_k_convs_x_k_holes_128_to_1024",
        128,
        3,
        build_wide_k_convs_x_k_holes_workspace,
        |ws| ws.as_ref().map(link_workspace_to_source),
    )?;
    assert_scaling(&wide_k_report);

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
            (acc, scratch)
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must be rejected by PMU harness, got {neg:?}"
    );
    Ok(())
}
