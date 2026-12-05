//! `O(n log n)` 1x-vs-8x scaling tests for `R2-03` multi-unit linking and
//! lossless `@hash` pin splicing in `zed-driver`, measuring both retired CPU
//! instructions and allocated heap bytes via `zed-benchkit`.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling_allocating,
};
use zed_driver::{
    CompileConfig, LoadedWorkspace, PackageConfig, compile_source, link_workspace_to_source,
    load_workspace_from_file, pin_workspace, splice_inline_hash_pins,
};
use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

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

fn bench_splice_inline_hash_pins() -> Result<(), BenchError> {
    let report = check_scaling_allocating(
        "zed_driver_r2_splice_inline_hash_pins",
        256,
        3,
        |n| {
            let mut src = String::with_capacity(n * 32);
            let mut hashes = BTreeMap::new();
            for i in 0..n {
                let key = format!("pkg.u{i:04}");
                let _ = writeln!(src, "import {key};");
                hashes.insert(key.clone(), Hasher::hash_str(Domain::Module, &key));
            }
            let _ = writeln!(src, "main() -> int = 0;");
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            (src, interner, parsed, hashes)
        },
        |(src, interner, parsed, hashes)| {
            let (out, count) = splice_inline_hash_pins(
                src,
                &parsed.arena,
                &parsed.top_decls,
                interner,
                hashes,
                false,
            );
            assert_eq!(count, hashes.len());
            out
        },
    )?;
    assert_scaling(&report);
    Ok(())
}

static SCALING_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn build_multi_unit_workspace(n: usize) -> Option<LoadedWorkspace> {
    let seq = SCALING_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let root: PathBuf = std::env::temp_dir().join(format!(
        "zed-r2-scale-link-{n}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&root);
    assert!(fs::create_dir_all(&root).is_ok());
    assert!(fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n").is_ok());

    let mut main_src = String::with_capacity(n * 48);
    for i in 0..n {
        let unit_src = format!("local c = {i};\nf{i}(x: int) -> int = x + c;\n");
        assert!(fs::write(root.join(format!("u{i}.zed")), unit_src).is_ok());
        let _ = writeln!(main_src, "import u{i}.{{f{i}}};");
    }
    let _ = writeln!(main_src, "main() -> int = {{");
    for i in 0..n {
        if i == 0 {
            let _ = writeln!(main_src, "    local a0 = f0(0);");
        } else {
            let _ = writeln!(main_src, "    local _a{i} = f{i}({i});");
        }
    }
    let _ = writeln!(main_src, "    a0\n}};");
    let main_path = root.join("main.zed");
    assert!(fs::write(&main_path, main_src).is_ok());

    let loaded = load_workspace_from_file(&main_path, &PackageConfig::default()).ok();
    let _ = fs::remove_dir_all(&root);
    assert!(loaded.as_ref().is_some_and(|w| !w.has_errors()));
    loaded
}

fn bench_link_workspace_to_source() -> Result<(), BenchError> {
    let pre = build_multi_unit_workspace(4)
        .as_ref()
        .map(link_workspace_to_source)
        .unwrap_or_default();
    assert!(!pre.is_empty());

    let report = check_scaling_allocating(
        "zed_driver_r2_link_workspace_to_source",
        48,
        3,
        build_multi_unit_workspace,
        |loaded| loaded.as_ref().map(link_workspace_to_source),
    )?;
    assert_scaling(&report);
    Ok(())
}

struct ScaleTmpDir(PathBuf);

impl Drop for ScaleTmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn setup_pinned_workspace(n: usize) -> (ScaleTmpDir, PathBuf) {
    let seq = SCALING_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let root = std::env::temp_dir().join(format!(
        "zed-r2-scale-pins-{n}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&root);
    assert!(fs::create_dir_all(&root).is_ok());
    assert!(fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n").is_ok());

    let mut main_src = String::with_capacity(n * 32);
    for i in 0..n {
        let unit_src = format!("f{i}(x: int) -> int = x + {i};\n");
        assert!(fs::write(root.join(format!("m{i}.zed")), unit_src).is_ok());
        let _ = writeln!(main_src, "import m{i};");
    }
    let _ = writeln!(main_src, "main() -> int = m0.f0(1);");
    let main_path = root.join("main.zed");
    assert!(fs::write(&main_path, main_src).is_ok());
    let rep = pin_workspace(&main_path, false, false);
    assert!(rep.is_ok());
    (ScaleTmpDir(root), main_path)
}

fn bench_strict_pin_verification() -> Result<(), BenchError> {
    let (_pre_g, pre_main) = setup_pinned_workspace(4);
    let pre_ws = load_workspace_from_file(
        &pre_main,
        &PackageConfig {
            verify_pins: true,
            ..PackageConfig::default()
        },
    );
    assert!(pre_ws.as_ref().is_ok_and(|loaded| !loaded.has_errors()));

    let report = check_scaling_allocating(
        "zed_driver_r2_strict_pin_verify",
        48,
        3,
        setup_pinned_workspace,
        |(_guard, main_path)| {
            load_workspace_from_file(
                main_path,
                &PackageConfig {
                    verify_pins: true,
                    ..PackageConfig::default()
                },
            )
        },
    )?;
    assert_scaling(&report);
    Ok(())
}

fn bench_prelude_link_and_compile() -> Result<(), BenchError> {
    let pre_src = "fn_0(x: int) -> int = clamp(x, 0, 100) + gcd(x + 12, 18) + sign(x);\nmain() -> int = fn_0(7);\n";
    let pre_u = compile_source("scale_prel.zed", pre_src, CompileConfig::default());
    assert!(
        pre_u.as_ref().is_ok_and(|u| !u.has_errors()
            && u.prelude_used
            && u.metrics().max_check_executions == 1)
    );

    // Uses n = 64 -> 512 (reducing fixed embedded prelude overhead) and returns owned CompiledUnit.
    let report = check_scaling_allocating(
        "zed_driver_r2_prelude_prepare_and_compile",
        64,
        3,
        |n| {
            let mut src = String::with_capacity(n * 96);
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "fn_{i}(x: int) -> int = clamp(x + {i}, 0, 100) + gcd(x + 12, 18) + sign(x);"
                );
            }
            let last = n.saturating_sub(1);
            let _ = writeln!(src, "main() -> int = fn_{last}(7);");
            src
        },
        |src| compile_source("scale_prel.zed", src, CompileConfig::default()),
    )?;
    assert_scaling(&report);
    Ok(())
}

fn build_ufcs_linking_workspaces(n: usize) -> (Option<LoadedWorkspace>, Option<LoadedWorkspace>) {
    let seq = SCALING_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let root1 = std::env::temp_dir().join(format!(
        "zed-r2-scale-ufcs-prel-{n}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&root1);
    assert!(fs::create_dir_all(root1.join("custom")).is_ok());
    assert!(
        fs::write(
            root1.join("zed.manifest"),
            "version = \"0.1.0\";\nprelude = \"custom.prel\";\n",
        )
        .is_ok()
    );
    assert!(
        fs::write(
            root1.join("custom/prel.zed"),
            "is_big(n: int) -> bool = n > 100;\nwrap_big(n: int) -> { is_big: bool } = { is_big: n > 50 };\n",
        )
        .is_ok()
    );
    let mut m1 = String::with_capacity(n * 110);
    for i in 0..n {
        let _ = writeln!(
            m1,
            "f{i}(x: int) -> bool = {{ local v = x.wrap_big; (x + {i}).is_big && {{ is_big: true }}.is_big && v.is_big }};"
        );
    }
    let last = n.saturating_sub(1);
    let _ = writeln!(m1, "main() -> bool = f{last}(200);");
    let main1 = root1.join("main.zed");
    assert!(fs::write(&main1, m1).is_ok());
    let ws1 = load_workspace_from_file(&main1, &PackageConfig::default()).ok();
    let _ = fs::remove_dir_all(&root1);
    assert!(ws1.as_ref().is_some_and(|w| !w.has_errors()));

    let root2 = std::env::temp_dir().join(format!(
        "zed-r2-scale-ufcs-shadow-{n}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&root2);
    assert!(fs::create_dir_all(&root2).is_ok());
    assert!(fs::write(root2.join("zed.manifest"), "version = \"0.1.0\";\n").is_ok());
    let mut h2 = String::with_capacity(n * 80);
    for i in 0..n {
        let _ = writeln!(
            h2,
            "h{i}(x: int) -> bool = (x + {i}).is_even && {{ is_even: true }}.is_even;"
        );
    }
    assert!(fs::write(root2.join("helper.zed"), h2).is_ok());
    let main2 = root2.join("main.zed");
    assert!(
        fs::write(
            &main2,
            format!("import helper.{{h{last}}};\nis_even = true;\nmain() -> bool = is_even && h{last}(42);\n")
        )
        .is_ok()
    );
    let ws2 = load_workspace_from_file(&main2, &PackageConfig::default()).ok();
    let _ = fs::remove_dir_all(&root2);
    assert!(ws2.as_ref().is_some_and(|w| !w.has_errors()));
    (ws1, ws2)
}

fn bench_multi_unit_zero_arg_ufcs_linking() -> Result<(), BenchError> {
    let (p1, p2) = build_ufcs_linking_workspaces(4);
    let l1 = p1
        .as_ref()
        .map(link_workspace_to_source)
        .unwrap_or_default();
    let l2 = p2
        .as_ref()
        .map(link_workspace_to_source)
        .unwrap_or_default();
    assert!(l1.contains(".__zed_u") && l1.contains(".is_big"));
    assert!(l2.contains(".__zed_prel_is_even") && l2.contains(".is_even"));

    let report = check_scaling_allocating(
        "zed_driver_r2_multi_unit_zero_arg_ufcs",
        256,
        3,
        build_ufcs_linking_workspaces,
        |(ws1, ws2)| {
            (
                ws1.as_ref().map(link_workspace_to_source),
                ws2.as_ref().map(link_workspace_to_source),
            )
        },
    )?;
    assert_scaling(&report);
    Ok(())
}

fn build_wide_top_methods_x_sibling_blocks(n: usize) -> Option<LoadedWorkspace> {
    let seq = SCALING_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let root = std::env::temp_dir().join(format!(
        "zed-r2-scale-top-chain-{n}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&root);
    assert!(fs::create_dir_all(&root).is_ok());
    assert!(fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n").is_ok());

    let mut helper = String::with_capacity(n * 140 + 128);
    for i in 0..n {
        let _ = writeln!(helper, "type T{i} = #t{i};\nT{i}.m() -> int = {i};");
    }
    let _ = writeln!(helper, "run() -> int = {{");
    for i in 0..n {
        let _ = writeln!(
            helper,
            "    _ = {{ local m(flag: bool) -> int = if flag {{ 1 }} else {{ 0 }}; (#t{i}).m() + m(true) }};"
        );
    }
    let _ = writeln!(helper, "    0\n}};");
    assert!(fs::write(root.join("helper.zed"), helper).is_ok());

    let main_path = root.join("main.zed");
    assert!(fs::write(&main_path, "import helper.{run};\nmain() -> int = run();\n").is_ok());

    let loaded = load_workspace_from_file(&main_path, &PackageConfig::default()).ok();
    let _ = fs::remove_dir_all(&root);
    assert!(loaded.as_ref().is_some_and(|w| !w.has_errors()));
    loaded
}

fn bench_wide_top_methods_x_sibling_blocks() -> Result<(), BenchError> {
    let pre = build_wide_top_methods_x_sibling_blocks(4)
        .as_ref()
        .map(link_workspace_to_source)
        .unwrap_or_default();
    assert!(pre.contains("__zed_u") && pre.contains("(#t0).m()"));

    let report = check_scaling_allocating(
        "zed_driver_r2_wide_top_methods_x_sibling_blocks",
        128,
        3,
        build_wide_top_methods_x_sibling_blocks,
        |ws| ws.as_ref().map(link_workspace_to_source),
    )?;
    assert_scaling(&report);
    Ok(())
}

fn build_same_name_overloaded_exports(n: usize) -> Option<LoadedWorkspace> {
    let seq = SCALING_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let root = std::env::temp_dir().join(format!(
        "zed-r2-scale-same-name-ov-{n}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&root);
    assert!(fs::create_dir_all(&root).is_ok());
    assert!(fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n").is_ok());

    let u0_src = "\
ov(tag: #a0, x: int) -> int = x + 1;
ov(tag: #b0, x: int) -> int = x * 2;
local ov(flag: bool) -> int = if flag { 1 } else { 0 };
use_ov0(x: int) -> int = ov(#a0, x) + ov(#b0, x) + ov(true);
";
    assert!(fs::write(root.join("u0.zed"), u0_src).is_ok());

    let mut main_src = String::with_capacity(n * 80 + 128);
    let _ = writeln!(main_src, "import u0;\nimport u0.{{ov}};");
    for i in 1..n {
        let ui_src = format!(
            "\
import u0.{{ov}};
ov(tag: #a{i}, x: int) -> int = x + {i};
ov(tag: #b{i}, x: int) -> int = x * 2 + {i};
local ov(flag: bool) -> int = if flag {{ {i} }} else {{ 0 }};
use_ov{i}(x: int) -> int = ov(#a0, x) + ov(#a{i}, x) + ov(#b{i}, x) + ov(true);
"
        );
        assert!(fs::write(root.join(format!("u{i}.zed")), ui_src).is_ok());
        let _ = writeln!(main_src, "import u{i};");
    }
    let _ = writeln!(main_src, "ov(tag: #entry, x: int) -> int = x + 99;");
    let _ = writeln!(main_src, "main() -> int = {{");
    let _ = writeln!(
        main_src,
        "    local acc0 = ov(#a0, 1) + ov(#entry, 2) + u0.use_ov0(3);"
    );
    for i in 1..n {
        let _ = writeln!(
            main_src,
            "    local _acc{i} = u{i}.use_ov{i}({i}) + u{i}.ov(#a{i}, {i});"
        );
    }
    let _ = writeln!(main_src, "    acc0\n}};");
    let main_path = root.join("main.zed");
    assert!(fs::write(&main_path, main_src).is_ok());

    let loaded = load_workspace_from_file(&main_path, &PackageConfig::default()).ok();
    let _ = fs::remove_dir_all(&root);
    assert!(loaded.as_ref().is_some_and(|w| !w.has_errors()));
    loaded
}

fn bench_same_name_overloaded_exports() -> Result<(), BenchError> {
    let pre = build_same_name_overloaded_exports(4)
        .as_ref()
        .map(link_workspace_to_source)
        .unwrap_or_default();
    assert!(
        pre.contains("_pub_ov") && pre.contains("_loc_ov") && pre.contains("__zed_ov0_ov"),
        "expected mangled pub/loc overloads and cross-unit shim in linked source:\n{pre}"
    );
    let pre_compiled = compile_source("same_name_ov_pre.zed", &pre, CompileConfig::default());
    assert!(pre_compiled.is_ok_and(|u| !u.has_errors()));

    let report = check_scaling_allocating(
        "zed_driver_r2_same_name_overloaded_exports",
        48,
        3,
        build_same_name_overloaded_exports,
        |ws| ws.as_ref().map(link_workspace_to_source),
    )?;
    assert_scaling(&report);
    Ok(())
}

#[test]
fn zed_driver_r2_scaling_suite() -> Result<(), BenchError> {
    bench_splice_inline_hash_pins()?;
    bench_link_workspace_to_source()?;
    bench_strict_pin_verification()?;
    bench_prelude_link_and_compile()?;
    bench_multi_unit_zero_arg_ufcs_linking()?;
    bench_wide_top_methods_x_sibling_blocks()?;
    bench_same_name_overloaded_exports()?;

    let neg = check_scaling_allocating(
        "zed_driver_r2_quadratic_negative_control",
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
