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
    ScalingReport, check_scaling_allocating,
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
            let _ = writeln!(main_src, "    a0 = f0(0);");
        } else {
            let _ = writeln!(main_src, "    _a{i} = f{i}({i});");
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
    let report = check_scaling_allocating(
        "zed_driver_r2_link_workspace_to_source",
        48,
        3,
        build_multi_unit_workspace,
        |loaded| {
            assert!(loaded.is_some());
            if let Some(ws) = loaded {
                let linked = link_workspace_to_source(ws);
                assert!(!linked.is_empty());
                linked.len()
            } else {
                0
            }
        },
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
    let report = check_scaling_allocating(
        "zed_driver_r2_strict_pin_verify",
        48,
        3,
        setup_pinned_workspace,
        |(_guard, main_path)| {
            let ws = load_workspace_from_file(
                main_path,
                &PackageConfig {
                    verify_pins: true,
                    ..PackageConfig::default()
                },
            );
            assert!(ws.is_ok());
            if let Ok(loaded) = ws {
                assert!(!loaded.has_errors());
                loaded.units.len()
            } else {
                0
            }
        },
    )?;
    assert_scaling(&report);
    Ok(())
}

fn bench_prelude_link_and_compile() -> Result<(), BenchError> {
    // Uses n = 48 -> 384 (reducing fixed embedded prelude overhead) and calls
    // `compile_source` directly without a redundant `prepare_source_with_prelude` call.
    let report = check_scaling_allocating(
        "zed_driver_r2_prelude_prepare_and_compile",
        48,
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
        |src| {
            let unit = compile_source("scale_prel.zed", src, CompileConfig::default());
            assert!(unit.is_ok());
            if let Ok(u) = unit {
                assert!(!u.has_errors());
                assert!(u.prelude_used);
                assert_eq!(u.metrics().max_check_executions, 1);
                u.metrics().pruned_nodes
            } else {
                0
            }
        },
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
            "f{i}(x: int) -> bool = {{ v = x.wrap_big; (x + {i}).is_big && {{ is_big: true }}.is_big && v.is_big }};"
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
    let report = check_scaling_allocating(
        "zed_driver_r2_multi_unit_zero_arg_ufcs",
        32,
        3,
        build_ufcs_linking_workspaces,
        |(ws1, ws2)| {
            assert!(ws1.is_some() && ws2.is_some());
            if let (Some(w1), Some(w2)) = (ws1, ws2) {
                let l1 = link_workspace_to_source(w1);
                let l2 = link_workspace_to_source(w2);
                assert!(l1.contains(".__zed_u") && l1.contains(".is_big"));
                assert!(l2.contains(".__zed_prel_is_even") && l2.contains(".is_even"));
                (l1.len(), l2.len())
            } else {
                (0, 0)
            }
        },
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
    Ok(())
}
