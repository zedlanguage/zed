//! `O(n log n)` 1x-vs-8x scaling tests for `R2-03` multi-unit linking and
//! lossless `@hash` pin splicing in `zed-driver`, measuring both retired CPU
//! instructions and allocated heap bytes via `zed-benchkit`.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, check_scaling,
};
use zed_driver::{
    LoadedWorkspace, PackageConfig, link_workspace_to_source, load_workspace_from_file,
    pin_workspace, splice_inline_hash_pins,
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
    let report = check_scaling(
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
            black_box(out);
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
        let _ = writeln!(main_src, "    a{i} = f{i}({i});");
    }
    let _ = writeln!(main_src, "    a0\n}};");
    let main_path = root.join("main.zed");
    assert!(fs::write(&main_path, main_src).is_ok());

    let ws = load_workspace_from_file(&main_path, &PackageConfig::default()).ok();
    let _ = fs::remove_dir_all(&root);
    if let Some(ref loaded) = ws {
        assert!(!loaded.has_errors());
    }
    assert!(ws.is_some());
    ws
}

fn bench_link_workspace_to_source() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_driver_r2_link_workspace_to_source",
        16,
        3,
        build_multi_unit_workspace,
        |ws| {
            if let Some(loaded) = ws {
                let linked = link_workspace_to_source(loaded);
                assert!(!linked.is_empty());
                black_box(linked);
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
    let report = check_scaling(
        "zed_driver_r2_strict_pin_verify",
        16,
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
                black_box(loaded.units.len());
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
    Ok(())
}
