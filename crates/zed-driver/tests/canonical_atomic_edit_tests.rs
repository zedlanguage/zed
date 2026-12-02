//! Regression tests for canonical package sibling discovery (`pkg/../pkg/...`),
//! bounded-length temp files on 246-byte `.zed` filenames, invalid unit-path
//! error propagation, and zero-budget OOM errors in `kernel_to_word`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    EditOp, EditOptions, PackageConfig, RunConfig, compile_workspace_file, edit_file,
    hash_source_hex, kernel_to_word, run_workspace_jit,
};
use zed_kernel::Value;
use zed_num::{Int, Rat};
use zed_rt::RtContext;

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

struct ScratchDir {
    path: PathBuf,
}

impl ScratchDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_drv_canon_atomic_{tag}_{}_{}",
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self { path: dir })
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[test]
fn non_canonical_parent_traversal_updates_package_siblings() -> Result<(), Box<dyn Error>> {
    let scratch = ScratchDir::new("dotdot")?;
    let pkg = scratch.path.join("pkg");
    fs::create_dir_all(&pkg)?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;

    let base_src = "helper(x: int) -> int = x + 1;\n";
    let caller_src = "import base.{helper};\nmain() -> int = helper(41);\n";
    let base_p = pkg.join("base.zed");
    let caller_p = pkg.join("caller.zed");
    fs::write(&base_p, base_src)?;
    fs::write(&caller_p, caller_src)?;

    // Pass non-canonical `pkg/../pkg/base.zed` path to `edit_file`.
    let non_canon = pkg.join("..").join("pkg").join("base.zed");
    let out = edit_file(
        &non_canon,
        &EditOptions {
            expect_hash: hash_source_hex(base_src),
            op: EditOp::Rename {
                old: "helper".to_owned(),
                new: "inc_one".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;

    assert!(out.written);
    assert_eq!(out.file, non_canon.display().to_string());
    let updated_base = fs::read_to_string(&base_p)?;
    let updated_caller = fs::read_to_string(&caller_p)?;
    assert!(updated_base.contains("inc_one(x: int)"));
    assert!(
        updated_caller.contains("import base.{inc_one}"),
        "sibling importer missed update: {updated_caller}"
    );
    assert!(updated_caller.contains("inc_one(41)"));

    let compiled = compile_workspace_file(&caller_p, PackageConfig::default())?;
    assert!(!compiled.has_errors());
    let run = run_workspace_jit(
        &caller_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(run.canonical, "int:42");
    Ok(())
}

#[test]
fn rename_updates_246_byte_valid_sibling_filename_without_enametoolong()
-> Result<(), Box<dyn Error>> {
    let scratch = ScratchDir::new("longname")?;
    let pkg = scratch.path.join("pkg");
    fs::create_dir_all(&pkg)?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;

    let stem = format!("s{}", "a".repeat(241));
    let long_name = format!("{stem}.zed");
    assert_eq!(long_name.len(), 246);

    let base_src = "compute(v: int) -> int = v * 2;\n";
    let sib_src = "import base.{compute};\nmain() -> int = compute(21);\n";
    let base_p = pkg.join("base.zed");
    let sib_p = pkg.join(&long_name);
    fs::write(&base_p, base_src)?;
    fs::write(&sib_p, sib_src)?;

    let out = edit_file(
        &base_p,
        &EditOptions {
            expect_hash: hash_source_hex(base_src),
            op: EditOp::Rename {
                old: "compute".to_owned(),
                new: "double_val".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(out.written);

    let sib_after = fs::read_to_string(&sib_p)?;
    assert!(sib_after.contains("import base.{double_val}"));
    assert!(sib_after.contains("double_val(21)"));

    let leftovers: Vec<_> = fs::read_dir(&pkg)?
        .filter_map(Result::ok)
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.contains(".zedc-tmp-") || n.contains(".zedc-bak-"))
        .collect();
    assert!(leftovers.is_empty(), "leftover temp files: {leftovers:?}");

    let run = run_workspace_jit(
        &sib_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(run.canonical, "int:42");
    Ok(())
}

#[test]
fn package_edit_propagates_invalid_unit_path_error() -> Result<(), Box<dyn Error>> {
    let scratch = ScratchDir::new("badunit")?;
    let pkg = scratch.path.join("pkg");
    fs::create_dir_all(&pkg)?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;

    let bad_src = "f(x: int) -> int = x;\n";
    let bad_p = pkg.join("bad-unit.zed");
    fs::write(&bad_p, bad_src)?;

    let err = edit_file(
        &bad_p,
        &EditOptions {
            expect_hash: hash_source_hex(bad_src),
            op: EditOp::Rename {
                old: "f".to_owned(),
                new: "g".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    );
    assert!(err.is_err(), "expected invalid unit filename error");
    assert_eq!(fs::read_to_string(&bad_p)?, bad_src);
    Ok(())
}

#[test]
fn kernel_to_word_reports_oom_error_for_bigint_and_rat_without_leaks() -> Result<(), Box<dyn Error>>
{
    let mut oom = RtContext::with_limits(64, 0);
    let big = Value::Int(Int::from(i128::from(i64::MAX) + 1));
    let rat = Value::Rat(Rat::new(Int::from(7), Int::from(3))?);

    assert!(kernel_to_word(&mut oom, &big).is_err());
    assert!(kernel_to_word(&mut oom, &rat).is_err());
    assert_eq!(oom.heap.live_objects(), 0);
    Ok(())
}
