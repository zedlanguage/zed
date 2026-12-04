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

#[cfg(unix)]
#[test]
fn symlinked_module_alias_updates_importers_when_editing_alias_or_target()
-> Result<(), Box<dyn Error>> {
    use std::os::unix::fs::symlink;

    let scratch = ScratchDir::new("symlink_alias")?;
    let pkg = scratch.path.join("pkg");
    fs::create_dir_all(&pkg)?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;

    let base_src = "helper(x: int) -> int = x + 10;\n";
    let main_src = "import alias.{helper};\nmain() -> int = helper(32);\n";
    let base_p = pkg.join("base.zed");
    let alias_p = pkg.join("alias.zed");
    let main_p = pkg.join("main.zed");
    fs::write(&base_p, base_src)?;
    symlink(&base_p, &alias_p)?;
    fs::write(&main_p, main_src)?;

    // 1. Editing through the symlink path `alias.zed` preserves `alias` and updates `main.zed`.
    let out1 = edit_file(
        &alias_p,
        &EditOptions {
            expect_hash: hash_source_hex(base_src),
            op: EditOp::Rename {
                old: "helper".to_owned(),
                new: "add_ten".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(out1.written);
    let main_after_1 = fs::read_to_string(&main_p)?;
    assert!(
        main_after_1.contains("import alias.{add_ten}"),
        "sibling importing symlink alias missed update: {main_after_1}"
    );
    assert!(main_after_1.contains("add_ten(32)"));
    let run1 = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(run1.canonical, "int:42");

    // 2. Editing the canonical target `base.zed` directly ALSO discovers `alias.zed` and updates `main.zed`.
    let base_mid = fs::read_to_string(&base_p)?;
    let out2 = edit_file(
        &base_p,
        &EditOptions {
            expect_hash: hash_source_hex(&base_mid),
            op: EditOp::Rename {
                old: "add_ten".to_owned(),
                new: "plus_ten".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(out2.written);
    let main_after_2 = fs::read_to_string(&main_p)?;
    assert!(
        main_after_2.contains("import alias.{plus_ten}"),
        "editing base.zed missed symlink-alias importer: {main_after_2}"
    );
    assert!(main_after_2.contains("plus_ten(32)"));
    let run2 = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(run2.canonical, "int:42");

    // 3. In-package symlink whose canonical target has a non-unit filename still updates importers.
    let ext_p = pkg.join("ext-target.zed");
    let ext_src = "ext_fn(x: int) -> int = x * 3;\n";
    let ext_link = pkg.join("ext_alias.zed");
    let ext_main = pkg.join("ext_main.zed");
    fs::write(&ext_p, ext_src)?;
    symlink(&ext_p, &ext_link)?;
    fs::write(
        &ext_main,
        "import ext_alias.{ext_fn};\nmain() -> int = ext_fn(14);\n",
    )?;
    let out3 = edit_file(
        &ext_link,
        &EditOptions {
            expect_hash: hash_source_hex(ext_src),
            op: EditOp::Rename {
                old: "ext_fn".to_owned(),
                new: "triple_it".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(out3.written);
    let ext_main_after = fs::read_to_string(&ext_main)?;
    assert!(ext_main_after.contains("import ext_alias.{triple_it}"));
    let run3 = run_workspace_jit(
        &ext_main,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(run3.canonical, "int:42");

    // 4. Sibling importing BOTH `alias` and `base` receives cumulative edits (no clobber)
    // for both `--rename` and `--add-param`, and symlink to non-`.zed` target also updates.
    let dual_main = pkg.join("dual_main.zed");
    fs::write(
        &dual_main,
        concat!(
            "import alias;\n",
            "import base.{plus_ten};\n",
            "main() -> int = alias.plus_ten(11) + plus_ten(11);\n",
        ),
    )?;
    let base_cur = fs::read_to_string(&base_p)?;
    let out4 = edit_file(
        &alias_p,
        &EditOptions {
            expect_hash: hash_source_hex(&base_cur),
            op: EditOp::Rename {
                old: "plus_ten".to_owned(),
                new: "bump_ten".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(out4.written);
    let dual_after_ren = fs::read_to_string(&dual_main)?;
    assert!(
        dual_after_ren.contains("alias.bump_ten(11)")
            && dual_after_ren.contains("import base.{bump_ten}")
            && dual_after_ren.contains("+ bump_ten(11)"),
        "dual-alias rename clobbered sibling edits: {dual_after_ren}"
    );
    let run4 = run_workspace_jit(
        &dual_main,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(run4.canonical, "int:42");

    let base_cur2 = fs::read_to_string(&base_p)?;
    let out5 = edit_file(
        &base_p,
        &EditOptions {
            expect_hash: hash_source_hex(&base_cur2),
            op: EditOp::AddParam {
                func: "bump_ten".to_owned(),
                param_name: "extra".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "0".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(out5.written);
    let dual_after_add = fs::read_to_string(&dual_main)?;
    assert!(
        dual_after_add.contains("alias.bump_ten(11, 0)")
            && dual_after_add.contains("+ bump_ten(11, 0)"),
        "dual-alias add-param clobbered sibling edits: {dual_after_add}"
    );
    let run5 = run_workspace_jit(
        &dual_main,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(run5.canonical, "int:42");

    // 5. `.zed` symlink pointing to a non-`.zed` target file still triggers sibling updates.
    let raw_target = pkg.join("raw_impl.txt");
    let raw_alias = pkg.join("raw_alias.zed");
    let raw_main = pkg.join("raw_main.zed");
    let raw_src = "raw_fn(x: int) -> int = x + 2;\n";
    fs::write(&raw_target, raw_src)?;
    symlink(&raw_target, &raw_alias)?;
    fs::write(
        &raw_main,
        "import raw_alias.{raw_fn};\nmain() -> int = raw_fn(40);\n",
    )?;
    let out6 = edit_file(
        &raw_alias,
        &EditOptions {
            expect_hash: hash_source_hex(raw_src),
            op: EditOp::Rename {
                old: "raw_fn".to_owned(),
                new: "add_two".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(out6.written);
    let raw_main_after = fs::read_to_string(&raw_main)?;
    assert!(
        raw_main_after.contains("import raw_alias.{add_two}")
            && raw_main_after.contains("add_two(40)"),
        "non-.zed symlink target missed sibling update: {raw_main_after}"
    );
    let run6 = run_workspace_jit(
        &raw_main,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(run6.canonical, "int:42");

    // 6. Directory symlink alias (`aliasdir -> real`) + symlink loop (`loopdir -> pkg`)
    // AND unrelated in-package symlink pointing outside the package root (R4-B10 / #7 / R4-N5).
    let real_dir = pkg.join("real");
    fs::create_dir_all(&real_dir)?;
    let real_base = real_dir.join("mod_base.zed");
    let real_src = "helper(x: int) -> int = x + 5;\n";
    fs::write(&real_base, real_src)?;
    let alias_dir = pkg.join("aliasdir");
    symlink(&real_dir, &alias_dir)?;
    let loop_dir = pkg.join("loopdir");
    symlink(&pkg, &loop_dir)?;

    let out_pkg_file = scratch.path.join("outside_unrelated.zed");
    let out_pkg_src = "unrelated() -> int = 99;\n";
    fs::write(&out_pkg_file, out_pkg_src)?;
    symlink(&out_pkg_file, pkg.join("outside_link.zed"))?;
    let out_pkg_dir = scratch.path.join("outside_dir");
    fs::create_dir_all(&out_pkg_dir)?;
    fs::write(out_pkg_dir.join("ext.zed"), "ext() -> int = 1;\n")?;
    symlink(&out_pkg_dir, pkg.join("outside_dir_link"))?;

    let dir_main = pkg.join("dir_main.zed");
    fs::write(
        &dir_main,
        concat!(
            "import aliasdir.mod_base.{helper};\n",
            "main() -> int = helper(37);\n",
        ),
    )?;
    let out7 = edit_file(
        &real_base,
        &EditOptions {
            expect_hash: hash_source_hex(real_src),
            op: EditOp::Rename {
                old: "helper".to_owned(),
                new: "add_five".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(out7.written);
    let dir_main_after = fs::read_to_string(&dir_main)?;
    assert!(
        dir_main_after.contains("import aliasdir.mod_base.{add_five}")
            && dir_main_after.contains("add_five(37)"),
        "directory-symlink alias missed sibling update: {dir_main_after}"
    );
    assert_eq!(fs::read_to_string(&out_pkg_file)?, out_pkg_src);
    let run7 = run_workspace_jit(
        &dir_main,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(run7.canonical, "int:42");
    Ok(())
}

#[cfg(unix)]
#[test]
fn nested_subpackage_symlinks_excluded_and_unreadable_subdir_aborts_edit()
-> Result<(), Box<dyn Error>> {
    use std::os::unix::fs::{PermissionsExt as _, symlink};

    let scratch = ScratchDir::new("subpkg_and_eperm")?;
    let pkg = scratch.path.join("pkg");
    let sub_src = pkg.join("sub").join("src");
    fs::create_dir_all(&sub_src)?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        pkg.join("sub").join("zed.manifest"),
        "version = \"0.1.0\";\n",
    )?;

    let base_src = "helper(x: int) -> int = x + 1;\n";
    let caller_src = "import base.{helper};\nmain() -> int = helper(41);\n";
    let inner_src = "import base.{helper};\ninner_main() -> int = helper(9);\n";
    let base_p = pkg.join("base.zed");
    let caller_p = pkg.join("caller.zed");
    let inner_p = sub_src.join("inner.zed");
    fs::write(&base_p, base_src)?;
    fs::write(&caller_p, caller_src)?;
    fs::write(&inner_p, inner_src)?;

    // Symlinks from parent package pointing inside a nested sub-package's subdirectory/file.
    symlink(&sub_src, pkg.join("link_sub_src"))?;
    symlink(&inner_p, pkg.join("link_inner.zed"))?;

    let out = edit_file(
        &base_p,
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
    assert!(fs::read_to_string(&caller_p)?.contains("inc_one(41)"));
    assert_eq!(
        fs::read_to_string(&inner_p)?,
        inner_src,
        "nested sub-package file must never be edited via symlink"
    );

    // An unreadable subdirectory in the owning package must fail the edit rather than
    // silently skipping hidden sibling callers and publishing a partial broken rename.
    let blocked = pkg.join("blocked");
    fs::create_dir_all(&blocked)?;
    let hidden_p = blocked.join("hidden.zed");
    let hidden_src = "import base.{inc_one};\nmain() -> int = inc_one(1);\n";
    fs::write(&hidden_p, hidden_src)?;
    let base_before = fs::read_to_string(&base_p)?;
    let caller_before = fs::read_to_string(&caller_p)?;
    fs::set_permissions(&blocked, fs::Permissions::from_mode(0o000))?;
    let enforced = fs::read_dir(&blocked).is_err();
    let blocked_res = edit_file(
        &base_p,
        &EditOptions {
            expect_hash: hash_source_hex(&base_before),
            op: EditOp::Rename {
                old: "inc_one".to_owned(),
                new: "inc_two".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    );
    fs::set_permissions(&blocked, fs::Permissions::from_mode(0o755))?;
    if enforced {
        assert!(
            blocked_res.is_err(),
            "unreadable in-package directory must abort package edit cleanly"
        );
        assert_eq!(fs::read_to_string(&base_p)?, base_before);
        assert_eq!(fs::read_to_string(&caller_p)?, caller_before);
    }
    Ok(())
}

#[cfg(unix)]
#[test]
fn unreadable_sibling_file_and_non_searchable_subdir_abort_edit_cleanly()
-> Result<(), Box<dyn Error>> {
    use std::os::unix::fs::{PermissionsExt as _, symlink};
    use zed_driver::DriverError;

    let scratch = ScratchDir::new("eperm_sib_and_noexec")?;
    let pkg = scratch.path.join("pkg");
    fs::create_dir_all(&pkg)?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;

    let base_src = "helper(x: int) -> int = x + 1;\n";
    let caller_src = "import base.{helper};\nmain() -> int = helper(41);\n";
    let base_p = pkg.join("base.zed");
    let caller_p = pkg.join("caller.zed");
    fs::write(&base_p, base_src)?;
    fs::write(&caller_p, caller_src)?;

    // Dangling symlink in the package is skipped cleanly without aborting valid edits.
    symlink(pkg.join("does_not_exist.zed"), pkg.join("dangling.zed"))?;

    // 1. `0o000` unreadable sibling `.zed` file must propagate `DriverError::Io` and leave `base.zed` untouched.
    //    Check OS enforcement BEFORE running `edit_file` so root/`CAP_DAC_OVERRIDE` never mutates `base.zed`.
    fs::set_permissions(&caller_p, fs::Permissions::from_mode(0o000))?;
    let file_enforced = fs::read_to_string(&caller_p).is_err();
    if file_enforced {
        let res_file = edit_file(
            &base_p,
            &EditOptions {
                expect_hash: hash_source_hex(base_src),
                op: EditOp::Rename {
                    old: "helper".to_owned(),
                    new: "inc_one".to_owned(),
                },
                dry_run: false,
                force: false,
            },
        );
        fs::set_permissions(&caller_p, fs::Permissions::from_mode(0o644))?;
        assert!(
            matches!(res_file, Err(DriverError::Io(_))),
            "expected DriverError::Io on 0o000 sibling file, got {res_file:?}"
        );
        assert_eq!(fs::read_to_string(&base_p)?, base_src);
        assert_eq!(fs::read_to_string(&caller_p)?, caller_src);
    } else {
        fs::set_permissions(&caller_p, fs::Permissions::from_mode(0o644))?;
    }

    // 2. `0o400` (`+r, -x`) readable but non-searchable subdir causes `read_dir` to succeed
    //    and `canonicalize(&entry)` to fail with `PermissionDenied` -> must propagate `DriverError::Io`!
    let noexec = pkg.join("noexec_sub");
    fs::create_dir_all(&noexec)?;
    let hidden_p = noexec.join("hidden.zed");
    fs::write(
        &hidden_p,
        "import base.{helper};\nrun() -> int = helper(7);\n",
    )?;
    let base_before = fs::read_to_string(&base_p)?;
    fs::set_permissions(&noexec, fs::Permissions::from_mode(0o400))?;
    let dir_enforced = fs::canonicalize(&hidden_p).is_err();
    if dir_enforced {
        let res_dir = edit_file(
            &base_p,
            &EditOptions {
                expect_hash: hash_source_hex(&base_before),
                op: EditOp::Rename {
                    old: "helper".to_owned(),
                    new: "inc_one".to_owned(),
                },
                dry_run: false,
                force: false,
            },
        );
        fs::set_permissions(&noexec, fs::Permissions::from_mode(0o755))?;
        assert!(
            matches!(res_dir, Err(DriverError::Io(_))),
            "expected DriverError::Io on 0o400 non-searchable subdir, got {res_dir:?}"
        );
        assert_eq!(fs::read_to_string(&base_p)?, base_before);
    } else {
        fs::set_permissions(&noexec, fs::Permissions::from_mode(0o755))?;
    }

    // 3. Root-independent I/O abort controls (always enforced even under `uid == 0`):
    //    (a) symlink loop `ELOOP` during package discovery,
    //    (b) non-UTF-8 sibling file during sibling import scan,
    //    (c) `ENOTDIR` non-`NotFound` canonicalization error on a sibling import path (`C-NB6`).
    let loop_a = pkg.join("loop_a.zed");
    let loop_b = pkg.join("loop_b.zed");
    symlink(&loop_b, &loop_a)?;
    symlink(&loop_a, &loop_b)?;
    let res_loop = edit_file(
        &base_p,
        &EditOptions {
            expect_hash: hash_source_hex(&base_before),
            op: EditOp::Rename {
                old: "helper".to_owned(),
                new: "inc_one".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    );
    fs::remove_file(&loop_a)?;
    fs::remove_file(&loop_b)?;
    assert!(
        matches!(res_loop, Err(DriverError::Io(_))),
        "symlink loop ELOOP must abort edit with DriverError::Io even as root, got {res_loop:?}"
    );
    assert_eq!(fs::read_to_string(&base_p)?, base_before);
    assert_eq!(fs::read_to_string(&caller_p)?, caller_src);

    let bad_utf8 = pkg.join("bad_utf8.zed");
    fs::write(&bad_utf8, [0xFFu8, 0xFEu8])?;
    let res_utf8 = edit_file(
        &base_p,
        &EditOptions {
            expect_hash: hash_source_hex(&base_before),
            op: EditOp::Rename {
                old: "helper".to_owned(),
                new: "inc_one".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    );
    fs::remove_file(&bad_utf8)?;
    assert!(
        matches!(res_utf8, Err(DriverError::Io(_))),
        "unreadable non-UTF-8 sibling must abort edit with DriverError::Io, got {res_utf8:?}"
    );
    assert_eq!(fs::read_to_string(&base_p)?, base_before);

    let not_a_dir = pkg.join("not_a_dir");
    fs::write(&not_a_dir, "plain file")?;
    let bad_imp = pkg.join("bad_imp.zed");
    fs::write(&bad_imp, "import not_a_dir.child.{x};\nf() -> int = 0;\n")?;
    let res_enotdir = edit_file(
        &base_p,
        &EditOptions {
            expect_hash: hash_source_hex(&base_before),
            op: EditOp::Rename {
                old: "helper".to_owned(),
                new: "inc_one".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    );
    fs::remove_file(&bad_imp)?;
    fs::remove_file(&not_a_dir)?;
    assert!(
        matches!(res_enotdir, Err(DriverError::Io(_))),
        "non-NotFound import canonicalization ENOTDIR must abort with DriverError::Io, got {res_enotdir:?}"
    );
    assert_eq!(fs::read_to_string(&base_p)?, base_before);

    // 4. After restoring permissions and removing faults, the dangling symlink still does not block a valid edit.
    let ok_out = edit_file(
        &base_p,
        &EditOptions {
            expect_hash: hash_source_hex(&base_before),
            op: EditOp::Rename {
                old: "helper".to_owned(),
                new: "inc_one".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(ok_out.written);
    assert!(fs::read_to_string(&caller_p)?.contains("inc_one(41)"));
    assert!(fs::read_to_string(&hidden_p)?.contains("inc_one(7)"));
    Ok(())
}
