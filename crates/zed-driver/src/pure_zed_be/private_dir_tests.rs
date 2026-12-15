//! Unit tests for `private_dir` `0700` provisioning, ownership/mode checks, and `O_NOFOLLOW` locks.

#![forbid(unsafe_code)]

use std::ffi::OsStr;
use std::fs;
use std::path::Path;
use std::sync::atomic::AtomicU64;

use super::{
    CachedBinaryState, binary_sidecar_path, check_cached_binary_state, current_euid,
    current_euid_from_proc, ensure_private_dir, ensure_private_dir_for_uid,
    open_lock_file_nofollow, resolve_default_private_dir, resolve_default_private_dir_from,
    seed_verified_cached_binary_io, verify_private_regular_file,
    verify_private_regular_file_for_uid,
};
use crate::oracle::TempDirGuard;

#[test]
fn private_dir_euid_mode_symlink_and_lockfile_nofollow_checks() {
    let tmp = TempDirGuard::new("priv_dir_cov").unwrap();
    let euid = current_euid();
    assert_eq!(
        euid,
        current_euid_from_proc(Path::new("/no_such_proc_self"))
    );

    #[cfg(unix)]
    {
        use std::os::unix::fs::{PermissionsExt as _, symlink};

        let probed = super::probe_euid_in_dir(&tmp.dir);
        assert_eq!(probed, euid);
        assert!(super::probe_euid_in_dir(&tmp.dir.join("missing_probe_dir")).is_none());

        let pid = std::process::id();
        let collide = tmp
            .dir
            .join(format!(".zed-euid-probe-{pid}-{:016x}.tmp", 0));
        fs::write(&collide, b"x").unwrap();
        let seq = AtomicU64::new(0);
        assert!(super::probe_euid_in_dir_with(&tmp.dir, 1, &seq).is_none());

        // 0700 creation + 0755->0700 tightening + 0777 rejection + symlink rejection + UID mismatch.
        let pdir = tmp.dir.join("p0700/nested");
        ensure_private_dir(&pdir).unwrap();
        assert_eq!(
            fs::metadata(&pdir).unwrap().permissions().mode() & 0o777,
            0o700
        );
        // Second call hits existing-dir fast path.
        ensure_private_dir(&pdir).unwrap();

        let p0755 = tmp.dir.join("p0755");
        fs::create_dir(&p0755).unwrap();
        fs::set_permissions(&p0755, fs::Permissions::from_mode(0o755)).unwrap();
        ensure_private_dir(&p0755).unwrap();
        assert_eq!(
            fs::metadata(&p0755).unwrap().permissions().mode() & 0o777,
            0o700
        );

        let p0777 = tmp.dir.join("p0777");
        fs::create_dir(&p0777).unwrap();
        fs::set_permissions(&p0777, fs::Permissions::from_mode(0o777)).unwrap();
        assert!(ensure_private_dir(&p0777).is_err());

        let sym_dir = tmp.dir.join("sym_dir");
        symlink(&pdir, &sym_dir).unwrap();
        assert!(ensure_private_dir(&sym_dir).is_err());

        let reg = tmp.dir.join("reg_as_dir");
        fs::write(&reg, b"file").unwrap();
        assert!(ensure_private_dir(&reg).is_err());
        assert!(ensure_private_dir_for_uid(&pdir, Some(u32::MAX)).is_err());

        // Regular file validation: exec, group/world-writable, symlink, wrong UID.
        let exe = tmp.dir.join("ok_exe");
        fs::write(&exe, b"elf").unwrap();
        fs::set_permissions(&exe, fs::Permissions::from_mode(0o700)).unwrap();
        verify_private_regular_file(&exe, true).unwrap();
        assert!(verify_private_regular_file_for_uid(&exe, true, Some(u32::MAX)).is_err());

        let non_exe = tmp.dir.join("non_exe");
        fs::write(&non_exe, b"data").unwrap();
        fs::set_permissions(&non_exe, fs::Permissions::from_mode(0o600)).unwrap();
        verify_private_regular_file(&non_exe, false).unwrap();
        assert!(verify_private_regular_file(&non_exe, true).is_err());

        let writable = tmp.dir.join("world_w");
        fs::write(&writable, b"bad").unwrap();
        fs::set_permissions(&writable, fs::Permissions::from_mode(0o666)).unwrap();
        assert!(verify_private_regular_file(&writable, false).is_err());

        let sym_file = tmp.dir.join("sym_file");
        symlink(&non_exe, &sym_file).unwrap();
        assert!(verify_private_regular_file(&sym_file, false).is_err());
        assert!(verify_private_regular_file(&pdir, false).is_err());

        // `open_lock_file_nofollow` creates `0600`, reopens cleanly, and rejects symlinks & `0666`.
        let lock_ok = pdir.join("ok.lock");
        let f1 = open_lock_file_nofollow(&lock_ok).unwrap();
        assert_eq!(f1.metadata().unwrap().permissions().mode() & 0o777, 0o600);
        drop(f1);
        let _f2 = open_lock_file_nofollow(&lock_ok).unwrap();

        let lock_sym = pdir.join("sym.lock");
        symlink(&non_exe, &lock_sym).unwrap();
        assert!(open_lock_file_nofollow(&lock_sym).is_err());
        assert!(open_lock_file_nofollow(&writable).is_err());
    }
}

#[test]
fn resolve_default_private_dir_covers_runtime_cache_home_and_temp_fallbacks() {
    let tmp = TempDirGuard::new("priv_dir_res").unwrap();
    let rt_base = tmp.dir.join("xdg_rt");
    let cache_base = tmp.dir.join("xdg_cache");
    let home_base = tmp.dir.join("home");
    let temp_base = tmp.dir.join("tmp_fb");
    fs::create_dir_all(&temp_base).unwrap();

    // 1. XDG_RUNTIME_DIR branch when `runtime_name` is Some.
    let d1 = resolve_default_private_dir_from(
        Some(rt_base.as_os_str()),
        Some(cache_base.as_os_str()),
        Some(home_base.as_os_str()),
        Some("zedc-locks"),
        "locks",
        "zedc-locks",
        &temp_base,
    )
    .unwrap();
    assert_eq!(d1, rt_base.join("zedc-locks"));

    // 2. XDG_CACHE_HOME branch when `runtime_name` is None or `xdg_runtime` is relative/unusable.
    let blocker = tmp.dir.join("blocker_file");
    fs::write(&blocker, b"not-a-dir").unwrap();
    let d2 = resolve_default_private_dir_from(
        Some(blocker.as_os_str()),
        Some(cache_base.as_os_str()),
        Some(home_base.as_os_str()),
        Some("zedc-locks"),
        "pure-be",
        "zed-pure-be-cache",
        &temp_base,
    )
    .unwrap();
    assert_eq!(d2, cache_base.join("zed/pure-be"));

    // 3. HOME/.cache/zed/<subpath> branch when XDG_CACHE_HOME is relative/empty.
    let d3 = resolve_default_private_dir_from(
        None,
        Some(OsStr::new("relative/not/allowed")),
        Some(home_base.as_os_str()),
        None,
        "pure-be",
        "zed-pure-be-cache",
        &temp_base,
    )
    .unwrap();
    assert_eq!(d3, home_base.join(".cache/zed/pure-be"));

    // 4. UID-scoped temp_base fallback when HOME is unusable or unset.
    let d4 = resolve_default_private_dir_from(
        None,
        Some(blocker.as_os_str()),
        Some(blocker.as_os_str()),
        None,
        "pure-be",
        "zed-pure-be-cache",
        &temp_base,
    )
    .unwrap();
    assert!(d4.starts_with(&temp_base));

    // 5. Public env-driven entrypoint smoke check.
    let live = resolve_default_private_dir(Some("zedc-locks"), "locks", "zedc-locks").unwrap();
    assert!(live.is_dir());

    // 6. Cached binary BLAKE3 sidecar lifecycle and negative controls.
    let cache_dir = tmp.dir.join("bin_cache");
    ensure_private_dir(&cache_dir).unwrap();
    let absent_bin = cache_dir.join("stage1-absent");
    assert_eq!(
        check_cached_binary_state(&absent_bin),
        CachedBinaryState::Absent
    );
    assert!(matches!(
        check_cached_binary_state(&blocker.join("enotdir_child")),
        CachedBinaryState::Invalid(_)
    ));

    let src_exe = tmp.dir.join("src_exe");
    fs::write(&src_exe, b"\x7fELF-mock-compiler").unwrap();
    let dst_bin = cache_dir.join("stage1-0123456789abcdef");
    seed_verified_cached_binary_io(&src_exe, &dst_bin).unwrap();
    assert_eq!(
        check_cached_binary_state(&dst_bin),
        CachedBinaryState::Verified
    );

    // Tamper 1 byte in cached binary -> rejected!
    fs::write(&dst_bin, b"\x7fELF-TAMPERED-compiler").unwrap();
    assert!(matches!(
        check_cached_binary_state(&dst_bin),
        CachedBinaryState::Invalid(msg) if msg.contains("BLAKE3 digest mismatch")
    ));

    // Reseed, then corrupt UTF-8 in `.blake3` sidecar -> rejected!
    seed_verified_cached_binary_io(&src_exe, &dst_bin).unwrap();
    let sidecar = binary_sidecar_path(&dst_bin);
    fs::write(&sidecar, b"\xff\xfe").unwrap();
    assert!(matches!(
        check_cached_binary_state(&dst_bin),
        CachedBinaryState::Invalid(_)
    ));

    // Delete sidecar -> rejected!
    fs::remove_file(&sidecar).unwrap();
    assert!(matches!(
        check_cached_binary_state(&dst_bin),
        CachedBinaryState::Invalid(msg) if msg.contains("sidecar")
    ));

    // Renaming over an existing directory fails cleanly and removes staged/sidecar files.
    let dir_target = cache_dir.join("dir_target");
    fs::create_dir(&dir_target).unwrap();
    assert!(seed_verified_cached_binary_io(&src_exe, &dir_target).is_err());
    assert!(!binary_sidecar_path(&dir_target).exists());
}

#[test]
fn private_dir_child_bare_seed_and_error_edges() -> Result<(), Box<dyn std::error::Error>> {
    const CHILD_ENV: &str = "ZED_PRIV_DIR_BARE_SEED_CHILD";
    if std::env::var_os(CHILD_ENV).is_some() {
        fs::write("src_bare", b"\x7fELF-bare-seed")?;
        seed_verified_cached_binary_io(Path::new("src_bare"), Path::new("bare_seeded"))?;
        assert_eq!(
            check_cached_binary_state(Path::new("bare_seeded")),
            CachedBinaryState::Verified
        );
        return Ok(());
    }

    let tmp = TempDirGuard::new("priv_dir_extra")?;
    let blocker = tmp.dir.join("blocker_file");
    fs::write(&blocker, b"not-a-dir")?;

    #[cfg(unix)]
    {
        let pid = std::process::id();
        let collide = tmp
            .dir
            .join(format!(".zed-euid-probe-{pid}-{:016x}.tmp", 0));
        fs::write(&collide, b"x")?;
        let seq = AtomicU64::new(0);
        let probed = super::probe_euid_in_dir_with(&tmp.dir, 2, &seq);
        assert_eq!(probed, current_euid());
    }

    // Cover `runtime_name = Some` with `xdg_runtime = None`, `home = None` (line 216),
    // and fallback `ensure_private_dir` failure when `temp_base` is a regular file.
    assert!(
        resolve_default_private_dir_from(
            None,
            None,
            None,
            Some("zedc-locks"),
            "locks",
            "zedc-locks",
            &blocker,
        )
        .is_err()
    );
    let temp_fb = tmp.dir.join("temp_fb2");
    fs::create_dir_all(&temp_fb)?;
    let d_empty = resolve_default_private_dir_from(
        Some(OsStr::new("")),
        Some(OsStr::new("")),
        Some(OsStr::new("relative/home")),
        Some("zedc-locks"),
        "locks",
        "zedc-locks",
        &temp_fb,
    )?;
    assert!(d_empty.starts_with(&temp_fb));

    // Cover `open_lock_file_nofollow` `opts.open` error branch on missing parent directory.
    let missing_lock = tmp.dir.join("missing_lock_parent/x.lock");
    assert!(open_lock_file_nofollow(&missing_lock).is_err());

    // Cover short (< 64-char) digest in `.blake3` sidecar and install/seed error arms.
    let cache_dir = tmp.dir.join("extra_cache");
    ensure_private_dir(&cache_dir)?;
    let src_exe = tmp.dir.join("src_exe2");
    fs::write(&src_exe, b"\x7fELF-mock2")?;
    let dst_bin = cache_dir.join("stage1-short-digest");
    seed_verified_cached_binary_io(&src_exe, &dst_bin)?;
    fs::write(binary_sidecar_path(&dst_bin), "abcd\n")?;
    assert!(matches!(
        check_cached_binary_state(&dst_bin),
        CachedBinaryState::Invalid(msg) if msg.contains("BLAKE3 digest mismatch")
    ));

    assert!(
        super::install_verified_cached_binary_io(
            &tmp.dir.join("no_such_staged"),
            &cache_dir.join("out_bin"),
        )
        .is_err()
    );
    let staged_ok = tmp.dir.join("staged_ok");
    fs::write(&staged_ok, b"\x7fELF-staged")?;
    assert!(
        super::install_verified_cached_binary_io(
            &staged_ok,
            &tmp.dir.join("missing_final_parent/bin"),
        )
        .is_err()
    );
    let blocked_bin = blocker.join("blocked_bin");
    assert!(seed_verified_cached_binary_io(&src_exe, &blocked_bin).is_err());
    assert!(
        seed_verified_cached_binary_io(
            &tmp.dir.join("no_such_src"),
            &cache_dir.join("never_seeded"),
        )
        .is_err()
    );

    // Spawn child in a `0700` working directory to exercise bare-filename `unwrap_or_else` (L473).
    let priv_cwd = tmp.dir.join("priv_cwd");
    ensure_private_dir(&priv_cwd)?;
    let out = std::process::Command::new(std::env::current_exe()?)
        .arg("private_dir_child_bare_seed_and_error_edges")
        .current_dir(&priv_cwd)
        .env(CHILD_ENV, "1")
        .output()?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() && stdout.contains("1 passed"),
        "child bare seed failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    Ok(())
}
