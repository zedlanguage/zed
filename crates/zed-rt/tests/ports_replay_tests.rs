//! Capability-denial, path-isolation, symlink-sandbox, `MemoryPortHost`, and
//! `StdPortHost` tests for `zed-rt`.

use std::io::Cursor;

use zed_rt::{
    ClockReading, MemoryPortHost, PortCaps, PortError, RtPortHost, StdPortHost, Word, builtin_atom,
    normalize_port_path,
};

#[test]
fn port_path_normalization_and_traversal_rejection() {
    assert_eq!(normalize_port_path("/"), Ok("/".to_owned()));
    assert_eq!(normalize_port_path("."), Ok(".".to_owned()));
    assert_eq!(normalize_port_path("./a//b/."), Ok("a/b".to_owned()));
    assert_eq!(
        normalize_port_path("/tmp//x/./y"),
        Ok("/tmp/x/y".to_owned())
    );
    for bad in [
        "",
        "a\0b",
        "../secret",
        "/tmp/../etc/passwd",
        r"a\b",
        r"..\secret",
    ] {
        let err = normalize_port_path(bad).unwrap_err();
        assert_eq!(err.to_atom(), Word::atom(builtin_atom::PERMISSION_DENIED));
    }
}

#[test]
fn port_caps_deny_all_and_segment_boundary_prefix_isolation() {
    let mut denied = MemoryPortHost::new(PortCaps::deny_all())
        .with_stdin("line\n")
        .with_file("work/a.txt", b"ok")
        .unwrap();
    assert!(matches!(
        denied.stdin_read_line(),
        Err(PortError::PermissionDenied {
            capability: "stdin",
            ..
        })
    ));
    assert!(matches!(
        denied.stdout_write(b"x"),
        Err(PortError::PermissionDenied {
            capability: "stdout",
            ..
        })
    ));
    assert!(matches!(
        denied.stderr_write(b"x"),
        Err(PortError::PermissionDenied {
            capability: "stderr",
            ..
        })
    ));
    assert!(matches!(
        denied.clock_now(),
        Err(PortError::PermissionDenied {
            capability: "clock",
            ..
        })
    ));
    assert!(matches!(
        denied.file_read("work/a.txt"),
        Err(PortError::PermissionDenied {
            capability: "fs.read",
            ..
        })
    ));
    assert!(matches!(
        denied.file_write("work/a.txt", b"y"),
        Err(PortError::PermissionDenied {
            capability: "fs.write",
            ..
        })
    ));

    let caps = PortCaps::stdio()
        .with_clock(true)
        .allow_read("work")
        .unwrap()
        .allow_write("work/out")
        .unwrap();
    assert!(caps.check_read_path("work").is_ok());
    assert!(caps.check_read_path("work/sub/file.txt").is_ok());
    assert!(caps.check_read_path("workspace/secret.txt").is_err());
    assert!(
        PortCaps::deny_all()
            .allow_read("/")
            .unwrap()
            .check_read_path("/a")
            .is_ok()
    );
    assert!(
        PortCaps::deny_all()
            .allow_read("/")
            .unwrap()
            .check_read_path("rel")
            .is_err()
    );
    assert!(
        PortCaps::deny_all()
            .allow_read(".")
            .unwrap()
            .check_read_path("rel/a")
            .is_ok()
    );
    assert!(
        PortCaps::deny_all()
            .allow_read(".")
            .unwrap()
            .check_read_path("/abs")
            .is_err()
    );
}

#[test]
fn memory_port_host_stdio_files_utf8_and_clock() {
    let caps = PortCaps::stdio()
        .with_clock(true)
        .allow_read("work")
        .unwrap()
        .allow_write("work/out")
        .unwrap();
    let mut mem = MemoryPortHost::new(caps)
        .with_stdin("first\r\nsecond\nlast")
        .with_file("work/in.txt", b"hello")
        .unwrap()
        .with_clock(1_000_000, 500, 250);
    assert_eq!(mem.stdin_read_line().unwrap().as_deref(), Some("first"));
    assert_eq!(mem.stdin_read_line().unwrap().as_deref(), Some("second"));
    assert_eq!(mem.stdin_read_line().unwrap().as_deref(), Some("last"));
    assert_eq!(mem.stdin_read_line().unwrap(), None);
    mem.stdout_write(b"out").unwrap();
    mem.stderr_write(b"err").unwrap();
    assert_eq!(mem.stdout_str().unwrap(), "out");
    assert_eq!(mem.stderr_str().unwrap(), "err");
    assert_eq!(mem.stdout_bytes(), b"out");
    assert_eq!(mem.stderr_bytes(), b"err");
    assert_eq!(mem.file_read("work/in.txt").unwrap(), b"hello");
    assert_eq!(
        mem.file_read("work/missing.txt").unwrap_err().to_atom(),
        Word::atom(builtin_atom::NOT_FOUND)
    );
    mem.file_write("work/out/res.txt", b"written").unwrap();
    assert_eq!(mem.file_bytes("work/out/res.txt"), Some(&b"written"[..]));
    assert_eq!(mem.file_bytes("../escape"), None);
    assert_eq!(
        mem.clock_now().unwrap(),
        ClockReading {
            wall_ns: 1_000_000,
            monotonic_ns: 500
        }
    );
    assert_eq!(
        mem.clock_now().unwrap(),
        ClockReading {
            wall_ns: 1_000_250,
            monotonic_ns: 750
        }
    );

    let mut bad_stdin = MemoryPortHost::new(PortCaps::deny_all().with_stdin(true))
        .with_stdin(vec![0xff, 0xfe, b'\n']);
    assert_eq!(
        bad_stdin.stdin_read_line().unwrap_err().to_atom(),
        Word::atom(builtin_atom::IO_ERROR)
    );
    assert!(
        MemoryPortHost::new(PortCaps::deny_all())
            .with_file("../bad", b"x")
            .is_err()
    );
}

#[test]
fn std_port_host_read_line_from_handles_crlf_lf_eof_and_bad_utf8() {
    let mut cur = Cursor::new(b"one\r\ntwo\n".as_slice());
    assert_eq!(
        StdPortHost::read_line_from(&mut cur).unwrap().as_deref(),
        Some("one")
    );
    assert_eq!(
        StdPortHost::read_line_from(&mut cur).unwrap().as_deref(),
        Some("two")
    );
    assert_eq!(StdPortHost::read_line_from(&mut cur).unwrap(), None);
    let mut bad_cur = Cursor::new([0xffu8, b'\n'].as_slice());
    assert!(matches!(
        StdPortHost::read_line_from(&mut bad_cur),
        Err(PortError::Io {
            op: "stdin.read_line",
            ..
        })
    ));
}

#[test]
fn std_port_host_filesystem_roundtrip_permissions_and_single_file_grants() {
    let tmp_dir =
        std::env::temp_dir().join(format!("zed_rt_std_host_roundtrip_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).unwrap();
    let dir_str = tmp_dir.to_string_lossy().into_owned();
    let file_path = format!("{dir_str}/probe.txt");
    let missing_path = format!("{dir_str}/missing.txt");
    let std_caps = PortCaps::deny_all()
        .with_stdout(true)
        .with_stderr(true)
        .with_clock(true)
        .allow_read(&dir_str)
        .unwrap()
        .allow_write(&dir_str)
        .unwrap();
    let mut std_host = StdPortHost::new(std_caps);
    assert!(std_host.caps().clock);
    assert!(std_host.stdin_read_line().is_err());
    std_host.stdout_write(b"").unwrap();
    std_host.stderr_write(b"").unwrap();
    std_host.file_write(&file_path, b"std-ok").unwrap();
    assert_eq!(std_host.file_read(&file_path).unwrap(), b"std-ok");
    assert!(matches!(
        std_host.file_read(&missing_path),
        Err(PortError::NotFound { .. })
    ));
    let t1 = std_host.clock_now().unwrap();
    let t2 = std_host.clock_now().unwrap();
    assert!(t2.monotonic_ns >= t1.monotonic_ns);
    assert!(t1.wall_ns > 0);
    assert!(matches!(
        std_host.file_read(&dir_str),
        Err(PortError::Io { .. })
    ));

    let orig_perms = std::fs::metadata(&file_path).unwrap().permissions();
    let mut ro = orig_perms.clone();
    ro.set_readonly(true);
    std::fs::set_permissions(&file_path, ro).unwrap();
    assert!(matches!(
        std_host.file_write(&file_path, b"denied"),
        Err(PortError::PermissionDenied { .. })
    ));
    std::fs::set_permissions(&file_path, orig_perms).unwrap();

    let mut std_denied = StdPortHost::new(PortCaps::deny_all());
    assert!(std_denied.stdout_write(b"x").is_err());
    assert!(std_denied.stderr_write(b"x").is_err());
    assert!(std_denied.file_read(&file_path).is_err());
    assert!(std_denied.file_write(&file_path, b"x").is_err());
    assert!(std_denied.clock_now().is_err());

    let single_new = format!("{dir_str}/single_new.txt");
    let mut single_host = StdPortHost::new(
        PortCaps::deny_all()
            .allow_write("/nonexistent_zed_rt_grant_dir/sub")
            .unwrap()
            .allow_write(&single_new)
            .unwrap(),
    );
    single_host.file_write(&single_new, b"created").unwrap();
    assert_eq!(std::fs::read(&single_new).unwrap(), b"created");
    assert!(matches!(
        std_host.file_write(&format!("{dir_str}/no_such_subdir/f.txt"), b"x"),
        Err(PortError::NotFound { .. })
    ));
    assert!(matches!(
        std_host.file_write(&format!("{file_path}/not_a_dir"), b"x"),
        Err(PortError::Io { .. })
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[cfg(unix)]
#[test]
fn std_port_host_blocks_unix_symlink_escapes() {
    use std::os::unix::fs::symlink;

    let pid = std::process::id();
    let tmp_dir = std::env::temp_dir().join(format!("zed_rt_std_host_symlink_{pid}"));
    let outside = std::env::temp_dir().join(format!("zed_rt_outside_symlink_{pid}"));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    let _ = std::fs::remove_dir_all(&outside);
    std::fs::create_dir_all(&tmp_dir).unwrap();
    std::fs::create_dir_all(&outside).unwrap();

    let dir_str = tmp_dir.to_string_lossy().into_owned();
    let mut std_host = StdPortHost::new(
        PortCaps::deny_all()
            .allow_read(&dir_str)
            .unwrap()
            .allow_write(&dir_str)
            .unwrap(),
    );

    let secret = outside.join("secret.txt");
    std::fs::write(&secret, b"top-secret").unwrap();
    let file_link = tmp_dir.join("escape_file");
    let dangling_link = tmp_dir.join("escape_dangling");
    let dir_link = tmp_dir.join("escape_dir");
    symlink(&secret, &file_link).unwrap();
    symlink(outside.join("should_not_exist.txt"), &dangling_link).unwrap();
    symlink(&outside, &dir_link).unwrap();

    assert!(matches!(
        std_host.file_read(&file_link.to_string_lossy()),
        Err(PortError::PermissionDenied {
            capability: "fs.read",
            ..
        })
    ));
    assert!(matches!(
        std_host.file_write(&file_link.to_string_lossy(), b"pwn"),
        Err(PortError::PermissionDenied {
            capability: "fs.write",
            ..
        })
    ));
    assert!(matches!(
        std_host.file_write(&dangling_link.to_string_lossy(), b"pwn"),
        Err(PortError::PermissionDenied {
            capability: "fs.write",
            ..
        })
    ));
    let via_dir = format!("{}/secret.txt", dir_link.to_string_lossy());
    let new_via_dir = format!("{}/new.txt", dir_link.to_string_lossy());
    assert!(matches!(
        std_host.file_read(&via_dir),
        Err(PortError::PermissionDenied {
            capability: "fs.read",
            ..
        })
    ));
    assert!(matches!(
        std_host.file_write(&new_via_dir, b"pwn"),
        Err(PortError::PermissionDenied {
            capability: "fs.write",
            ..
        })
    ));
    assert_eq!(std::fs::read(&secret).unwrap(), b"top-secret");
    assert!(!outside.join("should_not_exist.txt").exists());
    assert!(!outside.join("new.txt").exists());
    let _ = std::fs::remove_dir_all(&outside);
    let _ = std::fs::remove_dir_all(&tmp_dir);
}
