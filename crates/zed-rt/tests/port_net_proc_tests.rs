//! Functional, security, and `#1077` regression suite for `R5-01a/net-proc`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::ffi::OsStr;
use std::fs;
use std::io::{self, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, Shutdown, SocketAddr};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::os::unix::net::UnixListener;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::Duration;

use zed_rt::port_fs::{
    DirEdit, DirEntry, DurableCloseWrite, FileKind, FsError, SandboxedFs, validate_entry_name,
    write_and_close_durable,
};
use zed_rt::port_log::{
    LogClock, LogError, LogKeypath, LogMode, SeededRandom, StructuredLogger, encode_keypath_leb128,
    encode_leb128_u64, escape_log_text, escaped, threefish256_decrypt, threefish256_encrypt,
};
use zed_rt::port_net::{HostPattern, NetError, NetGrant, NetHost, NetResourceTable, PortRange};
use zed_rt::port_proc::{
    DEFAULT_STOP_GRACE_NS, DEFAULT_WARN_AFTER_NS, ExitCode, KillPolicy, OomCause, ProcError,
    ProcGrant, ProcHost, ProcResourceTable, ProcStatus, SpawnSpec,
};
use zed_rt::{
    ClockReading, IoReason, PortCaps, PortError, ResourceError, ResourceFinalizerRegistry, RtError,
    RtHeap, Word, builtin_atom,
};

type TestResult = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, io::Error> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_rt_np_{tag}_{}_{id}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn j(b: &str, r: &str) -> String {
    format!("{b}/{r}")
}
fn sh(s: &str) -> SpawnSpec {
    SpawnSpec::new("/bin/sh").with_args(["-c", s])
}
fn sh_kill(s: &str) -> SpawnSpec {
    sh(s).with_kill_policy(KillPolicy::ImmediateKill)
}
fn kp(v: &[u64]) -> LogKeypath {
    LogKeypath::new(v.to_vec())
}
fn atom(id: u32) -> Word {
    Word::atom(id)
}
fn fs_denied<T>(r: Result<T, FsError>) -> bool {
    matches!(r, Err(FsError::PermissionDenied { .. }))
}
fn fs_budget<T>(r: Result<T, FsError>) -> bool {
    matches!(r, Err(FsError::BudgetExceeded { .. }))
}
fn net_denied<T>(r: Result<T, NetError>) -> bool {
    matches!(r, Err(NetError::PermissionDenied { .. }))
}
fn net_busy<T>(r: Result<T, NetError>) -> bool {
    matches!(
        r,
        Err(NetError::Io {
            reason: IoReason::Busy,
            ..
        })
    )
}
fn net_timeout<T>(r: Result<T, NetError>) -> bool {
    matches!(r, Err(NetError::Timeout { .. }))
}
fn net_budget<T>(r: Result<T, NetError>) -> bool {
    matches!(r, Err(NetError::BudgetExceeded { .. }))
}
fn proc_denied<T>(r: Result<T, ProcError>, c: &str) -> bool {
    matches!(r, Err(ProcError::PermissionDenied { capability, .. }) if capability == c)
}
fn proc_budget<T>(r: Result<T, ProcError>, lim: usize) -> bool {
    matches!(r, Err(ProcError::BudgetExceeded { limit, .. }) if limit == lim)
}
fn io_op(e: PortError, exp: &str) -> bool {
    matches!(e, PortError::Io { op, .. } if op == exp)
}
fn is_budget(e: PortError) -> bool {
    matches!(e, PortError::BudgetExceeded { .. })
}
fn is_denied(e: PortError) -> bool {
    matches!(e, PortError::PermissionDenied { .. })
}
fn dead_pid(pid: i32) -> bool {
    !Path::new(&format!("/proc/{pid}")).exists()
}

#[test]
fn port_caps_default_deny_and_intersectional_narrowing() -> TestResult {
    let deny = PortCaps::deny_all();
    assert!(deny.check_log().is_err() && deny.check_env("PATH").is_err());
    assert!(deny.check_net_connect("127.0.0.1:8080".parse()?).is_err());
    assert!(deny.check_net_connect_host("localhost", 8080).is_err());
    assert!(deny.check_net_listen("127.0.0.1:0".parse()?).is_err());
    assert!(deny.check_proc_spawn("/bin/sh", &[]).is_err());
    assert!(deny.check_proc_spawn("rel", &[]).is_err());
    assert!(PortRange::new(9000, 8000).is_err());
    assert!(HostPattern::ipv4_cidr(Ipv4Addr::LOCALHOST, 33).is_err());
    assert!(HostPattern::ipv6_cidr(Ipv6Addr::LOCALHOST, 129).is_err());
    assert!(HostPattern::exact_host("").is_err());
    assert!(HostPattern::exact_host("bad host!").is_err());
    assert!(ProcGrant::new("rel/bin").is_err() && ProcGrant::new("/").is_err());
    assert!(ProcGrant::new("/bin/sh")?.allow_env("BAD=KEY").is_err());

    let (r_any, r_eph) = (PortRange::any(), PortRange::ephemeral());
    let r_s = PortRange::single(8080);
    assert!(r_any.contains(0) && r_eph.contains(8080) && !r_eph.contains(80));
    assert_eq!(r_eph.intersect(r_s), Some(r_s));
    assert_eq!(
        PortRange::new(100, 200)?.intersect(PortRange::new(300, 400)?),
        None
    );

    let v4_all = HostPattern::ipv4_cidr(Ipv4Addr::UNSPECIFIED, 0)?;
    let v4_lo8 = HostPattern::ipv4_cidr(Ipv4Addr::new(127, 0, 0, 1), 8)?;
    let v4_lo32 = HostPattern::loopback_v4();
    let v4_other = HostPattern::ipv4_cidr(Ipv4Addr::new(10, 0, 0, 1), 8)?;
    assert!(v4_all.matches_ip(IpAddr::V4(Ipv4Addr::new(192, 168, 1, 1))));
    assert!(!v4_lo8.matches_ip(IpAddr::V6(Ipv6Addr::LOCALHOST)));
    assert_eq!(v4_lo8.intersect(&v4_lo32), Some(v4_lo32.clone()));
    assert_eq!(v4_lo32.intersect(&v4_lo8), Some(v4_lo32.clone()));
    assert_eq!(v4_lo8.intersect(&v4_other), None);

    let v6_all = HostPattern::ipv6_cidr(Ipv6Addr::UNSPECIFIED, 0)?;
    let v6_lo = HostPattern::loopback_v6();
    let v6_other = HostPattern::ipv6_cidr(Ipv6Addr::new(0xfe80, 0, 0, 0, 0, 0, 0, 1), 64)?;
    assert!(v6_all.matches_host("::1"));
    assert_eq!(v6_all.intersect(&v6_lo), Some(v6_lo.clone()));
    assert_eq!(v6_lo.intersect(&v6_all), Some(v6_lo.clone()));
    assert!(v6_lo.intersect(&v6_other).is_none() && v4_lo32.intersect(&v6_lo).is_none());

    let h_a = HostPattern::exact_host("Api.Example.COM")?;
    let h_b = HostPattern::exact_host("api.example.com")?;
    let h_c = HostPattern::exact_host("other.example.com")?;
    assert!(h_a.matches_host("API.example.com") && !v4_lo32.matches_host("localhost"));
    assert_eq!(h_a.intersect(&h_b), Some(h_b.clone()));
    assert_eq!(h_a.intersect(&h_c), None);

    let g_wide = NetGrant::new(v4_lo8, PortRange::new(1000, 5000)?);
    let g_narrow = NetGrant::loopback_v4(PortRange::new(2000, 9000)?);
    let g_v6 = NetGrant::loopback_v6(PortRange::single(443));
    assert!(g_v6.matches_addr("[::1]:443".parse()?));
    let exp_g = NetGrant::loopback_v4(PortRange::new(2000, 5000)?);
    assert_eq!(g_wide.intersect(&g_narrow), Some(exp_g));
    assert_eq!(g_wide.intersect(&g_v6), None);

    let pg_p = ProcGrant::new("/bin/sh")?.allow_env("A")?.allow_env("B")?;
    let pg_c = ProcGrant::new("/bin/sh")?.allow_env("B")?.allow_env("C")?;
    let pg_o = ProcGrant::new("/bin/cat")?;
    assert_eq!(pg_p.intersect(&pg_o), None);
    assert_eq!(pg_p.intersect(&pg_c).expect("same").allowed_env.len(), 1);

    let p = PortCaps::stdio()
        .with_clock(false)
        .with_log(true)
        .allow_read("/work/sub")?
        .allow_write("/work")?
        .allow_env("SAFE")?
        .allow_net_connect(g_wide)
        .allow_net_connect(NetGrant::new(h_a, PortRange::single(443)))
        .allow_net_listen(NetGrant::loopback_v4(PortRange::new(4000, 4100)?))
        .allow_proc_spawn(pg_p);
    let c = PortCaps::deny_all()
        .with_stdin(true)
        .with_stdout(true)
        .with_stderr(false)
        .with_clock(true)
        .with_log(true)
        .allow_read("/work")?
        .allow_write("/work/out")?
        .allow_env("SAFE")?
        .allow_env("SECRET")?
        .allow_net_connect(g_narrow)
        .allow_net_connect(NetGrant::new(h_b, PortRange::single(443)))
        .allow_net_listen(NetGrant::loopback_v4(PortRange::any()))
        .allow_proc_spawn(pg_c)
        .allow_proc_spawn(pg_o);

    let n = p.intersect(&c);
    assert!(n.stdin && n.stdout && !n.stderr && !n.clock && n.log);
    assert!(n.check_read_path("/work/sub/a.txt").is_ok());
    assert!(n.check_read_path("/work/escape.txt").is_err());
    assert!(n.check_write_path("/work/out/f.txt").is_ok());
    assert!(n.check_write_path("/work/root.txt").is_err());
    assert!(n.check_env("SAFE").is_ok() && n.check_env("SECRET").is_err());
    assert!(n.check_net_connect("127.0.0.1:3000".parse()?).is_ok());
    assert!(n.check_net_connect("127.0.0.1:1500".parse()?).is_err());
    assert!(n.check_net_connect("127.0.0.1:7000".parse()?).is_err());
    assert!(n.check_net_connect_host("api.example.com", 443).is_ok());
    assert!(n.check_net_listen("127.0.0.1:4050".parse()?).is_ok());
    assert!(n.check_net_listen("127.0.0.1:9000".parse()?).is_err());
    assert!(n.check_proc_spawn("/bin/sh", &["B"]).is_ok());
    assert!(n.check_proc_spawn("/bin/sh", &["A"]).is_err());
    assert!(n.check_proc_spawn("/bin/sh", &["C"]).is_err());
    assert!(n.check_proc_spawn("/bin/cat", &[]).is_err());
    assert!(HostPattern::exact_host("127.0.0.1")?.matches_host("127.0.0.1"));
    Ok(())
}

#[test]
fn sandboxed_fs_dir_listing_edits_delete_and_anti_toctou_symlink_escape() -> TestResult {
    let fks = [
        FileKind::File,
        FileKind::Dir,
        FileKind::Link,
        FileKind::Other,
    ];
    assert_eq!(
        fks.map(FileKind::atom_name),
        ["file", "dir", "link", "other"]
    );
    let eds = [
        DirEdit::Create,
        DirEdit::CreateParents,
        DirEdit::Remove,
        DirEdit::RemoveTree,
    ];
    assert_eq!(
        eds.map(DirEdit::atom_name),
        ["create", "createParents", "remove", "removeTree"]
    );
    assert!(validate_entry_name("ok_file.txt").is_ok());
    for bad in ["", ".", "..", "a/b", "a\\b", "nul\0byte"] {
        let e = validate_entry_name(bad).unwrap_err();
        assert_eq!(e.reason(), IoReason::BadName);
        assert_eq!(e.to_atom(), atom(builtin_atom::IO_ERROR));
    }

    let tmp = TempDirGuard::new("fs")?;
    let (box_dir, outside) = (tmp.0.join("sandbox"), tmp.0.join("outside"));
    fs::create_dir_all(&box_dir)?;
    fs::create_dir_all(&outside)?;
    fs::write(outside.join("secret.txt"), b"TOP_SECRET")?;
    let b = box_dir.to_str().expect("utf8");
    let out_s = outside.to_str().expect("utf8");
    let sfs = SandboxedFs::new(PortCaps::deny_all().allow_read(b)?.allow_write(b)?);
    assert_eq!(sfs.caps().read_paths.len(), 1);
    assert!(fs_denied(sfs.list_dir("/etc")) && fs_denied(sfs.read_file_bounded(b, None)));
    let ghost = SandboxedFs::new(PortCaps::deny_all().allow_read("/nonexistent_zed_grant")?);
    assert!(fs_denied(ghost.list_dir("/nonexistent_zed_grant")));

    sfs.apply_dir_edit(&j(b, "sub_z"), DirEdit::Create)?;
    let dup = sfs
        .apply_dir_edit(&j(b, "sub_z"), DirEdit::Create)
        .unwrap_err();
    assert_eq!(dup.reason(), IoReason::Exists);
    sfs.apply_dir_edit(&j(b, "sub_z/nested"), DirEdit::Create)?;
    sfs.apply_dir_edit(&j(b, "sub_z/nested"), DirEdit::Remove)?;
    sfs.apply_dir_edit(&j(b, "deep/a/b"), DirEdit::CreateParents)?;
    sfs.apply_dir_edit(&j(b, "deep/a/b"), DirEdit::CreateParents)?;
    sfs.write_file_durable(&j(b, "b_file.txt"), b"hello", true)?;
    sfs.write_file_durable(&j(b, "A_file.txt"), b"world", false)?;
    sfs.write_file_durable(&j(b, "deep/a/b/leaf.txt"), b"leaf", false)?;
    assert_eq!(
        sfs.read_file_bounded(&j(b, "deep/a/b/leaf.txt"), Some(16))?,
        b"leaf"
    );
    let _uds = UnixListener::bind(box_dir.join("z_sock.uds"))?;
    symlink(&outside, box_dir.join("escape_link"))?;
    symlink(outside.join("secret.txt"), box_dir.join("file_link"))?;
    symlink(&outside, box_dir.join("deep/a/out_link"))?;

    let entries = sfs.list_dir(b)?;
    let got: Vec<(&str, FileKind)> = entries.iter().map(|e| (e.name.as_str(), e.kind)).collect();
    let exp = vec![
        ("A_file.txt", FileKind::File),
        ("b_file.txt", FileKind::File),
        ("deep", FileKind::Dir),
        ("escape_link", FileKind::Link),
        ("file_link", FileKind::Link),
        ("sub_z", FileKind::Dir),
        ("z_sock.uds", FileKind::Other),
    ];
    assert_eq!(got, exp);
    assert_eq!(
        entries[0],
        DirEntry {
            name: "A_file.txt".to_owned(),
            kind: FileKind::File
        }
    );
    let over = sfs.list_dir_bounded(b, Some(2)).unwrap_err();
    assert!(over.to_atom() == atom(builtin_atom::ALLOC_FAILED) && over.reason() == IoReason::Limit);
    assert!(is_budget(over.to_port_error()));

    assert_eq!(
        sfs.read_file_bounded(&j(b, "b_file.txt"), Some(16))?,
        b"hello"
    );
    assert!(fs_budget(
        sfs.read_file_bounded(&j(b, "b_file.txt"), Some(2))
    ));
    let proc_fs = SandboxedFs::new(PortCaps::deny_all().allow_read("/")?);
    let pid_stat = format!("/proc/{}/stat", std::process::id());
    assert!(fs_budget(proc_fs.read_file_bounded(&pid_stat, Some(4))));

    // Radix sort oracle across 80 entries with shared prefixes & varied lengths.
    let sort_dir = box_dir.join("radix_oracle");
    fs::create_dir(&sort_dir)?;
    let mut exp_names = Vec::new();
    for i in 0..80usize {
        let r = (i * 29 + 7) % 80;
        let nm = if i % 5 == 0 {
            format!("pfx_{r:02}")
        } else {
            format!("pfx_{r:02}_t_{i:02}")
        };
        fs::write(sort_dir.join(&nm), b"1")?;
        exp_names.push(nm);
    }
    exp_names.sort();
    let got_n: Vec<String> = sfs
        .list_dir(sort_dir.to_str().expect("u"))?
        .into_iter()
        .map(|e| e.name)
        .collect();
    assert_eq!(got_n, exp_names);

    // Anti-TOCTOU symlink escape checks.
    for esc in [
        "escape_link",
        "escape_link/secret.txt",
        "../outside/secret.txt",
    ] {
        assert!(fs_denied(sfs.list_dir(&j(b, esc))));
    }
    assert!(fs_denied(sfs.read_file_bounded(&j(b, "file_link"), None)));
    assert!(fs_denied(sfs.write_file_durable(
        &j(b, "file_link"),
        b"p",
        false
    )));
    for ed in [DirEdit::Remove, DirEdit::RemoveTree] {
        assert!(fs_denied(sfs.apply_dir_edit(&j(b, "escape_link"), ed)));
    }
    assert!(fs_denied(
        sfs.apply_dir_edit(&j(b, "escape_link/s"), DirEdit::CreateParents)
    ));
    assert!(fs_denied(sfs.apply_dir_edit(b, DirEdit::RemoveTree)));
    assert_eq!(
        sfs.list_dir(&j(b, "bad\0p")).unwrap_err().reason(),
        IoReason::BadName
    );

    // `#removeTree` unlinks internal symlink WITHOUT touching `outside`.
    sfs.apply_dir_edit(&j(b, "deep/a/b"), DirEdit::RemoveTree)?;
    sfs.apply_dir_edit(&j(b, "deep"), DirEdit::RemoveTree)?;
    assert!(
        !box_dir.join("deep").exists() && fs::read(outside.join("secret.txt"))? == b"TOP_SECRET"
    );
    assert!(
        sfs.apply_dir_edit(&j(b, "deep"), DirEdit::RemoveTree)
            .unwrap_err()
            .is_not_found()
    );
    for ed in [DirEdit::Remove, DirEdit::RemoveTree] {
        assert_eq!(
            sfs.apply_dir_edit(&j(b, "b_file.txt"), ed)
                .unwrap_err()
                .reason(),
            IoReason::NotADirectory
        );
    }
    sfs.apply_dir_edit(&j(b, "sub_z"), DirEdit::Remove)?;

    // `#delete` removes file/symlink without touching target; rejects dir with `#notAFile`.
    sfs.delete_file(&j(b, "file_link"))?;
    assert_eq!(fs::read(outside.join("secret.txt"))?, b"TOP_SECRET");
    sfs.apply_dir_edit(&j(b, "keep_dir"), DirEdit::Create)?;
    assert_eq!(
        sfs.delete_file(&j(b, "keep_dir")).unwrap_err().reason(),
        IoReason::NotAFile
    );
    let nf = sfs.delete_file(&j(b, "keep_dir/missing.txt")).unwrap_err();
    assert!(nf.is_not_found() && nf.to_atom() == atom(builtin_atom::NOT_FOUND));
    assert!(matches!(nf.to_port_error(), PortError::NotFound { .. }));
    assert_eq!(
        sfs.read_file_bounded(&j(b, "keep_dir"), None)
            .unwrap_err()
            .reason(),
        IoReason::NotAFile
    );
    assert!(
        fs_denied(sfs.read_file_bounded(out_s, None))
            && fs_denied(sfs.write_file_durable(out_s, b"x", false))
    );
    assert!(
        fs_denied(sfs.write_file_durable(b, b"x", false))
            && fs_denied(sfs.delete_file(out_s))
            && fs_denied(sfs.delete_file(b))
    );
    let miss_f = j(b, "no_dir/f");
    assert!(
        sfs.read_file_bounded(&miss_f, None)
            .unwrap_err()
            .is_not_found()
    );
    assert!(
        sfs.write_file_durable(&miss_f, b"x", false)
            .unwrap_err()
            .is_not_found()
    );
    assert!(sfs.delete_file(&miss_f).unwrap_err().is_not_found());
    let no_sub = j(b, "no_dir/sub");
    for ed in [DirEdit::Create, DirEdit::Remove, DirEdit::RemoveTree] {
        assert!(sfs.apply_dir_edit(&no_sub, ed).unwrap_err().is_not_found());
    }
    let ml = j(b, "missing_leaf");
    assert!(
        sfs.apply_dir_edit(&ml, DirEdit::Remove)
            .unwrap_err()
            .is_not_found()
    );

    // Multi-grant specificity sort + OS permission-denied paths on unreadable/read-only dirs.
    let ms = j(b, "keep_dir");
    let multi_fs = SandboxedFs::new(PortCaps::deny_all().allow_read(b)?.allow_read(&ms)?);
    assert!(multi_fs.list_dir(&ms)?.is_empty());
    let (ro_tree, rt) = (box_dir.join("ro_tree"), DirEdit::RemoveTree);
    let ro_sub = ro_tree.join("sub");
    fs::create_dir_all(&ro_sub)?;
    fs::write(ro_sub.join("locked.txt"), b"x")?;
    let (ro_s, sub_s) = (ro_tree.to_str().expect("u"), ro_sub.to_str().expect("u"));
    let cm = |p: &Path, m| fs::set_permissions(p, fs::Permissions::from_mode(m));
    cm(&ro_sub, 0o555)?;
    let r_ro = sfs.apply_dir_edit(ro_s, rt);
    cm(&ro_sub, 0o444)?;
    let (r_ls4, r_rm4) = (sfs.list_dir(sub_s), sfs.apply_dir_edit(sub_s, rt));
    cm(&ro_sub, 0o000)?;
    let (r_no, r_root) = (sfs.apply_dir_edit(ro_s, rt), sfs.apply_dir_edit(sub_s, rt));
    cm(&ro_sub, 0o755)?;
    cm(&ro_tree, 0o555)?;
    let r_par = sfs.apply_dir_edit(ro_s, rt);
    cm(&ro_tree, 0o755)?;
    assert!(r_ro.is_err() && r_ls4.is_err() && r_rm4.is_err());
    assert!(r_no.is_err() && r_root.is_err() && r_par.is_err());
    sfs.apply_dir_edit(ro_s, rt)?;

    // Non-UTF-8 entry fails `fs::dir` with `#badName` + escaped hex.
    let bad_dir = box_dir.join("non_utf8_dir");
    fs::create_dir(&bad_dir)?;
    let bad_name = OsStr::from_bytes(b"bad_\xff_entry");
    fs::write(bad_dir.join(bad_name), b"x")?;
    let bad_err = sfs.list_dir(bad_dir.to_str().expect("utf8")).unwrap_err();
    assert!(bad_err.reason() == IoReason::BadName && bad_err.to_string().contains("\\xff"));
    fs::remove_file(bad_dir.join(bad_name))?;

    // Post-construction grant-root & ancestor-directory symlink swaps MUST fail closed!
    fs::rename(&box_dir, tmp.0.join("moved_sandbox"))?;
    symlink(&outside, &box_dir)?;
    let sw = sfs.list_dir(b).unwrap_err();
    assert!(sw.to_atom() == atom(builtin_atom::PERMISSION_DENIED) && is_denied(sw.to_port_error()));

    let (anc_p, dec_p) = (tmp.0.join("anc_p"), tmp.0.join("dec_p"));
    let (anc_c, dec_c) = (anc_p.join("inner"), dec_p.join("inner"));
    fs::create_dir_all(&anc_c)?;
    fs::create_dir_all(&dec_c)?;
    let anc_s = anc_c.to_str().expect("utf8");
    let anc_fs = SandboxedFs::new(PortCaps::deny_all().allow_read(anc_s)?);
    assert!(anc_fs.list_dir(anc_s)?.is_empty());
    fs::rename(&anc_p, tmp.0.join("anc_moved"))?;
    symlink(&dec_p, &anc_p)?;
    assert!(fs_denied(anc_fs.list_dir(anc_s)));
    Ok(())
}

#[test]
fn close_failure_durability_never_silently_succeeds() -> TestResult {
    struct MockSink {
        buf: Vec<u8>,
        eintr: usize,
        fail_sync: bool,
        close_err: Option<io::ErrorKind>,
    }
    impl Write for MockSink {
        fn write(&mut self, data: &[u8]) -> io::Result<usize> {
            if self.eintr > 0 {
                self.eintr -= 1;
                return Err(io::Error::new(io::ErrorKind::Interrupted, "EINTR"));
            }
            self.buf.extend_from_slice(data);
            Ok(data.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    impl DurableCloseWrite for MockSink {
        fn sync_durable(&self) -> io::Result<()> {
            if self.fail_sync {
                Err(io::Error::from_raw_os_error(5))
            } else {
                Ok(())
            }
        }
        fn close_durable(self) -> io::Result<()> {
            self.close_err
                .map_or(Ok(()), |k| Err(io::Error::new(k, "close")))
        }
    }
    let mk = |e, s, c| MockSink {
        buf: Vec::new(),
        eintr: e,
        fail_sync: s,
        close_err: c,
    };
    write_and_close_durable(mk(2, false, None), "/ok", b"data")?;
    let se = write_and_close_durable(mk(0, true, None), "/sync", b"data").unwrap_err();
    assert_eq!(se.reason(), IoReason::DeviceError);
    let ce_sink = mk(0, false, Some(io::ErrorKind::StorageFull));
    let ce = write_and_close_durable(ce_sink, "/nfs", b"data").unwrap_err();
    assert!(ce.reason() == IoReason::NoSpace && io_op(ce.to_port_error(), "fs.close"));
    Ok(())
}

#[test]
fn threefish256_kat_seeded_random_and_structured_log_sanitization() -> TestResult {
    let cfg = [0x0000_0001_3341_4853u64, 0x0000_0000_0000_0100, 0, 0];
    let e = threefish256_encrypt([0; 4], [32, (1 << 63) | (1 << 62) | (4 << 56)], cfg);
    let iv = [e[0] ^ cfg[0], e[1] ^ cfg[1], e[2] ^ cfg[2], e[3] ^ cfg[3]];
    assert_eq!(
        iv,
        [
            0xfc9d_a860_d048_b449,
            0x2fca_6647_9fa7_d833,
            0xb33b_c389_6656_840f,
            0x6a54_e920_fde8_da69
        ]
    );
    let ct0 = threefish256_encrypt([0; 4], [0; 2], [0; 4]);
    assert_eq!(
        ct0,
        [
            0x94ee_ea8b_1f2a_da84,
            0xadf1_0331_3eae_6670,
            0x9524_19a1_f4b1_6d53,
            0xd83f_13e6_3c9f_6b11
        ]
    );
    assert_eq!(threefish256_decrypt([0; 4], [0; 2], ct0), [0; 4]);

    let mut leb = Vec::new();
    for v in [0u64, 127, 128, u64::MAX] {
        encode_leb128_u64(v, &mut leb);
    }
    assert_eq!(&leb[..4], &[0, 127, 0x80, 0x01]);
    let (k1, k2) = (
        encode_keypath_leb128(&[1, 23]),
        encode_keypath_leb128(&[12, 3]),
    );
    assert!(k1 != k2 && encode_keypath_leb128(&[1]) != encode_keypath_leb128(&[1, 0]));

    let mut r1 = SeededRandom::from_u64(0xDEAD_BEEF_CAFE_BABE, &[1, 2, 3]);
    let mut r2 = SeededRandom::from_u64(0xDEAD_BEEF_CAFE_BABE, &[1, 2, 3]);
    let mut r_diff = SeededRandom::from_u64(0xDEAD_BEEF_CAFE_BABE, &[1, 2, 4]);
    assert!(r1.per_draw_key() == r2.per_draw_key() && r1.per_draw_key() != r_diff.per_draw_key());
    let (mut full, mut split, mut other) = ([0u8; 73], [0u8; 73], [0u8; 73]);
    r1.fill_bytes(&mut full);
    for r in [0..1, 1..8, 8..40, 40..73] {
        r2.fill_bytes(&mut split[r]);
    }
    r_diff.fill_bytes(&mut other);
    assert!(full == split && full != other);

    let mut r_empty = SeededRandom::from_framed_keypath([7u8; 32], &[]);
    let long_kp: Vec<u64> = (0..40).map(|i| 10_000 + i * 131).collect();
    let mut r_long = SeededRandom::new([7u8; 32], &long_kp);
    assert!(r_empty.next_u64() != r_long.next_u64() && r_empty.below(0).is_none());
    for _ in 0..32 {
        assert!(r_empty.below(7).expect("nonzero") < 7);
    }
    let heap = RtHeap::with_memory_limit(16);
    assert_eq!(r_long.bytes_bounded(16, Some(&heap))?.len(), 16);
    let eb = r_long.bytes_bounded(32, Some(&heap)).unwrap_err();
    assert!(eb.to_atom() == atom(builtin_atom::ALLOC_FAILED) && is_budget(eb.to_port_error()));

    let clk = ClockReading {
        wall_ns: 1000,
        monotonic_ns: 500,
    };
    let mut den = StructuredLogger::new(
        PortCaps::deny_all(),
        LogMode::Precise,
        LogClock::injected(clk, 5),
    );
    let perm = den.log(kp(&[0]), "nope").unwrap_err();
    assert!(den.log_lines(&kp(&[0]), "a") == Err(LogError::PermissionDenied));
    assert!(den.discard_region(kp(&[0])) == Err(LogError::PermissionDenied));
    assert!(
        perm == LogError::PermissionDenied
            && perm.to_atom() == atom(builtin_atom::PERMISSION_DENIED)
    );
    assert!(is_denied(perm.to_port_error()));

    let caps_log = PortCaps::deny_all().with_log(true);
    let mut pr = StructuredLogger::new(
        caps_log.clone(),
        LogMode::Precise,
        LogClock::injected(clk, 10),
    );
    assert_eq!(pr.mode(), LogMode::Precise);
    pr.log(kp(&[2, 1]), "two")?;
    pr.log(kp(&[]), "root msg")?;
    pr.log(kp(&[1, 9]), "speculated")?;
    pr.log(kp(&[1, 2]), "one\n0 forged\x1b[31m\t\r\0\\\x07\u{202e}")?;
    pr.discard_region(kp(&[1, 9]))?;
    assert_eq!(pr.pending_len(), 3);
    pr.clock_mut().advance(100);
    let mut wire = Vec::new();
    assert_eq!(pr.flush_to_writer(&mut wire)?, 3);
    let lines: Vec<&str> = std::str::from_utf8(&wire)?.lines().collect();
    let exp_l = vec![
        "root root msg",
        "1.2 one\\n0 forged\\u{001b}[31m\\t\\r\\0\\\\\\u{0007}\\u{202e}",
        "2.1 two",
    ];
    assert_eq!(lines, exp_l);

    let mut esc_buf = String::new();
    escape_log_text("a\u{0085}\u{2028}b", &mut esc_buf);
    assert!(esc_buf == "a\\u{0085}\\u{2028}b" && escaped("ok") == "ok");

    let mut obs = StructuredLogger::new(caps_log, LogMode::AsObserved, LogClock::SystemBoottime);
    obs.clock_mut().advance(10);
    obs.log_lines(&kp(&[4, 0]), "line1\r\nline2\rline3")?;
    obs.log_lines(&kp(&[4, 0]), "trailing\n")?;
    obs.discard_region(kp(&[4, 1]))?;
    assert_eq!(obs.emitted().len(), 5);
    assert!(obs.emitted()[0].clock.monotonic_ns > 0 && obs.emitted()[4].discarded);
    assert_eq!(obs.emitted()[4].rendered, "4.1 discarded\n");
    assert!(format!("{}", kp(&[])) == "root" && format!("{}", kp(&[4, 1])) == "4.1");
    assert_eq!(kp(&[4, 1]).as_slice(), &[4, 1]);

    struct FailWriter;
    impl Write for FailWriter {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            Err(io::Error::new(io::ErrorKind::BrokenPipe, "closed"))
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let io_err = obs.flush_to_writer(&mut FailWriter).unwrap_err();
    assert!(
        io_err.to_atom() == atom(builtin_atom::IO_ERROR)
            && io_op(io_err.to_port_error(), "log.write")
    );
    Ok(())
}

#[test]
fn net_host_loopback_tcp_udp_budget_timeout_and_dag_finalizer() -> TestResult {
    let deny_host = NetHost::new(PortCaps::deny_all());
    let lo_zero: SocketAddr = "127.0.0.1:0".parse()?;
    let pe = deny_host.listen(lo_zero).unwrap_err();
    assert!(pe.to_rt_error().is_none() && pe.to_atom() == atom(builtin_atom::PERMISSION_DENIED));
    assert!(is_denied(pe.to_port_error()) && net_denied(deny_host.bind_udp(lo_zero)));
    assert!(net_denied(deny_host.connect("127.0.0.1:9".parse()?, None)));

    let caps = PortCaps::deny_all()
        .allow_net_listen(NetGrant::loopback_v4(PortRange::any()))
        .allow_net_connect(NetGrant::loopback_v4(PortRange::ephemeral()));
    let host = NetHost::new(caps);
    assert_eq!(host.caps().net_listen.len(), 1);

    let listener = host.listen(lo_zero)?;
    let addr = listener.local_addr()?;
    assert!(host.listen(addr).is_err());
    let mut client = host.connect(addr, Some(Duration::from_secs(2)))?;
    let (mut server, peer) = listener.accept()?;
    assert!(client.peer_addr()? == addr && client.local_addr()? == peer);
    client.set_nodelay(true)?;
    server.set_nodelay(true)?;
    client.write_all(b"ping")?;
    assert_eq!(server.read_chunk_bounded(16, None)?, b"ping");

    server.set_nonblocking(true)?;
    let busy = server.read_chunk_bounded(16, None).unwrap_err();
    assert!(
        busy.to_atom() == atom(builtin_atom::IO_ERROR)
            && io_op(busy.to_port_error(), "net.tcp.read")
    );
    assert!(net_busy::<()>(Err(busy)));
    server.set_nonblocking(false)?;

    server.set_read_timeout(Some(Duration::from_millis(15)))?;
    server.set_write_timeout(Some(Duration::from_millis(500)))?;
    let to_err = server.read_chunk_bounded(16, None).unwrap_err();
    assert!(
        to_err.to_atom() == atom(builtin_atom::TIMEOUT)
            && io_op(to_err.to_port_error(), "net.tcp.read")
    );
    server.set_read_timeout(Some(Duration::from_secs(2)))?;

    client.write_frame(b"framed-message")?;
    assert_eq!(server.read_frame_bounded(64, None)?, b"framed-message");
    let tight = RtHeap::with_memory_limit(8);
    client.write_frame(b"too-large-for-heap-budget")?;
    let be = server.read_frame_bounded(1024, Some(&tight)).unwrap_err();
    assert_eq!(be.to_rt_error(), Some(RtError::OutOfMemory { bytes: 25 }));
    assert!(be.to_atom() == atom(builtin_atom::ALLOC_FAILED) && is_budget(be.to_port_error()));

    // Truncated body & EOF frame header paths.
    let mut c2 = host.connect(addr, None)?;
    let (mut s2, _) = listener.accept()?;
    c2.write_all(&10u32.to_le_bytes())?;
    c2.write_all(b"abc")?;
    c2.shutdown(Shutdown::Write)?;
    assert!(s2.read_frame_bounded(64, None).is_err() && s2.read_frame_bounded(64, None).is_err());
    client.shutdown(Shutdown::Both)?;
    listener.set_nonblocking(true)?;
    assert!(net_busy(listener.accept()));
    drop(listener);
    assert!(host.connect(addr, None).is_err());
    assert!(
        host.connect(addr, Some(Duration::from_millis(200)))
            .is_err()
    );
    assert!(io_op(
        NetError::Resource(ResourceError::CapacityOverflow).to_port_error(),
        "net.registry"
    ));

    let (mut u1, mut u2) = (host.bind_udp(lo_zero)?, host.bind_udp(lo_zero)?);
    let u2_addr = u2.local_addr()?;
    assert!(host.bind_udp(u2_addr).is_err());
    assert_eq!(u1.send_to(host.caps(), b"udp-hello", u2_addr)?, 9);
    let (dg, from) = u2.recv_from_bounded(64, None)?;
    assert!(dg == b"udp-hello" && from == u1.local_addr()?);
    assert!(net_denied(u1.send_to(
        host.caps(),
        b"x",
        "127.0.0.1:80".parse()?
    )));
    assert!(net_budget(u2.recv_from_bounded(64, Some(&tight))));
    u2.set_nonblocking(true)?;
    assert!(net_busy(u2.recv_from_bounded(64, None)));
    u2.set_nonblocking(false)?;
    u2.set_read_timeout(Some(Duration::from_millis(15)))?;
    u1.set_write_timeout(Some(Duration::from_millis(500)))?;
    assert!(net_timeout(u2.recv_from_bounded(64, None)));

    assert_eq!(NetResourceTable::new().open_count(), 0);
    let mut tbl = NetResourceTable::with_capacity(8);
    let mut reg = ResourceFinalizerRegistry::new();
    let h_lis = host.listen_registered(lo_zero, &[], &mut tbl, &mut reg)?;
    let lis_addr = tbl.tcp_listener(h_lis)?.local_addr()?;
    let h_cli = host.connect_registered(lis_addr, None, &[], &mut tbl, &mut reg)?;
    let (h_srv, _) = NetHost::accept_registered(h_lis, &mut tbl, &mut reg)?;
    let h_udp = host.bind_udp_registered(lo_zero, &[], &mut tbl, &mut reg)?;
    assert!(tbl.open_count() == 4 && tbl.udp_socket(h_udp)?.local_addr()?.port() > 0);
    tbl.tcp_stream_mut(h_cli)?.write_all(b"hi")?;
    assert_eq!(
        tbl.tcp_stream_mut(h_srv)?.read_chunk_bounded(8, None)?,
        b"hi"
    );
    assert!(matches!(
        reg.release_one(h_lis.resource_id(), &mut tbl),
        Err(ResourceError::HasActiveDependents { .. })
    ));
    let mut order = Vec::new();
    assert_eq!(
        reg.release_all_with_observer(&mut tbl, |id, l| order.push((id, l))),
        4
    );
    assert!(tbl.open_count() == 0 && tbl.closed_count() == 4);
    let pos = |id| order.iter().position(|&(x, _)| x == id).expect("id");
    assert!(pos(h_srv.resource_id()) < pos(h_lis.resource_id()));
    let ce = tbl.tcp_stream_mut(h_cli).unwrap_err();
    assert!(matches!(ce, NetError::ClosedHandle { slot } if slot == h_cli.slot()));
    assert!(
        io_op(ce.to_port_error(), "net.handle")
            && tbl.tcp_listener(h_lis).is_err()
            && tbl.udp_socket(h_udp).is_err()
    );
    let deny_h = NetHost::new(PortCaps::deny_all());
    let (r1, r2, r3) = (
        deny_h.connect_registered(lo_zero, None, &[], &mut tbl, &mut reg),
        deny_h.listen_registered(lo_zero, &[], &mut tbl, &mut reg),
        deny_h.bind_udp_registered(lo_zero, &[], &mut tbl, &mut reg),
    );
    assert!(net_denied(r1) && net_denied(r2) && net_denied(r3));
    assert!(NetHost::accept_registered(h_lis, &mut tbl, &mut reg).is_err());
    assert!(net_budget(server.read_chunk_bounded(64, Some(&tight))));
    Ok(())
}

#[test]
fn proc_host_sandbox_env_budget_stop_protocol_and_dag_finalizer() -> TestResult {
    assert!(
        ExitCode::OK.code() == 0
            && DEFAULT_STOP_GRACE_NS == 10_000_000_000
            && DEFAULT_WARN_AFTER_NS == 2_000_000_000
    );
    assert!(
        ExitCode::OK.is_ok()
            && !ExitCode::OK.is_reserved_runtime()
            && !ExitCode::from_u8(42).is_reserved_runtime()
    );
    assert!(
        ExitCode::UNHANDLED_FAILURE.is_reserved_runtime()
            && ExitCode::CLI_USAGE.is_reserved_runtime()
            && ExitCode::LIMIT_OR_FAULT.is_reserved_runtime()
    );
    assert!(ExitCode::from_raw(-1).is_none() && ExitCode::from_raw(256).is_none());
    assert_eq!(ExitCode::from_raw(7), Some(ExitCode::from_u8(7)));
    assert_eq!(ProcStatus::Ok.to_atom(), atom(builtin_atom::OK));
    assert!(ProcStatus::Ok.is_ok() && ProcStatus::Timeout.to_atom() == atom(builtin_atom::TIMEOUT));
    let oom = atom(builtin_atom::OUT_OF_MEMORY);
    assert!(ProcStatus::OutOfMemory(OomCause::Limit).to_atom() == oom);
    assert!(ProcStatus::OutOfMemory(OomCause::System).to_atom() == oom);
    assert!(ProcStatus::Exit(ExitCode::from_u8(9)).to_atom() == atom(builtin_atom::IO_ERROR));
    let bg = KillPolicy::term(0, None).unwrap_err();
    assert!(bg.to_rt_error().is_none() && bg.to_atom() == atom(builtin_atom::INVALID_LIMIT));
    assert!(matches!(bg.to_port_error(), PortError::InvalidPath { .. }));
    let pe_reg = ProcError::Resource(ResourceError::CapacityOverflow).to_port_error();
    assert!(io_op(pe_reg, "proc.registry"));

    let tmp = TempDirGuard::new("proc")?;
    let (sub, out) = (tmp.0.join("work"), tmp.0.join("out_cwd"));
    fs::create_dir_all(&sub)?;
    fs::create_dir_all(&out)?;
    symlink(&out, sub.join("cwd_escape"))?;
    let sub_s = sub.to_str().expect("utf8");
    let caps = PortCaps::deny_all()
        .allow_read(sub_s)?
        .allow_proc_spawn(ProcGrant::new("/usr/bin/env")?.allow_env("ALLOWED_VAR")?)
        .allow_proc_spawn(ProcGrant::new("/bin/sh")?.allow_env("ALLOWED_VAR")?)
        .allow_proc_spawn(ProcGrant::new("/bin/cat")?)
        .allow_proc_spawn(ProcGrant::new("/nonexistent_zed_proc_bin")?);
    let host = ProcHost::new(caps);
    assert_eq!(host.caps().proc_spawn.len(), 4);

    let sp = SpawnSpec::new;
    let db = host.spawn(&sp("/bin/sleep")).unwrap_err();
    assert!(db.to_atom() == atom(builtin_atom::PERMISSION_DENIED) && is_denied(db.to_port_error()));
    assert!(proc_denied(host.spawn(&sp("rel_bin")), "proc.spawn"));
    assert!(proc_denied(
        host.spawn(&sp("/usr/bin/env").with_env("NO", "1")),
        "proc.env"
    ));
    assert!(proc_denied(
        host.spawn(&sp("/bin/cat").with_cwd("/etc")),
        "fs.read"
    ));
    let esc_cwd = sp("/bin/cat").with_cwd(j(sub_s, "cwd_escape"));
    assert!(proc_denied(host.spawn(&esc_cwd), "fs.read"));
    let zk = KillPolicy::Term {
        grace_ns: 0,
        warn_after_ns: None,
    };
    assert!(matches!(
        host.spawn(&sp("/bin/cat").with_kill_policy(zk)),
        Err(ProcError::InvalidGrace)
    ));
    let miss = host.spawn(&sp("/nonexistent_zed_proc_bin")).unwrap_err();
    assert!(
        miss.to_atom() == atom(builtin_atom::IO_ERROR) && io_op(miss.to_port_error(), "proc.spawn")
    );

    let es = sp("/usr/bin/env")
        .with_env("ALLOWED_VAR", "zed_ok")
        .with_cwd(sub_s);
    let eo = host.run(&es, None, None)?;
    assert!(
        eo.status == ProcStatus::Ok && String::from_utf8(eo.stdout)?.trim() == "ALLOWED_VAR=zed_ok"
    );
    let co = host.run(
        &sp("/bin/cat").with_max_output_bytes(1024),
        Some(b"echo"),
        None,
    )?;
    assert!(co.status == ProcStatus::Ok && co.stdout == b"echo");
    let big_cmd = "i=0; l='0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef'; while [ $i -lt 1200 ]; do printf '%s\\n' \"$l\"; printf '%s\\n' \"$l\" >&2; i=$((i+1)); done; exit 42";
    let big = host.run(&sh(big_cmd), None, None)?;
    assert!(
        big.status == ProcStatus::Exit(ExitCode::from_u8(42))
            && big.stdout.len() > 70_000
            && big.stderr.len() > 70_000
    );

    let tight = RtHeap::with_memory_limit(128);
    let sp_out =
        sh_kill("while true; do printf '0123456789abcdef'; done").with_max_output_bytes(1024);
    let be = host.run(&sp_out, None, Some(&tight)).unwrap_err();
    assert!(
        proc_budget::<()>(Err(be.clone()), 128)
            && matches!(be.to_rt_error(), Some(RtError::OutOfMemory { .. }))
    );
    assert!(be.to_atom() == atom(builtin_atom::ALLOC_FAILED) && is_budget(be.to_port_error()));
    let sp_err = sh_kill("while true; do printf '0123456789abcdef' >&2; done");
    assert!(proc_budget(host.run(&sp_err, None, Some(&tight)), 128));

    let pol30 = KillPolicy::term(30_000_000, None)?;
    let s1 = sh("sleep 30")
        .with_kill_policy(pol30)
        .with_timeout_ns(25_000_000);
    let s2 = sh_kill("while true; do printf x; sleep 0.005; done").with_timeout_ns(20_000_000);
    let s3 = sh_kill("sleep 30").with_timeout_ns(0);
    assert!(host.run(&s1, None, None)?.status == ProcStatus::Timeout);
    assert!(host.run(&s2, None, None)?.status == ProcStatus::Timeout);
    assert!(host.run(&s3, None, None)?.status == ProcStatus::Timeout);
    let no_cwd = sp("/bin/cat").with_cwd(j(sub_s, "no_such_cwd"));
    assert!(host.spawn(&no_cwd).is_err());
    assert!(proc_denied(
        host.run(&sp("/bin/sleep"), None, None),
        "proc.spawn"
    ));

    // `#1077` SIGTERM-trap + grandchild escalation -> SIGKILL kills entire process group!
    let marker = sub.join("trap_ready");
    let m_s = marker.to_str().expect("utf8");
    let trap_cmd =
        format!("trap '' TERM; sleep 30 & printf ok > '{m_s}'; while true; do sleep 1; done");
    let mut stub =
        host.spawn(&sh(&trap_cmd).with_kill_policy(KillPolicy::term(35_000_000, None)?))?;
    for _ in 0..100 {
        if marker.exists() {
            break;
        }
        thread::sleep(Duration::from_millis(5));
    }
    assert!(marker.exists());
    let spid = stub.pid();
    assert!(spid > 0 && !stub.is_reaped() && stub.try_wait()?.is_none());
    stub.write_and_close_stdin(b"")?;
    stub.write_and_close_stdin(b"")?;
    assert!(stub.stop() == ProcStatus::Signal(9) && stub.stop() == ProcStatus::Signal(9));
    assert!(stub.is_reaped() && !stub.pgroup_alive() && dead_pid(spid));

    let mut pol =
        host.spawn(&sh("sleep 30").with_kill_policy(KillPolicy::term(300_000_000, None)?))?;
    assert_eq!(pol.stop(), ProcStatus::Signal(15));
    let mut quick = host.spawn(&sh("exit 0"))?;
    while quick.try_wait()?.is_none() {
        thread::sleep(Duration::from_millis(2));
    }
    assert!(quick.try_wait()? == Some(ProcStatus::Ok) && quick.wait()? == ProcStatus::Ok);
    let mut done = host.spawn(&sh("exit 0"))?;
    thread::sleep(Duration::from_millis(30));
    assert_eq!(done.stop(), ProcStatus::Ok);
    let drop_pid = { host.spawn(&sh_kill("sleep 30"))?.pid() };
    assert!(dead_pid(drop_pid));

    let (mut pt, mut pr) = (ProcResourceTable::new(), ResourceFinalizerRegistry::new());
    let p1 = host.spawn_registered(&sh_kill("sleep 30"), &[], &mut pt, &mut pr)?;
    let p2 = host.spawn_registered(&sh_kill("sleep 30"), &[p1.resource_id()], &mut pt, &mut pr)?;
    let (pid1, pid2) = (pt.child_mut(p1)?.pid(), pt.child_mut(p2)?.pid());
    assert_eq!(pt.active_count(), 2);
    let mut rel = Vec::new();
    assert_eq!(
        pr.release_all_with_observer(&mut pt, |id, _| rel.push(id)),
        2
    );
    assert!(
        rel == vec![p2.resource_id(), p1.resource_id()]
            && pt.active_count() == 0
            && pt.stopped_count() == 2
    );
    assert!(dead_pid(pid1) && dead_pid(pid2));
    let cp = pt.child_mut(p1).unwrap_err();
    assert!(matches!(cp, ProcError::ClosedHandle { slot } if slot == p1.slot()));
    assert!(io_op(cp.to_port_error(), "proc.handle"));
    let deny_r = host.spawn_registered(&sp("/bin/sleep"), &[], &mut pt, &mut pr);
    assert!(proc_denied(deny_r, "proc.spawn"));
    Ok(())
}
