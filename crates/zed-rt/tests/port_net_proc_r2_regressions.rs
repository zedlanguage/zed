//! `#1077` Round-2 security and soundness regressions for `R5-01a/net-proc`:
//! - `ProcHost::run` enforces `spec.timeout_ns` even after child closes `stdout`/`stderr`.
//! - Opaque `HostPattern` enforces canonical CIDR masking, prefix bounds, and case folding.
//! - `NetHost::listen` / `bind_udp` verify OS-assigned ephemeral ports on port-`0` binds.
//! - `SandboxedFs` supports `"."` relative read/write grants while blocking escapes.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::path::{Path, PathBuf};
use std::time::Instant;

use zed_rt::PortCaps;
use zed_rt::port_fs::{DirEdit, FsError, SandboxedFs};
use zed_rt::port_net::{HostPattern, NetError, NetGrant, NetHost, PortRange};
use zed_rt::port_proc::{KillPolicy, ProcGrant, ProcHost, ProcStatus, SpawnSpec};

type TestResult = Result<(), Box<dyn Error>>;

struct CleanupDir(PathBuf);
impl Drop for CleanupDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn proc_run_enforces_timeout_after_child_closes_stdout_and_stderr() -> TestResult {
    let dir = std::env::temp_dir().join(format!("zed_rt_r2_proc_{}", std::process::id()));
    fs::create_dir_all(&dir)?;
    let _guard = CleanupDir(dir.clone());
    let pid_file = dir.join("child.pid");
    let pid_path = pid_file.to_str().expect("utf8 path");

    let caps = PortCaps::deny_all().allow_proc_spawn(ProcGrant::new("/bin/sh")?);
    let host = ProcHost::new(caps);

    // Child records its PID, closes BOTH stdout and stderr immediately, then sleeps 30s.
    let hang_cmd = format!("printf '%s' $$ > '{pid_path}'; exec >&- 2>&-; sleep 30");
    let hang_spec = SpawnSpec::new("/bin/sh")
        .with_args(["-c", &hang_cmd])
        .with_kill_policy(KillPolicy::ImmediateKill)
        .with_timeout_ns(35_000_000);
    let t0 = Instant::now();
    let out = host.run(&hang_spec, None, None)?;
    let elapsed_ms = t0.elapsed().as_millis();
    assert_eq!(out.status, ProcStatus::Timeout);
    assert!(
        elapsed_ms < 2_000,
        "timeout after pipe EOF took {elapsed_ms}ms (should not wait for 30s sleep)"
    );
    let pid_text = fs::read_to_string(&pid_file)?;
    let child_pid: i32 = pid_text.trim().parse()?;
    assert!(child_pid > 0);
    assert!(
        !Path::new(&format!("/proc/{child_pid}")).exists(),
        "timed-out child pid {child_pid} must be killed and reaped"
    );

    // Fast child closing pipes with generous timeout MUST still complete cleanly with `Ok`.
    let fast_spec = SpawnSpec::new("/bin/sh")
        .with_args(["-c", "exec >&- 2>&-; exit 0"])
        .with_timeout_ns(5_000_000_000);
    let fast_out = host.run(&fast_spec, None, None)?;
    assert_eq!(fast_out.status, ProcStatus::Ok);
    Ok(())
}

#[test]
fn host_pattern_opaque_invariants_zero_panic_and_canonical_intersection() -> TestResult {
    // Reject every out-of-range prefix length without panic.
    for bad_v4 in [33u8, 64, 128, u8::MAX] {
        assert!(HostPattern::ipv4_cidr(Ipv4Addr::LOCALHOST, bad_v4).is_err());
    }
    for bad_v6 in [129u8, 200, u8::MAX] {
        assert!(HostPattern::ipv6_cidr(Ipv6Addr::LOCALHOST, bad_v6).is_err());
    }

    // Unmasked host bits are canonically zeroed so equality, matching, and intersection hold.
    let v4_a = HostPattern::ipv4_cidr(Ipv4Addr::new(127, 9, 8, 7), 8)?;
    let v4_b = HostPattern::ipv4_cidr(Ipv4Addr::new(127, 0, 0, 0), 8)?;
    let v4_32 = HostPattern::ipv4_cidr(Ipv4Addr::new(127, 9, 8, 7), 32)?;
    assert_eq!(v4_a, v4_b);
    assert!(v4_a.matches_ip(IpAddr::V4(Ipv4Addr::new(127, 255, 1, 2))));
    assert_eq!(v4_a.intersect(&v4_32), Some(v4_32.clone()));
    assert_eq!(v4_32.intersect(&v4_a), Some(v4_32));

    let v6_a = HostPattern::ipv6_cidr(Ipv6Addr::new(0xfe80, 0, 0, 0, 0x1234, 0, 0, 0x99), 64)?;
    let v6_b = HostPattern::ipv6_cidr(Ipv6Addr::new(0xfe80, 0, 0, 0, 0, 0, 0, 0), 64)?;
    let v6_128 = HostPattern::ipv6_cidr(Ipv6Addr::new(0xfe80, 0, 0, 0, 0x1234, 0, 0, 0x99), 128)?;
    assert_eq!(v6_a, v6_b);
    assert_eq!(v6_a.intersect(&v6_128), Some(v6_128.clone()));

    // ExactHost always folds ASCII case canonically so intersection is case-invariant.
    let h_upper = HostPattern::exact_host("API.Example.COM")?;
    let h_lower = HostPattern::exact_host("api.example.com")?;
    assert_eq!(h_upper, h_lower);
    assert_eq!(h_upper.intersect(&h_lower), Some(h_lower));
    assert!(h_upper.matches_host("aPi.eXaMpLe.CoM"));
    Ok(())
}

#[test]
fn net_host_port_zero_bind_enforces_actual_os_assigned_port() -> TestResult {
    let lo_zero: SocketAddr = "127.0.0.1:0".parse()?;
    let narrow_caps =
        PortCaps::deny_all().allow_net_listen(NetGrant::loopback_v4(PortRange::new(0, 100)?));
    let narrow_host = NetHost::new(narrow_caps);

    let tcp_err = narrow_host.listen(lo_zero).unwrap_err();
    assert!(matches!(
        tcp_err,
        NetError::PermissionDenied {
            capability: "net.listen",
            ..
        }
    ));
    let udp_err = narrow_host.bind_udp(lo_zero).unwrap_err();
    assert!(matches!(
        udp_err,
        NetError::PermissionDenied {
            capability: "net.listen",
            ..
        }
    ));

    // `PortRange::any()` (0..=65535) and explicit single-port grants still succeed cleanly.
    let any_host = NetHost::new(
        PortCaps::deny_all().allow_net_listen(NetGrant::loopback_v4(PortRange::any())),
    );
    let lis = any_host.listen(lo_zero)?;
    let assigned = lis.local_addr()?;
    assert!(assigned.port() > 100);
    drop(lis);

    let udp = any_host.bind_udp(lo_zero)?;
    assert!(udp.local_addr()?.port() > 100);
    drop(udp);

    let exact_host = NetHost::new(
        PortCaps::deny_all()
            .allow_net_listen(NetGrant::loopback_v4(PortRange::single(assigned.port()))),
    );
    let _exact_udp = exact_host.bind_udp(assigned)?;
    Ok(())
}

#[test]
fn sandboxed_fs_dot_relative_grant_reads_writes_and_blocks_escapes() -> TestResult {
    let read_caps = PortCaps::deny_all().allow_read(".")?;
    let sfs_ro = SandboxedFs::new(read_caps);
    let root_entries = sfs_ro.list_dir(".")?;
    assert!(root_entries.iter().any(|e| e.name == "Cargo.toml"));
    let cargo_bytes = sfs_ro.read_file_bounded("Cargo.toml", Some(64 * 1024))?;
    assert!(!cargo_bytes.is_empty());
    assert!(matches!(
        sfs_ro.read_file_bounded("../Cargo.toml", None),
        Err(FsError::PermissionDenied { .. })
    ));
    assert!(matches!(
        sfs_ro.read_file_bounded("/etc/hostname", None),
        Err(FsError::PermissionDenied { .. })
    ));

    // Combining `"."` with `"/"` exercises the `grant == "."` rejection of absolute paths
    // before falling through to `"/"`.
    let both_caps = PortCaps::deny_all().allow_read(".")?.allow_read("/")?;
    let sfs_both = SandboxedFs::new(both_caps);
    let pid_stat = format!("/proc/{}/stat", std::process::id());
    assert!(
        !sfs_both
            .read_file_bounded(&pid_stat, Some(64 * 1024))?
            .is_empty()
    );
    assert!(
        !sfs_both
            .read_file_bounded("Cargo.toml", Some(64 * 1024))?
            .is_empty()
    );

    // Relative write + read + delete + removeTree strictly inside `"."` (cleaned up on Drop).
    let rel_dir = format!(".zed_rt_r2_dot_tmp_{}", std::process::id());
    let _guard = CleanupDir(PathBuf::from(&rel_dir));
    let rw_caps = PortCaps::deny_all().allow_read(".")?.allow_write(".")?;
    let sfs_rw = SandboxedFs::new(rw_caps);
    sfs_rw.apply_dir_edit(&rel_dir, DirEdit::Create)?;
    let rel_file = format!("{rel_dir}/note.txt");
    sfs_rw.write_file_durable(&rel_file, b"relative-dot-ok", true)?;
    assert_eq!(
        sfs_rw.read_file_bounded(&rel_file, Some(64))?,
        b"relative-dot-ok"
    );
    sfs_rw.delete_file(&rel_file)?;
    sfs_rw.apply_dir_edit(&rel_dir, DirEdit::RemoveTree)?;
    assert!(matches!(
        sfs_rw.write_file_durable("../zed_escape.txt", b"no", false),
        Err(FsError::PermissionDenied { .. })
    ));
    Ok(())
}
