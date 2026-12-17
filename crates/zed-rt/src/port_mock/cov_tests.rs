//! Targeted unit coverage for `port_cap::narrow`, `port_mock::{fs_double,host_impl,wire}`,
//! `port_proc::unix_pipes`, `port_host_ext`, and `port_std`.

use crate::port_cap::{NetGrant, PortCaps, PortError, PortRange, ProcGrant};
use crate::port_fs::DirEdit;
use crate::port_mock::{MockFs, MockPortHost};
use crate::port_proc::{ProcHost, SpawnSpec};
use crate::port_signal::SignalKind;
use crate::port_std::StdPortHost;
use crate::ports::RtPortHost;

type TestResult = Result<(), Box<dyn std::error::Error>>;

#[test]
fn cov_port_cap_narrow_and_mock_denied_branches() -> TestResult {
    let dir = std::env::temp_dir().join(format!("zed_r2a_cap_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::create_dir_all(&dir);
    let manifest = dir.join("zed.manifest");
    let _ = std::fs::write(&manifest, b"[package]\n");

    // Protected manifest basename check + "/" parent_or_dot closure.
    let dir_str = dir.to_string_lossy().into_owned();
    let caps_dir = PortCaps::default().allow_write(&dir_str)?;
    assert!(
        caps_dir
            .check_write_path(&manifest.to_string_lossy())
            .is_err()
    );
    let _ = PortCaps::default().allow_read("nonexistent_r2a_rel_file");
    let caps_root = PortCaps::default().allow_write("/")?;
    assert!(caps_root.check_write_path("/").is_ok());

    // MockFs denied & invalid path edges.
    let mut mfs = MockFs::new();
    let empty_caps = PortCaps::default();
    assert!(mfs.file_bytes("a/../b").is_none());
    assert!(mfs.delete_file(&empty_caps, "/a").is_err());
    assert!(mfs.list_dir(&empty_caps, "/").is_err());
    let _ = mfs.seed_file("/x/y.txt", b"hi");
    assert!(mfs.edit_dir(&empty_caps, "/z/w", DirEdit::Create).is_err());

    // MockPortHost denied capability branches across host_impl.
    let mut mh = MockPortHost::new(PortCaps::default());
    assert!(mh.stdin_read_line().is_err());
    assert!(mh.stdin_read_bytes_bounded(8).is_err());
    assert!(mh.stdout_write(b"x").is_err());
    assert!(mh.stderr_write(b"x").is_err());
    assert!(mh.file_read_bounded("/a", Some(8)).is_err());
    assert!(mh.file_write("/a", b"x").is_err());
    assert!(mh.clock_now().is_err());
    assert!(mh.signal_subscribe(SignalKind::SigInt).is_err());
    assert!(mh.signal_unsubscribe(SignalKind::SigInt).is_err());
    assert!(mh.signal_poll().is_err());

    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn cov_port_mock_wire_invalid_utf8_and_err_kind() {
    use super::wire::{Decoder, push_opt_bytes};
    let mut buf = Vec::new();
    push_opt_bytes(&mut buf, None);
    assert_eq!(buf, vec![0]);

    // Invalid UTF-8 string in Decoder::read_string.
    let mut bad_utf8 = Vec::new();
    bad_utf8.extend_from_slice(&2u64.to_le_bytes());
    bad_utf8.extend_from_slice(&[0xff, 0xfe]);
    let mut dec = Decoder::new(&bad_utf8);
    assert!(matches!(
        dec.read_string("utf8"),
        Err(PortError::CorruptReplayLog { .. })
    ));

    // Invalid bool flag in Decoder::read_flag.
    let mut dec_flag = Decoder::new(&[2u8]);
    assert!(matches!(
        dec_flag.read_flag("flag"),
        Err(PortError::CorruptReplayLog { .. })
    ));

    // Invalid err_kind tag in Decoder::read_err_kind.
    let mut dec2 = Decoder::new(&[0xfe]);
    assert!(matches!(
        dec2.read_err_kind(),
        Err(PortError::CorruptReplayLog { .. })
    ));
}

#[test]
fn cov_port_std_and_host_ext_tcp_udp_fs_and_proc_pipes() -> TestResult {
    let dir = std::env::temp_dir().join(format!("zed_r2a_std_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::create_dir_all(&dir);
    let fpath = dir.join("sample.txt");
    let _ = std::fs::write(&fpath, b"hello std");
    let dir_s = dir.to_string_lossy().into_owned();
    let file_s = fpath.to_string_lossy().into_owned();

    let pr = PortRange::new(0, 65535)?;
    let ng = NetGrant::loopback_v4(pr);
    let caps = PortCaps::default()
        .allow_read(&dir_s)?
        .allow_write(&dir_s)?
        .with_stdout(true)
        .with_stderr(true)
        .allow_net_listen(ng.clone())
        .allow_net_connect(ng);
    let mut host = StdPortHost::new(caps);

    // stdout / stderr zero-byte write (hits write_all_to_dyn cleanly).
    assert!(host.stdout_write(b"").is_ok());
    assert!(host.stderr_write(b"").is_ok());
    // stdin denied when not granted.
    assert!(host.stdin_read_bytes_bounded(4).is_err());

    // Protected manifest write denied via dir grant, allowed only with explicit manifest grant.
    let man_path = dir.join("zed.manifest");
    let man_s = man_path.to_string_lossy().into_owned();
    assert!(host.file_write(&man_s, b"x").is_err());
    let man_caps = PortCaps::default().allow_write(&man_s)?;
    let mut man_host = StdPortHost::new(man_caps);
    assert!(man_host.file_write(&man_s, b"ok").is_ok());

    // file_exists & file_list (existing + missing + denied).
    assert_eq!(host.file_exists(&file_s).ok(), Some(true));
    assert_eq!(
        host.file_exists(&dir.join("missing.txt").to_string_lossy())
            .ok(),
        Some(false)
    );
    let list = host.file_list(&dir_s).unwrap_or_default();
    assert!(list.contains(&"sample.txt".to_owned()));
    assert!(
        host.file_list(&dir.join("missing_dir").to_string_lossy())
            .is_err()
    );

    // TCP listen -> local_addr -> connect -> accept -> send -> recv -> wrong-handle -> close.
    let lid = host.net_tcp_listen("127.0.0.1:0")?;
    let laddr = host.net_local_addr(lid)?;
    let cid = host.net_tcp_connect(&laddr)?;
    let sid = host.net_tcp_accept(lid)?;
    assert!(host.net_local_addr(cid).is_ok());
    assert_eq!(host.net_tcp_send(cid, b"ping").ok(), Some(4));
    assert_eq!(host.net_tcp_recv(sid, 16).ok(), Some(b"ping".to_vec()));
    // Wrong handle types & invalid address errors.
    assert!(host.net_tcp_accept(cid).is_err());
    assert!(host.net_tcp_send(lid, b"x").is_err());
    assert!(host.net_tcp_recv(lid, 8).is_err());
    assert!(host.net_tcp_listen("not-an-addr").is_err());
    assert!(host.net_tcp_connect("not-an-addr").is_err());
    assert!(host.net_local_addr(999_999).is_err());
    assert!(host.net_close(cid).is_ok());
    assert!(host.net_close(sid).is_ok());
    assert!(host.net_close(lid).is_ok());
    assert!(host.net_close(lid).is_err());

    // UDP bind -> local_addr -> send_to -> recv_from -> wrong handle -> close.
    let u1 = host.net_udp_bind("127.0.0.1:0")?;
    let u2 = host.net_udp_bind("127.0.0.1:0")?;
    let u2_addr = host.net_local_addr(u2)?;
    assert_eq!(host.net_udp_send_to(u1, &u2_addr, b"hi").ok(), Some(2));
    assert_eq!(
        host.net_udp_recv_from(u2, 16).map(|(_, b)| b).ok(),
        Some(b"hi".to_vec())
    );
    assert!(host.net_udp_bind("not-an-addr").is_err());
    assert!(host.net_udp_send_to(u1, "not-an-addr", b"x").is_err());
    assert!(host.net_close(u1).is_ok());
    assert!(host.net_close(u2).is_ok());

    // Denied StdPortHost checks (clock, file_read, stdin_read_line).
    let mut denied = StdPortHost::new(PortCaps::default());
    assert!(denied.clock_now().is_err());
    assert!(denied.file_read_bounded(&file_s, Some(16)).is_err());
    assert!(denied.stdin_read_line().is_err());

    // ProcHost unix_pipes: child exits immediately with large stdin (EPIPE -> DoneOrClosed).
    let pg = ProcGrant::new("/bin/true")?;
    let proc_caps = PortCaps::default().allow_proc_spawn(pg);
    let proc_host = ProcHost::new(proc_caps);
    let big_stdin = vec![b'x'; 256 * 1024];
    let spec = SpawnSpec::new("/bin/true");
    for _ in 0..4 {
        let _ = proc_host.run(&spec, Some(&big_stdin), None);
    }

    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}
