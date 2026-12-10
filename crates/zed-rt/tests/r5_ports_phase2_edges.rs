//! Targeted edge-case coverage tests for Phase-2 `zed-rt` port hosts, mock net,
//! extended `ZEDRLOG3` recording/replay mismatches, `StdPortHost`, and `StoreTable`
//! (`R5-01a/port-types`, `R5-01a/net-proc`, `R5-01a/resilience`, `R5-01a/test-doubles`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::port_net::{NetGrant, PortRange};
use zed_rt::port_policy::QueuePushOutcome;
use zed_rt::port_proc::ProcGrant;
use zed_rt::rt_state_ext::{RtPolicyTable, RtStoreTable};
use zed_rt::store::StoreError;
use zed_rt::{
    MemoryPortHost, MockPortHost, PortCaps, PortError, RecordingHost, ReplayHost, ReplayLog,
    RtPortHost, StdPortHost,
};

type TestRes = Result<(), Box<dyn Error>>;

static NEXT_DIR: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = NEXT_DIR.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r5_edges_{tag}_{}_{}", std::process::id(), id));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn net_caps() -> PortCaps {
    PortCaps {
        stdin: true,
        stdout: true,
        stderr: true,
        clock: true,
        log: true,
        ..PortCaps::deny_all()
    }
    .allow_net_listen(NetGrant::loopback_v4(PortRange::any()))
    .allow_net_connect(NetGrant::loopback_v4(PortRange::any()))
}

#[test]
fn std_host_and_mock_net_missing_handles_and_wrong_socket_kinds() -> TestRes {
    let dir = TempDir::new("std")?;
    let p_str = dir.0.to_str().ok_or("non-utf8 temp dir")?.to_owned();
    let other = TempDir::new("other")?;
    let other_file = other.0.join("denied.txt");
    let other_s = other_file.to_str().ok_or("non-utf8")?.to_owned();

    let caps = net_caps().allow_read(&p_str)?.allow_write(&p_str)?;
    let mut std_host = StdPortHost::new(caps);
    // Missing handle branches in `port_host_ext.rs` (lines 62, 74, 84, 93, 117, 132):
    assert!(matches!(
        std_host.net_tcp_accept(999),
        Err(PortError::NotFound { .. })
    ));
    assert!(matches!(
        std_host.net_tcp_send(999, b"x"),
        Err(PortError::NotFound { .. })
    ));
    assert!(matches!(
        std_host.net_tcp_recv(999, 8),
        Err(PortError::NotFound { .. })
    ));
    assert!(matches!(
        std_host.net_local_addr(999),
        Err(PortError::NotFound { .. })
    ));
    assert!(matches!(
        std_host.net_udp_send_to(999, "127.0.0.1:9", b"x"),
        Err(PortError::NotFound { .. })
    ));
    assert!(matches!(
        std_host.net_udp_recv_from(999, 8),
        Err(PortError::NotFound { .. })
    ));
    // `port_std.rs` write denied when `write_paths` is non-empty but path is outside sandbox:
    assert!(matches!(
        std_host.file_write(&other_s, b"nope"),
        Err(PortError::PermissionDenied { .. })
    ));

    // Mock net edge cases in `port_net_mock.rs` (explicit non-zero port, missing handles, wrong socket kind):
    let mut mock = MockPortHost::new(net_caps());
    let lis = mock.net_tcp_listen("127.0.0.1:45123")?;
    assert_eq!(mock.net_local_addr(lis)?, "127.0.0.1:45123");
    assert!(matches!(
        mock.net_tcp_accept(999),
        Err(PortError::NotFound { .. })
    ));
    assert!(matches!(
        mock.net_local_addr(999),
        Err(PortError::NotFound { .. })
    ));
    // Calling UDP ops on a TCP listener handle hits wrong-kind Io error!
    assert!(matches!(
        mock.net_udp_send_to(lis, "127.0.0.1:45123", b"x"),
        Err(PortError::Io { .. })
    ));
    assert!(matches!(
        mock.net_udp_recv_from(lis, 16),
        Err(PortError::Io { .. })
    ));
    mock.net_close(lis)?;
    Ok(())
}

#[test]
fn replay_ext_recording_errors_and_replay_divergence_paths() -> TestRes {
    let dir = TempDir::new("rep")?;
    let p_str = dir.0.to_str().ok_or("non-utf8")?.to_owned();

    // 1. Record error outcomes for fs.list (denied), fs.exists (denied), stdin.read_bytes (denied), log.write (denied):
    let err_caps = PortCaps::deny_all().allow_read(&p_str)?;
    let mut rec_err = RecordingHost::new(MemoryPortHost::new(err_caps));
    assert!(rec_err.file_list("/outside/nope").is_err());
    assert!(rec_err.file_exists("/outside/nope").is_err());
    assert!(rec_err.stdin_read_bytes_bounded(4).is_err());
    assert!(rec_err.log_write("denied").is_err());
    let (_, err_log) = rec_err.into_parts();
    assert!(err_log.len() >= 4);

    // 2. Record happy events and trigger every divergence/budget mismatch branch in `replay_ext.rs`:
    let ok_caps = net_caps()
        .allow_read(&p_str)?
        .allow_proc_spawn(ProcGrant::new("/bin/echo")?);
    let inner = MockPortHost::new(ok_caps.clone())
        .with_stdin("abcdef")
        .with_file(&format!("{p_str}/a.txt"), b"hi")?;
    let mut rec = RecordingHost::new(inner);
    let _ = rec.stdin_read_bytes_bounded(6)?;
    let _ = rec.file_exists(&format!("{p_str}/a.txt"))?;
    let _ = rec.file_list(&p_str)?;
    rec.log_write("msg")?;
    let lis = rec.net_tcp_listen("127.0.0.1:0")?;
    let addr = rec.net_local_addr(lis)?;
    let cli = rec.net_tcp_connect(&addr)?;
    let srv = rec.net_tcp_accept(lis)?;
    let _ = rec.net_tcp_send(cli, b"hi")?;
    let _ = rec.net_tcp_recv(srv, 16)?;
    rec.net_close(cli)?;
    rec.net_close(srv)?;
    rec.net_close(lis)?;
    let log = ReplayLog::decode(&rec.into_parts().1.encode_v3())?;

    // Budget exceeded on stdin_read_bytes replay (recorded 6 bytes, requested max_bytes = 2):
    let mut r_bud = ReplayHost::new(ok_caps.clone(), log.clone());
    assert!(matches!(
        r_bud.stdin_read_bytes_bounded(2),
        Err(PortError::BudgetExceeded { .. })
    ));

    // Divergent op against stdin_read_bytes slot:
    let mut r_div1 = ReplayHost::new(ok_caps.clone(), log.clone());
    assert!(matches!(
        r_div1.file_exists(&format!("{p_str}/a.txt")),
        Err(PortError::ReplayMismatch { .. })
    ));

    // Advance past stdin_read_bytes, then diverge on fs.list, log.write, net.listen, net.recv, stdin.read_bytes:
    let mut r_div2 = ReplayHost::new(ok_caps.clone(), log.clone());
    let _ = r_div2.stdin_read_bytes_bounded(6)?;
    assert!(matches!(
        r_div2.file_list(&p_str),
        Err(PortError::ReplayMismatch { .. })
    ));

    let mut r_div3 = ReplayHost::new(ok_caps.clone(), log.clone());
    let _ = r_div3.stdin_read_bytes_bounded(6)?;
    let _ = r_div3.file_exists(&format!("{p_str}/a.txt"))?;
    assert!(matches!(
        r_div3.log_write("msg"),
        Err(PortError::ReplayMismatch { .. })
    ));

    let mut r_div4 = ReplayHost::new(ok_caps.clone(), log.clone());
    let _ = r_div4.stdin_read_bytes_bounded(6)?;
    let _ = r_div4.file_exists(&format!("{p_str}/a.txt"))?;
    let _ = r_div4.file_list(&p_str)?;
    assert!(matches!(
        r_div4.stdin_read_bytes_bounded(4),
        Err(PortError::ReplayMismatch { .. })
    ));

    let mut r_div5 = ReplayHost::new(ok_caps.clone(), log.clone());
    let _ = r_div5.stdin_read_bytes_bounded(6)?;
    let _ = r_div5.file_exists(&format!("{p_str}/a.txt"))?;
    let _ = r_div5.file_list(&p_str)?;
    r_div5.log_write("msg")?;
    assert!(matches!(
        r_div5.net_tcp_connect("127.0.0.1:1"),
        Err(PortError::ReplayMismatch { .. })
    ));

    let mut r_div6 = ReplayHost::new(ok_caps, log);
    let _ = r_div6.stdin_read_bytes_bounded(6)?;
    let _ = r_div6.file_exists(&format!("{p_str}/a.txt"))?;
    let _ = r_div6.file_list(&p_str)?;
    r_div6.log_write("msg")?;
    let l2 = r_div6.net_tcp_listen("127.0.0.1:0")?;
    // Next slot is net_local_addr, so calling net_tcp_recv diverges on replay_net_bytes!
    assert!(matches!(
        r_div6.net_tcp_recv(l2, 16),
        Err(PortError::ReplayMismatch { .. })
    ));

    // `rt_state_ext.rs` missing key & missing store generation:
    let mut stores = RtStoreTable::default();
    let sid = stores.open_store(0)?;
    let tid = stores.begin(sid)?;
    assert!(matches!(
        stores.get(sid, tid, "absent"),
        Err(StoreError::NotFound { .. })
    ));
    assert!(matches!(
        stores.generation(999),
        Err(StoreError::NotFound { .. })
    ));
    Ok(())
}

#[test]
fn rt_store_and_policy_table_exhaustive_branches() -> TestRes {
    let mut stores = RtStoreTable::default();
    let sid = stores.open_store(0)?;
    assert_eq!(stores.generation(sid)?, 0);
    assert!(stores.generation(999).is_err());
    let t1 = stores.begin(sid)?;
    stores.put(sid, t1, "k", "v")?;
    assert_eq!(stores.get(sid, t1, "k")?, "v");
    stores.delete(sid, t1, "k")?;
    assert!(stores.get(sid, t1, "k").is_err());
    stores.rollback(sid, t1)?;
    assert!(stores.get(sid, t1, "k").is_err());
    assert!(stores.put(sid, t1, "k", "v").is_err());
    assert!(stores.delete(sid, t1, "k").is_err());
    assert!(stores.commit(sid, t1).is_err());
    assert!(stores.rollback(sid, t1).is_err());
    let _open_on_drop = stores.begin(sid)?;
    drop(stores);

    let mut pol = RtPolicyTable::default();
    assert!(RtPolicyTable::check_timeout(0, 0).is_err());
    assert!(RtPolicyTable::check_timeout(10, -1).is_err());
    assert!(RtPolicyTable::check_timeout(10, 5).is_ok());
    assert!(RtPolicyTable::check_timeout(10, 15).is_err());
    assert!(RtPolicyTable::run_retry(-1, 1, 0, true).is_err());
    assert!(RtPolicyTable::run_retry(1, -1, 0, true).is_err());
    assert!(RtPolicyTable::run_retry(1, 1, -1, true).is_err());
    assert!(RtPolicyTable::run_retry(1, 1, 0, false).is_err());
    assert_eq!(RtPolicyTable::run_retry(2, 10, 1, true)?.0, 2);
    assert!(RtPolicyTable::run_hedge(-1, 1, 1, true).is_err());
    assert!(RtPolicyTable::run_hedge(1, 1, 1, false).is_err());
    assert_eq!(RtPolicyTable::run_hedge(5, 2, 10, true)?.0, 1);
    assert_eq!(RtPolicyTable::run_hedge(5, 50, 1, true)?.0, 2);
    assert!(pol.new_breaker(-1, 1).is_err());
    assert!(pol.new_breaker(1, -1).is_err());
    let b = pol.new_breaker(1, 100)?;
    assert!(pol.breaker_call(b, true, -1).is_err());
    assert!(pol.breaker_call(999, true, 0).is_err());
    assert!(pol.breaker_call(b, true, 0)?);
    assert!(!pol.breaker_call(b, false, 10)?);
    assert!(pol.breaker_call(b, true, 20).is_err());
    assert!(pol.new_rate(-1, 1, 0).is_err());
    let r = pol.new_rate(1, 10, 0)?;
    assert!(pol.rate_allow(r, -1).is_err());
    assert!(pol.rate_allow(999, 0).is_err());
    pol.rate_allow(r, 0)?;
    assert!(pol.rate_allow(r, 1).is_err());
    assert!(pol.new_bound(-1, 0).is_err());
    assert!(pol.new_bound(1, 9).is_err());
    for mode in 0..=3 {
        let q = pol.new_bound(1, mode)?;
        assert!(matches!(pol.bound_push(q, 7)?, QueuePushOutcome::Enqueued));
        let _ = pol.bound_push(q, 8)?;
        assert!(pol.bound_pop(q)?.is_some());
    }
    assert!(pol.bound_push(999, 1).is_err());
    assert!(pol.bound_pop(999).is_err());
    Ok(())
}
