//! Unit and defensive-branch coverage suite for Phase-2 `zed-rt` port hosts,
//! `ScalarStdPortHost`, `MockPortHost`, `ZEDRLOG3` replay, `RtStoreTable`,
//! `RtPolicyTable`, and all Phase-2 `extern "C"` C-ABI entrypoints (`R5-01a`).

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::ptr;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::abi::{
    zed_rt_port_file_exists, zed_rt_port_file_list, zed_rt_port_log_write, zed_rt_port_net_close,
    zed_rt_port_net_local_addr, zed_rt_port_net_tcp_accept, zed_rt_port_net_tcp_connect,
    zed_rt_port_net_tcp_listen, zed_rt_port_net_tcp_recv, zed_rt_port_net_tcp_send,
    zed_rt_port_net_udp_bind, zed_rt_port_net_udp_recv_from, zed_rt_port_net_udp_send_to,
    zed_rt_port_policy_bound_new, zed_rt_port_policy_bound_pop, zed_rt_port_policy_bound_push,
    zed_rt_port_policy_breaker_call, zed_rt_port_policy_breaker_new, zed_rt_port_policy_hedge,
    zed_rt_port_policy_rate_allow, zed_rt_port_policy_rate_new, zed_rt_port_policy_retry,
    zed_rt_port_policy_timeout, zed_rt_port_proc_run, zed_rt_port_stdin_read_bytes,
    zed_rt_port_store_begin, zed_rt_port_store_commit, zed_rt_port_store_delete,
    zed_rt_port_store_gen, zed_rt_port_store_get, zed_rt_port_store_new, zed_rt_port_store_put,
    zed_rt_port_store_rollback,
};
use zed_rt::port_mock::fault::{FaultTarget, MockFault};
use zed_rt::port_mock::wire::{NetEvent, ReplayNetOp};
use zed_rt::port_net::{NetGrant, PortRange};
use zed_rt::port_proc::{ExitCode, ProcGrant, ProcStatus, RunOutput};
use zed_rt::port_types::PortAck;
use zed_rt::word::builtin_atom;
use zed_rt::{
    MainLimits, MemoryPortHost, MockPortHost, PortCaps, PortError, RecordingHost, ReplayEvent,
    ReplayHost, ReplayLog, RtContext, RtPortHost, ScalarStdPortHost, StdPortHost, Word,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_rt_p2_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn full_test_caps(dir: &str) -> Result<PortCaps, Box<dyn Error>> {
    let caps = PortCaps {
        stdin: true,
        stdout: true,
        stderr: true,
        clock: true,
        log: true,
        ..PortCaps::deny_all()
    }
    .allow_read(dir)?
    .allow_write(dir)?
    .allow_net_listen(NetGrant::loopback_v4(PortRange::any()))
    .allow_net_connect(NetGrant::loopback_v4(PortRange::any()))
    .allow_proc_spawn(ProcGrant::new("/bin/echo")?);
    Ok(caps)
}

#[test]
fn scalar_and_std_port_host_coverage() -> TestRes {
    let tmp = TempDir::new("std")?;
    let dir = tmp.0.to_str().ok_or("utf8 path")?;
    let file_p = tmp.0.join("a.txt");
    let file_s = file_p.to_str().ok_or("utf8 file")?;

    let mut scalar = ScalarStdPortHost::new(
        PortCaps {
            clock: true,
            ..PortCaps::deny_all()
        }
        .allow_read(dir)?,
    );
    assert!(scalar.caps().clock);
    assert!(scalar.clock_now()?.monotonic_ns <= scalar.monotonic_ns_unchecked() + 10_000_000);
    assert!(matches!(
        scalar.file_read(file_s),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        scalar.file_write(file_s, b"x"),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        scalar.stdin_read_line(),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        scalar.stdin_read_bytes_bounded(4),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        scalar.stdout_write(b""),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        scalar.stderr_write(b""),
        Err(PortError::PermissionDenied { .. })
    ));

    let caps = full_test_caps(dir)?;
    let mut host = StdPortHost::new(caps);
    let _cloned = host.clone();
    assert!(!host.file_exists(file_s)?);
    host.file_write(file_s, b"hello")?;
    assert!(host.file_exists(file_s)?);
    assert_eq!(host.file_list(dir)?, vec!["a.txt".to_owned()]);
    host.log_write("std-log-entry")?;
    let (code, out, err) = host.proc_run("/bin/echo", &["hi".to_owned()], Some(1024))?;
    assert_eq!((code, out, err), (0, b"hi\n".to_vec(), Vec::new()));

    let lid = host.net_tcp_listen("127.0.0.1:0")?;
    let addr = host.net_local_addr(lid)?;
    let cid = host.net_tcp_connect(&addr)?;
    let aid = host.net_tcp_accept(lid)?;
    assert!(!host.net_local_addr(cid)?.is_empty());
    assert_eq!(host.net_tcp_send(cid, b"ping")?, 4);
    assert_eq!(host.net_tcp_recv(aid, 16)?, b"ping");
    assert!(host.net_tcp_accept(cid).is_err());
    assert!(host.net_tcp_send(lid, b"x").is_err());
    assert!(host.net_tcp_recv(lid, 8).is_err());
    assert!(host.net_udp_send_to(lid, &addr, b"x").is_err());
    assert!(host.net_udp_recv_from(lid, 8).is_err());
    host.net_close(aid)?;
    host.net_close(cid)?;
    host.net_close(lid)?;
    assert!(host.net_close(9999).is_err());

    let u1 = host.net_udp_bind("127.0.0.1:0")?;
    let u2 = host.net_udp_bind("127.0.0.1:0")?;
    let u2_addr = host.net_local_addr(u2)?;
    assert_eq!(host.net_udp_send_to(u1, &u2_addr, b"dg")?, 2);
    let (peer, body) = host.net_udp_recv_from(u2, 16)?;
    assert!(!peer.is_empty() && body == b"dg");
    host.net_close(u1)?;
    host.net_close(u2)?;
    Ok(())
}

#[test]
fn memory_and_mock_port_hosts_net_and_fault_coverage() -> TestRes {
    let caps = full_test_caps("/sandbox")?;
    let mut mem = MemoryPortHost::new(caps.clone())
        .with_stdin("abcdef")
        .with_file("/sandbox/sub/x.txt", b"1")?;
    assert_eq!(mem.stdin_read_bytes_bounded(2)?, b"ab");
    assert_eq!(mem.stdin_read_bytes_bounded(16)?, b"cdef");
    assert!(mem.stdin_read_bytes_bounded(4)?.is_empty());
    assert!(mem.file_exists("/sandbox/sub/x.txt")?);
    assert_eq!(mem.file_list("/sandbox")?, vec!["sub".to_owned()]);
    mem.log_write("mem-log")?;

    let lid = mem.net_tcp_listen("127.0.0.1:0")?;
    let addr = mem.net_local_addr(lid)?;
    assert!(mem.net_tcp_accept(lid).is_err());
    let cid = mem.net_tcp_connect(&addr)?;
    let aid = mem.net_tcp_accept(lid)?;
    assert!(!mem.net_local_addr(cid)?.is_empty());
    assert_eq!(mem.net_tcp_send(cid, b"hello")?, 5);
    assert!(matches!(
        mem.net_tcp_recv(aid, 2),
        Err(PortError::BudgetExceeded { .. })
    ));
    assert_eq!(mem.net_tcp_send(cid, b"ok")?, 2);
    assert_eq!(mem.net_tcp_recv(aid, 8)?, b"ok");
    let orphan = mem.net_tcp_connect("127.0.0.1:49999")?;
    assert_eq!(mem.net_tcp_send(orphan, b"x")?, 1);
    assert!(mem.net_tcp_accept(cid).is_err());
    assert!(mem.net_tcp_send(lid, b"x").is_err());
    assert!(mem.net_tcp_recv(lid, 8).is_err());
    assert!(mem.net_local_addr(999).is_err());
    mem.net_close(orphan)?;
    mem.net_close(aid)?;
    mem.net_close(cid)?;
    mem.net_close(lid)?;
    assert!(mem.net_close(999).is_err());

    let u1 = mem.net_udp_bind("127.0.0.1:0")?;
    let u2 = mem.net_udp_bind("127.0.0.1:0")?;
    let u2a = mem.net_local_addr(u2)?;
    assert!(mem.net_udp_recv_from(u2, 8).is_err());
    assert_eq!(mem.net_udp_send_to(u1, &u2a, b"abcd")?, 4);
    assert!(matches!(
        mem.net_udp_recv_from(u2, 2),
        Err(PortError::BudgetExceeded { .. })
    ));
    assert_eq!(mem.net_udp_send_to(u1, &u2a, b"ok")?, 2);
    assert_eq!(mem.net_udp_recv_from(u2, 8)?.1, b"ok");
    assert!(mem.net_udp_send_to(999, &u2a, b"x").is_err());
    assert!(mem.net_udp_recv_from(999, 8).is_err());
    mem.net_close(u1)?;
    mem.net_close(u2)?;

    let mut mock = MockPortHost::new(caps)
        .with_clock(100, 10, 5)
        .with_stdin("longline\nxy\n")
        .with_file("/sandbox/f.txt", b"v")?;
    mock.proc_mut().script_run(
        "/bin/echo",
        vec!["z".to_owned()],
        RunOutput {
            status: ProcStatus::Exit(ExitCode::from_u8(2)),
            stdout: b"out".to_vec(),
            stderr: b"err".to_vec(),
        },
    );
    assert!(matches!(
        mock.stdin_read_line_bounded(Some(3)),
        Err(PortError::BudgetExceeded { .. })
    ));
    assert_eq!(mock.stdin_read_bytes_bounded(1)?, b"x");
    assert_eq!(mock.stdin_read_bytes_bounded(4)?, b"y");
    assert!(mock.stdin_read_bytes_bounded(4)?.is_empty());
    assert!(mock.file_exists("/sandbox/f.txt")?);
    assert_eq!(mock.file_list("/sandbox")?, vec!["f.txt".to_owned()]);
    assert_eq!(mock.clock_now()?.monotonic_ns, 10);
    assert_eq!(mock.clock_now()?.monotonic_ns, 15);
    assert_eq!(mock.monotonic_ns_unchecked(), 15);
    mock.log_write("m")?;
    assert_eq!(
        mock.proc_run("/bin/echo", &["z".to_owned()], None)?,
        (2, b"out".to_vec(), b"err".to_vec())
    );
    mock.faults_mut()
        .push_fault(FaultTarget::Stdin, MockFault::Timeout);
    assert!(mock.stdin_read_line().is_err());
    mock.faults_mut()
        .push_fault(FaultTarget::Stdin, MockFault::Timeout);
    assert!(mock.stdin_read_bytes_bounded(2).is_err());
    mock.faults_mut()
        .push_fault(FaultTarget::Stdout, MockFault::Timeout);
    assert!(mock.stdout_write(b"a").is_err());
    mock.faults_mut()
        .push_fault(FaultTarget::Stderr, MockFault::Timeout);
    assert!(mock.stderr_write(b"a").is_err());
    mock.faults_mut()
        .push_fault(FaultTarget::FsRead, MockFault::Timeout);
    assert!(mock.file_read("/sandbox/f.txt").is_err());
    mock.faults_mut()
        .push_fault(FaultTarget::FsWrite, MockFault::Timeout);
    assert!(mock.file_write("/sandbox/f.txt", b"b").is_err());
    mock.faults_mut()
        .push_fault(FaultTarget::Clock, MockFault::Timeout);
    assert!(mock.clock_now().is_err());
    Ok(())
}

#[test]
fn replay_ext_record_replay_and_divergence_coverage() -> TestRes {
    let caps = full_test_caps("/sandbox")?;
    let mut mock = MockPortHost::new(caps.clone())
        .with_clock(500, 100, 10)
        .with_stdin("abc\n")
        .with_file("/sandbox/k.txt", b"v")?;
    mock.proc_mut().script_run(
        "/bin/echo",
        vec!["a".to_owned()],
        RunOutput {
            status: ProcStatus::Ok,
            stdout: b"a\n".to_vec(),
            stderr: Vec::new(),
        },
    );
    mock.proc_mut().script_run(
        "/bin/echo",
        vec!["b".to_owned()],
        RunOutput {
            status: ProcStatus::Exit(ExitCode::from_u8(3)),
            stdout: Vec::new(),
            stderr: b"e".to_vec(),
        },
    );
    let mut rec = RecordingHost::new(mock);
    let _ = rec.stdin_read_bytes_bounded(2)?;
    let _ = rec.file_exists("/sandbox/k.txt")?;
    let _ = rec.file_list("/sandbox")?;
    rec.log_write("rec-log")?;
    let _ = rec.proc_run("/bin/echo", &["a".to_owned()], None)?;
    let _ = rec.proc_run("/bin/echo", &["b".to_owned()], None)?;
    let lid = rec.net_tcp_listen("127.0.0.1:0")?;
    let addr = rec.net_local_addr(lid)?;
    let cid = rec.net_tcp_connect(&addr)?;
    let aid = rec.net_tcp_accept(lid)?;
    let _ = rec.net_tcp_send(cid, b"hi")?;
    let _ = rec.net_tcp_recv(aid, 8)?;
    let u1 = rec.net_udp_bind("127.0.0.1:0")?;
    let u2 = rec.net_udp_bind("127.0.0.1:0")?;
    let u2a = rec.net_local_addr(u2)?;
    let _ = rec.net_udp_send_to(u1, &u2a, b"dg")?;
    let _ = rec.net_udp_recv_from(u2, 8)?;
    rec.net_close(u1)?;
    rec.net_close(u2)?;
    rec.net_close(aid)?;
    rec.net_close(cid)?;
    rec.net_close(lid)?;
    let _ = rec.net_close(9999);
    let _ = rec.net_tcp_recv(9999, 8);
    let _ = rec.net_udp_recv_from(9999, 8);
    let _ = rec.proc_run("/bin/echo", &["missing".to_owned()], None);
    let (_, log) = rec.into_parts();

    let mut rep = ReplayHost::new(caps.clone(), log);
    assert_eq!(rep.stdin_read_bytes_bounded(2)?, b"ab");
    assert!(rep.file_exists("/sandbox/k.txt")?);
    assert_eq!(rep.file_list("/sandbox")?, vec!["k.txt".to_owned()]);
    rep.log_write("rec-log")?;
    assert_eq!(rep.proc_run("/bin/echo", &["a".to_owned()], None)?.0, 0);
    assert_eq!(rep.proc_run("/bin/echo", &["b".to_owned()], None)?.0, 3);
    let rlid = rep.net_tcp_listen("127.0.0.1:0")?;
    let raddr = rep.net_local_addr(rlid)?;
    let rcid = rep.net_tcp_connect(&raddr)?;
    let raid = rep.net_tcp_accept(rlid)?;
    assert_eq!(rep.net_tcp_send(rcid, b"hi")?, 2);
    assert_eq!(rep.net_tcp_recv(raid, 8)?, b"hi");
    let ru1 = rep.net_udp_bind("127.0.0.1:0")?;
    let ru2 = rep.net_udp_bind("127.0.0.1:0")?;
    let ru2a = rep.net_local_addr(ru2)?;
    assert_eq!(rep.net_udp_send_to(ru1, &ru2a, b"dg")?, 2);
    assert_eq!(rep.net_udp_recv_from(ru2, 8)?.1, b"dg");
    rep.net_close(ru1)?;
    rep.net_close(ru2)?;
    rep.net_close(raid)?;
    rep.net_close(rcid)?;
    rep.net_close(rlid)?;
    assert!(rep.net_close(9999).is_err());
    assert!(rep.net_tcp_recv(9999, 8).is_err());
    assert!(rep.net_udp_recv_from(9999, 8).is_err());
    let _ = rep.proc_run("/bin/echo", &["missing".to_owned()], None);

    // Truncated/invalid UDP replay frame and divergence checks:
    let mut bad_log = ReplayLog::new();
    bad_log.push(ReplayEvent::Net(NetEvent {
        op: ReplayNetOp::UdpRecv,
        addr: "udp_recv:1".to_owned(),
        payload: vec![1, 2],
        ack: PortAck::Ok,
    }));
    bad_log.push(ReplayEvent::Net(NetEvent {
        op: ReplayNetOp::UdpRecv,
        addr: "udp_recv:1".to_owned(),
        payload: vec![9, 0, 0, 0, b'a'],
        ack: PortAck::Ok,
    }));
    bad_log.push(ReplayEvent::Net(NetEvent {
        op: ReplayNetOp::UdpRecv,
        addr: "udp_recv:1".to_owned(),
        payload: vec![2, 0, 0, 0, 0xff, 0xfe],
        ack: PortAck::Ok,
    }));
    let mut bad_rep = ReplayHost::new(caps, bad_log);
    assert!(bad_rep.net_udp_recv_from(1, 8).is_err());
    assert!(bad_rep.net_udp_recv_from(1, 8).is_err());
    assert!(bad_rep.net_udp_recv_from(1, 8).is_err());
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "exercising Phase-2 extern C port ABI defensive branches"
)]
#[test]
fn cabi_phase2_null_ctx_limits_denied_and_happy_paths() -> TestRes {
    let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
    let pd = Word::atom(builtin_atom::PERMISSION_DENIED);
    let to = Word::atom(builtin_atom::TIMEOUT);
    let lim = Word::atom(builtin_atom::INVALID_LIMIT);
    let u = Word::unit();
    let (ut, up) = (u.tag(), u.payload_bits());
    // SAFETY: All Phase-2 C-ABI functions must fail closed on null `ctx`.
    unsafe {
        assert_eq!(zed_rt_port_stdin_read_bytes(ptr::null_mut(), u), tm);
        assert_eq!(zed_rt_port_file_exists(ptr::null_mut(), u), tm);
        assert_eq!(zed_rt_port_file_list(ptr::null_mut(), u), tm);
        assert_eq!(zed_rt_port_log_write(ptr::null_mut(), u), tm);
        assert_eq!(zed_rt_port_proc_run(ptr::null_mut(), u, u), tm);
        assert_eq!(zed_rt_port_net_tcp_listen(ptr::null_mut(), u), tm);
        assert_eq!(zed_rt_port_net_tcp_connect(ptr::null_mut(), u), tm);
        assert_eq!(zed_rt_port_net_tcp_accept(ptr::null_mut(), u), tm);
        assert_eq!(zed_rt_port_net_tcp_send(ptr::null_mut(), u, u), tm);
        assert_eq!(zed_rt_port_net_tcp_recv(ptr::null_mut(), u, u), tm);
        assert_eq!(zed_rt_port_net_local_addr(ptr::null_mut(), u), tm);
        assert_eq!(zed_rt_port_net_udp_bind(ptr::null_mut(), u), tm);
        assert_eq!(
            zed_rt_port_net_udp_send_to(ptr::null_mut(), ut, up, ut, up, ut, up),
            tm
        );
        assert_eq!(zed_rt_port_net_udp_recv_from(ptr::null_mut(), u, u), tm);
        assert_eq!(zed_rt_port_net_close(ptr::null_mut(), u), tm);
        assert_eq!(zed_rt_port_store_new(ptr::null_mut(), u), tm);
        assert_eq!(zed_rt_port_store_begin(ptr::null_mut(), u), tm);
        assert_eq!(
            zed_rt_port_store_get(ptr::null_mut(), ut, up, ut, up, ut, up),
            tm
        );
        assert_eq!(
            zed_rt_port_store_put(ptr::null_mut(), ut, up, ut, up, ut, up, ut, up),
            tm
        );
        assert_eq!(
            zed_rt_port_store_delete(ptr::null_mut(), ut, up, ut, up, ut, up),
            tm
        );
        assert_eq!(zed_rt_port_store_commit(ptr::null_mut(), u, u), tm);
        assert_eq!(zed_rt_port_store_rollback(ptr::null_mut(), u, u), tm);
        assert_eq!(zed_rt_port_store_gen(ptr::null_mut(), u), tm);
        assert_eq!(zed_rt_port_policy_timeout(ptr::null_mut(), u, u), tm);
        assert_eq!(
            zed_rt_port_policy_retry(ptr::null_mut(), ut, up, ut, up, ut, up, ut, up),
            tm
        );
        assert_eq!(
            zed_rt_port_policy_hedge(ptr::null_mut(), ut, up, ut, up, ut, up, ut, up),
            tm
        );
        assert_eq!(zed_rt_port_policy_breaker_new(ptr::null_mut(), u, u), tm);
        assert_eq!(
            zed_rt_port_policy_breaker_call(ptr::null_mut(), ut, up, ut, up, ut, up),
            tm
        );
        assert_eq!(
            zed_rt_port_policy_rate_new(ptr::null_mut(), ut, up, ut, up, ut, up),
            tm
        );
        assert_eq!(zed_rt_port_policy_rate_allow(ptr::null_mut(), u, u), tm);
        assert_eq!(zed_rt_port_policy_bound_new(ptr::null_mut(), u, u), tm);
        assert_eq!(zed_rt_port_policy_bound_push(ptr::null_mut(), u, u), tm);
        assert_eq!(zed_rt_port_policy_bound_pop(ptr::null_mut(), u), tm);
    }

    // Exhausted MainLimits -> `#timeout` on store/policy/net_close:
    let mut lim_ctx = RtContext::with_main_limits(MainLimits::unbounded().with_steps(0));
    // SAFETY: `lim_ctx` is exclusively borrowed and live.
    unsafe {
        assert_eq!(zed_rt_port_net_close(&mut lim_ctx, Word::int(1)), to);
        assert_eq!(zed_rt_port_store_new(&mut lim_ctx, Word::int(0)), to);
        assert_eq!(zed_rt_port_store_begin(&mut lim_ctx, Word::int(1)), to);
        assert_eq!(
            zed_rt_port_store_get(&mut lim_ctx, ut, up, ut, up, ut, up),
            to
        );
        assert_eq!(
            zed_rt_port_store_put(&mut lim_ctx, ut, up, ut, up, ut, up, ut, up),
            to
        );
        assert_eq!(
            zed_rt_port_store_delete(&mut lim_ctx, ut, up, ut, up, ut, up),
            to
        );
        assert_eq!(zed_rt_port_store_commit(&mut lim_ctx, u, u), to);
        assert_eq!(zed_rt_port_store_rollback(&mut lim_ctx, u, u), to);
        assert_eq!(zed_rt_port_store_gen(&mut lim_ctx, u), to);
        assert_eq!(zed_rt_port_policy_timeout(&mut lim_ctx, u, u), to);
        assert_eq!(
            zed_rt_port_policy_retry(&mut lim_ctx, ut, up, ut, up, ut, up, ut, up),
            to
        );
        assert_eq!(
            zed_rt_port_policy_hedge(&mut lim_ctx, ut, up, ut, up, ut, up, ut, up),
            to
        );
        assert_eq!(zed_rt_port_policy_breaker_new(&mut lim_ctx, u, u), to);
        assert_eq!(
            zed_rt_port_policy_breaker_call(&mut lim_ctx, ut, up, ut, up, ut, up),
            to
        );
        assert_eq!(
            zed_rt_port_policy_rate_new(&mut lim_ctx, ut, up, ut, up, ut, up),
            to
        );
        assert_eq!(zed_rt_port_policy_rate_allow(&mut lim_ctx, u, u), to);
        assert_eq!(zed_rt_port_policy_bound_new(&mut lim_ctx, u, u), to);
        assert_eq!(zed_rt_port_policy_bound_push(&mut lim_ctx, u, u), to);
        assert_eq!(zed_rt_port_policy_bound_pop(&mut lim_ctx, u), to);
    }

    // Denied capabilities & invalid args with clean RtContext:
    let mut denied = RtContext::default();
    let ds = denied.heap.alloc_rope_str("x")?;
    let (dst, dsp) = (ds.tag(), ds.payload_bits());
    // SAFETY: `denied` is exclusively borrowed and live; `ds` is a live rope on `denied.heap`.
    unsafe {
        assert_eq!(zed_rt_port_stdin_read_bytes(&mut denied, Word::int(4)), pd);
        assert_eq!(zed_rt_port_file_exists(&mut denied, u), tm);
        assert_eq!(zed_rt_port_file_exists(&mut denied, ds), pd);
        assert_eq!(zed_rt_port_file_list(&mut denied, ds), pd);
        assert_eq!(zed_rt_port_log_write(&mut denied, ds), pd);
        assert_eq!(zed_rt_port_proc_run(&mut denied, ds, u), pd);
        assert_eq!(zed_rt_port_net_tcp_listen(&mut denied, ds), pd);
        assert_eq!(zed_rt_port_net_tcp_connect(&mut denied, ds), pd);
        assert_eq!(zed_rt_port_net_tcp_accept(&mut denied, u), pd);
        assert_eq!(zed_rt_port_net_tcp_send(&mut denied, u, ds), pd);
        assert_eq!(zed_rt_port_net_tcp_recv(&mut denied, u, u), pd);
        assert_eq!(zed_rt_port_net_local_addr(&mut denied, u), pd);
        assert_eq!(zed_rt_port_net_udp_bind(&mut denied, ds), pd);
        assert_eq!(
            zed_rt_port_net_udp_send_to(&mut denied, ut, up, dst, dsp, dst, dsp),
            pd
        );
        assert_eq!(zed_rt_port_net_udp_recv_from(&mut denied, u, u), pd);
        assert_eq!(zed_rt_port_store_new(&mut denied, Word::int(-2)), lim);
        assert_eq!(zed_rt_port_store_new(&mut denied, Word::bool(false)), tm);
        assert!(zed_rt_port_store_new(&mut denied, u).as_int().is_some());
        let _ = denied.heap.dec_rc(ds);
        assert_eq!(zed_rt_port_store_begin(&mut denied, u), tm);
        assert_eq!(
            zed_rt_port_store_get(&mut denied, ut, up, ut, up, ut, up),
            tm
        );
        assert_eq!(
            zed_rt_port_store_put(&mut denied, ut, up, ut, up, ut, up, ut, up),
            tm
        );
        assert_eq!(
            zed_rt_port_store_delete(&mut denied, ut, up, ut, up, ut, up),
            tm
        );
        assert_eq!(zed_rt_port_store_commit(&mut denied, u, u), tm);
        assert_eq!(zed_rt_port_store_rollback(&mut denied, u, u), tm);
        assert_eq!(zed_rt_port_store_gen(&mut denied, u), tm);
        assert_eq!(zed_rt_port_policy_timeout(&mut denied, u, u), tm);
        assert_eq!(
            zed_rt_port_policy_retry(&mut denied, ut, up, ut, up, ut, up, ut, up),
            tm
        );
        assert_eq!(
            zed_rt_port_policy_hedge(&mut denied, ut, up, ut, up, ut, up, ut, up),
            tm
        );
        assert_eq!(zed_rt_port_policy_breaker_new(&mut denied, u, u), tm);
        assert_eq!(
            zed_rt_port_policy_breaker_call(&mut denied, ut, up, ut, up, ut, up),
            tm
        );
        assert_eq!(
            zed_rt_port_policy_rate_new(&mut denied, ut, up, ut, up, ut, up),
            tm
        );
        assert_eq!(zed_rt_port_policy_rate_allow(&mut denied, u, u), tm);
        assert_eq!(zed_rt_port_policy_bound_new(&mut denied, u, u), tm);
        assert_eq!(zed_rt_port_policy_bound_push(&mut denied, u, u), tm);
        assert_eq!(zed_rt_port_policy_bound_pop(&mut denied, u), tm);
    }
    assert_eq!(denied.heap.live_objects(), 0);
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "exercising Phase-2 extern C port ABI bad-arg and limit paths"
)]
#[test]
fn cabi_phase2_allowed_bad_args_and_budget_paths() -> TestRes {
    let caps = full_test_caps("/sandbox")?;
    let host = MemoryPortHost::new(caps)
        .with_stdin("hi")
        .with_file("/sandbox/a", b"ok")?;
    let mut ctx = RtContext::with_limits(64, 1024).with_ports(Box::new(host));
    let u = Word::unit();
    let neg = Word::int(-1);
    let huge = Word::int(100_000_000);
    let over_budget = Word::int(2048);
    let (nt, np) = (neg.tag(), neg.payload_bits());
    let (it, ip) = (Word::int(1).tag(), Word::int(1).payload_bits());
    let (ut, up) = (u.tag(), u.payload_bits());
    // SAFETY: `ctx` is live and exclusively borrowed; all passed Words are immediate scalars.
    unsafe {
        assert_eq!(
            zed_rt_port_stdin_read_bytes(&mut ctx, neg),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_port_stdin_read_bytes(&mut ctx, huge),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_port_stdin_read_bytes(&mut ctx, over_budget),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
        assert_eq!(
            zed_rt_port_file_exists(&mut ctx, u),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_file_list(&mut ctx, u),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_log_write(&mut ctx, u),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_proc_run(&mut ctx, u, u),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_net_tcp_listen(&mut ctx, u),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_net_tcp_connect(&mut ctx, u),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_net_tcp_accept(&mut ctx, neg),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_port_net_tcp_send(&mut ctx, neg, u),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_port_net_tcp_send(&mut ctx, Word::int(1), u),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_net_tcp_recv(&mut ctx, neg, Word::int(4)),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_port_net_tcp_recv(&mut ctx, Word::int(1), huge),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_port_net_local_addr(&mut ctx, neg),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_port_net_udp_bind(&mut ctx, u),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_net_udp_send_to(&mut ctx, nt, np, ut, up, ut, up),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_port_net_udp_send_to(&mut ctx, it, ip, ut, up, ut, up),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_net_udp_recv_from(&mut ctx, neg, Word::int(4)),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_port_net_udp_recv_from(&mut ctx, Word::int(1), huge),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_port_net_close(&mut ctx, neg),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[expect(
    unsafe_code,
    reason = "exercising Phase-2 extern C happy and error paths across ext/net/store/resilience"
)]
#[test]
fn cabi_phase2_happy_and_error_paths_all_four_modules() -> TestRes {
    let caps = full_test_caps("/sandbox")?;
    let mut mock = MockPortHost::new(caps)
        .with_stdin("rawbytes")
        .with_file("/sandbox/a.txt", b"hi")?
        .with_file("/sandbox/b.txt", b"yo")?;
    mock.proc_mut().script_run(
        "/bin/echo",
        vec!["ok".to_owned()],
        RunOutput {
            status: ProcStatus::Ok,
            stdout: b"out".to_vec(),
            stderr: b"err".to_vec(),
        },
    );
    mock.proc_mut().script_run(
        "/bin/echo",
        vec!["bad_out".to_owned()],
        RunOutput {
            status: ProcStatus::Ok,
            stdout: vec![0xff, 0xfe],
            stderr: Vec::new(),
        },
    );
    mock.proc_mut().script_run(
        "/bin/echo",
        vec!["bad_err".to_owned()],
        RunOutput {
            status: ProcStatus::Ok,
            stdout: b"ok".to_vec(),
            stderr: vec![0xff, 0xfe],
        },
    );
    let mut ctx = RtContext::default().with_ports(Box::new(mock));
    let ok_a = Word::atom(builtin_atom::OK);
    let nf = Word::atom(builtin_atom::NOT_FOUND);
    let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
    let parts = |w: Word| (w.tag(), w.payload_bits());

    // SAFETY: All `Word` values live in `ctx.heap` and are released via `dec_rc` before returning.
    unsafe {
        // 1. `abi_ports_ext`: stdin_read_bytes, file_exists, file_list, log_write, proc_run (happy + bad UTF-8 + bad args):
        let sb = zed_rt_port_stdin_read_bytes(&mut ctx, Word::int(4));
        assert!(sb.as_atom().is_none());
        let _ = ctx.heap.dec_rc(sb);

        let p_a = ctx.heap.alloc_rope_str("/sandbox/a.txt")?;
        let p_dir = ctx.heap.alloc_rope_str("/sandbox")?;
        let p_miss = ctx.heap.alloc_rope_str("/sandbox/nope")?;
        let msg = ctx.heap.alloc_rope_str("structured-log")?;
        assert_eq!(zed_rt_port_file_exists(&mut ctx, p_a), Word::bool(true));
        assert_eq!(zed_rt_port_file_exists(&mut ctx, p_miss), Word::bool(false));
        let lst = zed_rt_port_file_list(&mut ctx, p_dir);
        assert!(lst.as_atom().is_none());
        let _ = ctx.heap.dec_rc(lst);
        assert_eq!(zed_rt_port_file_list(&mut ctx, p_miss), nf);
        assert_eq!(zed_rt_port_log_write(&mut ctx, msg), ok_a);

        let exe = ctx.heap.alloc_rope_str("/bin/echo")?;
        let a_ok = ctx.heap.alloc_rope_str("ok")?;
        let a_bo = ctx.heap.alloc_rope_str("bad_out")?;
        let a_be = ctx.heap.alloc_rope_str("bad_err")?;
        let pv_ok = ctx.heap.alloc_pvec(&[a_ok])?;
        let pv_bo = ctx.heap.alloc_pvec(&[a_bo])?;
        let pv_be = ctx.heap.alloc_pvec(&[a_be])?;
        let pr1 = zed_rt_port_proc_run(&mut ctx, exe, pv_ok);
        assert!(pr1.as_atom().is_none());
        let _ = ctx.heap.dec_rc(pr1);
        assert_eq!(
            zed_rt_port_proc_run(&mut ctx, exe, pv_bo),
            Word::atom(builtin_atom::INVALID_UTF8)
        );
        assert_eq!(
            zed_rt_port_proc_run(&mut ctx, exe, pv_be),
            Word::atom(builtin_atom::INVALID_UTF8)
        );
        assert_eq!(zed_rt_port_proc_run(&mut ctx, exe, Word::unit()), tm);
        for w in [
            p_a, p_dir, p_miss, msg, exe, a_ok, a_bo, a_be, pv_ok, pv_bo, pv_be,
        ] {
            let _ = ctx.heap.dec_rc(w);
        }

        // 2. `abi_ports_net`: TCP + UDP full happy + error paths:
        let addr_0 = ctx.heap.alloc_rope_str("127.0.0.1:0")?;
        let payload = ctx.heap.alloc_rope_str("pkt")?;
        let lis = zed_rt_port_net_tcp_listen(&mut ctx, addr_0);
        let laddr = zed_rt_port_net_local_addr(&mut ctx, lis);
        let cli = zed_rt_port_net_tcp_connect(&mut ctx, laddr);
        let srv = zed_rt_port_net_tcp_accept(&mut ctx, lis);
        assert_eq!(
            zed_rt_port_net_tcp_send(&mut ctx, cli, payload),
            Word::int(3)
        );
        let got = zed_rt_port_net_tcp_recv(&mut ctx, srv, Word::int(16));
        assert!(got.as_atom().is_none());
        let _ = ctx.heap.dec_rc(got);
        assert_eq!(zed_rt_port_net_close(&mut ctx, cli), ok_a);
        assert_eq!(zed_rt_port_net_close(&mut ctx, srv), ok_a);
        assert_eq!(zed_rt_port_net_close(&mut ctx, lis), ok_a);
        assert_eq!(zed_rt_port_net_tcp_accept(&mut ctx, Word::int(999)), nf);
        assert_eq!(
            zed_rt_port_net_tcp_send(&mut ctx, Word::int(999), payload),
            nf
        );
        assert_eq!(
            zed_rt_port_net_tcp_recv(&mut ctx, Word::int(999), Word::int(8)),
            nf
        );
        assert_eq!(zed_rt_port_net_local_addr(&mut ctx, Word::int(999)), nf);
        assert_eq!(zed_rt_port_net_close(&mut ctx, Word::int(999)), nf);

        let u1 = zed_rt_port_net_udp_bind(&mut ctx, addr_0);
        let u2 = zed_rt_port_net_udp_bind(&mut ctx, addr_0);
        let u2_addr = zed_rt_port_net_local_addr(&mut ctx, u2);
        let (u1t, u1p) = parts(u1);
        let (at, ap) = parts(u2_addr);
        let (pt, pp) = parts(payload);
        assert_eq!(
            zed_rt_port_net_udp_send_to(&mut ctx, u1t, u1p, at, ap, pt, pp),
            Word::int(3)
        );
        let dg = zed_rt_port_net_udp_recv_from(&mut ctx, u2, Word::int(16));
        assert!(dg.as_atom().is_none());
        let _ = ctx.heap.dec_rc(dg);
        assert_eq!(
            zed_rt_port_net_udp_send_to(&mut ctx, u1t, u1p, at, ap, Word::unit().tag(), 0),
            tm
        );
        assert_eq!(
            zed_rt_port_net_udp_recv_from(&mut ctx, Word::int(999), Word::int(8)),
            nf
        );
        assert_eq!(zed_rt_port_net_close(&mut ctx, u1), ok_a);
        assert_eq!(zed_rt_port_net_close(&mut ctx, u2), ok_a);
        for w in [addr_0, payload, laddr, u2_addr] {
            let _ = ctx.heap.dec_rc(w);
        }

        // 3. `abi_ports_store`: full Store/StoreTxn lifecycle + collision + overflow + errors:
        let sid = zed_rt_port_store_new(&mut ctx, Word::int(0));
        let tx1 = zed_rt_port_store_begin(&mut ctx, sid);
        let tx2 = zed_rt_port_store_begin(&mut ctx, sid);
        let k = ctx.heap.alloc_rope_str("k")?;
        let v = ctx.heap.alloc_rope_str("v")?;
        let (st, sp) = parts(sid);
        let (t1t, t1p) = parts(tx1);
        let (t2t, t2p) = parts(tx2);
        let (kt, kp) = parts(k);
        let (vt, vp) = parts(v);
        assert_eq!(
            zed_rt_port_store_put(&mut ctx, st, sp, t1t, t1p, kt, kp, vt, vp),
            ok_a
        );
        let gv = zed_rt_port_store_get(&mut ctx, st, sp, t1t, t1p, kt, kp);
        assert!(gv.as_atom().is_none());
        let _ = ctx.heap.dec_rc(gv);
        assert_eq!(
            zed_rt_port_store_delete(&mut ctx, st, sp, t1t, t1p, kt, kp),
            ok_a
        );
        assert_eq!(
            zed_rt_port_store_get(&mut ctx, st, sp, t1t, t1p, kt, kp),
            nf
        );
        assert_eq!(zed_rt_port_store_commit(&mut ctx, sid, tx1), Word::int(1));
        assert_eq!(zed_rt_port_store_gen(&mut ctx, sid), Word::int(1));
        assert_eq!(
            zed_rt_port_store_put(&mut ctx, st, sp, t2t, t2p, kt, kp, vt, vp),
            ok_a
        );
        assert_eq!(
            zed_rt_port_store_commit(&mut ctx, sid, tx2),
            Word::atom(builtin_atom::COLLISION)
        );
        let tx3 = zed_rt_port_store_begin(&mut ctx, sid);
        assert_eq!(zed_rt_port_store_rollback(&mut ctx, sid, tx3), ok_a);
        assert_eq!(
            zed_rt_port_store_rollback(&mut ctx, sid, tx3),
            Word::atom(builtin_atom::CONTRACT_MISMATCH)
        );
        assert_eq!(zed_rt_port_store_begin(&mut ctx, Word::int(999)), nf);
        assert_eq!(zed_rt_port_store_gen(&mut ctx, Word::int(999)), nf);
        assert_eq!(
            zed_rt_port_store_get(&mut ctx, st, sp, t1t, t1p, Word::unit().tag(), 0),
            tm
        );
        assert_eq!(
            zed_rt_port_store_put(&mut ctx, st, sp, t1t, t1p, Word::unit().tag(), 0, vt, vp),
            tm
        );
        assert_eq!(
            zed_rt_port_store_put(&mut ctx, st, sp, t1t, t1p, kt, kp, Word::unit().tag(), 0),
            tm
        );
        assert_eq!(
            zed_rt_port_store_delete(&mut ctx, st, sp, t1t, t1p, Word::unit().tag(), 0),
            tm
        );
        let cm = Word::atom(builtin_atom::CONTRACT_MISMATCH);
        assert_eq!(
            zed_rt_port_store_put(&mut ctx, st, sp, t1t, t1p, kt, kp, vt, vp),
            cm
        );
        assert_eq!(
            zed_rt_port_store_delete(&mut ctx, st, sp, t1t, t1p, kt, kp),
            cm
        );
        let s_max = zed_rt_port_store_new(&mut ctx, Word::int(-1));
        let tx_m = zed_rt_port_store_begin(&mut ctx, s_max);
        assert_eq!(
            zed_rt_port_store_commit(&mut ctx, s_max, tx_m),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );
        assert_eq!(
            zed_rt_port_store_gen(&mut ctx, s_max),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );
        let _ = ctx.heap.dec_rc(k);
        let _ = ctx.heap.dec_rc(v);

        // 4. `abi_ports_resilience`: timeout, retry, hedge, breaker, rate, bound (happy + error paths):
        assert_eq!(
            zed_rt_port_policy_timeout(&mut ctx, Word::int(10), Word::int(5)),
            ok_a
        );
        assert_eq!(
            zed_rt_port_policy_timeout(&mut ctx, Word::int(10), Word::int(20)),
            Word::atom(builtin_atom::TIMEOUT)
        );
        let (i3t, i3p) = parts(Word::int(3));
        let (i10t, i10p) = parts(Word::int(10));
        let (i1t, i1p) = parts(Word::int(1));
        let (bt, bp) = parts(Word::bool(true));
        let (ft, fp) = parts(Word::bool(false));
        let rw = zed_rt_port_policy_retry(&mut ctx, i3t, i3p, i10t, i10p, i1t, i1p, bt, bp);
        assert!(rw.as_atom().is_none());
        let _ = ctx.heap.dec_rc(rw);
        assert_eq!(
            zed_rt_port_policy_retry(&mut ctx, i3t, i3p, i10t, i10p, i1t, i1p, ft, fp),
            Word::atom(builtin_atom::CONTRACT_MISMATCH)
        );
        let hw = zed_rt_port_policy_hedge(&mut ctx, i10t, i10p, i10t, i10p, i3t, i3p, bt, bp);
        assert!(hw.as_atom().is_none());
        let _ = ctx.heap.dec_rc(hw);
        assert_eq!(
            zed_rt_port_policy_hedge(&mut ctx, i10t, i10p, i10t, i10p, i3t, i3p, ft, fp),
            Word::atom(builtin_atom::CONTRACT_MISMATCH)
        );
        let br = zed_rt_port_policy_breaker_new(&mut ctx, Word::int(1), Word::int(50));
        assert_eq!(
            zed_rt_port_policy_breaker_new(&mut ctx, Word::int(0), Word::int(50)),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        let (brt, brp) = parts(br);
        let (n1t, n1p) = parts(Word::int(10));
        let (n2t, n2p) = parts(Word::int(100));
        assert_eq!(
            zed_rt_port_policy_breaker_call(&mut ctx, brt, brp, ft, fp, n1t, n1p),
            Word::atom(builtin_atom::IO_ERROR)
        );
        assert_eq!(
            zed_rt_port_policy_breaker_call(&mut ctx, brt, brp, bt, bp, n1t, n1p),
            Word::atom(builtin_atom::BREAKER_OPEN)
        );
        assert_eq!(
            zed_rt_port_policy_breaker_call(&mut ctx, brt, brp, bt, bp, n2t, n2p),
            ok_a
        );
        let rl = zed_rt_port_policy_rate_new(&mut ctx, i1t, i1p, i10t, i10p, n1t, n1p);
        assert_eq!(
            zed_rt_port_policy_rate_new(&mut ctx, Word::int(0).tag(), 0, i10t, i10p, n1t, n1p),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_port_policy_rate_allow(&mut ctx, rl, Word::int(10)),
            ok_a
        );
        assert_eq!(
            zed_rt_port_policy_rate_allow(&mut ctx, rl, Word::int(10)),
            Word::atom(builtin_atom::RATE_LIMITED)
        );
        let q = zed_rt_port_policy_bound_new(&mut ctx, Word::int(1), Word::int(0));
        assert_eq!(
            zed_rt_port_policy_bound_new(&mut ctx, Word::int(0), Word::int(0)),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_port_policy_bound_push(&mut ctx, q, Word::int(42)),
            ok_a
        );
        assert_eq!(
            zed_rt_port_policy_bound_push(&mut ctx, q, Word::int(43)),
            Word::atom(builtin_atom::FULL)
        );
        assert_eq!(
            zed_rt_port_policy_bound_push(&mut ctx, Word::int(999), Word::int(1)),
            nf
        );
        assert_eq!(zed_rt_port_policy_bound_pop(&mut ctx, q), Word::int(42));
        assert_eq!(
            zed_rt_port_policy_bound_pop(&mut ctx, q),
            Word::atom(builtin_atom::EMPTY)
        );
        assert_eq!(zed_rt_port_policy_bound_pop(&mut ctx, Word::int(999)), nf);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
