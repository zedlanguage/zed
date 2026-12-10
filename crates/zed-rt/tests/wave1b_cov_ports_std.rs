//! Coverage integration tests for `port_std.rs`, `port_host_ext.rs`, and
//! `port_mock/host_impl.rs` (100% root-safe, zero TTY blocking, deterministic).

#![forbid(unsafe_code)]

use std::io::{self, BufRead, Cursor, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::port_log::LogMode;
use zed_rt::port_mock::{FaultTarget, MockFault};
use zed_rt::port_net::{NetGrant, PortRange};
use zed_rt::port_proc::{ExitCode, OomCause, ProcGrant, ProcStatus, RunOutput};
use zed_rt::port_types::IoReason;
use zed_rt::{
    DurableWrite, MemoryPortHost, MockPortHost, PortCaps, PortError, RtPortHost, ScalarStdPortHost,
    StdPortHost,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const STDIN_CHILD_ENV: &str = "ZED_RT_WAVE1B_STDIN_CHILD";

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> io::Result<Self> {
        let dir = std::env::temp_dir().join(format!(
            "zed_rt_cov_std_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir)?;
        Ok(Self(std::fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

struct FailIo;

impl Read for FailIo {
    fn read(&mut self, _buf: &mut [u8]) -> io::Result<usize> {
        Err(io::Error::other("read fail"))
    }
}

impl BufRead for FailIo {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        Err(io::Error::other("fill fail"))
    }

    fn consume(&mut self, _amt: usize) {}
}

impl Write for FailIo {
    fn write(&mut self, _buf: &[u8]) -> io::Result<usize> {
        Err(io::Error::other("write fail"))
    }

    fn flush(&mut self) -> io::Result<()> {
        Err(io::Error::other("flush fail"))
    }
}

impl DurableWrite for FailIo {
    fn sync_durable(&self) -> io::Result<()> {
        Err(io::Error::other("sync fail"))
    }
}

struct OkDurable(Vec<u8>);

impl Write for OkDurable {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.extend_from_slice(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl DurableWrite for OkDurable {
    fn sync_durable(&self) -> io::Result<()> {
        Ok(())
    }
}

#[test]
fn std_and_scalar_port_host_root_safe_full_matrix() {
    // Generic helper entrypoints on StdPortHost (read_line_from*, write_all_to,
    // write_durable_to, read_bounded_from) including budget/EOF/UTF8/IO error branches.
    let mut c1 = Cursor::new(b"hi\r\nlongline\nshort\n".as_slice());
    assert_eq!(
        StdPortHost::read_line_from(&mut c1).expect("l1").as_deref(),
        Some("hi")
    );
    assert!(matches!(
        StdPortHost::read_line_from_bounded(&mut c1, Some(4)),
        Err(PortError::BudgetExceeded { limit: 4, .. })
    ));
    assert_eq!(
        StdPortHost::read_line_from_bounded(&mut c1, Some(6))
            .expect("l3")
            .as_deref(),
        Some("short")
    );
    assert_eq!(StdPortHost::read_line_from(&mut c1).expect("eof"), None);
    let mut bad_utf8 = Cursor::new([0xFFu8, b'\n'].as_slice());
    assert!(StdPortHost::read_line_from(&mut bad_utf8).is_err());
    let mut c_exact_nl = Cursor::new(b"1234\n".as_slice());
    assert!(matches!(
        StdPortHost::read_line_from_bounded(&mut c_exact_nl, Some(4)),
        Err(PortError::BudgetExceeded { .. })
    ));
    assert!(StdPortHost::read_line_from(&mut FailIo).is_err());

    let mut sink = OkDurable(Vec::new());
    StdPortHost::write_all_to(&mut sink, "op", "t", b"ab").expect("w");
    StdPortHost::write_durable_to(&mut sink, "t", b"cd").expect("wd");
    assert_eq!(sink.0, b"abcd");
    assert!(StdPortHost::write_all_to(&mut FailIo, "op", "t", b"a").is_err());
    assert!(StdPortHost::write_durable_to(&mut FailIo, "t", b"a").is_err());

    let mut r_ok = Cursor::new(b"abcdef".as_slice());
    assert_eq!(
        StdPortHost::read_bounded_from(&mut r_ok, "p", Some(6)).expect("rb"),
        b"abcdef"
    );
    let mut r_big = Cursor::new(b"abcdef".as_slice());
    assert!(matches!(
        StdPortHost::read_bounded_from(&mut r_big, "p", Some(3)),
        Err(PortError::BudgetExceeded { bytes: 4, limit: 3 })
    ));
    assert!(StdPortHost::read_bounded_from(&mut FailIo, "p", None).is_err());

    // StdPortHost filesystem, clock, log, net, proc, clone, and root-safe File::open error via Unix socket.
    let tmp = TmpDir::new("main").expect("tmp");
    let dir_s = tmp.path().to_string_lossy().into_owned();
    let f_path = format!("{dir_s}/a.txt");
    let sub_f = format!("{f_path}/child");
    let net_grant = NetGrant::loopback_v4(PortRange::new(0, 65535).expect("range"));
    let caps = PortCaps::deny_all()
        .with_stdout(true)
        .with_stderr(true)
        .with_clock(true)
        .with_log(true)
        .allow_read(&dir_s)
        .expect("r")
        .allow_write(&dir_s)
        .expect("w")
        .allow_net_listen(net_grant.clone())
        .allow_net_connect(net_grant)
        .allow_proc_spawn(ProcGrant::new("/bin/true").expect("pg1"))
        .allow_proc_spawn(ProcGrant::new("/bin/false").expect("pg2"))
        .allow_proc_spawn(ProcGrant::new("/bin/echo").expect("pg3"))
        .allow_proc_spawn(ProcGrant::new("/nonexistent_zed_rt_bin_xyz").expect("pg4"));

    let mut host = StdPortHost::new(caps.clone());
    let cloned = host.clone();
    assert!(cloned.caps().clock);
    assert!(host.stdin_read_line().is_err());
    assert!(host.stdin_read_bytes_bounded(4).is_err());
    host.stdout_write(b"").expect("out");
    host.stderr_write(b"").expect("err");
    host.file_write(&f_path, b"hello-world").expect("fw");
    assert_eq!(host.file_read(&f_path).expect("fr"), b"hello-world");
    assert!(matches!(
        host.file_read_bounded(&f_path, Some(3)),
        Err(PortError::BudgetExceeded { limit: 3, .. })
    ));
    assert!(host.file_exists(&f_path).expect("ex1"));
    assert!(!host.file_exists(&format!("{dir_s}/nope")).expect("ex2"));
    // Regular file treated as parent dir -> ENOTDIR != NotFound -> covers port_host_ext line 186!
    assert!(matches!(
        host.file_exists(&sub_f),
        Err(PortError::Io { .. })
    ));
    assert_eq!(host.file_list(&dir_s).expect("ls"), vec!["a.txt"]);
    assert!(matches!(
        host.file_list(&format!("{dir_s}/nope")),
        Err(PortError::NotFound { .. })
    ));
    assert!(matches!(host.file_list(&f_path), Err(PortError::Io { .. })));

    #[cfg(unix)]
    {
        // Root-safe File::open failure after canonicalize succeeds: a Unix domain socket yields ENXIO!
        let sock_path = tmp.path().join("unopenable.sock");
        let _sock = std::os::unix::net::UnixListener::bind(&sock_path).expect("bind unix");
        assert!(matches!(
            host.file_read(&sock_path.to_string_lossy()),
            Err(PortError::Io { .. })
        ));
    }

    let c_now = host.clock_now().expect("clk");
    assert!(c_now.wall_ns > 0);
    host.log_write("structured-msg").expect("log");

    // Net round-trip + invalid addr + wrong handle kinds + missing handles + denied caps.
    assert!(host.net_tcp_listen("not-an-addr").is_err());
    assert!(host.net_tcp_connect("not-an-addr").is_err());
    assert!(host.net_udp_bind("not-an-addr").is_err());
    let l_id = host.net_tcp_listen("127.0.0.1:0").expect("listen");
    let l_addr = host.net_local_addr(l_id).expect("l_addr");
    assert!(host.net_udp_send_to(l_id, "not-an-addr", b"x").is_err());
    assert!(host.net_udp_send_to(l_id, "127.0.0.1:9", b"x").is_err());
    assert!(host.net_udp_recv_from(l_id, 16).is_err());
    assert!(host.net_tcp_send(l_id, b"x").is_err());
    assert!(host.net_tcp_recv(l_id, 16).is_err());
    let c_id = host.net_tcp_connect(&l_addr).expect("connect");
    let _c_addr = host.net_local_addr(c_id).expect("c_addr");
    let a_id = host.net_tcp_accept(l_id).expect("accept");
    assert!(host.net_tcp_accept(c_id).is_err());
    assert_eq!(host.net_tcp_send(c_id, b"ping").expect("send"), 4);
    assert_eq!(host.net_tcp_recv(a_id, 16).expect("recv"), b"ping");
    let u1 = host.net_udp_bind("127.0.0.1:0").expect("u1");
    let u2 = host.net_udp_bind("127.0.0.1:0").expect("u2");
    let u2_addr = host.net_local_addr(u2).expect("u2_addr");
    assert_eq!(
        host.net_udp_send_to(u1, &u2_addr, b"udp").expect("usend"),
        3
    );
    let (_peer, udata) = host.net_udp_recv_from(u2, 16).expect("urecv");
    assert_eq!(udata, b"udp");
    assert_eq!(
        host.net_udp_send_to(u1, &u2_addr, b"0123456789")
            .expect("us2"),
        10
    );
    assert_eq!(host.net_udp_recv_from(u2, 2).expect("trunc").1.len(), 2);
    // Close accepted peer and send to trigger EPIPE/ECONNRESET on tcp_send.
    host.net_close(a_id).expect("close a");
    let big = vec![0x55u8; 2 * 1024 * 1024];
    let _ = host.net_tcp_send(c_id, &big);
    for h in [c_id, l_id, u1, u2] {
        host.net_close(h).expect("close");
    }
    assert!(host.net_tcp_connect(&l_addr).is_err());
    assert!(host.net_close(999).is_err());
    assert!(host.net_local_addr(999).is_err());
    assert!(host.net_tcp_accept(999).is_err());
    assert!(host.net_tcp_send(999, b"a").is_err());
    assert!(host.net_tcp_recv(999, 8).is_err());
    assert!(host.net_udp_send_to(999, &u2_addr, b"a").is_err());
    assert!(host.net_udp_recv_from(999, 8).is_err());

    // Denied net / fs / log / proc errors exercise map_net_err, map_fs_err, map_proc_err, map_log_err.
    let mut denied = StdPortHost::new(PortCaps::deny_all());
    assert!(matches!(
        denied.net_tcp_listen("127.0.0.1:0"),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        denied.net_tcp_connect("127.0.0.1:9"),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        denied.net_udp_bind("127.0.0.1:0"),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        denied.file_exists(&f_path),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        denied.file_list(&dir_s),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        denied.log_write("no"),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        denied.proc_run("/bin/true", &[], None),
        Err(PortError::PermissionDenied { .. })
    ));

    // Real proc_run: Ok, non-zero Exit, NotFound, and BudgetExceeded.
    let (code0, _, _) = host.proc_run("/bin/true", &[], Some(64)).expect("true");
    assert_eq!(code0, 0);
    let (code1, _, _) = host.proc_run("/bin/false", &[], Some(64)).expect("false");
    assert_eq!(code1, 1);
    assert!(matches!(
        host.proc_run("/nonexistent_zed_rt_bin_xyz", &[], Some(64)),
        Err(PortError::NotFound { .. })
    ));
    assert!(matches!(
        host.proc_run("/bin/echo", &["0123456789abcdef".to_owned()], Some(4)),
        Err(PortError::BudgetExceeded { .. })
    ));

    // ScalarStdPortHost: granted stdout/stderr/clock/fs(still denied!), denied stdin.
    let mut scalar = ScalarStdPortHost::new(caps);
    assert!(scalar.caps().stdout);
    assert!(scalar.stdin_read_line().is_err());
    assert!(scalar.stdin_read_bytes_bounded(4).is_err());
    scalar.stdout_write(b"").expect("sout");
    scalar.stderr_write(b"").expect("serr");
    assert!(matches!(
        scalar.file_read(&f_path),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        scalar.file_write(&f_path, b"x"),
        Err(PortError::PermissionDenied { .. })
    ));
    let sc = scalar.clock_now().expect("sclk");
    assert!(sc.wall_ns > 0);
    let mut scalar_denied = ScalarStdPortHost::new(PortCaps::deny_all());
    assert!(scalar_denied.stdout_write(b"x").is_err());
    assert!(scalar_denied.stderr_write(b"x").is_err());
    assert!(scalar_denied.clock_now().is_err());
    assert!(scalar_denied.file_read(&f_path).is_err());
    assert!(scalar_denied.file_write(&f_path, b"x").is_err());
}

#[test]
fn memory_and_mock_port_host_all_ext_branches() {
    // mem_file_list with "/", ".", and subdirectory grants.
    let mut mem_root = MemoryPortHost::new(PortCaps::deny_all().allow_read("/").expect("r"))
        .with_file("/a.txt", b"1")
        .expect("f1")
        .with_file("/sub/b.txt", b"2")
        .expect("f2");
    assert_eq!(mem_root.file_list("/").expect("ls /"), vec!["a.txt", "sub"]);
    assert!(mem_root.file_exists("/a.txt").expect("ex"));
    let mut mem_denied = MemoryPortHost::new(PortCaps::deny_all());
    assert!(mem_denied.file_exists("a").is_err());
    assert!(mem_denied.file_list("a").is_err());

    let mut mem_dot = MemoryPortHost::new(PortCaps::deny_all().allow_read(".").expect("r"))
        .with_file("rel.txt", b"1")
        .expect("f1")
        .with_file("dir/nested.txt", b"2")
        .expect("f2");
    assert_eq!(
        mem_dot.file_list(".").expect("ls ."),
        vec!["dir", "rel.txt"]
    );
    assert_eq!(
        mem_dot.file_list("dir").expect("ls dir"),
        vec!["nested.txt"]
    );

    // MockPortHost: non-UTF8 tail split on stdin_read_bytes_bounded, all faults,
    // log cap denial (map_log_err), and all 5 ProcStatus variants (proc_status_code)!
    let caps = PortCaps::stdio()
        .with_clock(true)
        .with_log(false)
        .allow_read("work")
        .expect("r")
        .allow_write("work")
        .expect("w")
        .allow_proc_spawn(ProcGrant::new("/bin/sim").expect("p"));
    let mut mock = MockPortHost::new(caps)
        .with_stdin("é")
        .with_log_mode(LogMode::Precise);
    // Split 2-byte UTF-8 "é" at 1 byte -> invalid UTF-8 tail exercises line 56 of host_impl.rs!
    assert_eq!(mock.stdin_read_bytes_bounded(1).expect("b1").len(), 1);
    assert_eq!(mock.stdin_read_bytes_bounded(4).expect("empty"), b"");

    // Faults on every target in host_impl.rs.
    mock.faults_mut()
        .push_fault(FaultTarget::Stdin, MockFault::Io(IoReason::Lost));
    assert!(mock.stdin_read_line().is_err());
    mock.faults_mut()
        .push_fault(FaultTarget::Stdin, MockFault::Io(IoReason::Lost));
    assert!(mock.stdin_read_bytes_bounded(4).is_err());
    mock.faults_mut()
        .push_fault(FaultTarget::Stdout, MockFault::Io(IoReason::Lost));
    assert!(mock.stdout_write(b"a").is_err());
    mock.faults_mut()
        .push_fault(FaultTarget::Stderr, MockFault::Io(IoReason::Lost));
    assert!(mock.stderr_write(b"a").is_err());
    mock.faults_mut()
        .push_fault(FaultTarget::FsRead, MockFault::Io(IoReason::NotFound));
    assert!(mock.file_read("work/a").is_err());
    mock.faults_mut()
        .push_fault(FaultTarget::FsWrite, MockFault::Io(IoReason::NoSpace));
    assert!(mock.file_write("work/a", b"x").is_err());
    mock.faults_mut()
        .push_fault(FaultTarget::Clock, MockFault::Timeout);
    assert!(mock.clock_now().is_err());
    assert!(matches!(
        mock.log_write("denied"),
        Err(PortError::PermissionDenied { .. })
    ));

    for (status, want_code) in [
        (ProcStatus::Ok, 0),
        (ProcStatus::Exit(ExitCode::from_u8(7)), 7),
        (ProcStatus::Signal(9), 137),
        (ProcStatus::Timeout, 124),
        (ProcStatus::OutOfMemory(OomCause::Limit), 137),
    ] {
        mock.proc_mut().script_run(
            "/bin/sim",
            vec![],
            RunOutput {
                status,
                stdout: b"o".to_vec(),
                stderr: b"e".to_vec(),
            },
        );
        let (code, _, _) = mock.proc_run("/bin/sim", &[], None).expect("sim");
        assert_eq!(code, want_code);
    }

    // Denied stdin / stdout / stderr / fs / clock on MockPortHost.
    let mut mock_denied = MockPortHost::new(PortCaps::deny_all());
    assert!(mock_denied.stdin_read_line().is_err());
    assert!(mock_denied.stdin_read_bytes_bounded(4).is_err());
    assert!(mock_denied.stdout_write(b"x").is_err());
    assert!(mock_denied.stderr_write(b"x").is_err());
    assert!(mock_denied.file_read("a").is_err());
    assert!(mock_denied.file_write("a", b"x").is_err());
    assert!(mock_denied.file_exists("a").is_err());
    assert!(mock_denied.file_list("a").is_err());
    assert!(mock_denied.clock_now().is_err());
}

#[test]
fn std_and_scalar_stdin_piped_child_coverage() {
    if std::env::var_os(STDIN_CHILD_ENV).is_some() {
        let caps = PortCaps::deny_all().with_stdin(true);
        let mut std_h = StdPortHost::new(caps.clone());
        assert_eq!(
            std_h.stdin_read_line().expect("line").as_deref(),
            Some("hello")
        );
        assert_eq!(std_h.stdin_read_bytes_bounded(5).expect("bytes"), b"world");
        let mut scalar_h = ScalarStdPortHost::new(caps);
        assert_eq!(scalar_h.stdin_read_line().expect("eof"), None);
        assert_eq!(scalar_h.stdin_read_bytes_bounded(4).expect("eof2"), b"");
        return;
    }
    let exe = std::env::current_exe().expect("current_exe");
    let mut child = Command::new(exe)
        .arg("--exact")
        .arg("std_and_scalar_stdin_piped_child_coverage")
        .arg("--nocapture")
        .env(STDIN_CHILD_ENV, "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn child");
    {
        let mut stdin = child.stdin.take().expect("stdin");
        stdin.write_all(b"hello\nworld").expect("write pipe");
    }
    let st = child.wait().expect("wait");
    assert!(st.success(), "piped stdin child failed: {st}");
}
