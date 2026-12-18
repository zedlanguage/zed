//! Whitebox unit and live `fork + pre_exec + execve` FD-hygiene tests for
//! [`super::sys_fd_hygiene`].

use std::ffi::c_int;
use std::fs;
use std::io;
use std::os::fd::{AsRawFd, RawFd};
use std::process::Command;

use super::sys_fd_hygiene::{
    EINVAL, ENOSYS, TEST_FD_LOCK, apply_close_range_or_fallback, close_inherited_fds_from,
    close_range_cloexec, mark_dirent_batch, parse_ascii_fd, run_child_ipc_pre_exec,
    walk_proc_fd_dir,
};
use super::sys_linux::{
    configure_child_pre_exec, create_cloexec_pipe, create_sealed_memfd, create_worker_ipc_pipes,
    relocate_fd_above_ipc,
};

const F_GETFD: c_int = 1;
const F_SETFD: c_int = 2;
const FD_CLOEXEC: c_int = 1;
const EPERM: i32 = 1;

#[expect(
    unsafe_code,
    reason = "declaring POSIX fcntl for whitebox FD_CLOEXEC hygiene verification"
)]
unsafe extern "C" {
    fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
}

fn get_fd_flags(fd: RawFd) -> c_int {
    #[expect(
        unsafe_code,
        reason = "reading FD_CLOEXEC state in whitebox hygiene test"
    )]
    // SAFETY: `fd` is an open test pipe descriptor.
    unsafe {
        fcntl(fd, F_GETFD)
    }
}

fn clear_cloexec(fd: RawFd) -> c_int {
    #[expect(
        unsafe_code,
        reason = "clearing FD_CLOEXEC on test pipe to verify hygiene"
    )]
    // SAFETY: `fd` is an open test pipe descriptor.
    unsafe {
        fcntl(fd, F_SETFD, 0 as c_int)
    }
}

#[test]
fn fd_hygiene_close_range_proc_fallback_and_live_pre_exec() -> Result<(), Box<dyn std::error::Error>>
{
    let _fd_lock = TEST_FD_LOCK.lock().ok();

    // 1. Live `fork + pre_exec + execve` verification (positive + negative controls
    //    in BOTH SelfExe and sealed `memfd` launch paths) BEFORE any in-process CLOEXEC sweep.
    let (leak_r, _leak_w) = create_cloexec_pipe()?;
    let leak_reloc = relocate_fd_above_ipc(leak_r)?;
    let leak_fd = leak_reloc.as_raw_fd();
    assert!(leak_fd >= 10);
    assert_eq!(clear_cloexec(leak_fd), 0);
    assert_eq!(get_fd_flags(leak_fd) & FD_CLOEXEC, 0);
    let leak_proc = format!("/proc/self/fd/{leak_fd}");

    // Negative control: WITHOUT `configure_child_pre_exec`, child inherits `leak_fd`!
    let neg = Command::new("/usr/bin/test")
        .args(["-e", &leak_proc])
        .status()?;
    assert_eq!(
        neg.code(),
        Some(0),
        "negative control must confirm non-CLOEXEC fd leaks without pre_exec hygiene"
    );

    // Self-exec path WITH `configure_child_pre_exec`: `leak_fd` is closed (`exit 1`)
    // while IPC fds `3` and `4` survive (`exit 0`).
    let (req_r, _req_w, _resp_r, resp_w) = create_worker_ipc_pipes()?;
    let mut cmd_leak = Command::new("/usr/bin/test");
    cmd_leak.args(["-e", &leak_proc]);
    configure_child_pre_exec(&mut cmd_leak, req_r.as_raw_fd(), resp_w.as_raw_fd());
    let st_leak = cmd_leak.status()?;
    assert_eq!(st_leak.code(), Some(1), "leaked fd must be closed in child");

    let mut cmd_ipc = Command::new("/usr/bin/test");
    cmd_ipc.args(["-e", "/proc/self/fd/3", "-a", "-e", "/proc/self/fd/4"]);
    configure_child_pre_exec(&mut cmd_ipc, req_r.as_raw_fd(), resp_w.as_raw_fd());
    let st_ipc = cmd_ipc.status()?;
    assert_eq!(st_ipc.code(), Some(0), "IPC fds 3 & 4 must survive execve");

    // Sealed `memfd` path (`/proc/self/fd/<mfd>`): `CLOSE_RANGE_CLOEXEC` MUST keep
    // `<mfd>` open until `execve` completes AND close `leak_fd` inside the child!
    let test_bin = fs::read("/usr/bin/test")?;
    let mfd = create_sealed_memfd(&test_bin)?;
    let mfd_path = format!("/proc/self/fd/{}", mfd.as_raw_fd());

    let mut mfd_leak = Command::new(&mfd_path);
    mfd_leak.args(["-e", &leak_proc]);
    configure_child_pre_exec(&mut mfd_leak, req_r.as_raw_fd(), resp_w.as_raw_fd());
    let st_mfd_leak = mfd_leak.status()?;
    assert_eq!(
        st_mfd_leak.code(),
        Some(1),
        "memfd exec must succeed AND close leaked fd"
    );

    let mut mfd_ipc = Command::new(&mfd_path);
    mfd_ipc.args(["-e", "/proc/self/fd/3", "-a", "-e", "/proc/self/fd/4"]);
    configure_child_pre_exec(&mut mfd_ipc, req_r.as_raw_fd(), resp_w.as_raw_fd());
    let st_mfd_ipc = mfd_ipc.status()?;
    assert_eq!(
        st_mfd_ipc.code(),
        Some(0),
        "memfd exec must preserve IPC fds 3 & 4"
    );

    // 2. Unit checks for `parse_ascii_fd`, `close_range`, and `/proc/self/fd` fallback.
    assert_eq!(parse_ascii_fd(b""), None);
    assert_eq!(parse_ascii_fd(b"."), None);
    assert_eq!(parse_ascii_fd(b".."), None);
    assert_eq!(parse_ascii_fd(b"999999999999999999999"), None);
    assert_eq!(parse_ascii_fd(b"0"), Some(0));
    assert_eq!(parse_ascii_fd(b"42"), Some(42));

    assert!(run_child_ipc_pre_exec(-1, [-1, -1]).is_err());
    assert!(close_inherited_fds_from(-1).is_err());
    assert!(close_range_cloexec(10, 5).is_err());
    assert!(walk_proc_fd_dir(-1, 5).is_err());
    assert!(apply_close_range_or_fallback(Ok(()), 5).is_ok());
    assert!(apply_close_range_or_fallback(Err(io::Error::from_raw_os_error(EPERM)), 5).is_err());
    assert_eq!(mark_dirent_batch(&[0u8; 20], 5, -1), 0);

    // Synthetic dirent with `reclen = 28` pointing to non-existent fd `999999` (`fcntl` EBADF).
    let mut fake_dirent = [0u8; 28];
    fake_dirent[16..18].copy_from_slice(&28u16.to_ne_bytes());
    fake_dirent[19..25].copy_from_slice(b"999999");
    assert_eq!(mark_dirent_batch(&fake_dirent, 5, -1), 0);

    let (r1, _w1) = create_cloexec_pipe()?;
    let raw1 = r1.as_raw_fd();
    assert_eq!(clear_cloexec(raw1), 0);
    assert_eq!(get_fd_flags(raw1) & FD_CLOEXEC, 0);
    close_inherited_fds_from(raw1)?;
    assert_ne!(get_fd_flags(raw1) & FD_CLOEXEC, 0);

    assert_eq!(clear_cloexec(raw1), 0);
    assert_eq!(get_fd_flags(raw1) & FD_CLOEXEC, 0);
    apply_close_range_or_fallback(Err(io::Error::from_raw_os_error(ENOSYS)), raw1)?;
    assert_ne!(get_fd_flags(raw1) & FD_CLOEXEC, 0);

    assert_eq!(clear_cloexec(raw1), 0);
    apply_close_range_or_fallback(Err(io::Error::from_raw_os_error(EINVAL)), raw1)?;
    assert_ne!(get_fd_flags(raw1) & FD_CLOEXEC, 0);
    Ok(())
}

#[test]
fn sys_linux_wait_pid_guard_and_deadline_edges() -> io::Result<()> {
    let _fd_lock = TEST_FD_LOCK.lock().ok();
    use super::sys_linux::{
        NonblockStep, apply_nonblock_step, check_rc_bool, check_rc_unit, kill_pgroup, pgroup_alive,
        read_exact_timeout, set_fd_nonblocking, wait_pid_status, write_all_raw, write_all_timeout,
    };

    assert!(check_rc_unit(-1).is_err());
    assert!(check_rc_bool(-1).is_err());
    assert!(write_all_raw(-1, b"x").is_err());
    kill_pgroup(0);
    kill_pgroup(i32::MAX);
    assert!(!pgroup_alive(0));
    assert!(!pgroup_alive(i32::MAX));

    let mut idx = 0usize;
    assert!(apply_nonblock_step(Ok(0), &mut idx, true).is_err());
    assert!(matches!(
        apply_nonblock_step(
            Err(io::Error::from(io::ErrorKind::WouldBlock)),
            &mut idx,
            false
        )?,
        NonblockStep::Continue
    ));
    assert!(apply_nonblock_step(Err(io::Error::other("io")), &mut idx, false).is_err());

    let err0 = wait_pid_status(0, false).expect_err("pid 0 must fail closed");
    assert_eq!(err0.kind(), io::ErrorKind::InvalidInput);
    let err_neg = wait_pid_status(-42, true).expect_err("negative pid must fail closed");
    assert_eq!(err_neg.kind(), io::ErrorKind::InvalidInput);
    assert!(wait_pid_status(i32::MAX, false).is_err());

    let (r, w) = create_cloexec_pipe()?;
    set_fd_nonblocking(r.as_raw_fd())?;
    set_fd_nonblocking(w.as_raw_fd())?;

    let mut dst = [0u8; 4];
    let err_to =
        read_exact_timeout(r.as_raw_fd(), &mut dst, 1).expect_err("expired deadline must time out");
    assert_eq!(err_to.kind(), io::ErrorKind::TimedOut);
    assert!(set_fd_nonblocking(-1).is_err());
    let soon = crate::port_cap::read_linux_monotonic_ns()
        .unwrap_or(0)
        .saturating_add(5_000_000);
    let err_poll_to = read_exact_timeout(r.as_raw_fd(), &mut dst, soon)
        .expect_err("short future deadline must time out in poll");
    assert_eq!(err_poll_to.kind(), io::ErrorKind::TimedOut);

    write_all_timeout(w.as_raw_fd(), b"ping", u64::MAX)?;
    assert!(read_exact_timeout(r.as_raw_fd(), &mut dst, u64::MAX)?);
    assert_eq!(&dst, b"ping");

    drop(r);
    let err_bp =
        write_all_timeout(w.as_raw_fd(), b"x", u64::MAX).expect_err("closed read end must fail");
    assert_eq!(err_bp.kind(), io::ErrorKind::BrokenPipe);
    Ok(())
}

#[test]
fn landlock_apply_ruleset_with_mock_kernel_covers_paths_net_and_errors() -> io::Result<()> {
    use super::sandbox::{
        CompiledLandlockPlan, LANDLOCK_ACCESS_FS_MAKE_REG, LANDLOCK_ACCESS_FS_READ_FILE,
        LANDLOCK_ACCESS_NET_CONNECT_TCP, LandlockNetRule, LandlockPathRule,
    };
    use super::sys_sandbox::{apply_landlock_ruleset, apply_landlock_ruleset_with};
    use std::ffi::{c_long, c_ulong};
    use std::os::fd::IntoRawFd;

    fn mock_sys_ok(nr: c_long, _a1: c_ulong, _a2: c_ulong, _a3: c_ulong, _a4: c_ulong) -> isize {
        if nr == 444 {
            create_cloexec_pipe()
                .map(|(r, _w)| r.into_raw_fd() as isize)
                .unwrap_or(-1)
        } else {
            0
        }
    }

    let plan = CompiledLandlockPlan {
        abi: 4,
        handled_access_fs: LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_MAKE_REG,
        handled_access_net: LANDLOCK_ACCESS_NET_CONNECT_TCP,
        scoped: 0,
        path_rules: vec![
            LandlockPathRule {
                path: "/tmp".to_owned(),
                access_fs: LANDLOCK_ACCESS_FS_READ_FILE,
            },
            LandlockPathRule {
                path: "/dev/null".to_owned(),
                access_fs: LANDLOCK_ACCESS_FS_MAKE_REG,
            },
            LandlockPathRule {
                path: "/nonexistent_zed_landlock_probe_path".to_owned(),
                access_fs: LANDLOCK_ACCESS_FS_READ_FILE,
            },
        ],
        net_port_rules: vec![LandlockNetRule {
            port: 443,
            access_net: LANDLOCK_ACCESS_NET_CONNECT_TCP,
        }],
        digest: [0u8; 32],
    };
    // Best-effort mode skips ENOENT, applies dir + file (mask==0) + net port + restrict_self.
    assert!(apply_landlock_ruleset_with(&plan, 4, false, mock_sys_ok)?);
    // Strict mode fails closed on ENOENT.
    assert!(apply_landlock_ruleset_with(&plan, 4, true, mock_sys_ok).is_err());
    // NUL byte in path fails closed before restrict_self; safe to probe real landlock_syscall too.
    let nul_plan = CompiledLandlockPlan {
        path_rules: vec![LandlockPathRule {
            path: "/tmp/bad\0path".to_owned(),
            access_fs: LANDLOCK_ACCESS_FS_READ_FILE,
        }],
        ..plan
    };
    assert!(apply_landlock_ruleset(&nul_plan, 4, true).is_err());
    assert!(apply_landlock_ruleset_with(&nul_plan, 4, false, mock_sys_ok).is_err());
    Ok(())
}

#[test]
fn worker_launcher_and_child_worker_over_errors() {
    use super::config::{IsolateConfig, LauncherMode};
    use super::error::IsolateFailure;
    use super::ipc::{IsolateFrame, IsolateFrameKind, write_frame};
    use super::server::{WorkerDispatchResult, run_child_worker_over};
    use super::worker_launch::{build_launcher_command, validate_child_args, validate_child_env};
    use std::collections::BTreeMap;
    use std::io::Cursor;

    fn echo_dispatch(
        _op: u32,
        _handles: &[crate::ffi_handle::HandleId],
        payload: &[u8],
    ) -> WorkerDispatchResult {
        WorkerDispatchResult::Ok(payload.to_vec())
    }

    let mut cfg = IsolateConfig::new("libw");
    cfg.launcher = LauncherMode::MemfdExecveat;
    let mut env = BTreeMap::new();
    env.insert("K".to_owned(), "V".to_owned());
    assert!(validate_child_args(&["--ok".to_owned()]).is_ok());
    assert!(validate_child_args(&["bad\0arg".to_owned()]).is_err());
    assert!(validate_child_env(&env).is_ok());
    assert!(build_launcher_command(&cfg, None, &[], &env).is_ok());
    assert!(build_launcher_command(&cfg, Some(b""), &["--flag".to_owned()], &env).is_ok());
    assert!(build_launcher_command(&cfg, Some(b"ELF"), &[], &env).is_ok());
    env.insert(String::new(), "bad".to_owned());
    assert!(validate_child_env(&env).is_err());

    let mut out = Vec::new();
    let mut handler = echo_dispatch;
    assert!(matches!(
        run_child_worker_over(&mut Cursor::new(&[][..]), &mut out, 1024, &mut handler),
        Err(IsolateFailure::Lost { .. })
    ));
    let mut non_init = Vec::new();
    let shut = IsolateFrame::new(IsolateFrameKind::Shutdown, 0, 0, Vec::new(), Vec::new());
    assert!(write_frame(&mut non_init, &shut, 1024).is_ok());
    assert!(matches!(
        run_child_worker_over(&mut Cursor::new(&non_init), &mut out, 1024, &mut handler),
        Err(IsolateFailure::ProtocolError { .. })
    ));
    let mut bad_init = Vec::new();
    let init_bad = IsolateFrame::new(IsolateFrameKind::Init, 0, 2, Vec::new(), vec![0u8; 4]);
    assert!(write_frame(&mut bad_init, &init_bad, 1024).is_ok());
    assert!(matches!(
        run_child_worker_over(&mut Cursor::new(&bad_init), &mut out, 1024, &mut handler),
        Err(IsolateFailure::ProtocolError { .. })
    ));
}

#[test]
fn sandbox_strict_abi_server_fault_and_loss_held_buffer_edges() {
    use super::config::SandboxReport;
    use super::config::{IsolateConfig, LauncherMode, SandboxEnforcement};
    use super::error::IsolateFailure;
    use super::ipc::{IsolateFrame, IsolateFrameKind, read_frame, write_frame};
    use super::loss::HandleLossTracker;
    use super::sandbox::compile_sandbox_policy;
    use super::sandbox_wire::encode_sandbox_policy_bytes;
    use super::server::{WorkerDispatchResult, run_child_worker_over_with};
    use crate::RtHeap;
    use crate::ffi_handle::{
        FailureAtom, FfiHandleError, FfiHandleRegistry, HandleConsumePolicy, HandleKind, HandleSpec,
    };
    use std::io::Cursor;

    // 1. sandbox.rs strict ABI < 3 (fs paths) and ABI < 4 (tcp ports).
    let mut cfg_fs = IsolateConfig::new("libfs");
    cfg_fs.restrict.enforcement = SandboxEnforcement::Strict;
    cfg_fs.restrict.read_paths.push("/tmp".to_owned());
    assert!(compile_sandbox_policy(&cfg_fs, 2).is_err());

    let mut cfg_net = IsolateConfig::new("libnet");
    cfg_net.restrict.enforcement = SandboxEnforcement::Strict;
    cfg_net.restrict.read_paths.clear();
    cfg_net.restrict.write_paths.clear();
    cfg_net.restrict.allow_network = true;
    cfg_net.restrict.allowed_tcp_ports.push(443);
    assert!(compile_sandbox_policy(&cfg_net, 3).is_err());
    cfg_net.restrict.enforcement = SandboxEnforcement::BestEffort;
    let _ = compile_sandbox_policy(&cfg_net, 4);

    // 2. server.rs: apply_child_sandbox failure emits ResponseFault frame.
    let mut strict_cfg = IsolateConfig::new("libstrict");
    strict_cfg.restrict.enforcement = SandboxEnforcement::Strict;
    strict_cfg.restrict.read_paths.push("/tmp".to_owned());
    if let Ok(policy) = compile_sandbox_policy(&strict_cfg, 4) {
        let mut init_bytes = Vec::new();
        let init_frame = IsolateFrame::new(
            IsolateFrameKind::Init,
            7,
            u32::from(LauncherMode::SelfExeFallback.tag()),
            Vec::new(),
            encode_sandbox_policy_bytes(&policy),
        );
        assert!(write_frame(&mut init_bytes, &init_frame, 64 * 1024).is_ok());
        let mut out = Vec::new();
        let mut h = |_: u32, _: &[crate::ffi_handle::HandleId], payload: &[u8]| {
            WorkerDispatchResult::Ok(payload.to_vec())
        };
        // Inject sandbox failure via `run_child_worker_over_with` so we never mutate
        // process-wide `RLIMIT_AS` / `PR_SET_NO_NEW_PRIVS` inside the live test runner.
        let err_res = run_child_worker_over_with(
            &mut Cursor::new(&init_bytes),
            &mut out,
            64 * 1024,
            &mut h,
            |_, _| {
                Err(IsolateFailure::SandboxViolation {
                    mechanism: "landlock",
                    detail: "injected sandbox failure".to_owned(),
                    atom: FailureAtom::Lost,
                })
            },
        );
        assert!(err_res.is_err());
        let reply = read_frame(&mut Cursor::new(&out), 64 * 1024);
        assert!(matches!(reply, Ok(f) if f.kind == IsolateFrameKind::ResponseFault));
        // Also exercise Ok(report) -> Handshake + Shutdown via run_child_worker_over_with.
        let mut ok_in = init_bytes.clone();
        let shut = IsolateFrame::new(IsolateFrameKind::Shutdown, 8, 0, Vec::new(), Vec::new());
        assert!(write_frame(&mut ok_in, &shut, 64 * 1024).is_ok());
        let mut ok_out = Vec::new();
        let handled = run_child_worker_over_with(
            &mut Cursor::new(&ok_in),
            &mut ok_out,
            64 * 1024,
            &mut h,
            |_, mode| {
                Ok(SandboxReport {
                    dumpable_disabled: true,
                    rlimits_applied: true,
                    no_new_privs_applied: true,
                    landlock_abi_detected: 4,
                    landlock_enforced: true,
                    seccomp_enforced: true,
                    launcher_used: mode,
                })
            },
        );
        assert_eq!(handled.ok(), Some(0));
        let hs = read_frame(&mut Cursor::new(&ok_out), 64 * 1024);
        assert!(matches!(hs, Ok(f) if f.kind == IsolateFrameKind::Handshake));
    }

    // 3. loss.rs: HeldBuffer reverse CSR edge + MissingHeapForPinnedWord on dependent.
    let mut heap = RtHeap::new();
    let mut reg = FfiHandleRegistry::new();
    let holder = reg
        .register(HandleSpec {
            kind: HandleKind::IntegerFd {
                raw_fd: 5,
                min_valid: 0,
            },
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "close".to_owned(),
            },
            keeps: Vec::new(),
            not_passed_during_stop: false,
        })
        .unwrap();
    let pinned = heap.alloc_bytes_owned(b"pinned").unwrap();
    let held = reg
        .register_with_pinned_word(
            HandleSpec {
                kind: HandleKind::HeldBuffer {
                    holder,
                    raw_addr: 0x1000,
                    byte_len: 6,
                    align: 1,
                },
                policy: HandleConsumePolicy::AutoRelease {
                    release_fn: "drop_buf".to_owned(),
                },
                keeps: Vec::new(),
                not_passed_during_stop: false,
            },
            &pinned,
            &mut heap,
        )
        .unwrap();
    heap.release(pinned).unwrap();
    let mut tracker = HandleLossTracker::new();
    tracker.track(holder);
    let err = tracker
        .mark_all_lost(&mut reg, None)
        .expect_err("missing heap for pinned dependent must fail closed");
    assert!(matches!(
        err,
        IsolateFailure::Handle(FfiHandleError::MissingHeapForPinnedWord { id }) if id == held
    ));
    let lost = tracker.mark_all_lost(&mut reg, Some(&mut heap)).unwrap();
    assert_eq!(lost, 2);
    assert_eq!(heap.live_objects(), 0);
    // 4. ffi_runtime_iso: dispatch_child_ffi_release truncated & zero-ptr payloads.
    assert!(matches!(
        crate::ffi_runtime::dispatch_ffi_isolate_release_payload(&[]),
        WorkerDispatchResult::Fault(_)
    ));
    assert!(matches!(
        crate::ffi_runtime::dispatch_ffi_isolate_release_payload(&[0u8; 24]),
        WorkerDispatchResult::Fault(_)
    ));
}
