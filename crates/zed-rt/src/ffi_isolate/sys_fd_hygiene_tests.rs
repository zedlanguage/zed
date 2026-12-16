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
