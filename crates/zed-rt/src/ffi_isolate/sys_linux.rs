//! Minimal isolated Linux 64-bit process, pipe, and sealed `memfd_create` bridge
//! for [`super`] (`design/05-06 §7.1`, `design/05-04 §1.4(6)`).

use std::ffi::{c_int, c_long, c_short, c_ulong, c_void};
use std::fs::File;
use std::io;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
use std::os::unix::process::CommandExt;
use std::process::Command;
use std::thread;
use std::time::Duration;

use crate::port_cap::read_linux_monotonic_ns;
use crate::port_types::retry_on_eintr;

/// Fixed child-side IPC read file descriptor (`dup2` target in `pre_exec`).
pub const ISOLATE_IPC_RX_FD: RawFd = 3;
/// Fixed child-side IPC write file descriptor (`dup2` target in `pre_exec`).
pub const ISOLATE_IPC_TX_FD: RawFd = 4;

const O_CLOEXEC: c_int = 0x0008_0000;
const O_NONBLOCK: c_int = 0x800;
const F_GETFL: c_int = 3;
const F_SETFL: c_int = 4;
const F_DUPFD_CLOEXEC: c_int = 1030;
const F_ADD_SEALS: c_int = 1033;
const F_SEAL_ALL: c_int = 0x01 | 0x02 | 0x04 | 0x08;
const MFD_CLOEXEC: c_ulong = 0x0001;
const MFD_ALLOW_SEALING: c_ulong = 0x0002;

const POLLIN: c_short = 0x0001;
const POLLOUT: c_short = 0x0004;
const POLLERR: c_short = 0x0008;
const POLLHUP: c_short = 0x0010;
const POLLNVAL: c_short = 0x0020;

const SIGKILL: c_int = 9;
const WNOHANG: c_int = 1;
const ESRCH: i32 = 3;

#[cfg(target_arch = "x86_64")]
const SYS_MEMFD_CREATE: c_long = 319;
#[cfg(target_arch = "aarch64")]
const SYS_MEMFD_CREATE: c_long = 279;

#[repr(C)]
#[derive(Clone, Copy)]
struct PollFd {
    fd: c_int,
    events: c_short,
    revents: c_short,
}

#[expect(
    unsafe_code,
    reason = "declaring standard Linux/POSIX syscalls for isolated child IPC and reaping"
)]
unsafe extern "C" {
    fn pipe2(fds: *mut c_int, flags: c_int) -> c_int;
    fn dup2(oldfd: c_int, newfd: c_int) -> c_int;
    fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
    fn setpgid(pid: c_int, pgid: c_int) -> c_int;
    fn kill(pid: c_int, sig: c_int) -> c_int;
    fn waitpid(pid: c_int, wstatus: *mut c_int, options: c_int) -> c_int;
    fn poll(fds: *mut PollFd, nfds: usize, timeout: c_int) -> c_int;
    fn read(fd: c_int, buf: *mut c_void, count: usize) -> isize;
    fn write(fd: c_int, buf: *const c_void, count: usize) -> isize;
    fn syscall(num: c_long, ...) -> c_long;
    fn signal(sig: c_int, handler: usize) -> usize;
    fn raise(sig: c_int) -> c_int;
}

/// Decoded child termination observed via `waitpid`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum WaitTermination {
    Exited(i32),
    Signaled(i32),
}

pub(super) fn check_rc(rc: isize) -> io::Result<usize> {
    if rc < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(rc as usize)
    }
}

pub(super) fn check_rc_unit(rc: isize) -> io::Result<()> {
    if rc < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(())
    }
}

pub(super) fn check_rc_bool(rc: isize) -> io::Result<bool> {
    if rc < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(true)
    }
}

/// Probes whether Linux `memfd_create(MFD_CLOEXEC | MFD_ALLOW_SEALING)` and `F_ADD_SEALS` succeed.
#[must_use]
pub fn probe_memfd_support() -> bool {
    create_sealed_memfd(b"").is_ok()
}

/// Duplicates raw descriptor `raw` onto a `CLOEXEC` descriptor `>= 10`.
pub(super) fn dup_fd_above_ipc(raw: RawFd) -> io::Result<OwnedFd> {
    #[expect(
        unsafe_code,
        reason = "relocating descriptor above child IPC fd range via F_DUPFD_CLOEXEC"
    )]
    // SAFETY: `fcntl(F_DUPFD_CLOEXEC)` fails closed with `EBADF` on invalid fds.
    let dup = check_rc(unsafe { fcntl(raw, F_DUPFD_CLOEXEC, 10 as c_int) } as isize)? as c_int;
    #[expect(
        unsafe_code,
        reason = "wrapping freshly duplicated CLOEXEC descriptor in OwnedFd"
    )]
    // SAFETY: `dup` is a uniquely owned open file descriptor returned by `fcntl`.
    Ok(unsafe { OwnedFd::from_raw_fd(dup) })
}

/// Duplicates `fd` onto a `CLOEXEC` descriptor `>= 10` so it never collides with
/// child IPC fds `3` and `4` during `pre_exec` `dup2`, closing the original descriptor.
pub(super) fn relocate_fd_above_ipc(fd: OwnedFd) -> io::Result<OwnedFd> {
    let res = dup_fd_above_ipc(fd.as_raw_fd());
    drop(fd);
    res
}

/// Writes `bytes` completely to blocking descriptor `fd`, retrying on `EINTR`.
pub(super) fn write_all_raw(fd: RawFd, bytes: &[u8]) -> io::Result<()> {
    let mut pos = 0usize;
    while pos < bytes.len() {
        let n = retry_on_eintr(|| {
            #[expect(unsafe_code, reason = "writing bytes into RAM memfd descriptor")]
            // SAFETY: `bytes[pos..]` is readable memory; kernel validates `fd`.
            check_rc(unsafe {
                write(
                    fd,
                    bytes[pos..].as_ptr().cast::<c_void>(),
                    bytes.len() - pos,
                )
            })
        })?;
        if n == 0 {
            return Err(io::Error::new(
                io::ErrorKind::WriteZero,
                "zero-byte memfd write",
            ));
        }
        pos += n;
    }
    Ok(())
}

/// Applies `F_SEAL_ALL` to a `memfd_create(MFD_ALLOW_SEALING)` descriptor.
pub(super) fn seal_memfd(fd: RawFd) -> io::Result<()> {
    #[expect(
        unsafe_code,
        reason = "sealing RAM memfd against writes, resizing, and further seals"
    )]
    // SAFETY: `fcntl(F_ADD_SEALS)` fails closed with `EINVAL`/`EPERM` on non-sealable fds.
    check_rc_unit(unsafe { fcntl(fd, F_ADD_SEALS, F_SEAL_ALL) } as isize)
}

/// Populates `fd` with `bytes` and seals it with `F_SEAL_ALL`.
pub(super) fn populate_and_seal_memfd(fd: RawFd, bytes: &[u8]) -> io::Result<()> {
    write_all_raw(fd, bytes)?;
    seal_memfd(fd)
}

/// Creates a sealed RAM-backed executable `memfd` containing `bytes` with `fd >= 10`
/// so it never collides with child IPC fds `3` and `4`.
pub(super) fn create_sealed_memfd(bytes: &[u8]) -> io::Result<OwnedFd> {
    #[expect(
        unsafe_code,
        reason = "creating sealed anonymous RAM memfd via memfd_create"
    )]
    // SAFETY: `c"zed_iso_worker"` is a valid NUL-terminated static string.
    let raw = unsafe {
        syscall(
            SYS_MEMFD_CREATE,
            c"zed_iso_worker".as_ptr(),
            MFD_CLOEXEC | MFD_ALLOW_SEALING,
        )
    };
    let fd = check_rc(raw as isize)? as c_int;
    #[expect(unsafe_code, reason = "taking RAII ownership of freshly created memfd")]
    // SAFETY: `fd` is a valid uniquely owned file descriptor.
    let owned = relocate_fd_above_ipc(unsafe { OwnedFd::from_raw_fd(fd) })?;
    populate_and_seal_memfd(owned.as_raw_fd(), bytes).map(|()| owned)
}

/// Creates a `pipe2(O_CLOEXEC)` pair returning `(read_end, write_end)`.
pub(super) fn create_cloexec_pipe() -> io::Result<(OwnedFd, OwnedFd)> {
    let mut fds = [-1 as c_int; 2];
    #[expect(unsafe_code, reason = "creating O_CLOEXEC pipe pair via Linux pipe2")]
    // SAFETY: `fds` is valid 2-element writable stack storage.
    check_rc_unit(unsafe { pipe2(fds.as_mut_ptr(), O_CLOEXEC) } as isize).map(|()| {
        #[expect(
            unsafe_code,
            reason = "wrapping freshly created pipe fds into RAII OwnedFd handles"
        )]
        // SAFETY: Both descriptors are uniquely owned open pipe ends returned by `pipe2`.
        unsafe {
            (OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1]))
        }
    })
}

fn setup_ipc_channel(relocate_read: bool) -> io::Result<(OwnedFd, OwnedFd)> {
    let (r, w) = create_cloexec_pipe()?;
    let (to_reloc, to_nb) = if relocate_read { (r, w) } else { (w, r) };
    let reloc = relocate_fd_above_ipc(to_reloc)?;
    set_fd_nonblocking(to_nb.as_raw_fd()).map(|()| {
        if relocate_read {
            (reloc, to_nb)
        } else {
            (to_nb, reloc)
        }
    })
}

/// Allocates the request/response `O_CLOEXEC` IPC pipe pair, relocates child ends above
/// fd `10` for collision-free `dup2`, and marks parent ends `O_NONBLOCK`.
pub(super) fn create_worker_ipc_pipes() -> io::Result<(OwnedFd, OwnedFd, OwnedFd, OwnedFd)> {
    let (req_r, req_w) = setup_ipc_channel(true)?;
    setup_ipc_channel(false).map(|(resp_r, resp_w)| (req_r, req_w, resp_r, resp_w))
}

/// Enables `O_NONBLOCK` on an open pipe file descriptor.
pub(super) fn set_fd_nonblocking(fd: RawFd) -> io::Result<()> {
    #[expect(
        unsafe_code,
        reason = "enabling O_NONBLOCK on IPC pipe via fcntl(F_GETFL/F_SETFL)"
    )]
    // SAFETY: `fd` is an open pipe descriptor owned by `IsolatedWorker`.
    let rc = unsafe {
        let flags = fcntl(fd, F_GETFL);
        if flags < 0 {
            -1
        } else {
            fcntl(fd, F_SETFL, flags | O_NONBLOCK)
        }
    };
    check_rc_unit(rc as isize)
}

pub(super) fn remaining_poll_ms(deadline_ns: u64) -> Option<c_int> {
    let now = read_linux_monotonic_ns().unwrap_or(0);
    let rem_ns = deadline_ns.checked_sub(now).filter(|&r| r > 0)?;
    let rem_ms = rem_ns.div_ceil(1_000_000);
    Some(c_int::try_from(rem_ms).unwrap_or(c_int::MAX).max(1))
}

fn poll_single_fd(fd: RawFd, events: c_short, deadline_ns: u64) -> io::Result<c_short> {
    let mut pfd = PollFd {
        fd,
        events,
        revents: 0,
    };
    let n = retry_on_eintr(|| {
        let Some(timeout_ms) = remaining_poll_ms(deadline_ns) else {
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                "IPC deadline expired",
            ));
        };
        #[expect(
            unsafe_code,
            reason = "polling single IPC pipe fd with monotonic deadline"
        )]
        // SAFETY: `pfd` is a valid 1-element initialized `PollFd`.
        check_rc(unsafe { poll(&raw mut pfd, 1, timeout_ms) } as isize)
    })?;
    if n == 0 {
        return Err(io::Error::new(
            io::ErrorKind::TimedOut,
            "IPC poll timed out",
        ));
    }
    Ok(pfd.revents)
}

/// Outcome of one non-blocking POSIX `read`/`write` step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum NonblockStep {
    Continue,
    Eof,
}

pub(super) fn apply_nonblock_step(
    res: io::Result<usize>,
    pos: &mut usize,
    eof_as_broken_pipe: bool,
) -> io::Result<NonblockStep> {
    match res {
        Ok(0) if eof_as_broken_pipe => Err(io::Error::new(
            io::ErrorKind::BrokenPipe,
            "zero-byte IPC write",
        )),
        Ok(0) => Ok(NonblockStep::Eof),
        Ok(n) => {
            *pos += n;
            Ok(NonblockStep::Continue)
        }
        Err(err) if err.kind() == io::ErrorKind::WouldBlock => Ok(NonblockStep::Continue),
        Err(err) => Err(err),
    }
}

/// Writes `buf` completely to non-blocking `fd` before `deadline_ns`.
pub(super) fn write_all_timeout(fd: RawFd, buf: &[u8], deadline_ns: u64) -> io::Result<()> {
    let mut pos = 0usize;
    while pos < buf.len() {
        let rev = poll_single_fd(fd, POLLOUT, deadline_ns)?;
        if (rev & (POLLERR | POLLHUP | POLLNVAL)) != 0 {
            return Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "IPC pipe closed by isolated worker",
            ));
        }
        let res = retry_on_eintr(|| {
            #[expect(unsafe_code, reason = "non-blocking POSIX write to child IPC pipe")]
            // SAFETY: `fd` is valid and `buf[pos..]` is readable memory.
            check_rc(unsafe { write(fd, buf[pos..].as_ptr().cast::<c_void>(), buf.len() - pos) })
        });
        let _ = apply_nonblock_step(res, &mut pos, true)?;
    }
    Ok(())
}

/// Reads exactly `buf.len()` bytes from non-blocking `fd` before `deadline_ns`.
/// Returns `Ok(true)` on complete read, `Ok(false)` on EOF before completion, or `Err(TimedOut)`.
pub(super) fn read_exact_timeout(fd: RawFd, buf: &mut [u8], deadline_ns: u64) -> io::Result<bool> {
    let mut pos = 0usize;
    while pos < buf.len() {
        let _rev = poll_single_fd(fd, POLLIN, deadline_ns)?;
        let res = retry_on_eintr(|| {
            #[expect(unsafe_code, reason = "non-blocking POSIX read from child IPC pipe")]
            // SAFETY: `fd` is valid and `buf[pos..]` is writable memory.
            check_rc(unsafe {
                read(
                    fd,
                    buf[pos..].as_mut_ptr().cast::<c_void>(),
                    buf.len() - pos,
                )
            })
        });
        if apply_nonblock_step(res, &mut pos, false)? == NonblockStep::Eof {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Duplicates `(src0 -> dst0)` and `(src1 -> dst1)` via strictly async-signal-safe `dup2`.
pub(super) fn dup2_pair_into(src0: RawFd, dst0: RawFd, src1: RawFd, dst1: RawFd) -> io::Result<()> {
    #[expect(
        unsafe_code,
        reason = "strictly async-signal-safe dup2 pair for isolated child IPC setup"
    )]
    // SAFETY: `dup2` is POSIX async-signal-safe; invalid fds fail closed with `EBADF`.
    let rc = unsafe {
        if dup2(src0, dst0) >= 0 {
            dup2(src1, dst1)
        } else {
            -1
        }
    };
    check_rc_unit(rc as isize)
}

/// Installs async-signal-safe `pre_exec` isolation: `setpgid(0, 0)`, collision-free
/// `dup2` of relocated (`>= 10`) IPC pipes onto fds `3` and `4`, and `CLOEXEC`
/// hygiene on every descriptor `>= 5`.
pub(super) fn configure_child_pre_exec(cmd: &mut Command, req_r: RawFd, resp_w: RawFd) {
    let fds = [req_r, resp_w];
    #[expect(
        unsafe_code,
        reason = "CommandExt::pre_exec runs strictly async-signal-safe setpgid, dup2, and close_range"
    )]
    // SAFETY: Runs strictly async-signal-safe `setpgid` + `dup2` + `close_range(CLOEXEC)` on fds `>= 5`.
    unsafe {
        cmd.pre_exec(move || super::sys_fd_hygiene::run_child_ipc_pre_exec(setpgid(0, 0), fds));
    }
}

/// Opens child-side IPC fds `3` and `4` as RAII [`File`] handles.
pub(super) fn open_child_ipc_files() -> (File, File) {
    #[expect(
        unsafe_code,
        reason = "adopting inherited child IPC pipe descriptors 3 and 4 as RAII File handles"
    )]
    // SAFETY: `configure_child_pre_exec` guarantees fds `3` and `4` are open dedicated IPC pipes.
    unsafe {
        (
            File::from_raw_fd(ISOLATE_IPC_RX_FD),
            File::from_raw_fd(ISOLATE_IPC_TX_FD),
        )
    }
}

fn decode_wait_status(wstatus: c_int) -> WaitTermination {
    let sig = wstatus & 0x7f;
    if sig == 0 {
        WaitTermination::Exited((wstatus >> 8) & 0xff)
    } else {
        WaitTermination::Signaled(sig)
    }
}

/// Calls `waitpid` (blocking or `WNOHANG`), retrying on `EINTR`.
pub(super) fn wait_pid_status(pid: i32, blocking: bool) -> io::Result<Option<WaitTermination>> {
    if pid <= 0 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "invalid child pid",
        ));
    }
    let opts = if blocking { 0 } else { WNOHANG };
    let mut wstatus: c_int = 0;
    let rc = retry_on_eintr(|| {
        #[expect(unsafe_code, reason = "reaping isolated child via POSIX waitpid")]
        // SAFETY: `wstatus` is valid writable stack storage.
        check_rc(unsafe { waitpid(pid, &raw mut wstatus, opts) } as isize)
    })?;
    Ok((rc != 0).then(|| decode_wait_status(wstatus)))
}

/// Waits briefly (`<= grace_ms`) for a dying child to finish kernel `do_exit()` and report its
/// authentic signal/exit status; if still alive, sends `SIGKILL` to `-pid` and reaps blocking.
pub(super) fn reap_or_kill_pgroup(pid: i32, grace_ms: u64) -> WaitTermination {
    let start = read_linux_monotonic_ns().unwrap_or(0);
    let grace_ns = grace_ms.saturating_mul(1_000_000);
    loop {
        if let Ok(Some(term)) = wait_pid_status(pid, false) {
            kill_pgroup(pid);
            return term;
        }
        if read_linux_monotonic_ns().unwrap_or(0).saturating_sub(start) >= grace_ns {
            break;
        }
        thread::sleep(Duration::from_millis(1));
    }
    kill_pgroup(pid);
    wait_pid_status(pid, true)
        .ok()
        .flatten()
        .unwrap_or(WaitTermination::Signaled(SIGKILL))
}

pub(super) fn kill_pgroup(pid: i32) {
    if pid > 0 {
        #[expect(
            unsafe_code,
            reason = "sending SIGKILL to isolated child process group -pid"
        )]
        // SAFETY: `pid > 0` targets only the child process group created by `setpgid(0, 0)`.
        let _ = unsafe { kill(-pid, SIGKILL) };
    }
}

/// Returns `true` iff any process in isolated child process group `pid` still exists.
#[must_use]
pub(super) fn pgroup_alive(pid: i32) -> bool {
    pid > 0 && {
        #[expect(
            unsafe_code,
            reason = "probing isolated child process group via kill(-pid, 0)"
        )]
        // SAFETY: `pid > 0` targets only the child process group; signal 0 probes existence.
        let rc = unsafe { kill(-pid, 0) };
        rc == 0 || io::Error::last_os_error().raw_os_error() != Some(ESRCH)
    }
}

/// Resets `sig` to `SIG_DFL` (when `sig > 0`) and raises `sig` via POSIX `raise(3)`.
/// Passing `sig == 0` performs a POSIX no-op signal probe (`raise(0)`).
pub fn trigger_fault_signal(sig: i32) -> io::Result<()> {
    #[expect(
        unsafe_code,
        reason = "resetting SIG_DFL and raising authentic POSIX signal inside child crash harness"
    )]
    // SAFETY: For `sig == 0`, POSIX `raise(0)` is a read-only probe; for fault signals inside
    // an isolated child, resets `SIG_DFL` and delivers the authentic signal to terminate the child.
    let rc = unsafe {
        if sig > 0 {
            let _ = signal(sig, 0);
        }
        raise(sig)
    };
    check_rc_unit(rc as isize)
}
