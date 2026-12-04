//! Linux/Unix POSIX process-group isolation (`setpgid`), deterministic stop
//! (`SIGTERM` + `SIGCONT` -> `CLOCK_MONOTONIC` grace -> `SIGKILL` + `waitpid`),
//! and deadlock-free bounded `poll(2)` pipe capture (`R5-01a/net-proc`).

use std::ffi::{c_int, c_short, c_void};
use std::io;
use std::os::fd::{AsRawFd, RawFd};
use std::os::unix::process::CommandExt;
use std::process::{ChildStderr, ChildStdout, Command};
use std::thread;
use std::time::Duration;

use crate::port_cap::read_linux_monotonic_ns;
use crate::port_types::retry_on_eintr;

use super::types::{ExitCode, KillPolicy, ProcError, ProcStatus, map_proc_res};

const SIGKILL: c_int = 9;
const SIGTERM: c_int = 15;
const SIGCONT: c_int = 18;
const WNOHANG: c_int = 1;
const ESRCH: i32 = 3;

const F_GETFL: c_int = 3;
const F_SETFL: c_int = 4;
const O_NONBLOCK: c_int = 0x800;

const POLLIN: c_short = 0x1;
const POLLERR: c_short = 0x8;
const POLLHUP: c_short = 0x10;
const POLLNVAL: c_short = 0x20;

#[repr(C)]
#[derive(Clone, Copy)]
struct PollFd {
    fd: c_int,
    events: c_short,
    revents: c_short,
}

#[expect(
    unsafe_code,
    reason = "declaring standard POSIX process-group, waitpid, fcntl, poll, and read symbols"
)]
unsafe extern "C" {
    fn setpgid(pid: c_int, pgid: c_int) -> c_int;
    fn kill(pid: c_int, sig: c_int) -> c_int;
    fn waitpid(pid: c_int, wstatus: *mut c_int, options: c_int) -> c_int;
    fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
    fn poll(fds: *mut PollFd, nfds: usize, timeout: c_int) -> c_int;
    fn read(fd: c_int, buf: *mut c_void, count: usize) -> isize;
}

fn check_nonneg(rc: isize) -> io::Result<usize> {
    if rc < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(rc as usize)
    }
}

/// Configures `cmd` so the spawned child immediately becomes leader of a new
/// isolated process group (`pgid == pid`) via async-signal-safe `setpgid(0, 0)`.
pub(super) fn configure_isolated_pgroup(cmd: &mut Command) {
    #[expect(
        unsafe_code,
        reason = "CommandExt::pre_exec runs strictly async-signal-safe setpgid(0, 0) in child"
    )]
    // SAFETY: The closure calls only POSIX async-signal-safe `setpgid(0, 0)` with zero
    // allocations, zero locks, and zero access to mutable parent state.
    unsafe {
        cmd.pre_exec(|| check_nonneg(setpgid(0, 0) as isize).map(|_| ()));
    }
}

/// Decodes a POSIX `waitpid` status integer into [`ProcStatus`].
#[must_use]
pub(super) fn decode_wait_status(wstatus: c_int) -> ProcStatus {
    let sig = wstatus & 0x7f;
    if sig == 0 {
        let code = ((wstatus >> 8) & 0xff) as u8;
        if code == 0 {
            ProcStatus::Ok
        } else {
            ProcStatus::Exit(ExitCode::from_u8(code))
        }
    } else {
        ProcStatus::Signal(sig)
    }
}

pub(super) fn wait_pid_opts(pid: c_int, options: c_int) -> Result<Option<ProcStatus>, io::Error> {
    let mut wstatus: c_int = 0;
    let rc = retry_on_eintr(|| {
        #[expect(unsafe_code, reason = "calling POSIX waitpid(pid, &wstatus, options)")]
        // SAFETY: `wstatus` is valid writable stack storage.
        check_nonneg(unsafe { waitpid(pid, &raw mut wstatus, options) } as isize)
    })?;
    Ok((rc != 0).then(|| decode_wait_status(wstatus)))
}

/// Non-blocking `waitpid(pid, WNOHANG)` returning `Ok(Some(status))` once reaped.
pub(super) fn try_wait_pid(pid: c_int) -> Result<Option<ProcStatus>, io::Error> {
    wait_pid_opts(pid, WNOHANG)
}

/// Blocking `waitpid(pid, 0)` retrying on `EINTR` to reap child without zombies.
pub(super) fn wait_pid_blocking(pid: c_int) -> ProcStatus {
    wait_pid_opts(pid, 0)
        .ok()
        .flatten()
        .unwrap_or(ProcStatus::Signal(SIGKILL))
}

/// Waits for `pid` up to `start_ns + limit_ns` on `CLOCK_MONOTONIC`, returning
/// `Ok(Some(status))` once reaped or `Ok(None)` if the deadline expires first.
pub(super) fn wait_pid_with_deadline(
    pid: c_int,
    start_ns: u64,
    limit_ns: u64,
) -> Result<Option<ProcStatus>, io::Error> {
    loop {
        if let Some(status) = try_wait_pid(pid)? {
            return Ok(Some(status));
        }
        let elapsed = read_linux_monotonic_ns()
            .unwrap_or(0)
            .saturating_sub(start_ns);
        if elapsed >= limit_ns {
            return Ok(None);
        }
        let rem_ns = limit_ns - elapsed;
        thread::sleep(Duration::from_nanos(rem_ns.min(2_000_000)));
    }
}

/// Sends `sig` to the entire child process group `-pgid` (ignoring `ESRCH` if already gone).
fn signal_pgroup(pgid: c_int, sig: c_int) {
    if pgid > 0 {
        #[expect(
            unsafe_code,
            reason = "signaling isolated child process group via POSIX kill(-pgid, sig)"
        )]
        // SAFETY: `pgid > 0` guarantees `-pgid < 0` targets only the child process group.
        let _ = unsafe { kill(-pgid, sig) };
    }
}

/// Checks whether any process in process group `pgid` still exists (`kill(-pgid, 0)`).
pub(super) fn pgroup_alive(pgid: c_int) -> bool {
    pgid > 0 && {
        #[expect(
            unsafe_code,
            reason = "probing process group existence with POSIX kill(-pgid, 0)"
        )]
        // SAFETY: `pgid > 0` targets only the child process group; signal 0 checks existence.
        let rc = unsafe { kill(-pgid, 0) };
        rc == 0 || io::Error::last_os_error().raw_os_error() != Some(ESRCH)
    }
}

fn escalate_after_grace(pid: c_int, grace_ns: u64) -> Option<ProcStatus> {
    signal_pgroup(pid, SIGTERM);
    signal_pgroup(pid, SIGCONT);
    let start = read_linux_monotonic_ns().unwrap_or(0);
    loop {
        if let Ok(Some(status)) = try_wait_pid(pid) {
            signal_pgroup(pid, SIGKILL);
            wait_pgroup_gone(pid);
            return Some(status);
        }
        let elapsed = read_linux_monotonic_ns().unwrap_or(0).saturating_sub(start);
        if elapsed >= grace_ns {
            signal_pgroup(pid, SIGKILL);
            return None;
        }
        let rem_ns = grace_ns - elapsed;
        thread::sleep(Duration::from_nanos(rem_ns.min(2_000_000)));
    }
}

fn wait_pgroup_gone(pid: c_int) {
    for _ in 0..50 {
        if !pgroup_alive(pid) {
            break;
        }
        thread::sleep(Duration::from_millis(1));
    }
}

/// Executes the deterministic stop protocol (`design/03-06 §6.5`) with **zero heap allocation**:
/// `SIGTERM` + `SIGCONT` -> `CLOCK_MONOTONIC` grace period -> `SIGKILL` -> blocking `waitpid`.
pub(super) fn stop_pgroup_and_reap(pid: c_int, policy: KillPolicy) -> ProcStatus {
    if let Ok(Some(status)) = try_wait_pid(pid) {
        signal_pgroup(pid, SIGKILL);
        wait_pgroup_gone(pid);
        return status;
    }
    match policy {
        KillPolicy::Term { grace_ns, .. } => {
            if let Some(status) = escalate_after_grace(pid, grace_ns) {
                return status;
            }
        }
        KillPolicy::ImmediateKill => {
            signal_pgroup(pid, SIGKILL);
        }
    }
    let status = wait_pid_blocking(pid);
    signal_pgroup(pid, SIGKILL);
    wait_pgroup_gone(pid);
    status
}

fn set_fd_nonblocking(fd: RawFd) -> io::Result<usize> {
    #[expect(
        unsafe_code,
        reason = "setting O_NONBLOCK on child pipe via POSIX fcntl(F_GETFL/F_SETFL)"
    )]
    // SAFETY: `fd` is a valid open pipe file descriptor owned by `capture_pipes_bounded`.
    let rc = unsafe {
        let flags = fcntl(fd, F_GETFL);
        if flags < 0 {
            -1
        } else {
            fcntl(fd, F_SETFL, flags | O_NONBLOCK)
        }
    };
    check_nonneg(rc as isize)
}

/// Outcome of bounded non-blocking `stdout` + `stderr` pipe capture.
pub(super) enum CaptureOutcome {
    Done { stdout: Vec<u8>, stderr: Vec<u8> },
    TimedOut { stdout: Vec<u8>, stderr: Vec<u8> },
    BudgetExceeded { bytes: usize, limit: usize },
}

enum DrainState {
    Pending,
    Eof,
    BudgetExceeded { bytes: usize, limit: usize },
}

fn read_nonblock_chunk(fd: RawFd, buf: &mut [u8]) -> io::Result<usize> {
    retry_on_eintr(|| {
        #[expect(unsafe_code, reason = "non-blocking POSIX read from child output pipe")]
        // SAFETY: `fd` is a valid non-blocking pipe fd and `buf` is writable stack storage.
        check_nonneg(unsafe { read(fd, buf.as_mut_ptr().cast::<c_void>(), buf.len()) })
    })
}

fn drain_nonblocking_fd(
    fd: RawFd,
    dst: &mut Vec<u8>,
    total_bytes: &mut usize,
    budget: Option<usize>,
) -> io::Result<DrainState> {
    let mut tmp = [0u8; 4096];
    loop {
        match read_nonblock_chunk(fd, &mut tmp) {
            Ok(0) => return Ok(DrainState::Eof),
            Ok(count) => {
                let next_total = total_bytes.saturating_add(count);
                if let Some(limit) = budget
                    && next_total > limit
                {
                    return Ok(DrainState::BudgetExceeded {
                        bytes: next_total,
                        limit,
                    });
                }
                dst.extend_from_slice(&tmp[..count]);
                *total_bytes = next_total;
            }
            Err(err) if err.kind() == io::ErrorKind::WouldBlock => return Ok(DrainState::Pending),
            Err(err) => return Err(err),
        }
    }
}

fn is_poll_ready(revents: c_short) -> bool {
    (revents & (POLLIN | POLLHUP | POLLERR | POLLNVAL)) != 0
}

fn build_poll_fds(fd_slots: [Option<RawFd>; 2]) -> [PollFd; 2] {
    [
        PollFd {
            fd: fd_slots[0].unwrap_or(-1),
            events: POLLIN,
            revents: 0,
        },
        PollFd {
            fd: fd_slots[1].unwrap_or(-1),
            events: POLLIN,
            revents: 0,
        },
    ]
}

/// Captures `stdout` and `stderr` concurrently using `poll(2)` without deadlocking on
/// full pipe buffers, enforcing cumulative `budget` and `CLOCK_MONOTONIC` `timeout_ns`.
pub(super) fn capture_pipes_bounded(
    stdout_pipe: Option<ChildStdout>,
    stderr_pipe: Option<ChildStderr>,
    budget: Option<usize>,
    start_ns: u64,
    timeout_ns: Option<u64>,
    target: &str,
) -> Result<CaptureOutcome, ProcError> {
    let mut fd_slots = [
        stdout_pipe.as_ref().map(AsRawFd::as_raw_fd),
        stderr_pipe.as_ref().map(AsRawFd::as_raw_fd),
    ];
    for fd in fd_slots.into_iter().flatten() {
        map_proc_res(set_fd_nonblocking(fd), "proc.pipe.nonblock", target)?;
    }
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let mut total_bytes = 0usize;
    while fd_slots[0].is_some() || fd_slots[1].is_some() {
        let poll_timeout_ms = compute_poll_timeout_ms(start_ns, timeout_ns);
        if poll_timeout_ms == Some(0) {
            return Ok(CaptureOutcome::TimedOut { stdout, stderr });
        }
        let mut fds = build_poll_fds(fd_slots);
        let timeout_arg = poll_timeout_ms.unwrap_or(-1);
        let ready = map_proc_res(
            retry_on_eintr(|| {
                #[expect(
                    unsafe_code,
                    reason = "polling child stdout and stderr pipes via POSIX poll(2)"
                )]
                // SAFETY: `fds` contains exactly 2 valid initialized `PollFd` entries.
                check_nonneg(unsafe { poll(fds.as_mut_ptr(), 2, timeout_arg) } as isize)
            }),
            "proc.poll",
            target,
        )?;
        if ready == 0 {
            return Ok(CaptureOutcome::TimedOut { stdout, stderr });
        }
        for (idx, dst) in [(0usize, &mut stdout), (1usize, &mut stderr)] {
            if let Some(fd) = fd_slots[idx]
                && is_poll_ready(fds[idx].revents)
            {
                let st = map_proc_res(
                    drain_nonblocking_fd(fd, dst, &mut total_bytes, budget),
                    "proc.read_pipe",
                    target,
                )?;
                match st {
                    DrainState::Pending => {}
                    DrainState::Eof => fd_slots[idx] = None,
                    DrainState::BudgetExceeded { bytes, limit } => {
                        return Ok(CaptureOutcome::BudgetExceeded { bytes, limit });
                    }
                }
            }
        }
    }
    Ok(CaptureOutcome::Done { stdout, stderr })
}

fn compute_poll_timeout_ms(start_ns: u64, timeout_ns: Option<u64>) -> Option<c_int> {
    let limit = timeout_ns?;
    let elapsed = read_linux_monotonic_ns()
        .unwrap_or(0)
        .saturating_sub(start_ns);
    if elapsed >= limit {
        return Some(0);
    }
    let rem_ms = (limit - elapsed).div_ceil(1_000_000);
    Some(c_int::try_from(rem_ms).unwrap_or(c_int::MAX).max(1))
}
