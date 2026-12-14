//! Linux/Unix POSIX process-group isolation (`setpgid`), deterministic stop
//! (`SIGTERM` + `SIGCONT` -> `CLOCK_MONOTONIC` grace -> `SIGKILL` before final `waitpid`),
//! and non-reaping `waitid(WNOWAIT)` status probing.

use std::ffi::{c_int, c_uint};
use std::io;
use std::os::fd::RawFd;
use std::os::unix::process::CommandExt;
use std::process::Command;
use std::thread;
use std::time::Duration;

use crate::port_cap::read_linux_monotonic_ns;
use crate::port_types::retry_on_eintr;

use super::types::{ExitCode, KillPolicy, ProcStatus};

const SIGKILL: c_int = 9;
const SIGTERM: c_int = 15;
const SIGCONT: c_int = 18;
const WNOHANG: c_int = 1;
const WEXITED: c_int = 4;
const WNOWAIT: c_int = 0x0100_0000;
const P_PID: c_int = 1;
const ESRCH: i32 = 3;
const F_GETFL: c_int = 3;
const F_SETFL: c_int = 4;
const O_NONBLOCK: c_int = 0x800;

#[repr(C)]
#[derive(Clone, Copy)]
struct LinuxSigInfo {
    si_signo: c_int,
    si_errno: c_int,
    si_code: c_int,
    _pad0: c_int,
    si_pid: c_int,
    _rest: [u8; 128 - 20],
}

const _: () = {
    assert!(std::mem::size_of::<LinuxSigInfo>() == 128);
    assert!(std::mem::offset_of!(LinuxSigInfo, si_pid) == 16);
};

#[expect(
    unsafe_code,
    reason = "declaring standard POSIX fcntl, process-group, waitpid, and waitid symbols"
)]
unsafe extern "C" {
    fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
    fn setpgid(pid: c_int, pgid: c_int) -> c_int;
    fn kill(pid: c_int, sig: c_int) -> c_int;
    fn waitpid(pid: c_int, wstatus: *mut c_int, options: c_int) -> c_int;
    fn waitid(idtype: c_int, id: c_uint, infop: *mut LinuxSigInfo, options: c_int) -> c_int;
}

pub(super) fn check_nonneg(rc: isize) -> io::Result<usize> {
    if rc < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(rc as usize)
    }
}

/// Sets `O_NONBLOCK` on an open child pipe file descriptor via `fcntl(F_GETFL/F_SETFL)`.
pub(super) fn set_fd_nonblocking(fd: RawFd) -> io::Result<usize> {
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

/// Returns nanoseconds elapsed since `start_ns` on `CLOCK_MONOTONIC`.
pub(super) fn monotonic_elapsed_ns(start_ns: u64) -> u64 {
    read_linux_monotonic_ns()
        .unwrap_or(0)
        .saturating_sub(start_ns)
}

/// Returns remaining nanoseconds until `start_ns + limit_ns`, or `None` once expired.
pub(super) fn remaining_deadline_ns(start_ns: u64, limit_ns: u64) -> Option<u64> {
    let elapsed = monotonic_elapsed_ns(start_ns);
    limit_ns.checked_sub(elapsed).filter(|&rem| rem > 0)
}

/// Computes the `poll(2)` millisecond timeout remaining until `start_ns + timeout_ns`.
pub(super) fn compute_poll_timeout_ms(start_ns: u64, timeout_ns: Option<u64>) -> Option<c_int> {
    let limit = timeout_ns?;
    let Some(rem_ns) = remaining_deadline_ns(start_ns, limit) else {
        return Some(0);
    };
    let rem_ms = rem_ns.div_ceil(1_000_000);
    Some(c_int::try_from(rem_ms).unwrap_or(c_int::MAX).max(1))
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
        let Some(rem_ns) = remaining_deadline_ns(start_ns, limit_ns) else {
            return Ok(None);
        };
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

#[cfg(target_os = "linux")]
fn parse_proc_stat_pgrp(stat: &str) -> Option<(&str, c_int)> {
    let rparen = stat.rfind(')')?;
    let mut fields = stat[rparen + 1..].split_whitespace();
    let state = fields.next()?;
    let _ppid = fields.next()?;
    let pgrp = fields.next()?.parse::<c_int>().ok()?;
    Some((state, pgrp))
}

#[cfg(target_os = "linux")]
fn linux_pgroup_has_non_zombie(pgid: c_int) -> bool {
    let Ok(entries) = std::fs::read_dir("/proc") else {
        return true;
    };
    for ent in entries.flatten() {
        let name = ent.file_name();
        if !name
            .to_str()
            .is_some_and(|ns| ns.bytes().all(|b| b.is_ascii_digit()))
        {
            continue;
        }
        if let Ok(stat) = std::fs::read_to_string(ent.path().join("stat"))
            && let Some((state, pgrp)) = parse_proc_stat_pgrp(&stat)
            && pgrp == pgid
            && !matches!(state, "Z" | "X" | "x")
        {
            return true;
        }
    }
    false
}

/// Checks whether any non-zombie process in process group `pgid` still exists.
pub(super) fn pgroup_alive(pgid: c_int) -> bool {
    if pgid <= 0 {
        return false;
    }
    #[expect(
        unsafe_code,
        reason = "probing process group existence with POSIX kill(-pgid, 0)"
    )]
    // SAFETY: `pgid > 0` targets only the child process group; signal 0 checks existence.
    let rc = unsafe { kill(-pgid, 0) };
    let exists = rc == 0 || io::Error::last_os_error().raw_os_error() != Some(ESRCH);
    #[cfg(target_os = "linux")]
    if exists {
        return linux_pgroup_has_non_zombie(pgid);
    }
    exists
}

/// Non-reaping `waitid(P_PID, pid, ..., WEXITED | WNOHANG | WNOWAIT)` check so
/// `SIGKILL` can be delivered to `-pid` while `pid` is still pinned as a zombie,
/// preventing any post-reap PID-reuse signaling race.
fn peek_pid_exited(pid: c_int) -> bool {
    let mut info = LinuxSigInfo {
        si_signo: 0,
        si_errno: 0,
        si_code: 0,
        _pad0: 0,
        si_pid: 0,
        _rest: [0; 128 - 20],
    };
    let rc = retry_on_eintr(|| {
        #[expect(
            unsafe_code,
            reason = "non-reaping POSIX waitid(WEXITED | WNOHANG | WNOWAIT) into stack siginfo"
        )]
        // SAFETY: `info` is valid 128-byte zero-initialized stack storage matching Linux `siginfo_t`.
        check_nonneg(unsafe {
            waitid(
                P_PID,
                pid as c_uint,
                &raw mut info,
                WEXITED | WNOHANG | WNOWAIT,
            )
        } as isize)
    });
    rc.is_ok() && info.si_pid == pid
}

fn wait_for_grace_exit(pid: c_int, grace_ns: u64) {
    signal_pgroup(pid, SIGTERM);
    signal_pgroup(pid, SIGCONT);
    let start = read_linux_monotonic_ns().unwrap_or(0);
    while !peek_pid_exited(pid) {
        let Some(rem_ns) = remaining_deadline_ns(start, grace_ns) else {
            break;
        };
        thread::sleep(Duration::from_nanos(rem_ns.min(2_000_000)));
    }
}

fn wait_pgroup_gone(pid: c_int) {
    let start = read_linux_monotonic_ns().unwrap_or(0);
    while pgroup_alive(pid) {
        let Some(rem_ns) = remaining_deadline_ns(start, 50_000_000) else {
            break;
        };
        thread::sleep(Duration::from_nanos(rem_ns.min(2_000_000)));
    }
}

/// Executes the deterministic stop protocol (`design/03-06 §6.5`) with **zero heap allocation**:
/// `SIGTERM` + `SIGCONT` -> `CLOCK_MONOTONIC` grace -> `SIGKILL` to `-pid` **before** final
/// `waitpid` reap (closing the post-reap PID-reuse window).
pub(super) fn stop_pgroup_and_reap(pid: c_int, policy: KillPolicy) -> ProcStatus {
    if !peek_pid_exited(pid)
        && let KillPolicy::Term { grace_ns, .. } = policy
    {
        wait_for_grace_exit(pid, grace_ns);
    }
    // Always signal `-pid` with `SIGKILL` BEFORE reaping `pid` so lingering
    // grandchildren die while the OS kernel still pins `pgid == pid`.
    signal_pgroup(pid, SIGKILL);
    let status = wait_pid_blocking(pid);
    wait_pgroup_gone(pid);
    status
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pgroup_alive_rejects_nonpositive_and_detects_live_process() {
        assert!(!pgroup_alive(0));
        assert!(!pgroup_alive(-1));
        #[cfg(target_os = "linux")]
        {
            assert_eq!(parse_proc_stat_pgrp("123 (sh) S 1 456 0"), Some(("S", 456)));
            assert_eq!(parse_proc_stat_pgrp("123 (sh) Z 1 456 0"), Some(("Z", 456)));
            assert_eq!(parse_proc_stat_pgrp("malformed"), None);
            assert_eq!(parse_proc_stat_pgrp("123 (sh) S 1 nope"), None);
            assert_eq!(parse_proc_stat_pgrp("123 (sh)"), None);
            assert_eq!(parse_proc_stat_pgrp("123 (sh) S"), None);
            assert_eq!(parse_proc_stat_pgrp("123 (sh) S 1"), None);
            let self_stat = std::fs::read_to_string("/proc/self/stat").unwrap_or_default();
            if let Some((_, pgrp)) = parse_proc_stat_pgrp(&self_stat) {
                assert!(pgroup_alive(pgrp));
            }
            assert!(!linux_pgroup_has_non_zombie(c_int::MAX));
        }
        assert!(set_fd_nonblocking(-1).is_err());
        assert_eq!(decode_wait_status(0), ProcStatus::Ok);
        assert_eq!(
            decode_wait_status(7 << 8),
            ProcStatus::Exit(ExitCode::from_u8(7))
        );
        assert_eq!(decode_wait_status(9), ProcStatus::Signal(9));
        assert_eq!(compute_poll_timeout_ms(0, None), None);
        assert_eq!(compute_poll_timeout_ms(0, Some(0)), Some(0));
        assert!(compute_poll_timeout_ms(0, Some(u64::MAX)).is_some());
        assert_eq!(remaining_deadline_ns(0, 0), None);
        wait_pgroup_gone(0);
        signal_pgroup(0, SIGTERM);
        assert!(check_nonneg(0).is_ok());
        assert_eq!(check_nonneg(42).ok(), Some(42));
        assert!(check_nonneg(-1).is_err());
        assert_eq!(
            decode_wait_status(1 << 8),
            ProcStatus::Exit(ExitCode::from_u8(1))
        );
        assert_eq!(decode_wait_status(15), ProcStatus::Signal(15));
        assert_eq!(wait_pid_blocking(-1), ProcStatus::Signal(SIGKILL));
        assert!(wait_pid_with_deadline(-1, 0, 0).is_err());
        wait_for_grace_exit(0, 0);
        assert!(!peek_pid_exited(c_int::MAX));
        if let Ok(f) = std::fs::File::open("/dev/null") {
            use std::os::fd::AsRawFd;
            let _ = set_fd_nonblocking(f.as_raw_fd());
        }
        let mut cmd = Command::new("/bin/sleep");
        cmd.arg("5");
        configure_isolated_pgroup(&mut cmd);
        if let Ok(child) = cmd.spawn() {
            let pid = child.id() as c_int;
            let start = read_linux_monotonic_ns().unwrap_or(0);
            assert!(matches!(
                wait_pid_with_deadline(pid, start, 3_000_000),
                Ok(None)
            ));
            let st = stop_pgroup_and_reap(
                pid,
                KillPolicy::Term {
                    grace_ns: 200_000_000,
                    warn_after_ns: None,
                },
            );
            assert!(!matches!(st, ProcStatus::Ok));
            let _ = std::mem::ManuallyDrop::new(child);
        }
        let mut fast = Command::new("/bin/true");
        configure_isolated_pgroup(&mut fast);
        if let Ok(child) = fast.spawn() {
            let pid = child.id() as c_int;
            let start = read_linux_monotonic_ns().unwrap_or(0);
            assert_eq!(
                wait_pid_with_deadline(pid, start, 500_000_000).ok(),
                Some(Some(ProcStatus::Ok))
            );
            let _ = std::mem::ManuallyDrop::new(child);
        }
        let mut quick = Command::new("/bin/sleep");
        quick.arg("5");
        configure_isolated_pgroup(&mut quick);
        if let Ok(child) = quick.spawn() {
            let pid = child.id() as c_int;
            let st = stop_pgroup_and_reap(pid, KillPolicy::ImmediateKill);
            assert!(!matches!(st, ProcStatus::Ok));
            let _ = std::mem::ManuallyDrop::new(child);
        }
        #[cfg(target_os = "linux")]
        {
            let self_stat = std::fs::read_to_string("/proc/self/stat").unwrap_or_default();
            if let Some((_, pgrp)) = parse_proc_stat_pgrp(&self_stat) {
                wait_pgroup_gone(pgrp);
            }
        }
    }
}
