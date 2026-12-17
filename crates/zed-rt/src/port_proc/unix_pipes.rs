//! Deadlock-free 3-fd (`stdin`, `stdout`, `stderr`) non-blocking `poll(2)` pipe
//! capture with per-turn byte capping, cumulative budget enforcement, and
//! `CLOCK_MONOTONIC` deadline checks.

use std::ffi::{c_int, c_short, c_void};
use std::io;
use std::os::fd::{AsRawFd, RawFd};
use std::process::{ChildStderr, ChildStdin, ChildStdout};

use crate::port_types::retry_on_eintr;

use super::types::{ProcError, map_proc_res};
use super::unix_proc::{check_nonneg, compute_poll_timeout_ms, set_fd_nonblocking};

const POLLIN: c_short = 0x1;
const POLLOUT: c_short = 0x4;
const POLLERR: c_short = 0x8;
const POLLHUP: c_short = 0x10;
const POLLNVAL: c_short = 0x20;

const MAX_TURN_BYTES: usize = 64 * 1024;

#[repr(C)]
#[derive(Clone, Copy)]
struct PollFd {
    fd: c_int,
    events: c_short,
    revents: c_short,
}

#[expect(
    unsafe_code,
    reason = "declaring standard POSIX poll, read, and write symbols for child pipes"
)]
unsafe extern "C" {
    fn poll(fds: *mut PollFd, nfds: usize, timeout: c_int) -> c_int;
    fn read(fd: c_int, buf: *mut c_void, count: usize) -> isize;
    fn write(fd: c_int, buf: *const c_void, count: usize) -> isize;
}

/// Inputs and bounds for deadlock-free 3-fd (`stdin`, `stdout`, `stderr`) `poll(2)` capture.
pub(super) struct CapturePipes<'a> {
    pub(super) stdin: Option<ChildStdin>,
    pub(super) stdin_bytes: &'a [u8],
    pub(super) stdout: Option<ChildStdout>,
    pub(super) stderr: Option<ChildStderr>,
    pub(super) budget: Option<usize>,
    pub(super) start_ns: u64,
    pub(super) timeout_ns: Option<u64>,
    pub(super) target: &'a str,
}

/// Outcome of bounded non-blocking `stdin` + `stdout` + `stderr` pipe capture.
pub(super) enum CaptureOutcome {
    Done { stdout: Vec<u8>, stderr: Vec<u8> },
    TimedOut { stdout: Vec<u8>, stderr: Vec<u8> },
    BudgetExceeded { bytes: usize, limit: usize },
}

enum DrainState {
    Pending,
    Eof,
    TimedOut,
    BudgetExceeded { bytes: usize, limit: usize },
}

enum StdinWriteState {
    Pending,
    DoneOrClosed,
}

fn read_nonblock_chunk(fd: RawFd, buf: &mut [u8]) -> io::Result<usize> {
    retry_on_eintr(|| {
        #[expect(unsafe_code, reason = "non-blocking POSIX read from child output pipe")]
        // SAFETY: `fd` is a valid non-blocking pipe fd and `buf` is writable stack storage.
        check_nonneg(unsafe { read(fd, buf.as_mut_ptr().cast::<c_void>(), buf.len()) })
    })
}

fn write_nonblock_chunk(fd: RawFd, slice: &[u8]) -> io::Result<usize> {
    retry_on_eintr(|| {
        #[expect(unsafe_code, reason = "non-blocking POSIX write to child stdin pipe")]
        // SAFETY: `fd` is a valid non-blocking pipe fd and `slice` is readable memory.
        check_nonneg(unsafe { write(fd, slice.as_ptr().cast::<c_void>(), slice.len()) })
    })
}

fn write_nonblock_stdin_turn(
    fd: RawFd,
    bytes: &[u8],
    pos: &mut usize,
) -> io::Result<StdinWriteState> {
    let mut written_turn = 0usize;
    while *pos < bytes.len() && written_turn < MAX_TURN_BYTES {
        let cap = (bytes.len() - *pos).min(MAX_TURN_BYTES - written_turn);
        match write_nonblock_chunk(fd, &bytes[*pos..*pos + cap]) {
            Ok(n) => {
                *pos += n;
                written_turn += n;
                if n == 0 {
                    return Ok(StdinWriteState::DoneOrClosed);
                }
            }
            Err(err) => match err.kind() {
                io::ErrorKind::WouldBlock => return Ok(StdinWriteState::Pending),
                io::ErrorKind::BrokenPipe => return Ok(StdinWriteState::DoneOrClosed),
                _ => return Err(err),
            },
        }
    }
    Ok(if *pos >= bytes.len() {
        StdinWriteState::DoneOrClosed
    } else {
        StdinWriteState::Pending
    })
}

fn drain_nonblocking_fd(
    fd: RawFd,
    dst: &mut Vec<u8>,
    total_bytes: &mut usize,
    budget: Option<usize>,
    start_ns: u64,
    timeout_ns: Option<u64>,
) -> io::Result<DrainState> {
    let mut tmp = [0u8; 4096];
    let mut turn_bytes = 0usize;
    while turn_bytes < MAX_TURN_BYTES {
        if compute_poll_timeout_ms(start_ns, timeout_ns) == Some(0) {
            return Ok(DrainState::TimedOut);
        }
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
                turn_bytes += count;
            }
            Err(err) if err.kind() == io::ErrorKind::WouldBlock => return Ok(DrainState::Pending),
            Err(err) => return Err(err),
        }
    }
    Ok(DrainState::Pending)
}

fn is_poll_read_ready(revents: c_short) -> bool {
    (revents & (POLLIN | POLLHUP | POLLERR | POLLNVAL)) != 0
}

fn build_poll_fds(fd_slots: [Option<RawFd>; 2], stdin_fd: Option<RawFd>) -> [PollFd; 3] {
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
        PollFd {
            fd: stdin_fd.unwrap_or(-1),
            events: POLLOUT,
            revents: 0,
        },
    ]
}

fn step_stdin_poll_fd(
    fd: RawFd,
    revents: c_short,
    stdin_bytes: &[u8],
    stdin_pos: &mut usize,
    target: &str,
) -> Result<bool, ProcError> {
    if (revents & (POLLOUT | POLLERR | POLLHUP | POLLNVAL)) != 0 {
        let st = map_proc_res(
            write_nonblock_stdin_turn(fd, stdin_bytes, stdin_pos),
            "proc.stdin",
            target,
        )?;
        return Ok(matches!(st, StdinWriteState::DoneOrClosed));
    }
    Ok(false)
}

fn step_stdin_poll(
    stdin_pipe: &mut Option<ChildStdin>,
    revents: c_short,
    stdin_bytes: &[u8],
    stdin_pos: &mut usize,
    target: &str,
) -> Result<(), ProcError> {
    if let Some(fd) = stdin_pipe.as_ref().map(AsRawFd::as_raw_fd)
        && step_stdin_poll_fd(fd, revents, stdin_bytes, stdin_pos, target)?
    {
        *stdin_pipe = None;
    }
    Ok(())
}

fn poll_three_fds(
    fds: &mut [PollFd; 3],
    start_ns: u64,
    timeout_ns: Option<u64>,
    target: &str,
) -> Result<usize, ProcError> {
    map_proc_res(
        retry_on_eintr(|| {
            let timeout_arg = match compute_poll_timeout_ms(start_ns, timeout_ns) {
                Some(0) => return Ok(0),
                Some(ms) => ms,
                None => -1,
            };
            #[expect(
                unsafe_code,
                reason = "polling child stdout, stderr, and stdin pipes via POSIX poll(2)"
            )]
            // SAFETY: `fds` contains exactly 3 valid initialized `PollFd` entries.
            check_nonneg(unsafe { poll(fds.as_mut_ptr(), 3, timeout_arg) } as isize)
        }),
        "proc.poll",
        target,
    )
}

/// Captures `stdout` and `stderr` concurrently while streaming `stdin` in a single 3-fd
/// `poll(2)` loop without pipe deadlock, enforcing `budget`, `MAX_TURN_BYTES`, and `timeout_ns`.
pub(super) fn capture_pipes_bounded(
    mut spec: CapturePipes<'_>,
) -> Result<CaptureOutcome, ProcError> {
    let mut fd_slots = [
        spec.stdout.as_ref().map(AsRawFd::as_raw_fd),
        spec.stderr.as_ref().map(AsRawFd::as_raw_fd),
    ];
    for fd in fd_slots
        .into_iter()
        .chain(std::iter::once(spec.stdin.as_ref().map(AsRawFd::as_raw_fd)))
        .flatten()
    {
        map_proc_res(set_fd_nonblocking(fd), "proc.pipe.nonblock", spec.target)?;
    }
    let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
    let (mut total_bytes, mut stdin_pos) = (0usize, 0usize);
    while fd_slots[0].is_some() || fd_slots[1].is_some() || spec.stdin.is_some() {
        let poll_timeout_ms = compute_poll_timeout_ms(spec.start_ns, spec.timeout_ns);
        if poll_timeout_ms == Some(0) {
            return Ok(CaptureOutcome::TimedOut { stdout, stderr });
        }
        let mut fds = build_poll_fds(fd_slots, spec.stdin.as_ref().map(AsRawFd::as_raw_fd));
        if poll_three_fds(&mut fds, spec.start_ns, spec.timeout_ns, spec.target)? == 0 {
            return Ok(CaptureOutcome::TimedOut { stdout, stderr });
        }
        step_stdin_poll(
            &mut spec.stdin,
            fds[2].revents,
            spec.stdin_bytes,
            &mut stdin_pos,
            spec.target,
        )?;
        let mut timed_out = false;
        for (idx, dst) in [(0usize, &mut stdout), (1usize, &mut stderr)] {
            if let Some(fd) = fd_slots[idx]
                && is_poll_read_ready(fds[idx].revents)
            {
                let st = map_proc_res(
                    drain_nonblocking_fd(
                        fd,
                        dst,
                        &mut total_bytes,
                        spec.budget,
                        spec.start_ns,
                        spec.timeout_ns,
                    ),
                    "proc.read_pipe",
                    spec.target,
                )?;
                match st {
                    DrainState::Pending => {}
                    DrainState::Eof => fd_slots[idx] = None,
                    DrainState::TimedOut => {
                        timed_out = true;
                        break;
                    }
                    DrainState::BudgetExceeded { bytes, limit } => {
                        return Ok(CaptureOutcome::BudgetExceeded { bytes, limit });
                    }
                }
            }
        }
        if timed_out {
            return Ok(CaptureOutcome::TimedOut { stdout, stderr });
        }
    }
    Ok(CaptureOutcome::Done { stdout, stderr })
}

#[cfg(test)]
#[path = "unix_pipes_cov_tests.rs"]
mod pipes_cov_tests;
