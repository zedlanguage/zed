//! Async-signal-safe inherited file-descriptor hygiene for isolated child workers
//! (`design/05-06 §7.1`).
//!
//! Invoked in `CommandExt::pre_exec` right after `setpgid(0, 0)` and `dup2` of the
//! IPC pipe pair onto descriptors `3` and `4`. Uses Linux `close_range(first_fd,
//! u32::MAX, CLOSE_RANGE_CLOEXEC)` so every non-IPC descriptor `>= 5` (including
//! parent descriptors created without `O_CLOEXEC`) is atomically closed on `execve`
//! while preserving `memfd` executables (`/proc/self/fd/<mfd>`) and Rust's internal
//! `CLOEXEC` exec-error pipe through the `execve` transition. Falls back on pre-5.11
//! kernels (`ENOSYS`/`EINVAL`) to an async-signal-safe, zero-allocation `/proc/self/fd`
//! `getdents64` + `fcntl(F_SETFD, FD_CLOEXEC)` walk.

use std::ffi::{c_char, c_int, c_long, c_uint, c_void};
use std::io;
use std::os::fd::RawFd;

use super::sys_linux::{check_rc, check_rc_unit, dup2_pair_into};

const O_RDONLY: c_int = 0;
const O_CLOEXEC: c_int = 0x0008_0000;
#[cfg(target_arch = "aarch64")]
const O_DIRECTORY: c_int = 0x0000_4000;
#[cfg(not(target_arch = "aarch64"))]
const O_DIRECTORY: c_int = 0x0001_0000;

const F_SETFD: c_int = 2;
const FD_CLOEXEC: c_int = 1;
pub(super) const EINVAL: i32 = 22;
pub(super) const ENOSYS: i32 = 38;

const SYS_CLOSE_RANGE: c_long = 436;
const CLOSE_RANGE_CLOEXEC: c_uint = 4;

#[cfg(target_arch = "aarch64")]
const SYS_GETDENTS64: c_long = 61;
#[cfg(not(target_arch = "aarch64"))]
const SYS_GETDENTS64: c_long = 217;

/// Minimum `struct linux_dirent64` header size (`d_ino + d_off + d_reclen + d_type`).
const DIRENT64_NAME_OFFSET: usize = 19;

#[expect(
    unsafe_code,
    reason = "declaring async-signal-safe Linux syscalls for child fd CLOEXEC hygiene"
)]
unsafe extern "C" {
    fn open(path: *const c_char, flags: c_int, ...) -> c_int;
    fn close(fd: c_int) -> c_int;
    fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
    fn syscall(num: c_long, ...) -> c_long;
}

/// Runs async-signal-safe `pre_exec` descriptor setup: verifies `setpgid`, duplicates
/// the relocated IPC pair onto `dst_fds`, and marks every fd `>= first_close_fd` `CLOEXEC`.
pub(super) fn run_pre_exec_fd_setup(
    pg_rc: c_int,
    src_fds: [RawFd; 2],
    dst_fds: [RawFd; 2],
    first_close_fd: RawFd,
) -> io::Result<()> {
    check_rc_unit(pg_rc as isize)?;
    dup2_pair_into(src_fds[0], dst_fds[0], src_fds[1], dst_fds[1])?;
    close_inherited_fds_from(first_close_fd)
}

pub(super) fn run_child_ipc_pre_exec(pg_rc: c_int, src_fds: [RawFd; 2]) -> io::Result<()> {
    run_pre_exec_fd_setup(
        pg_rc,
        src_fds,
        [
            super::sys_linux::ISOLATE_IPC_RX_FD,
            super::sys_linux::ISOLATE_IPC_TX_FD,
        ],
        super::sys_linux::ISOLATE_IPC_TX_FD + 1,
    )
}

/// Marks every inherited file descriptor `>= first_fd` with `FD_CLOEXEC` so only
/// `stdin`/`stdout`/`stderr` (`0..=2`) and the IPC pipe pair (`3..=4`) survive `execve`.
pub(super) fn close_inherited_fds_from(first_fd: RawFd) -> io::Result<()> {
    let Ok(start) = u32::try_from(first_fd) else {
        return Err(io::Error::from_raw_os_error(EINVAL));
    };
    let res = close_range_cloexec(start, u32::MAX);
    apply_close_range_or_fallback(res, first_fd)
}

pub(super) fn close_range_cloexec(first: u32, last: u32) -> io::Result<()> {
    #[expect(
        unsafe_code,
        reason = "setting FD_CLOEXEC across [first, last] via async-signal-safe close_range"
    )]
    // SAFETY: `close_range` with `CLOSE_RANGE_CLOEXEC` is async-signal-safe and takes integers only.
    let rc = unsafe { syscall(SYS_CLOSE_RANGE, first, last, CLOSE_RANGE_CLOEXEC) };
    check_rc_unit(rc as isize)
}

pub(super) fn apply_close_range_or_fallback(
    close_range_res: io::Result<()>,
    first_fd: RawFd,
) -> io::Result<()> {
    match close_range_res {
        Ok(()) => Ok(()),
        Err(err) if matches!(err.raw_os_error(), Some(ENOSYS | EINVAL)) => {
            mark_proc_self_fds_cloexec(first_fd).map(|_| ())
        }
        Err(err) => Err(err),
    }
}

/// Parses an ASCII non-negative decimal file descriptor name (no allocation).
pub(super) fn parse_ascii_fd(bytes: &[u8]) -> Option<RawFd> {
    if bytes.is_empty() {
        return None;
    }
    let mut val: RawFd = 0;
    for &b in bytes {
        if !b.is_ascii_digit() {
            return None;
        }
        val = val.checked_mul(10)?.checked_add(RawFd::from(b - b'0'))?;
    }
    Some(val)
}

/// Async-signal-safe, zero-allocation fallback marking every `/proc/self/fd` entry
/// `>= first_fd` with `FD_CLOEXEC`.
pub(super) fn mark_proc_self_fds_cloexec(first_fd: RawFd) -> io::Result<usize> {
    #[expect(
        unsafe_code,
        reason = "opening /proc/self/fd with O_RDONLY | O_DIRECTORY | O_CLOEXEC without heap alloc"
    )]
    // SAFETY: `c"/proc/self/fd"` is a valid NUL-terminated static path.
    let dir_fd = check_rc(unsafe {
        open(
            c"/proc/self/fd".as_ptr(),
            O_RDONLY | O_DIRECTORY | O_CLOEXEC,
        )
    } as isize)? as c_int;
    let res = walk_proc_fd_dir(dir_fd, first_fd);
    #[expect(unsafe_code, reason = "closing /proc/self/fd directory descriptor")]
    // SAFETY: `dir_fd` was opened in this function and is closed exactly once here.
    let _ = unsafe { close(dir_fd) };
    res
}

pub(super) fn walk_proc_fd_dir(dir_fd: c_int, first_fd: RawFd) -> io::Result<usize> {
    let mut marked = 0usize;
    let mut buf = [0u8; 4096];
    loop {
        #[expect(
            unsafe_code,
            reason = "enumerating /proc/self/fd entries via async-signal-safe getdents64"
        )]
        // SAFETY: `dir_fd` is passed to Linux `getdents64` with valid writable stack storage `buf`.
        let n = unsafe {
            syscall(
                SYS_GETDENTS64,
                dir_fd,
                buf.as_mut_ptr().cast::<c_void>(),
                buf.len(),
            )
        };
        if n == 0 {
            return Ok(marked);
        }
        if n < 0 {
            return Err(io::Error::last_os_error());
        }
        marked += mark_dirent_batch(&buf[..(n as usize)], first_fd, dir_fd);
    }
}

pub(super) fn mark_dirent_batch(batch: &[u8], first_fd: RawFd, dir_fd: c_int) -> usize {
    let mut marked = 0usize;
    let mut pos = 0usize;
    while pos + DIRENT64_NAME_OFFSET <= batch.len() {
        let reclen = usize::from(u16::from_ne_bytes([batch[pos + 16], batch[pos + 17]]));
        if reclen < DIRENT64_NAME_OFFSET || pos + reclen > batch.len() {
            break;
        }
        let name_field = &batch[pos + DIRENT64_NAME_OFFSET..pos + reclen];
        let end = name_field
            .iter()
            .position(|&b| b == 0)
            .unwrap_or(name_field.len());
        if let Some(fd) = parse_ascii_fd(&name_field[..end])
            && fd >= first_fd
            && fd != dir_fd
        {
            #[expect(
                unsafe_code,
                reason = "setting FD_CLOEXEC on inherited fd in async-signal-safe pre_exec fallback"
            )]
            // SAFETY: `fcntl(F_SETFD, FD_CLOEXEC)` is async-signal-safe; invalid fds fail benignly.
            if unsafe { fcntl(fd, F_SETFD, FD_CLOEXEC) } == 0 {
                marked += 1;
            }
        }
        pos += reclen;
    }
    marked
}

#[cfg(test)]
pub(super) static TEST_FD_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
