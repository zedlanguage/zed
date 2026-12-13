//! Linux descriptor-relative POSIX `openat`/`statx`/`mkdirat`/`unlinkat`/`fsync`/`close`
//! wrappers for anti-TOCTOU sandboxed filesystem operations (`R5-01a/net-proc`).

use std::ffi::{CStr, CString, c_char, c_int, c_uint};
use std::fs::File;
use std::io::{self, Read, Write};
use std::os::fd::{AsRawFd, FromRawFd, IntoRawFd, OwnedFd, RawFd};
use std::path::Path;

use crate::port_types::{IoReason, retry_on_eintr};

use super::types::{FileKind, FsError, map_io_err};

const AT_FDCWD: c_int = -100;
const AT_SYMLINK_NOFOLLOW: c_int = 0x100;
const AT_REMOVEDIR: c_int = 0x200;
const AT_EMPTY_PATH: c_int = 0x1000;

const O_RDONLY: c_int = 0;
const O_WRONLY: c_int = 1;
const O_CREAT: c_int = 0x40;
const O_TRUNC: c_int = 0x200;
const O_NONBLOCK: c_int = 0x800;
const O_CLOEXEC: c_int = 0x8_0000;

#[cfg(target_arch = "aarch64")]
const O_DIRECTORY: c_int = 0x4000;
#[cfg(not(target_arch = "aarch64"))]
const O_DIRECTORY: c_int = 0x1_0000;

#[cfg(target_arch = "aarch64")]
const O_NOFOLLOW: c_int = 0x8000;
#[cfg(not(target_arch = "aarch64"))]
const O_NOFOLLOW: c_int = 0x2_0000;

const STATX_TYPE: c_uint = 0x1;

const S_IFMT: u16 = 0o17_0000;
const S_IFREG: u16 = 0o10_0000;
const S_IFDIR: u16 = 0o04_0000;
const S_IFLNK: u16 = 0o12_0000;

const ENXIO: i32 = 6;
const ENOTDIR: i32 = 20;
const ELOOP: i32 = 40;

#[repr(C)]
struct LinuxStatx {
    stx_mask: u32,
    stx_blksize: u32,
    stx_attributes: u64,
    stx_nlink: u32,
    stx_uid: u32,
    stx_gid: u32,
    stx_mode: u16,
    _pad0: u16,
    stx_ino: u64,
    stx_size: u64,
    _rest: [u8; 256 - 48],
}

const _: () = {
    assert!(std::mem::size_of::<usize>() == 8);
    assert!(std::mem::size_of::<LinuxStatx>() == 256);
    assert!(std::mem::offset_of!(LinuxStatx, stx_mode) == 28);
    assert!(std::mem::offset_of!(LinuxStatx, stx_size) == 40);
};

#[expect(
    unsafe_code,
    reason = "declaring standard Linux POSIX *at, statx, fsync, and close symbols"
)]
unsafe extern "C" {
    fn openat(dirfd: c_int, pathname: *const c_char, flags: c_int, ...) -> c_int;
    fn mkdirat(dirfd: c_int, pathname: *const c_char, mode: c_uint) -> c_int;
    fn unlinkat(dirfd: c_int, pathname: *const c_char, flags: c_int) -> c_int;
    fn statx(
        dirfd: c_int,
        pathname: *const c_char,
        flags: c_int,
        mask: c_uint,
        statxbuf: *mut LinuxStatx,
    ) -> c_int;
    fn fsync(fd: c_int) -> c_int;
    fn close(fd: c_int) -> c_int;
}

#[derive(Clone, Copy, Debug)]
pub(super) struct EntryStat {
    pub(super) kind: FileKind,
}

pub(super) fn map_fs_res<T>(
    res: io::Result<T>,
    op: &'static str,
    display: &str,
) -> Result<T, FsError> {
    match res {
        Ok(val) => Ok(val),
        Err(err) => Err(map_io_err(op, display, &err)),
    }
}

fn check_posix_zero(rc: c_int) -> io::Result<()> {
    if rc == 0 {
        Ok(())
    } else {
        Err(io::Error::last_os_error())
    }
}

fn check_open_fd(fd: c_int) -> io::Result<c_int> {
    if fd < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(fd)
    }
}

fn mode_to_kind(mode: u16) -> FileKind {
    match mode & S_IFMT {
        S_IFREG => FileKind::File,
        S_IFDIR => FileKind::Dir,
        S_IFLNK => FileKind::Link,
        _ => FileKind::Other,
    }
}

fn map_openat_err(
    dir_fd: RawFd,
    c_name: &CStr,
    op: &'static str,
    display: &str,
    err: &io::Error,
) -> FsError {
    if err.raw_os_error() == Some(ELOOP) {
        return FsError::PermissionDenied {
            capability: op,
            target: display.to_owned(),
        };
    }
    if err.raw_os_error() == Some(ENOTDIR)
        && let Ok(st) = stat_no_follow_cstr(dir_fd, c_name, op, display)
        && st.kind == FileKind::Link
    {
        return FsError::PermissionDenied {
            capability: op,
            target: display.to_owned(),
        };
    }
    map_io_err(op, display, err)
}

pub(super) fn open_dir_root(
    root: &Path,
    op: &'static str,
    display: &str,
) -> Result<OwnedFd, FsError> {
    let text = root.to_str().unwrap_or("");
    let Ok(c_root) = CString::new(text) else {
        return Err(FsError::bad_name(
            op,
            display,
            "grant root contains interior NUL byte",
        ));
    };
    open_dir_at_cstr(AT_FDCWD, &c_root, op, display)
}

pub(super) fn open_dir_at_cstr(
    dir_fd: RawFd,
    c_name: &CStr,
    op: &'static str,
    display: &str,
) -> Result<OwnedFd, FsError> {
    let flags = O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC;
    let res = retry_on_eintr(|| {
        #[expect(
            unsafe_code,
            reason = "calling POSIX openat(dir_fd, c_name, O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC)"
        )]
        // SAFETY: `dir_fd` is valid (or AT_FDCWD) and `c_name` is NUL-terminated.
        check_open_fd(unsafe { openat(dir_fd, c_name.as_ptr(), flags) })
    });
    match res {
        Ok(fd) => {
            #[expect(
                unsafe_code,
                reason = "taking ownership of freshly opened directory fd"
            )]
            // SAFETY: `fd >= 0` was returned by `openat` with exclusive ownership.
            Ok(unsafe { OwnedFd::from_raw_fd(fd) })
        }
        Err(err) => Err(map_openat_err(dir_fd, c_name, op, display, &err)),
    }
}

fn statx_kind(
    dir_fd: RawFd,
    c_name: &CStr,
    flags: c_int,
    op: &'static str,
    display: &str,
) -> Result<FileKind, FsError> {
    let mut stx = LinuxStatx {
        stx_mask: 0,
        stx_blksize: 0,
        stx_attributes: 0,
        stx_nlink: 0,
        stx_uid: 0,
        stx_gid: 0,
        stx_mode: 0,
        _pad0: 0,
        stx_ino: 0,
        stx_size: 0,
        _rest: [0; 256 - 48],
    };
    let res = retry_on_eintr(|| {
        #[expect(
            unsafe_code,
            reason = "calling Linux statx into initialized stack buffer"
        )]
        // SAFETY: `dir_fd` is valid, `c_name` is NUL-terminated, and `stx` is writable 256-byte storage.
        let rc = unsafe { statx(dir_fd, c_name.as_ptr(), flags, STATX_TYPE, &raw mut stx) };
        check_posix_zero(rc)
    });
    map_fs_res(res, op, display)?;
    Ok(mode_to_kind(stx.stx_mode))
}

pub(super) fn open_file_at_cstr(
    dir_fd: RawFd,
    c_name: &CStr,
    write: bool,
    op: &'static str,
    display: &str,
) -> Result<OwnedFd, FsError> {
    let flags = if write {
        O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK
    } else {
        O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK
    };
    let res = retry_on_eintr(|| {
        #[expect(
            unsafe_code,
            reason = "calling POSIX openat(dir_fd, name, O_NOFOLLOW | O_CLOEXEC) for file I/O"
        )]
        // SAFETY: `dir_fd` is open and `c_name` is NUL-terminated; mode `0o644` is passed for O_CREAT.
        check_open_fd(unsafe { openat(dir_fd, c_name.as_ptr(), flags, 0o644 as c_uint) })
    });
    match res {
        Ok(fd) => {
            #[expect(unsafe_code, reason = "taking ownership of freshly opened file fd")]
            // SAFETY: `fd >= 0` was returned by `openat` with exclusive ownership.
            let owned = unsafe { OwnedFd::from_raw_fd(fd) };
            let kind = statx_kind(owned.as_raw_fd(), c"", AT_EMPTY_PATH, op, display)?;
            if kind != FileKind::File {
                let text = if write {
                    "write target is not a regular file"
                } else {
                    "read target is not a regular file"
                };
                return Err(FsError::Io {
                    op,
                    path: display.to_owned(),
                    reason: IoReason::NotAFile,
                    text: text.to_owned(),
                });
            }
            Ok(owned)
        }
        Err(err) if write && err.raw_os_error() == Some(ENXIO) => Err(FsError::Io {
            op,
            path: display.to_owned(),
            reason: IoReason::NotAFile,
            text: "write target is a non-regular file (FIFO without reader)".to_owned(),
        }),
        Err(err) => Err(map_openat_err(dir_fd, c_name, op, display, &err)),
    }
}

pub(super) fn stat_no_follow_cstr(
    dir_fd: RawFd,
    c_name: &CStr,
    op: &'static str,
    display: &str,
) -> Result<EntryStat, FsError> {
    let kind = statx_kind(dir_fd, c_name, AT_SYMLINK_NOFOLLOW, op, display)?;
    Ok(EntryStat { kind })
}

pub(super) fn mkdir_at_cstr(
    dir_fd: RawFd,
    c_name: &CStr,
    op: &'static str,
    display: &str,
) -> Result<(), FsError> {
    let res = retry_on_eintr(|| {
        #[expect(unsafe_code, reason = "calling POSIX mkdirat(dir_fd, name, 0o755)")]
        // SAFETY: `dir_fd` is open and `c_name` is NUL-terminated.
        let rc = unsafe { mkdirat(dir_fd, c_name.as_ptr(), 0o755) };
        check_posix_zero(rc)
    });
    map_fs_res(res, op, display)
}

pub(super) fn unlink_at_cstr(
    dir_fd: RawFd,
    c_name: &CStr,
    remove_dir: bool,
    op: &'static str,
    display: &str,
) -> Result<(), FsError> {
    let flags = if remove_dir { AT_REMOVEDIR } else { 0 };
    let res = retry_on_eintr(|| {
        #[expect(unsafe_code, reason = "calling POSIX unlinkat(dir_fd, name, flags)")]
        // SAFETY: `dir_fd` is open and `c_name` is NUL-terminated.
        let rc = unsafe { unlinkat(dir_fd, c_name.as_ptr(), flags) };
        check_posix_zero(rc)
    });
    map_fs_res(res, op, display)
}

pub(super) fn fsync_checked(fd: RawFd, op: &'static str, display: &str) -> Result<(), FsError> {
    let res = retry_on_eintr(|| {
        #[expect(unsafe_code, reason = "calling POSIX fsync(fd) for write durability")]
        // SAFETY: `fd` is a valid open file or directory descriptor.
        let rc = unsafe { fsync(fd) };
        check_posix_zero(rc)
    });
    map_fs_res(res, op, display)
}

pub(super) fn close_checked(
    owned: OwnedFd,
    op: &'static str,
    display: &str,
) -> Result<(), FsError> {
    let raw = owned.into_raw_fd();
    #[expect(
        unsafe_code,
        reason = "calling POSIX close(fd) once and checking return code for late write errors"
    )]
    // SAFETY: `raw` was exclusively owned by `owned` and is closed once here.
    let rc = unsafe { close(raw) };
    let res = check_posix_zero(rc);
    if let Err(err) = res
        && err.kind() != io::ErrorKind::Interrupted
    {
        return Err(map_io_err(op, display, &err));
    }
    Ok(())
}

pub(super) fn write_sync_close_fd(fd: OwnedFd, bytes: &[u8], display: &str) -> Result<(), FsError> {
    let mut file = File::from(fd);
    let io_res =
        retry_on_eintr(|| file.write_all(bytes)).and_then(|()| retry_on_eintr(|| file.flush()));
    let sync_res = fsync_checked(file.as_raw_fd(), "fs.write", display);
    let close_res = close_checked(OwnedFd::from(file), "fs.write", display);
    map_fs_res(io_res, "fs.write", display)?;
    sync_res?;
    close_res
}

pub(super) fn read_bounded_fd(
    fd: OwnedFd,
    max_bytes: Option<usize>,
    display: &str,
) -> Result<Vec<u8>, FsError> {
    let mut file = File::from(fd);
    if let Some(limit) = max_bytes
        && let Ok(meta) = file.metadata()
        && meta.len() > limit as u64
    {
        return Err(FsError::BudgetExceeded {
            bytes: usize::try_from(meta.len()).unwrap_or(usize::MAX),
            limit,
        });
    }
    let mut buf = Vec::new();
    let mut chunk = [0u8; 8192];
    loop {
        let n = map_fs_res(retry_on_eintr(|| file.read(&mut chunk)), "fs.read", display)?;
        if n == 0 {
            break;
        }
        let next_len = buf.len().saturating_add(n);
        if let Some(limit) = max_bytes
            && next_len > limit
        {
            return Err(FsError::BudgetExceeded {
                bytes: next_len,
                limit,
            });
        }
        buf.extend_from_slice(&chunk[..n]);
    }
    close_checked(OwnedFd::from(file), "fs.read", display)?;
    Ok(buf)
}
