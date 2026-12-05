//! Linux descriptor-relative directory streaming (`fdopendir`/`readdir`) and
//! iterative anti-TOCTOU `#removeTree` (`openat`/`unlinkat`) (`R5-01a/net-proc`).

use std::ffi::{CStr, CString, c_char, c_int, c_void};
use std::io;
use std::os::fd::{FromRawFd, IntoRawFd, OwnedFd, RawFd};
use std::ptr::NonNull;

use super::types::{DirEntry, FileKind, FsError, map_io_err};
use super::unix_at::{map_fs_res, open_dir_at_cstr, stat_no_follow_cstr, unlink_at_cstr};

#[repr(C)]
struct LinuxDirent64 {
    d_ino: u64,
    d_off: i64,
    d_reclen: u16,
    d_type: u8,
    d_name: [c_char; 256],
}

const _: () = {
    assert!(std::mem::size_of::<usize>() == 8);
    assert!(std::mem::offset_of!(LinuxDirent64, d_name) == 19);
};

#[expect(
    unsafe_code,
    reason = "declaring standard POSIX fdopendir, readdir, closedir, and errno symbols"
)]
unsafe extern "C" {
    fn fdopendir(fd: c_int) -> *mut c_void;
    fn readdir(dirp: *mut c_void) -> *mut LinuxDirent64;
    fn closedir(dirp: *mut c_void) -> c_int;
    fn __errno_location() -> *mut c_int;
}

struct DirGuard {
    ptr: NonNull<c_void>,
    fd: RawFd,
}

impl Drop for DirGuard {
    fn drop(&mut self) {
        #[expect(unsafe_code, reason = "closing POSIX DIR* stream owned by DirGuard")]
        // SAFETY: `self.ptr` was returned by `fdopendir` and is closed once in Drop.
        let _ = unsafe { closedir(self.ptr.as_ptr()) };
    }
}

fn open_dir_stream(dir_fd: OwnedFd, op: &'static str, display: &str) -> Result<DirGuard, FsError> {
    let raw = dir_fd.into_raw_fd();
    #[expect(
        unsafe_code,
        reason = "opening POSIX DIR* stream from owned CLOEXEC directory fd"
    )]
    // SAFETY: `raw` is an exclusively owned valid directory fd transferred to `fdopendir`.
    let dirp = unsafe { fdopendir(raw) };
    let res = match NonNull::new(dirp) {
        Some(ptr) => Ok(DirGuard { ptr, fd: raw }),
        None => {
            let err = io::Error::last_os_error();
            #[expect(
                unsafe_code,
                reason = "reclaiming directory fd after fdopendir failure"
            )]
            // SAFETY: `fdopendir` returned NULL, so `raw` was not consumed and stays owned here.
            let _ = unsafe { OwnedFd::from_raw_fd(raw) };
            Err(err)
        }
    };
    map_fs_res(res, op, display)
}

fn next_dir_name<'a>(
    guard: &'a DirGuard,
    op: &'static str,
    display: &str,
) -> Result<Option<&'a CStr>, FsError> {
    loop {
        #[expect(
            unsafe_code,
            reason = "clearing errno and calling POSIX readdir on owned DIR* stream"
        )]
        // SAFETY: `guard.ptr` is a valid open `DIR*`; `__errno_location()` returns thread-local errno.
        let entry = unsafe {
            *__errno_location() = 0;
            readdir(guard.ptr.as_ptr())
        };
        if entry.is_null() {
            #[expect(
                unsafe_code,
                reason = "reading thread-local errno after readdir returned NULL"
            )]
            // SAFETY: `__errno_location()` is always valid for the calling thread.
            let err_code = unsafe { *__errno_location() };
            let res = if err_code == 0 {
                Ok(None)
            } else {
                Err(io::Error::from_raw_os_error(err_code))
            };
            return map_fs_res(res, op, display);
        }
        #[expect(
            unsafe_code,
            reason = "reading NUL-terminated d_name pointer from valid LinuxDirent64 record"
        )]
        // SAFETY: `entry` is non-null; taking raw address of `d_name` avoids forming an oversized slice.
        let name_cstr = unsafe { CStr::from_ptr((&raw const (*entry).d_name).cast::<c_char>()) };
        let bytes = name_cstr.to_bytes();
        if bytes != b"." && bytes != b".." {
            return Ok(Some(name_cstr));
        }
    }
}

fn escape_non_utf8(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len());
    for &b in bytes {
        if b.is_ascii_graphic() || b == b' ' {
            out.push(b as char);
        } else {
            use std::fmt::Write as _;
            let _ = write!(out, "\\x{b:02x}");
        }
    }
    out
}

/// Lists all entries inside open `dir_fd` without following symlinks (`AT_SYMLINK_NOFOLLOW`),
/// rejecting non-UTF-8 names with `#badName` and sorting deterministically in UTF-8 byte order.
pub(super) fn list_dir_fd(
    dir_fd: OwnedFd,
    display: &str,
    max_entries: Option<usize>,
) -> Result<Vec<DirEntry>, FsError> {
    let guard = open_dir_stream(dir_fd, "fs.dir", display)?;
    let mut entries = Vec::new();
    while let Some(name_cstr) = next_dir_name(&guard, "fs.dir", display)? {
        if let Some(limit) = max_entries
            && entries.len() >= limit
        {
            return Err(FsError::BudgetExceeded {
                bytes: entries.len() + 1,
                limit,
            });
        }
        let bytes = name_cstr.to_bytes();
        let name = std::str::from_utf8(bytes).map_err(|_| {
            let escaped = escape_non_utf8(bytes);
            FsError::bad_name(
                "fs.dir",
                display,
                &format!("directory entry `{escaped}` is not valid UTF-8"),
            )
        })?;
        let stat = stat_no_follow_cstr(guard.fd, name_cstr, "fs.dir", display)?;
        entries.push(DirEntry {
            name: name.to_owned(),
            kind: stat.kind,
        });
    }
    sort_dir_entries(&mut entries);
    Ok(entries)
}

fn common_prefix_len(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b.iter()).take_while(|(x, y)| x == y).count()
}

fn bucket_at(entry: &DirEntry, pos: usize) -> usize {
    entry
        .name
        .as_bytes()
        .get(pos)
        .map_or(0, |&b| b as usize + 1)
}

/// Deterministically sorts [`DirEntry`] values in exact UTF-8 byte order using
/// iterative in-place MSD American Flag radix partitioning (`O(total_bytes)`).
fn sort_dir_entries(entries: &mut [DirEntry]) {
    const SMALL_BUCKET: usize = 32;
    if entries.len() <= SMALL_BUCKET {
        entries.sort_unstable_by(|a, b| a.name.as_bytes().cmp(b.name.as_bytes()));
        return;
    }
    let mut stack = vec![(0usize, entries.len())];
    while let Some((lo, hi)) = stack.pop() {
        let slice = &mut entries[lo..hi];
        if slice.len() <= SMALL_BUCKET {
            slice.sort_unstable_by(|a, b| a.name.as_bytes().cmp(b.name.as_bytes()));
            continue;
        }
        let mut lcp = slice[0].name.len();
        for e in &slice[1..] {
            lcp = common_prefix_len(&slice[0].name.as_bytes()[..lcp], e.name.as_bytes());
            if lcp == 0 {
                break;
            }
        }
        let mut counts = [0usize; 257];
        for e in slice.iter() {
            counts[bucket_at(e, lcp)] += 1;
        }
        let mut starts = [0usize; 257];
        let mut ends = [0usize; 257];
        let mut acc = 0usize;
        for b in 0..257 {
            starts[b] = acc;
            acc += counts[b];
            ends[b] = acc;
        }
        let mut next = starts;
        for b in 0..257 {
            while next[b] < ends[b] {
                let idx = next[b];
                let target = bucket_at(&slice[idx], lcp);
                if target == b {
                    next[b] += 1;
                } else {
                    let dest = next[target];
                    slice.swap(idx, dest);
                    next[target] += 1;
                }
            }
        }
        for b in 1..257 {
            let len = ends[b] - starts[b];
            if len > 1 {
                stack.push((lo + starts[b], lo + ends[b]));
            }
        }
    }
}

/// Iteratively removes an entire directory tree rooted at `(parent_fd, leaf)` using
/// descriptor-relative `openat(..., O_NOFOLLOW | O_DIRECTORY)` and `unlinkat`,
/// never following symlinks and using zero recursion (`design/03-06 §6.3`).
pub(super) fn remove_tree_at_cstr(
    parent_fd: RawFd,
    leaf: &CStr,
    display: &str,
) -> Result<(), FsError> {
    let root_stat = stat_no_follow_cstr(parent_fd, leaf, "fs.dir.removeTree", display)?;
    if root_stat.kind == FileKind::Link {
        return Err(FsError::PermissionDenied {
            capability: "fs.dir.removeTree",
            target: display.to_owned(),
        });
    }
    if root_stat.kind != FileKind::Dir {
        return Err(map_io_err(
            "fs.dir.removeTree",
            display,
            &io::Error::from_raw_os_error(20),
        ));
    }
    let root_dir = open_dir_at_cstr(parent_fd, leaf, "fs.dir.removeTree", display)?;
    struct Frame {
        guard: DirGuard,
        name: CString,
        children: Vec<CString>,
    }
    let open_frame = |dir_fd: OwnedFd, name: CString| -> Result<Frame, FsError> {
        let guard = open_dir_stream(dir_fd, "fs.dir.removeTree", display)?;
        let mut names = Vec::new();
        while let Some(name_cstr) = next_dir_name(&guard, "fs.dir.removeTree", display)? {
            names.push(name_cstr.to_owned());
        }
        names.reverse();
        Ok(Frame {
            guard,
            name,
            children: names,
        })
    };
    let mut stack = vec![open_frame(root_dir, leaf.to_owned())?];
    while let Some(mut frame) = stack.pop() {
        if let Some(child_name) = frame.children.pop() {
            let cur_fd = frame.guard.fd;
            let st = stat_no_follow_cstr(cur_fd, &child_name, "fs.dir.removeTree", display)?;
            if st.kind == FileKind::Dir {
                let child_fd = open_dir_at_cstr(cur_fd, &child_name, "fs.dir.removeTree", display)?;
                stack.push(frame);
                stack.push(open_frame(child_fd, child_name)?);
            } else {
                unlink_at_cstr(cur_fd, &child_name, false, "fs.dir.removeTree", display)?;
                stack.push(frame);
            }
        } else {
            drop(frame.guard);
            let enclosing = stack.last().map_or(parent_fd, |f| f.guard.fd);
            unlink_at_cstr(enclosing, &frame.name, true, "fs.dir.removeTree", display)?;
        }
    }
    Ok(())
}
