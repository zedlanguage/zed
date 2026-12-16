//! Runtime ELF64 static-constructor auditor and symlink-confined `O_NOFOLLOW`
//! loader for `@foreign` shared libraries (`CG-01` / `RTIO-07`).

#![forbid(unsafe_code)]

use std::fs::{File, OpenOptions};
use std::io::Read;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;

use crate::ffi_isolate::SandboxEnforcement;
use crate::ffi_isolate::{IsolateConfig, LauncherMode};
use crate::ffi_runtime_desc::{candidate_library_paths, logical_library_token};

const O_CLOEXEC: i32 = 0x8_0000;
#[cfg(target_arch = "aarch64")]
const O_NOFOLLOW: i32 = 0x8000;
#[cfg(not(target_arch = "aarch64"))]
const O_NOFOLLOW: i32 = 0x2_0000;

const SHT_INIT_ARRAY: u32 = 14;
const SHT_PREINIT_ARRAY: u32 = 16;
const PT_DYNAMIC: u32 = 2;
const DT_INIT_ARRAYSZ: i64 = 27;
const DT_PREINIT_ARRAYSZ: i64 = 33;

/// Opens `path` as a regular file without following symlinks (`O_NOFOLLOW | O_CLOEXEC`),
/// returning `None` for symlinks, directories, or unreadable paths.
pub(crate) fn open_regular_nofollow(path: &str) -> Option<File> {
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(O_NOFOLLOW | O_CLOEXEC)
        .open(path)
        .ok()?;
    file.metadata().ok()?.is_file().then_some(file)
}

/// Opens `path` with `O_NOFOLLOW` and, when `enforce_ctor_ban` is `true`, audits
/// the opened descriptor's bytes to block ELF static constructors before `dlopen`.
pub(crate) fn open_and_audit_library(path: &str, enforce_ctor_ban: bool) -> Option<File> {
    let mut file = open_regular_nofollow(path)?;
    if enforce_ctor_ban {
        let mut buf = Vec::new();
        file.read_to_end(&mut buf).ok()?;
        if !audit_elf64_no_user_ctors(&buf) {
            return None;
        }
    }
    Some(file)
}

fn read_u16(b: &[u8], off: usize) -> Option<u16> {
    Some(u16::from_le_bytes(b.get(off..off + 2)?.try_into().ok()?))
}

fn read_u32(b: &[u8], off: usize) -> Option<u32> {
    Some(u32::from_le_bytes(b.get(off..off + 4)?.try_into().ok()?))
}

fn read_u64(b: &[u8], off: usize) -> Option<u64> {
    Some(u64::from_le_bytes(b.get(off..off + 8)?.try_into().ok()?))
}

fn has_crt_frame_dummy(bytes: &[u8]) -> bool {
    bytes.windows(12).any(|w| w == b"frame_dummy\0")
}

fn init_array_size_allowed(bytes: &[u8], size: u64) -> bool {
    size == 0 || (size == 8 && has_crt_frame_dummy(bytes))
}

fn section_name(bytes: &[u8], strtab: (usize, usize), name_off: u32) -> &str {
    let start = strtab.0.saturating_add(name_off as usize);
    let end = strtab.0.saturating_add(strtab.1).min(bytes.len());
    let slice = bytes.get(start..end).unwrap_or(&[]);
    let nul = slice.iter().position(|&c| c == 0).unwrap_or(slice.len());
    std::str::from_utf8(&slice[..nul]).unwrap_or("")
}

fn is_banned_ctor_section_name(name: &str) -> bool {
    name == ".preinit_array"
        || name == ".ctors"
        || name.starts_with(".ctors.")
        || name == ".dtors"
        || name.starts_with(".dtors.")
}

fn audit_elf64_sections(bytes: &[u8]) -> bool {
    let shoff = read_u64(bytes, 40).unwrap_or(0) as usize;
    let shentsize = usize::from(read_u16(bytes, 58).unwrap_or(0));
    let shnum = usize::from(read_u16(bytes, 60).unwrap_or(0));
    let shstrndx = usize::from(read_u16(bytes, 62).unwrap_or(0));
    if shoff == 0 || shnum == 0 {
        return true;
    }
    if shentsize < 64 {
        return false;
    }
    let strtab = if shstrndx < shnum {
        let Some(base) = shstrndx
            .checked_mul(shentsize)
            .and_then(|o| shoff.checked_add(o))
        else {
            return false;
        };
        (
            base.checked_add(24)
                .and_then(|o| read_u64(bytes, o))
                .unwrap_or(0) as usize,
            base.checked_add(32)
                .and_then(|o| read_u64(bytes, o))
                .unwrap_or(0) as usize,
        )
    } else {
        (0, 0)
    };
    for idx in 0..shnum {
        let Some(base) = idx
            .checked_mul(shentsize)
            .and_then(|o| shoff.checked_add(o))
        else {
            return false;
        };
        let (Some(name_off), Some(sh_type), Some(sh_size)) = (
            read_u32(bytes, base),
            base.checked_add(4).and_then(|o| read_u32(bytes, o)),
            base.checked_add(32).and_then(|o| read_u64(bytes, o)),
        ) else {
            return false;
        };
        if sh_type == SHT_PREINIT_ARRAY && sh_size > 0 {
            return false;
        }
        if sh_type == SHT_INIT_ARRAY && !init_array_size_allowed(bytes, sh_size) {
            return false;
        }
        let name = section_name(bytes, strtab, name_off);
        if sh_size > 0 && is_banned_ctor_section_name(name) {
            return false;
        }
        if (name == ".init_array" || name.starts_with(".init_array."))
            && !init_array_size_allowed(bytes, sh_size)
        {
            return false;
        }
    }
    true
}

fn audit_elf64_dynamic(bytes: &[u8]) -> bool {
    let phoff = read_u64(bytes, 32).unwrap_or(0) as usize;
    let phentsize = usize::from(read_u16(bytes, 54).unwrap_or(0));
    let phnum = usize::from(read_u16(bytes, 56).unwrap_or(0));
    if phoff == 0 || phnum == 0 {
        return true;
    }
    if phentsize < 56 {
        return false;
    }
    for idx in 0..phnum {
        let Some(base) = idx
            .checked_mul(phentsize)
            .and_then(|o| phoff.checked_add(o))
        else {
            return false;
        };
        let Some(p_type) = read_u32(bytes, base) else {
            return false;
        };
        if p_type != PT_DYNAMIC {
            continue;
        }
        let (Some(off), Some(filesz)) = (
            base.checked_add(8)
                .and_then(|o| read_u64(bytes, o))
                .and_then(|v| usize::try_from(v).ok()),
            base.checked_add(32)
                .and_then(|o| read_u64(bytes, o))
                .and_then(|v| usize::try_from(v).ok()),
        ) else {
            return false;
        };
        let Some(end) = off.checked_add(filesz).filter(|&e| e <= bytes.len()) else {
            return false;
        };
        let mut pos = off;
        while pos + 16 <= end {
            let tag = read_u64(bytes, pos).unwrap_or(0) as i64;
            let val = read_u64(bytes, pos + 8).unwrap_or(0);
            if tag == 0 {
                break;
            }
            if tag == DT_PREINIT_ARRAYSZ && val > 0 {
                return false;
            }
            if tag == DT_INIT_ARRAYSZ && !init_array_size_allowed(bytes, val) {
                return false;
            }
            pos += 16;
        }
    }
    true
}

/// Returns `true` iff `bytes` is a valid ELF64 little-endian shared object with
/// no user static constructors or `.preinit_array`/`.ctors`/`.dtors` entries.
#[must_use]
pub fn audit_elf64_no_user_ctors(bytes: &[u8]) -> bool {
    if bytes.len() < 64 || &bytes[0..4] != b"\x7fELF" || bytes[4] != 2 || bytes[5] != 1 {
        return false;
    }
    audit_elf64_sections(bytes) && audit_elf64_dynamic(bytes)
}

pub(crate) fn build_worker_isolate_config(library: &str, dispatch_arg: &str) -> IsolateConfig {
    let mut cfg = IsolateConfig::new(logical_library_token(library));
    cfg.launcher = LauncherMode::SelfExeFallback;
    cfg.worker_dispatch_arg = dispatch_arg.to_owned();
    cfg.restrict.enforcement = SandboxEnforcement::BestEffort;
    cfg.limits.memory_bytes = 2 * 1024 * 1024 * 1024;
    populate_dlopen_read_paths(&mut cfg, library);
    cfg
}

fn populate_dlopen_read_paths(cfg: &mut IsolateConfig, library: &str) {
    let mut paths = vec![
        "/lib".to_owned(),
        "/lib64".to_owned(),
        "/usr/lib".to_owned(),
        "/usr/lib64".to_owned(),
        "/etc/ld.so.cache".to_owned(),
    ];
    for cand in candidate_library_paths(library) {
        if let Ok(canon) = std::fs::canonicalize(Path::new(&cand)) {
            if let Some(s) = canon.to_str() {
                paths.push(s.to_owned());
            }
            if let Some(parent) = canon.parent().and_then(|d| d.to_str()) {
                paths.push(parent.to_owned());
            }
        }
    }
    paths.retain(|p| Path::new(p).exists());
    paths.sort();
    paths.dedup();
    cfg.restrict.read_paths = paths;
}
