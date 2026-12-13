//! In-place ELF64 `ET_REL` panic/OOM backtrace-root pruning for `libzed_aot_rt.a`.
//!
//! Standalone AOT binaries compile with `panic = "abort"`, yet Rust's prebuilt
//! `libstd` still wires `rust_begin_unwind` -> `std::panicking::panic_with_hook`
//! and `std::alloc::default_alloc_error_hook` into `std::backtrace_rs::symbolize::gimli`
//! (~165 KB of DWARF/addr2line/miniz_oxide/rustc_demangle plus `.rodata` and
//! relocations). Replacing those three cold abort-only entrypoints in the
//! archive's relocatable `.o` members with immediate trap instructions and
//! clearing their relocations lets `--gc-sections` drop the entire backtrace
//! subsystem offline with zero `rust-src` dependency.

use std::fs;
use std::io;
use std::path::Path;

const AR_MAGIC: &[u8; 8] = b"!<arch>\n";
const AR_HDR_LEN: usize = 60;
const ELF_MAGIC: &[u8; 4] = b"\x7fELF";
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const ET_REL: u16 = 1;
const EM_X86_64: u16 = 62;
const EM_AARCH64: u16 = 183;
const SHDR64_MIN_SIZE: usize = 64;

/// Prunes panic/OOM backtrace roots inside `archive_path` in place, returning
/// the number of ELF sections patched across all archive members.
pub(crate) fn prune_archive_panic_backtrace_roots(archive_path: &Path) -> io::Result<usize> {
    let mut bytes = fs::read(archive_path)?;
    let patched = prune_archive_bytes(&mut bytes);
    if patched > 0 {
        fs::write(archive_path, &bytes)?;
    }
    Ok(patched)
}

/// Walks a GNU/BSD `!<arch>\n` archive buffer in place and prunes panic/OOM
/// backtrace-root sections inside every supported ELF64 `ET_REL` member.
pub(crate) fn prune_archive_bytes(buf: &mut [u8]) -> usize {
    if buf.len() < AR_MAGIC.len() || &buf[..AR_MAGIC.len()] != AR_MAGIC {
        return 0;
    }
    let mut off = AR_MAGIC.len();
    let mut patched = 0usize;
    while off + AR_HDR_LEN <= buf.len() {
        let Some(size) = parse_ar_decimal(&buf[off + 48..off + 58]) else {
            break;
        };
        let data_start = off + AR_HDR_LEN;
        let Some(data_end) = data_start.checked_add(size) else {
            break;
        };
        if data_end > buf.len() {
            break;
        }
        patched += prune_elf64_rel_panic_roots(&mut buf[data_start..data_end]);
        off = data_end.saturating_add(data_end & 1);
    }
    patched
}

fn parse_ar_decimal(field: &[u8]) -> Option<usize> {
    let s = std::str::from_utf8(field).ok()?.trim();
    if s.is_empty() {
        return None;
    }
    s.parse::<usize>().ok()
}

fn is_prunable_panic_root(sec_name: &str) -> bool {
    sec_name.contains("rust_begin_unwind")
        || sec_name.contains("panic_with_hook")
        || sec_name.contains("default_alloc_error_hook")
}

fn read_u16_le(buf: &[u8], off: usize) -> Option<u16> {
    let bytes: [u8; 2] = buf.get(off..off + 2)?.try_into().ok()?;
    Some(u16::from_le_bytes(bytes))
}

fn read_u32_le(buf: &[u8], off: usize) -> Option<u32> {
    let bytes: [u8; 4] = buf.get(off..off + 4)?.try_into().ok()?;
    Some(u32::from_le_bytes(bytes))
}

fn read_u64_le(buf: &[u8], off: usize) -> Option<u64> {
    let bytes: [u8; 8] = buf.get(off..off + 8)?.try_into().ok()?;
    Some(u64::from_le_bytes(bytes))
}

fn write_trap_body(body: &mut [u8], machine: u16) -> bool {
    match machine {
        EM_X86_64 if body.len() >= 2 => {
            body[0] = 0x0f;
            body[1] = 0x0b; // ud2
            body[2..].fill(0xcc); // int3 padding
            true
        }
        EM_AARCH64 if body.len() >= 4 => {
            for chunk in body.as_chunks_mut::<4>().0 {
                chunk.copy_from_slice(&0xd420_0000u32.to_le_bytes()); // brk #0
            }
            true
        }
        _ => false,
    }
}

fn resolve_shdr_table(obj: &[u8]) -> Option<(u16, usize, usize, usize, usize)> {
    if obj.len() < 64 || &obj[..4] != ELF_MAGIC {
        return None;
    }
    if obj[4] != ELFCLASS64 || obj[5] != ELFDATA2LSB {
        return None;
    }
    if read_u16_le(obj, 16)? != ET_REL {
        return None;
    }
    let machine = read_u16_le(obj, 18)?;
    if machine != EM_X86_64 && machine != EM_AARCH64 {
        return None;
    }
    let shoff = usize::try_from(read_u64_le(obj, 40)?).ok()?;
    let shentsize = usize::from(read_u16_le(obj, 58)?);
    if shentsize < SHDR64_MIN_SIZE || shoff == 0 || shoff + shentsize > obj.len() {
        return None;
    }
    let raw_shnum = usize::from(read_u16_le(obj, 60)?);
    let raw_shstrndx = usize::from(read_u16_le(obj, 62)?);
    let shnum = if raw_shnum == 0 {
        usize::try_from(read_u64_le(obj, shoff + 32)?).ok()?
    } else {
        raw_shnum
    };
    let shstrndx = if raw_shstrndx == 0xffff {
        usize::try_from(read_u32_le(obj, shoff + 44)?).ok()?
    } else {
        raw_shstrndx
    };
    let table_end = shoff.checked_add(shnum.checked_mul(shentsize)?)?;
    if table_end > obj.len() || shstrndx >= shnum {
        return None;
    }
    let shstr_hdr = shoff + shstrndx * shentsize;
    let shstr_off = usize::try_from(read_u64_le(obj, shstr_hdr + 24)?).ok()?;
    let shstr_size = usize::try_from(read_u64_le(obj, shstr_hdr + 32)?).ok()?;
    if shstr_off.checked_add(shstr_size)? > obj.len() {
        return None;
    }
    Some((machine, shoff, shentsize, shnum, shstr_off))
}

fn cstr_at(buf: &[u8], start: usize) -> Option<&str> {
    let tail = buf.get(start..)?;
    let nul = tail.iter().position(|&b| b == 0)?;
    std::str::from_utf8(&tail[..nul]).ok()
}

fn prune_elf64_rel_panic_roots(obj: &mut [u8]) -> usize {
    let Some((machine, shoff, shentsize, shnum, shstr_off)) = resolve_shdr_table(obj) else {
        return 0;
    };
    let mut ops: Vec<(bool, usize, usize)> = Vec::new();
    for idx in 0..shnum {
        let hdr = shoff + idx * shentsize;
        let Some(name_off) = read_u32_le(obj, hdr).and_then(|v| usize::try_from(v).ok()) else {
            continue;
        };
        let Some(sec_name) = shstr_off
            .checked_add(name_off)
            .and_then(|o| cstr_at(obj, o))
        else {
            continue;
        };
        if sec_name == ".eh_frame"
            || sec_name == ".rela.eh_frame"
            || sec_name.starts_with(".gcc_except_table")
            || sec_name.starts_with(".rela.gcc_except_table")
        {
            ops.push((false, hdr + 32, 0));
            continue;
        }
        if !is_prunable_panic_root(sec_name) {
            continue;
        }
        if sec_name.starts_with(".text.") {
            let Some(sec_off) = read_u64_le(obj, hdr + 24).and_then(|v| usize::try_from(v).ok())
            else {
                continue;
            };
            let Some(sec_size) = read_u64_le(obj, hdr + 32).and_then(|v| usize::try_from(v).ok())
            else {
                continue;
            };
            if sec_off
                .checked_add(sec_size)
                .is_some_and(|end| end <= obj.len())
            {
                ops.push((true, sec_off, sec_size));
            }
        } else if sec_name.starts_with(".rela.text.") || sec_name.starts_with(".gcc_except_table.")
        {
            ops.push((false, hdr + 32, 0));
        }
    }
    let mut patched = 0usize;
    for (is_text, off, len) in ops {
        if is_text {
            if write_trap_body(&mut obj[off..off + len], machine) {
                patched += 1;
            }
        } else {
            obj[off..off + 8].copy_from_slice(&0u64.to_le_bytes());
            patched += 1;
        }
    }
    patched
}

#[cfg(test)]
#[path = "rt_archive_prune_tests.rs"]
mod tests;
