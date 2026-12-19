//! In-place ELF64 `ET_REL` panic/OOM/backtrace/unwind-root pruning for `libzed_aot_rt.a`.
//!
//! Standalone AOT binaries compile with `panic = "abort"`, yet Rust's prebuilt
//! `libstd`/`libcore`/`liballoc` still wire `rust_begin_unwind` -> `panic_with_hook`,
//! `rust_oom`/`handle_alloc_error` -> `default_alloc_error_hook`, and cold slice/bounds/
//! overflow/assert formatting stubs into `std::backtrace_rs::symbolize::gimli` and
//! `core::fmt` (~165 KB+ of DWARF/addr2line/miniz_oxide/rustc_demangle plus `.rodata`
//! panic strings and `.eh_frame` tables). Replacing those diverging abort-only
//! entrypoints in the archive's relocatable `.o` members with immediate trap
//! instructions and clearing their relocations (plus `.eh_frame`, `.gcc_except_table*`,
//! `.comment`, and `.note.rustc`) lets `--gc-sections` drop the entire backtrace,
//! unwind, and cold panic-formatting subsystems offline with zero `rust-src` dependency.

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

/// Mangled symbol substrings identifying diverging panic/OOM/backtrace-only `.text.*`
/// sections in prebuilt `libstd`/`libcore`/`liballoc` archive members that can be
/// replaced with an immediate trap (`ud2` / `brk #0`) under `panic = "abort"`.
const PRUNABLE_PANIC_ROOT_PATTERNS: &[&str] = &[
    // Unwind and panic hook diverging entrypoints (lets --gc-sections drop backtrace/gimli/
    // addr2line/miniz_oxide/rustc_demangle cleanly without matching monomorphized `core`/`alloc`
    // generics whose Rust v0 mangling carries an instantiating-crate suffix like `_9addr2line`).
    "rust_begin_unwind",
    "panic_with_hook",
    "__rust_panic_cleanup",
    "9panicking5panic",
    "9panicking11begin_panic",
    "9panicking12default_hook",
    "handle_rt_panic",
    // OOM / allocator abort roots (keep `raw_vec` prefix so fallible `hashbrown` is untouched)
    "default_alloc_error_hook",
    "alloc_error_handler",
    "handle_alloc_error",
    "rust_oom",
    "raw_vec12handle_error",
    "raw_vec17capacity_overflow",
    "panic_arc_overflow",
    // Core/alloc diverging panic, assert, unwrap, slice-bounds & overflow roots
    "panic_fmt",
    "const_panic_fmt",
    "panic_nounwind",
    "panic_bounds_check",
    "panic_const_",
    "overflow_panic",
    "panic_in_cleanup",
    "panic_cannot_unwind",
    "panic_null_pointer_dereference",
    "panic_misaligned_pointer_dereference",
    "panic_invalid_enum_construction",
    "panic_null_reference_constructed",
    "panic_already_borrowed",
    "panic_already_mutably_borrowed",
    "panic_poisoned",
    "panic_on_ord_violation",
    "panic_default_msg",
    "todo_default_msg",
    "unreachable_default_msg",
    "unimplemented_default_msg",
    "from_ascii_bytes_radix_panic",
    "panic_for_negative_argument",
    "panic_for_nonpositive_argument",
    "assert_failed",
    "unwrap_failed",
    "expect_failed",
    "slice_error_fail",
    "slice_index_fail",
    "slice_index_order_fail",
    "slice_start_index_len_fail",
    "slice_end_index_len_fail",
    "len_mismatch_fail",
];

/// Prunes panic/OOM/backtrace roots and unwind/comment metadata inside `archive_path`
/// in place, returning the number of ELF sections patched across all archive members.
pub(crate) fn prune_archive_panic_backtrace_roots(archive_path: &Path) -> io::Result<usize> {
    let mut bytes = fs::read(archive_path)?;
    let patched = prune_archive_bytes(&mut bytes);
    if patched > 0 {
        fs::write(archive_path, &bytes)?;
    }
    Ok(patched)
}

/// Walks a GNU/BSD `!<arch>\n` archive buffer in place and prunes panic/OOM/backtrace
/// root sections and unwind/comment metadata inside every supported ELF64 `ET_REL` member.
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

fn is_prunable_metadata_section(sec_name: &str) -> bool {
    sec_name == ".eh_frame"
        || sec_name == ".rela.eh_frame"
        || sec_name == ".comment"
        || sec_name == ".note.rustc"
        || sec_name.starts_with(".gcc_except_table")
        || sec_name.starts_with(".rela.gcc_except_table")
}

fn is_prunable_panic_root(sec_name: &str) -> bool {
    PRUNABLE_PANIC_ROOT_PATTERNS
        .iter()
        .any(|pat| sec_name.contains(pat))
}

fn u16_le(buf: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([buf[off], buf[off + 1]])
}

fn u32_le(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
}

fn u64_le(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        buf[off],
        buf[off + 1],
        buf[off + 2],
        buf[off + 3],
        buf[off + 4],
        buf[off + 5],
        buf[off + 6],
        buf[off + 7],
    ])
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

fn resolve_shdr_table(obj: &[u8]) -> Option<(u16, usize, usize, usize, usize, usize)> {
    if obj.len() < 64
        || &obj[..4] != ELF_MAGIC
        || obj[4] != ELFCLASS64
        || obj[5] != ELFDATA2LSB
        || u16_le(obj, 16) != ET_REL
    {
        return None;
    }
    let machine = u16_le(obj, 18);
    if machine != EM_X86_64 && machine != EM_AARCH64 {
        return None;
    }
    let shoff = u64_le(obj, 40) as usize;
    let shentsize = usize::from(u16_le(obj, 58));
    if shentsize < SHDR64_MIN_SIZE || shoff == 0 || shoff.saturating_add(shentsize) > obj.len() {
        return None;
    }
    let raw_shnum = usize::from(u16_le(obj, 60));
    let raw_shstrndx = usize::from(u16_le(obj, 62));
    let shnum = if raw_shnum == 0 {
        u64_le(obj, shoff + 32) as usize
    } else {
        raw_shnum
    };
    let shstrndx = if raw_shstrndx == 0xffff {
        u32_le(obj, shoff + 44) as usize
    } else {
        raw_shstrndx
    };
    let table_end = shoff.saturating_add(shnum.saturating_mul(shentsize));
    if table_end > obj.len() || shstrndx >= shnum {
        return None;
    }
    let shstr_hdr = shoff + shstrndx * shentsize;
    let shstr_off = u64_le(obj, shstr_hdr + 24) as usize;
    let shstr_size = u64_le(obj, shstr_hdr + 32) as usize;
    let shstr_end = shstr_off.saturating_add(shstr_size);
    if shstr_end > obj.len() {
        return None;
    }
    Some((machine, shoff, shentsize, shnum, shstr_off, shstr_end))
}

fn cstr_at(buf: &[u8], start: usize) -> Option<&str> {
    let tail = buf.get(start..)?;
    let nul = tail.iter().position(|&b| b == 0)?;
    std::str::from_utf8(&tail[..nul]).ok()
}

fn prune_elf64_rel_panic_roots(obj: &mut [u8]) -> usize {
    let Some((machine, shoff, shentsize, shnum, shstr_off, shstr_end)) = resolve_shdr_table(obj)
    else {
        return 0;
    };
    let mut ops: Vec<(bool, usize, usize)> = Vec::new();
    let shstr = &obj[shstr_off..shstr_end];
    for idx in 0..shnum {
        let hdr = shoff + idx * shentsize;
        let name_off = u32_le(obj, hdr) as usize;
        let Some(sec_name) = cstr_at(shstr, name_off) else {
            continue;
        };
        if is_prunable_metadata_section(sec_name) {
            ops.push((false, hdr + 32, 0));
            continue;
        }
        if !is_prunable_panic_root(sec_name) {
            continue;
        }
        if sec_name.starts_with(".text.") {
            let sec_off = u64_le(obj, hdr + 24) as usize;
            let sec_size = u64_le(obj, hdr + 32) as usize;
            if sec_off.saturating_add(sec_size) <= obj.len() {
                ops.push((true, sec_off, sec_size));
            }
        } else if sec_name.starts_with(".rela.text.") {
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
