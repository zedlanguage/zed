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
mod tests {
    use super::*;

    fn build_synthetic_elf64_rel(machine: u16, use_extended_hdr: bool) -> Vec<u8> {
        let names = [
            "",
            ".shstrtab",
            ".text._RNvCs_rust_begin_unwind",
            ".rela.text._RNvCs_rust_begin_unwind",
            ".gcc_except_table._RNvNt_panic_with_hook",
            ".text.keep_me",
        ];
        let mut shstrtab = Vec::new();
        let mut name_offs = Vec::new();
        for name in names {
            name_offs.push(shstrtab.len() as u32);
            shstrtab.extend_from_slice(name.as_bytes());
            shstrtab.push(0);
        }
        let mut obj = vec![0u8; 64];
        obj[..4].copy_from_slice(ELF_MAGIC);
        obj[4] = ELFCLASS64;
        obj[5] = ELFDATA2LSB;
        obj[16..18].copy_from_slice(&ET_REL.to_le_bytes());
        obj[18..20].copy_from_slice(&machine.to_le_bytes());

        let shstr_off = obj.len();
        obj.extend_from_slice(&shstrtab);
        let text_off = obj.len();
        obj.extend_from_slice(&[0x90u8; 8]);
        let keep_off = obj.len();
        obj.extend_from_slice(&[0xc3u8; 4]);
        let rela_off = obj.len();
        obj.extend_from_slice(&[0xaa; 24]);

        let shoff = obj.len();
        obj[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
        obj[58..60].copy_from_slice(&(SHDR64_MIN_SIZE as u16).to_le_bytes());
        let shnum = names.len() as u16;
        obj[60..62].copy_from_slice(&(if use_extended_hdr { 0u16 } else { shnum }).to_le_bytes());
        obj[62..64]
            .copy_from_slice(&(if use_extended_hdr { 0xffffu16 } else { 1u16 }).to_le_bytes());

        let mut push_shdr = |name_off: u32, off: usize, size: usize, link: u32| {
            let mut h = [0u8; SHDR64_MIN_SIZE];
            h[0..4].copy_from_slice(&name_off.to_le_bytes());
            h[24..32].copy_from_slice(&(off as u64).to_le_bytes());
            h[32..40].copy_from_slice(&(size as u64).to_le_bytes());
            h[44..48].copy_from_slice(&link.to_le_bytes());
            obj.extend_from_slice(&h);
        };
        push_shdr(
            0,
            0,
            if use_extended_hdr {
                usize::from(shnum)
            } else {
                0
            },
            if use_extended_hdr { 1 } else { 0 },
        );
        push_shdr(name_offs[1], shstr_off, shstrtab.len(), 0);
        push_shdr(name_offs[2], text_off, 8, 0);
        push_shdr(name_offs[3], rela_off, 24, 0);
        push_shdr(name_offs[4], rela_off, 24, 0);
        push_shdr(name_offs[5], keep_off, 4, 0);
        obj
    }

    fn wrap_ar(members: &[(&str, &[u8])]) -> Vec<u8> {
        let mut ar = AR_MAGIC.to_vec();
        for (name, body) in members {
            let hdr = format!("{name:<16}{:<32}{:<10}`\n", "", body.len());
            assert_eq!(hdr.len(), AR_HDR_LEN);
            ar.extend_from_slice(hdr.as_bytes());
            ar.extend_from_slice(body);
            if body.len() % 2 == 1 {
                ar.push(b'\n');
            }
        }
        ar
    }

    #[test]
    fn prunes_x86_64_and_aarch64_members_and_preserves_other_sections() {
        let x64 = build_synthetic_elf64_rel(EM_X86_64, false);
        let a64 = build_synthetic_elf64_rel(EM_AARCH64, true);
        let mut ar = wrap_ar(&[("note.txt", b"odd"), ("x64.o", &x64), ("a64.o", &a64)]);
        assert_eq!(prune_archive_bytes(&mut ar), 6);
        assert_eq!(prune_archive_bytes(&mut [0u8; 4]), 0);
        let dir = std::env::temp_dir().join("zed_rt_archive_prune_test");
        let _ = fs::create_dir_all(&dir);
        let path = dir.join("libtest.a");
        fs::write(&path, &ar).unwrap();
        assert_eq!(prune_archive_panic_backtrace_roots(&path).unwrap(), 6);
        // Zero-patched file returns Ok(0) without rewriting.
        let clean = dir.join("clean.a");
        fs::write(&clean, b"!<arch>\n").unwrap();
        assert_eq!(prune_archive_panic_backtrace_roots(&clean).unwrap(), 0);
        assert!(prune_archive_panic_backtrace_roots(&dir.join("missing.a")).is_err());
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn rejects_malformed_ar_elf_and_short_trap_buffers() {
        let mut bad_empty = AR_MAGIC.to_vec();
        bad_empty.extend_from_slice(&[b' '; AR_HDR_LEN]);
        assert_eq!(prune_archive_bytes(&mut bad_empty), 0);
        let mut bad_trunc = AR_MAGIC.to_vec();
        bad_trunc.extend_from_slice(format!("{:<16}{:<32}{:<10}`\n", "a.o", "", 9999).as_bytes());
        assert_eq!(prune_archive_bytes(&mut bad_trunc), 0);
        let mut bad_ovf = AR_MAGIC.to_vec();
        bad_ovf
            .extend_from_slice(format!("{:<16}{:<32}{:<10}`\n", "a.o", "", usize::MAX).as_bytes());
        assert_eq!(prune_archive_bytes(&mut bad_ovf), 0);

        let base = build_synthetic_elf64_rel(EM_X86_64, false);
        let mut e_class = base.clone();
        e_class[4] = 1;
        assert_eq!(prune_elf64_rel_panic_roots(&mut e_class), 0);
        let mut e_type = base.clone();
        e_type[16..18].copy_from_slice(&2u16.to_le_bytes());
        assert_eq!(prune_elf64_rel_panic_roots(&mut e_type), 0);
        let mut e_mach = base.clone();
        e_mach[18..20].copy_from_slice(&3u16.to_le_bytes());
        assert_eq!(prune_elf64_rel_panic_roots(&mut e_mach), 0);
        let mut e_shent = base.clone();
        e_shent[58..60].copy_from_slice(&32u16.to_le_bytes());
        assert_eq!(prune_elf64_rel_panic_roots(&mut e_shent), 0);
        let mut e_shnum = base.clone();
        e_shnum[60..62].copy_from_slice(&999u16.to_le_bytes());
        assert_eq!(prune_elf64_rel_panic_roots(&mut e_shnum), 0);
        let mut e_shoff0 = base.clone();
        e_shoff0[40..48].copy_from_slice(&0u64.to_le_bytes());
        assert_eq!(prune_elf64_rel_panic_roots(&mut e_shoff0), 0);
        let mut e_shstrndx = base.clone();
        e_shstrndx[62..64].copy_from_slice(&99u16.to_le_bytes());
        assert_eq!(prune_elf64_rel_panic_roots(&mut e_shstrndx), 0);
        let mut e_shstr = base.clone();
        let shoff = usize::try_from(read_u64_le(&e_shstr, 40).unwrap()).unwrap();
        e_shstr[shoff + SHDR64_MIN_SIZE + 32..shoff + SHDR64_MIN_SIZE + 40]
            .copy_from_slice(&999_999u64.to_le_bytes());
        assert_eq!(prune_elf64_rel_panic_roots(&mut e_shstr), 0);
        let mut e_be = base.clone();
        e_be[5] = 2;
        assert_eq!(prune_elf64_rel_panic_roots(&mut e_be), 0);

        assert!(!write_trap_body(&mut [0u8; 1], EM_X86_64));
        assert!(!write_trap_body(&mut [0u8; 3], EM_AARCH64));
        assert!(!write_trap_body(&mut [0u8; 8], 999));
    }

    #[test]
    fn prunes_eh_frame_and_skips_oob_alloc_error_hook_section() {
        let names = [
            "",
            ".shstrtab",
            ".eh_frame",
            ".rela.eh_frame",
            ".text.default_alloc_error_hook",
        ];
        let mut shstr = Vec::new();
        let mut noffs = Vec::new();
        for n in names {
            noffs.push(shstr.len() as u32);
            shstr.extend_from_slice(n.as_bytes());
            shstr.push(0);
        }
        let mut obj = vec![0u8; 64];
        obj[..4].copy_from_slice(ELF_MAGIC);
        obj[4] = ELFCLASS64;
        obj[5] = ELFDATA2LSB;
        obj[16..18].copy_from_slice(&ET_REL.to_le_bytes());
        obj[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        let shstr_off = obj.len();
        obj.extend_from_slice(&shstr);
        let eh_off = obj.len();
        obj.extend_from_slice(&[0x11; 16]);
        let tiny_off = obj.len();
        obj.push(0x90); // 1-byte .text section -> write_trap_body returns false
        let shoff2 = obj.len();
        obj[40..48].copy_from_slice(&(shoff2 as u64).to_le_bytes());
        obj[58..60].copy_from_slice(&(SHDR64_MIN_SIZE as u16).to_le_bytes());
        obj[60..62].copy_from_slice(&((names.len() + 2) as u16).to_le_bytes());
        obj[62..64].copy_from_slice(&1u16.to_le_bytes());
        let mut add_h = |noff: u32, off: usize, sz: usize| {
            let mut h = [0u8; SHDR64_MIN_SIZE];
            h[0..4].copy_from_slice(&noff.to_le_bytes());
            h[24..32].copy_from_slice(&(off as u64).to_le_bytes());
            h[32..40].copy_from_slice(&(sz as u64).to_le_bytes());
            obj.extend_from_slice(&h);
        };
        add_h(0, 0, 0);
        add_h(noffs[1], shstr_off, shstr.len());
        add_h(noffs[2], eh_off, 16);
        add_h(noffs[3], eh_off, 16);
        add_h(noffs[4], 999_999, 8);
        add_h(noffs[4], tiny_off, 1);
        add_h(999_999, eh_off, 4); // OOB sh_name -> cstr_at None
        assert_eq!(prune_elf64_rel_panic_roots(&mut obj), 2);
        assert!(cstr_at(b"no_nul", 0).is_none());
        assert!(read_u16_le(&[0], 0).is_none());
        assert!(read_u32_le(&[0; 2], 0).is_none());
        assert!(read_u64_le(&[0; 4], 0).is_none());
    }
}
