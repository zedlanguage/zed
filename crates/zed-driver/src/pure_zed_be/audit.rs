//! Fail-closed structural container auditor for all 7 cross-compilation targets
//! (`ELF64`, `Mach-O 64` + `LC_CODE_SIGNATURE` + chained-fixups `_` symbols,
//! `PE32+` + `.pdata`/Exception/Import directories, and `Wasm32-WASI`).

#![forbid(unsafe_code)]

use crate::MAX_STANDALONE_AOT_BYTES;
use crate::agent_targets_triples::ReleaseTargetTriple;
use crate::pure_zed_be::{PureZedBeError, link};

fn err(msg: &'static str) -> PureZedBeError {
    PureZedBeError::ElfAuditFailed(msg.to_owned())
}

fn u16_le(b: &[u8], o: usize) -> u16 {
    u16::from_le_bytes([b[o], b[o + 1]])
}

fn u32_le(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}

fn u32_be(b: &[u8], o: usize) -> u32 {
    u32::from_be_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}

fn u64_le(b: &[u8], o: usize) -> u64 {
    let mut a = [0u8; 8];
    a.copy_from_slice(&b[o..o + 8]);
    u64::from_le_bytes(a)
}

fn has_bytes(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

fn audit_elf64(bytes: &[u8], a64: bool) -> Result<(), PureZedBeError> {
    let (mach, align) = if a64 {
        (183u16, 65_536u64)
    } else {
        (62u16, 4_096u64)
    };
    if bytes.len() < 64
        || &bytes[..4] != b"\x7fELF"
        || bytes[4] != 2
        || bytes[5] != 1
        || u16_le(bytes, 18) != mach
    {
        return Err(err("cross-target ELF64 header/machine mismatch"));
    }
    let (phoff, phent, phnum) = (
        u64_le(bytes, 32) as usize,
        usize::from(u16_le(bytes, 54)),
        usize::from(u16_le(bytes, 56)),
    );
    if phnum == 0 || phent < 56 || phoff.saturating_add(phent * phnum) > bytes.len() {
        return Err(err("cross-target ELF64 program header table invalid"));
    }
    let mut exec_load = false;
    for i in 0..phnum {
        let o = phoff + i * phent;
        if u32_le(bytes, o) == 1 {
            let (p_flags, p_off, p_fsz, p_align) = (
                u32_le(bytes, o + 4),
                u64_le(bytes, o + 8) as usize,
                u64_le(bytes, o + 32) as usize,
                u64_le(bytes, o + 48),
            );
            if p_off.saturating_add(p_fsz) > bytes.len() || p_align < align {
                return Err(err("cross-target ELF64 PT_LOAD bounds/alignment invalid"));
            }
            if (p_flags & 1) != 0 {
                exec_load = true;
            }
        }
    }
    if !exec_load {
        return Err(err("cross-target ELF64 missing executable PT_LOAD"));
    }
    let _ = link::audit_standalone_elf_bytes(bytes, Some(MAX_STANDALONE_AOT_BYTES), true)?;
    Ok(())
}

fn audit_macho_codesign(bytes: &[u8], cs_off: usize, cs_len: usize) -> Result<(), PureZedBeError> {
    if (cs_off & 15) != 0 || cs_len < 108 || cs_off.saturating_add(cs_len) > bytes.len() {
        return Err(err(
            "cross-target Mach-O LC_CODE_SIGNATURE bounds/alignment invalid",
        ));
    }
    let cd = cs_off + 20;
    if u32_be(bytes, cs_off) != 0xFADE_0CC0
        || u32_be(bytes, cd) != 0xFADE_0C02
        || u32_be(bytes, cd + 32) as usize != cs_off
        || bytes[cd + 36] != 32
        || bytes[cd + 37] != 2
        || bytes[cd + 39] != 12
    {
        return Err(err("cross-target Mach-O CodeDirectory invalid"));
    }
    Ok(())
}

fn audit_macho_fixups(bytes: &[u8], off: usize, len: usize) -> Result<(), PureZedBeError> {
    if len < 28 || off.saturating_add(len) > bytes.len() {
        return Err(err("cross-target Mach-O LC_DYLD_CHAINED_FIXUPS OOB"));
    }
    let (imp_off, sym_off, imp_cnt) = (
        u32_le(bytes, off + 8) as usize,
        u32_le(bytes, off + 12) as usize,
        u32_le(bytes, off + 16) as usize,
    );
    if imp_off.saturating_add(imp_cnt * 4) > len || sym_off >= len {
        return Err(err("cross-target Mach-O chained fixups table OOB"));
    }
    for i in 0..imp_cnt {
        let name_off = (u32_le(bytes, off + imp_off + i * 4) >> 9) as usize;
        let abs = off + sym_off + name_off;
        if abs >= off + len || bytes[abs] != b'_' {
            return Err(err("cross-target Mach-O import missing leading `_` prefix"));
        }
    }
    Ok(())
}

fn audit_macho64(bytes: &[u8], a64: bool) -> Result<(), PureZedBeError> {
    let (cpu, page) = if a64 {
        (0x0100_000Cu32, 16_384u64)
    } else {
        (0x0100_0007u32, 4_096u64)
    };
    if bytes.len() < 32 || u32_le(bytes, 0) != 0xFEED_FACF || u32_le(bytes, 4) != cpu {
        return Err(err("cross-target Mach-O 64 header/cputype mismatch"));
    }
    let (ncmds, sizeofcmds) = (u32_le(bytes, 16) as usize, u32_le(bytes, 20) as usize);
    if ncmds == 0 || 32usize.saturating_add(sizeofcmds) > bytes.len() {
        return Err(err("cross-target Mach-O 64 load commands OOB"));
    }
    let (mut has_seg, mut has_main, mut has_dylib) = (false, false, false);
    let mut codesig = None;
    let mut off = 32usize;
    for _ in 0..ncmds {
        if off + 8 > 32 + sizeofcmds {
            return Err(err("cross-target Mach-O 64 truncated load command"));
        }
        let (cmd, sz) = (u32_le(bytes, off), u32_le(bytes, off + 4) as usize);
        if sz < 8 || off.saturating_add(sz) > 32 + sizeofcmds {
            return Err(err("cross-target Mach-O 64 invalid load command size"));
        }
        match cmd {
            0x19 => {
                if sz < 72
                    || !u64_le(bytes, off + 24).is_multiple_of(page)
                    || !u64_le(bytes, off + 32).is_multiple_of(page)
                    || (u64_le(bytes, off + 40) as usize)
                        .saturating_add(u64_le(bytes, off + 48) as usize)
                        > bytes.len()
                {
                    return Err(err("cross-target Mach-O 64 LC_SEGMENT_64 invalid"));
                }
                has_seg = true;
            }
            0x8000_0028 => {
                if sz < 24 || (u64_le(bytes, off + 8) as usize) >= bytes.len() {
                    return Err(err("cross-target Mach-O 64 LC_MAIN invalid"));
                }
                has_main = true;
            }
            0x0C if has_bytes(&bytes[off..off + sz], b"/usr/lib/libSystem.B.dylib") => {
                has_dylib = true;
            }
            0x8000_0034 if sz >= 16 => {
                audit_macho_fixups(
                    bytes,
                    u32_le(bytes, off + 8) as usize,
                    u32_le(bytes, off + 12) as usize,
                )?;
            }
            0x1D if sz >= 16 => {
                codesig = Some((
                    u32_le(bytes, off + 8) as usize,
                    u32_le(bytes, off + 12) as usize,
                ));
            }
            _ => {}
        }
        off += sz;
    }
    let Some((cs_off, cs_len)) = codesig else {
        return Err(err("cross-target Mach-O 64 missing LC_CODE_SIGNATURE"));
    };
    if !has_seg || !has_main || !has_dylib {
        return Err(err("cross-target Mach-O 64 missing required load commands"));
    }
    audit_macho_codesign(bytes, cs_off, cs_len)
}

fn audit_pe32plus(bytes: &[u8], a64: bool) -> Result<(), PureZedBeError> {
    let mach = if a64 { 0xAA64u16 } else { 0x8664u16 };
    if bytes.len() < 0x100 || &bytes[..2] != b"MZ" {
        return Err(err("cross-target PE32+ missing MZ header"));
    }
    let pe = u32_le(bytes, 0x3C) as usize;
    let opt = pe.saturating_add(24);
    if opt.saturating_add(144) > bytes.len()
        || &bytes[pe..pe + 4] != b"PE\0\0"
        || u16_le(bytes, pe + 4) != mach
        || u16_le(bytes, opt) != 0x020B
    {
        return Err(err("cross-target PE32+ signature/machine mismatch"));
    }
    if u32_le(bytes, opt + 32) != 4_096 || u32_le(bytes, opt + 36) != 512 {
        return Err(err("cross-target PE32+ section/file alignment invalid"));
    }
    let (nsecs, opt_sz) = (
        usize::from(u16_le(bytes, pe + 6)),
        usize::from(u16_le(bytes, pe + 20)),
    );
    let tbl = opt + opt_sz;
    if nsecs == 0 || tbl.saturating_add(nsecs * 40) > bytes.len() {
        return Err(err("cross-target PE32+ section table OOB"));
    }
    let (mut has_text, mut rdata, mut pdata) = (false, None, None);
    for i in 0..nsecs {
        let s = tbl + i * 40;
        let (vsz, va, rsz, rptr) = (
            u32_le(bytes, s + 8),
            u32_le(bytes, s + 12),
            u32_le(bytes, s + 16) as usize,
            u32_le(bytes, s + 20) as usize,
        );
        if !va.is_multiple_of(4_096) || rptr.saturating_add(rsz) > bytes.len() {
            return Err(err("cross-target PE32+ section alignment/bounds invalid"));
        }
        let nm = &bytes[s..s + 8];
        if nm.starts_with(b".text\0") {
            has_text = true;
        } else if nm.starts_with(b".rdata\0") {
            rdata = Some((va, vsz));
        } else if nm.starts_with(b".pdata\0") {
            pdata = Some((va, vsz));
        }
    }
    let (Some((rd_va, rd_sz)), Some((pd_va, _))) = (rdata, pdata) else {
        return Err(err("cross-target PE32+ missing .rdata/.pdata section"));
    };
    let (imp_rva, exc_rva, exc_sz) = (
        u32_le(bytes, opt + 120),
        u32_le(bytes, opt + 136),
        u32_le(bytes, opt + 140),
    );
    if !has_text
        || exc_rva != pd_va
        || exc_sz == 0
        || (imp_rva != 0 && (imp_rva < rd_va || imp_rva >= rd_va.saturating_add(rd_sz)))
    {
        return Err(err("cross-target PE32+ directory RVA mismatch"));
    }
    Ok(())
}

/// Independently verifies container magic, architecture, alignments, sections, signatures, and hygiene.
pub fn audit_cross_binary(triple: ReleaseTargetTriple, bytes: &[u8]) -> Result<(), PureZedBeError> {
    use ReleaseTargetTriple as T;
    match triple {
        T::X86_64Linux => audit_elf64(bytes, false),
        T::Aarch64Linux => audit_elf64(bytes, true),
        T::X86_64Macos => audit_macho64(bytes, false),
        T::Aarch64Macos => audit_macho64(bytes, true),
        T::X86_64Windows => audit_pe32plus(bytes, false),
        T::Aarch64Windows => audit_pe32plus(bytes, true),
        T::Wasm32Wasi => {
            if bytes.len() < 8
                || &bytes[..8] != b"\x00asm\x01\x00\x00\x00"
                || !has_bytes(bytes, b"wasi_snapshot_preview1")
            {
                return Err(err("cross-target wasm32-wasi invalid header/imports"));
            }
            Ok(())
        }
    }
}
