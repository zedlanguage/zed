//! Mach-O 64 and PE/COFF binary static constructor/destructor scanners for [`super::ctor_audit`].

#![forbid(unsafe_code)]

use crate::ffi_call::FfiCallError;

use super::{
    CtorFinding, CtorHookKind, checked_table_off, read_cstr, slice_at, u16_at, u32_at, u64_at,
};

pub(super) fn scan_macho64(
    bytes: &[u8],
    member: Option<&str>,
    out: &mut Vec<CtorFinding>,
) -> Result<(), FfiCallError> {
    if bytes.len() < 32 {
        return Err(FfiCallError::StaticCtorAuditError(
            "truncated Mach-O 64 header".to_owned(),
        ));
    }
    let le = match &bytes[0..4] {
        [0xCF, 0xFA, 0xED, 0xFE] => true,
        [0xFE, 0xED, 0xFA, 0xCF] => false,
        _ => {
            return Err(FfiCallError::StaticCtorAuditError(
                "invalid Mach-O 64 magic".to_owned(),
            ));
        }
    };
    let ncmds = u32_at(bytes, 16, le) as usize;
    let mut off = 32usize;
    for _ in 0..ncmds {
        let hdr = slice_at(bytes, off, 8, "truncated Mach-O 64 load command")?;
        let cmd = u32_at(hdr, 0, le);
        let cmdsize = u32_at(hdr, 4, le) as usize;
        if cmdsize < 8 || off.checked_add(cmdsize).is_none_or(|e| e > bytes.len()) {
            return Err(FfiCallError::StaticCtorAuditError(
                "invalid Mach-O 64 load command size".to_owned(),
            ));
        }
        let lc = &bytes[off..off + cmdsize];
        if cmd == 0x19 && cmdsize >= 72 {
            let nsects = u32_at(lc, 64, le) as usize;
            let mut s_off = 72usize;
            for _ in 0..nsects {
                let sec = slice_at(lc, s_off, 80, "truncated Mach-O 64 section_64")?;
                let sect = read_cstr(&sec[0..16], 0);
                let seg = read_cstr(&sec[16..32], 0);
                let size = u64_at(sec, 40, le);
                let stype = u32_at(sec, 64, le) & 0xFF;
                let is_init = matches!(stype, 0x09 | 0x0A | 0x15 | 0x16 | 0x17)
                    || matches!(
                        (seg, sect),
                        (
                            "__DATA" | "__DATA_CONST" | "__DATA_DIRTY",
                            "__mod_init_func" | "__mod_term_func"
                        )
                    );
                if size > 0 && is_init {
                    out.push(CtorFinding {
                        member: member.map(str::to_owned),
                        kind: CtorHookKind::MachOSection,
                        detail: format!("{seg},{sect}"),
                        size_or_value: size,
                    });
                }
                s_off += 80;
            }
        } else if cmd == 0x1B && cmdsize >= 16 {
            let init_addr = u64_at(lc, 8, le);
            if init_addr != 0 {
                out.push(CtorFinding {
                    member: member.map(str::to_owned),
                    kind: CtorHookKind::MachORoutines,
                    detail: "LC_ROUTINES_64".to_owned(),
                    size_or_value: init_addr,
                });
            }
        }
        off += cmdsize;
    }
    Ok(())
}

pub(super) fn is_macho_fat(bytes: &[u8]) -> bool {
    bytes.len() >= 8
        && matches!(
            &bytes[0..4],
            [0xCA, 0xFE, 0xBA, 0xBE]
                | [0xBE, 0xBA, 0xFE, 0xCA]
                | [0xCA, 0xFE, 0xBA, 0xBF]
                | [0xBF, 0xBA, 0xFE, 0xCA]
        )
}

pub(super) fn scan_macho_fat(
    bytes: &[u8],
    member: Option<&str>,
    out: &mut Vec<CtorFinding>,
) -> Result<(), FfiCallError> {
    let hdr = slice_at(bytes, 0, 8, "truncated Mach-O fat header")?;
    let le = matches!(
        &hdr[0..4],
        [0xBE, 0xBA, 0xFE, 0xCA] | [0xBF, 0xBA, 0xFE, 0xCA]
    );
    let is64 = matches!(
        &hdr[0..4],
        [0xCA, 0xFE, 0xBA, 0xBF] | [0xBF, 0xBA, 0xFE, 0xCA]
    );
    let nfat = u32_at(hdr, 4, le) as usize;
    if nfat == 0 {
        return Err(FfiCallError::StaticCtorAuditError(
            "empty Mach-O universal binary".to_owned(),
        ));
    }
    let stride = if is64 { 32usize } else { 20usize };
    for idx in 0..nfat {
        let entry_off = checked_table_off(8, idx, stride, "Mach-O fat entry overflow")?;
        let ent = slice_at(bytes, entry_off, stride, "truncated Mach-O fat arch entry")?;
        let (off, sz) = if is64 {
            (u64_at(ent, 8, le) as usize, u64_at(ent, 16, le) as usize)
        } else {
            (u32_at(ent, 8, le) as usize, u32_at(ent, 12, le) as usize)
        };
        let slice = slice_at(bytes, off, sz, "truncated Mach-O fat arch slice")?;
        scan_macho64(slice, member, out)?;
    }
    Ok(())
}

pub(super) fn is_pe_or_coff(bytes: &[u8]) -> bool {
    if bytes.len() >= 64 && &bytes[0..2] == b"MZ" {
        let pe_off = u32::from_le_bytes([bytes[60], bytes[61], bytes[62], bytes[63]]) as usize;
        if pe_off.checked_add(4).and_then(|end| bytes.get(pe_off..end)) == Some(b"PE\0\0") {
            return true;
        }
    }
    if bytes.len() >= 20 {
        let mach = u16::from_le_bytes([bytes[0], bytes[1]]);
        let opt_sz = u16::from_le_bytes([bytes[16], bytes[17]]);
        if matches!(mach, 0x8664 | 0xAA64 | 0x014C) && opt_sz == 0 {
            return true;
        }
    }
    false
}

pub(super) fn scan_pe_coff(
    bytes: &[u8],
    member: Option<&str>,
    out: &mut Vec<CtorFinding>,
) -> Result<(), FfiCallError> {
    let coff_off = if bytes.len() >= 64 && &bytes[0..2] == b"MZ" {
        checked_table_off(
            u32_at(bytes, 60, true) as usize,
            1,
            4,
            "PE header offset overflow",
        )?
    } else {
        0
    };
    let coff = slice_at(bytes, coff_off, 20, "truncated PE/COFF header")?;
    let nsects = u16_at(coff, 2, true) as usize;
    let sym_off = u32_at(coff, 8, true) as usize;
    let nsyms = u32_at(coff, 12, true) as usize;
    let opt_sz = u16_at(coff, 16, true) as usize;
    let opt_off = coff_off + 20;
    if opt_sz >= 2 {
        scan_pe_tls_directory(bytes, opt_off, opt_sz, member, out)?;
    }
    let strtab_off = if sym_off != 0 {
        Some(
            nsyms
                .checked_mul(18)
                .and_then(|n| sym_off.checked_add(n))
                .ok_or_else(|| {
                    FfiCallError::StaticCtorAuditError(
                        "PE/COFF string table offset overflow".to_owned(),
                    )
                })?,
        )
    } else {
        None
    };
    let sec_base = checked_table_off(opt_off, 1, opt_sz, "PE/COFF section table overflow")?;
    for i in 0..nsects {
        let sec_off = checked_table_off(sec_base, i, 40, "PE/COFF section offset overflow")?;
        let sec = slice_at(bytes, sec_off, 40, "truncated PE/COFF section header")?;
        let name = pe_section_name(bytes, &sec[0..8], strtab_off);
        let vsz = u32_at(sec, 8, true);
        let rsz = u32_at(sec, 16, true);
        let eff_sz = u64::from(vsz.max(rsz));
        let is_ctor = name.starts_with(".CRT$XC")
            || name.starts_with(".CRT$XI")
            || name.starts_with(".CRT$XP")
            || name.starts_with(".CRT$XT")
            || name.starts_with(".CRT$XL")
            || name == ".ctors"
            || name.starts_with(".ctors.")
            || name == ".dtors"
            || name.starts_with(".dtors.")
            || name == ".tls"
            || name.starts_with(".tls$");
        if eff_sz > 0 && is_ctor {
            out.push(CtorFinding {
                member: member.map(str::to_owned),
                kind: CtorHookKind::PeCoffSection,
                detail: name.to_owned(),
                size_or_value: eff_sz,
            });
        }
    }
    Ok(())
}

fn scan_pe_tls_directory(
    bytes: &[u8],
    opt_off: usize,
    opt_sz: usize,
    member: Option<&str>,
    out: &mut Vec<CtorFinding>,
) -> Result<(), FfiCallError> {
    let opt = slice_at(bytes, opt_off, opt_sz, "truncated PE optional header")?;
    let dd_rel = match u16_at(opt, 0, true) {
        0x010B => Some((92usize, 96usize)),
        0x020B => Some((108usize, 112usize)),
        _ => None,
    };
    if let Some((cnt_rel, dd_start)) = dd_rel
        && opt.len() >= dd_start + 80
        && u32_at(opt, cnt_rel, true) > 9
    {
        let tls_off = dd_start + 9 * 8;
        let rva = u32_at(opt, tls_off, true);
        let sz = u32_at(opt, tls_off + 4, true);
        if rva != 0 && sz > 0 {
            out.push(CtorFinding {
                member: member.map(str::to_owned),
                kind: CtorHookKind::PeTlsDirectory,
                detail: "IMAGE_DIRECTORY_ENTRY_TLS".to_owned(),
                size_or_value: u64::from(sz),
            });
        }
    }
    Ok(())
}

fn pe_section_name<'a>(bytes: &'a [u8], raw: &'a [u8], strtab_off: Option<usize>) -> &'a str {
    let short = read_cstr(raw, 0);
    if let Some(rest) = short.strip_prefix('/')
        && let Ok(rel) = rest.parse::<usize>()
        && let Some(base) = strtab_off
        && let Some(tbl) = bytes.get(base..)
    {
        return read_cstr(tbl, rel);
    }
    short
}

#[expect(
    clippy::too_many_arguments,
    reason = "ELF64 phdr table descriptor fields"
)]
pub(super) fn scan_elf64_phdrs(
    bytes: &[u8],
    e_phoff: usize,
    e_phentsize: usize,
    e_phnum: usize,
    le: bool,
    scanned_dyn: &[(usize, usize)],
    member: Option<&str>,
    out: &mut Vec<CtorFinding>,
) -> Result<(), FfiCallError> {
    if e_phentsize < 56 {
        return Err(FfiCallError::StaticCtorAuditError(
            "invalid ELF64 program header size".to_owned(),
        ));
    }
    for idx in 0..e_phnum {
        let ph = slice_at(
            bytes,
            checked_table_off(e_phoff, idx, e_phentsize, "ELF64 phdr offset overflow")?,
            56,
            "truncated ELF64 phdr",
        )?;
        if u32_at(ph, 0, le) == 2 {
            let p_off = u64_at(ph, 8, le) as usize;
            let p_filesz = u64_at(ph, 32, le) as usize;
            if !scanned_dyn.contains(&(p_off, p_filesz)) {
                super::scan_elf64_dynamic(bytes, p_off, p_filesz, le, member, out)?;
            }
        }
    }
    Ok(())
}
