//! Unit tests and synthetic binary negative controls for [`super`].

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fs;

use super::*;

fn synth_elf64(sections: &[(&str, u32, &[u8])], dyn_entries: &[(u64, u64)]) -> Vec<u8> {
    let mut shstrtab = vec![0u8];
    let mut name_offs = Vec::new();
    for (name, _, _) in sections {
        name_offs.push(shstrtab.len() as u32);
        shstrtab.extend_from_slice(name.as_bytes());
        shstrtab.push(0);
    }
    let dyn_name_off = shstrtab.len() as u32;
    if !dyn_entries.is_empty() {
        shstrtab.extend_from_slice(b".dynamic\0");
    }
    let shstr_name_off = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".shstrtab\0");

    let mut buf = vec![0u8; 64];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1;

    let mut sec_meta: Vec<(u32, u32, u64, u64)> = vec![(0, 0, 0, 0)];
    for ((_, ty, data), &noff) in sections.iter().zip(&name_offs) {
        let off = buf.len() as u64;
        buf.extend_from_slice(data);
        sec_meta.push((noff, *ty, off, data.len() as u64));
    }
    if !dyn_entries.is_empty() {
        let off = buf.len() as u64;
        for &(tag, val) in dyn_entries {
            buf.extend_from_slice(&tag.to_le_bytes());
            buf.extend_from_slice(&val.to_le_bytes());
        }
        buf.extend_from_slice(&0u64.to_le_bytes());
        buf.extend_from_slice(&0u64.to_le_bytes());
        sec_meta.push((dyn_name_off, 6, off, (dyn_entries.len() as u64 + 1) * 16));
    }
    let shstr_off = buf.len() as u64;
    buf.extend_from_slice(&shstrtab);
    let shstr_idx = sec_meta.len() as u16;
    sec_meta.push((shstr_name_off, 3, shstr_off, shstrtab.len() as u64));

    let shoff = buf.len() as u64;
    for (noff, ty, off, sz) in &sec_meta {
        let mut sh = [0u8; 64];
        sh[0..4].copy_from_slice(&noff.to_le_bytes());
        sh[4..8].copy_from_slice(&ty.to_le_bytes());
        sh[24..32].copy_from_slice(&off.to_le_bytes());
        sh[32..40].copy_from_slice(&sz.to_le_bytes());
        buf.extend_from_slice(&sh);
    }
    buf[40..48].copy_from_slice(&shoff.to_le_bytes());
    buf[58..60].copy_from_slice(&64u16.to_le_bytes());
    buf[60..62].copy_from_slice(&(sec_meta.len() as u16).to_le_bytes());
    buf[62..64].copy_from_slice(&shstr_idx.to_le_bytes());
    buf
}

fn synth_macho64(sections: &[(&str, &str, u64, u32)], routines_addr: Option<u64>) -> Vec<u8> {
    let mut cmds = Vec::new();
    let mut ncmds = 0u32;
    if !sections.is_empty() {
        ncmds += 1;
        let cmdsize = 72u32 + (sections.len() as u32) * 80;
        let mut seg = vec![0u8; 72];
        seg[0..4].copy_from_slice(&0x19u32.to_le_bytes());
        seg[4..8].copy_from_slice(&cmdsize.to_le_bytes());
        seg[64..68].copy_from_slice(&(sections.len() as u32).to_le_bytes());
        cmds.extend_from_slice(&seg);
        for &(seg_name, sect_name, size, flags) in sections {
            let mut sh = [0u8; 80];
            let sb = sect_name.as_bytes();
            sh[0..sb.len()].copy_from_slice(sb);
            let gb = seg_name.as_bytes();
            sh[16..16 + gb.len()].copy_from_slice(gb);
            sh[40..48].copy_from_slice(&size.to_le_bytes());
            sh[64..68].copy_from_slice(&flags.to_le_bytes());
            cmds.extend_from_slice(&sh);
        }
    }
    if let Some(addr) = routines_addr {
        ncmds += 1;
        let mut rc = [0u8; 72];
        rc[0..4].copy_from_slice(&0x1Bu32.to_le_bytes());
        rc[4..8].copy_from_slice(&72u32.to_le_bytes());
        rc[8..16].copy_from_slice(&addr.to_le_bytes());
        cmds.extend_from_slice(&rc);
    }
    let mut buf = vec![0u8; 32];
    buf[0..4].copy_from_slice(&[0xCF, 0xFA, 0xED, 0xFE]);
    buf[16..20].copy_from_slice(&ncmds.to_le_bytes());
    buf[20..24].copy_from_slice(&(cmds.len() as u32).to_le_bytes());
    buf.extend_from_slice(&cmds);
    buf
}

fn synth_pe64(sections: &[(&str, u32)], tls_dir: Option<(u32, u32)>) -> Vec<u8> {
    let mut buf = vec![0u8; 64];
    buf[0..2].copy_from_slice(b"MZ");
    buf[60..64].copy_from_slice(&64u32.to_le_bytes());
    buf.extend_from_slice(b"PE\0\0");
    let opt_sz = 240u16;
    let mut coff = [0u8; 20];
    coff[0..2].copy_from_slice(&0x8664u16.to_le_bytes());
    coff[2..4].copy_from_slice(&(sections.len() as u16).to_le_bytes());
    coff[16..18].copy_from_slice(&opt_sz.to_le_bytes());
    buf.extend_from_slice(&coff);
    let mut opt = vec![0u8; opt_sz as usize];
    opt[0..2].copy_from_slice(&0x020Bu16.to_le_bytes());
    opt[108..112].copy_from_slice(&16u32.to_le_bytes());
    if let Some((rva, sz)) = tls_dir {
        let tls_off = 112 + 9 * 8;
        opt[tls_off..tls_off + 4].copy_from_slice(&rva.to_le_bytes());
        opt[tls_off + 4..tls_off + 8].copy_from_slice(&sz.to_le_bytes());
    }
    buf.extend_from_slice(&opt);
    for &(name, sz) in sections {
        let mut sh = [0u8; 40];
        let nb = name.as_bytes();
        let take = nb.len().min(8);
        sh[0..take].copy_from_slice(&nb[..take]);
        sh[8..12].copy_from_slice(&sz.to_le_bytes());
        sh[16..20].copy_from_slice(&sz.to_le_bytes());
        buf.extend_from_slice(&sh);
    }
    buf
}

fn synth_ar(members: &[(&str, &[u8])]) -> Vec<u8> {
    let mut buf = b"!<arch>\n".to_vec();
    for &(name, data) in members {
        let hdr = format!(
            "{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n",
            name,
            "0",
            "0",
            "0",
            "100644",
            data.len()
        );
        buf.extend_from_slice(hdr.as_bytes());
        buf.extend_from_slice(data);
        if data.len() & 1 == 1 {
            buf.push(b'\n');
        }
    }
    buf
}

#[test]
fn elf64_init_array_and_dt_init_rejected_then_allowed_when_isolated_or_waived() {
    let elf = synth_elf64(
        &[(".text", 1, &[0xC3]), (".init_array", 14, &[0u8; 8])],
        &[],
    );
    let err = audit_ffi_library_bytes("libbad.so", &elf, &CtorAuditPolicy::strict()).unwrap_err();
    assert!(matches!(err, FfiCallError::StaticCtorViolation { .. }));

    let iso = audit_ffi_library_bytes("libbad.so", &elf, &CtorAuditPolicy::isolated()).unwrap();
    assert!(iso.waived && iso.findings.len() == 1);

    let mut waived = CtorAuditPolicy::strict();
    waived.waived_libs = BTreeSet::from(["libbad.so".to_owned()]);
    let rep = audit_ffi_library_bytes("libbad.so", &elf, &waived).unwrap();
    assert!(rep.waived && rep.format == BinaryFormat::Elf64);

    let dyn_elf = synth_elf64(&[(".text", 1, &[0xC3])], &[(12, 0x1000), (32, 0x2000)]);
    let err2 =
        audit_ffi_library_bytes("libdyn.so", &dyn_elf, &CtorAuditPolicy::strict()).unwrap_err();
    assert!(err2.to_string().contains("DT_INIT"));

    let clean = synth_elf64(&[(".text", 1, &[0xC3]), (".init_array", 14, &[])], &[]);
    let ok = audit_ffi_library_bytes("libclean.so", &clean, &CtorAuditPolicy::strict()).unwrap();
    assert!(ok.findings.is_empty() && !ok.waived);
}

#[test]
fn macho64_mod_init_and_routines_rejected_and_clean_passes() {
    let bad = synth_macho64(&[("__DATA_CONST", "__mod_init_func", 8, 0x09)], None);
    let err =
        audit_ffi_library_bytes("libbad.dylib", &bad, &CtorAuditPolicy::strict()).unwrap_err();
    assert!(err.to_string().contains("__mod_init_func"));

    let routines = synth_macho64(&[("__TEXT", "__text", 16, 0)], Some(0x1000));
    let err2 = audit_ffi_library_bytes("librout.dylib", &routines, &CtorAuditPolicy::strict())
        .unwrap_err();
    assert!(err2.to_string().contains("LC_ROUTINES_64"));

    let clean = synth_macho64(&[("__TEXT", "__text", 16, 0)], Some(0));
    let ok = audit_ffi_library_bytes("libok.dylib", &clean, &CtorAuditPolicy::strict()).unwrap();
    assert!(ok.findings.is_empty() && ok.format == BinaryFormat::MachO64);
}

#[test]
fn pe_coff_crt_xcu_and_tls_rejected_and_clean_passes() {
    let bad = synth_pe64(&[(".text", 16), (".CRT$XCU", 8)], None);
    let err = audit_ffi_library_bytes("bad.dll", &bad, &CtorAuditPolicy::strict()).unwrap_err();
    assert!(err.to_string().contains(".CRT$XCU"));

    let tls = synth_pe64(&[(".text", 16)], Some((0x2000, 40)));
    let err2 = audit_ffi_library_bytes("tls.dll", &tls, &CtorAuditPolicy::strict()).unwrap_err();
    assert!(err2.to_string().contains("IMAGE_DIRECTORY_ENTRY_TLS"));

    let clean = synth_pe64(&[(".text", 16), (".CRT$XCU", 0)], Some((0, 0)));
    let ok = audit_ffi_library_bytes("ok.dll", &clean, &CtorAuditPolicy::strict()).unwrap();
    assert!(ok.findings.is_empty() && ok.format == BinaryFormat::PeCoff);
}

#[test]
fn unix_archive_and_path_audit_and_malformed_fail_closed() {
    let bad_obj = synth_elf64(&[(".ctors.100", 1, &[0u8; 8])], &[]);
    let clean_obj = synth_elf64(&[(".text", 1, &[0xC3])], &[]);
    let ar = synth_ar(&[
        ("/", &[0, 0, 0, 0]),
        ("ok.o/", &clean_obj),
        ("bad.o/", &bad_obj),
    ]);
    let err = audit_ffi_library_bytes("libmix.a", &ar, &CtorAuditPolicy::strict()).unwrap_err();
    assert!(err.to_string().contains("bad.o:.ctors.100"));

    let tmp = std::env::temp_dir().join("zed_ctor_audit_test_clean.a");
    let clean_ar = synth_ar(&[("ok.o/", &clean_obj)]);
    fs::write(&tmp, &clean_ar).unwrap();
    let rep = audit_ffi_library_path(&tmp, &CtorAuditPolicy::strict()).unwrap();
    let _ = fs::remove_file(&tmp);
    assert_eq!(rep.format, BinaryFormat::UnixArchive);
    assert_eq!(rep.members_audited, 1);

    assert!(
        audit_ffi_library_bytes("junk.bin", b"not a binary", &CtorAuditPolicy::strict()).is_err()
    );
    assert!(audit_ffi_library_bytes("short.elf", b"\x7fELF", &CtorAuditPolicy::strict()).is_err());
    assert!(
        audit_ffi_library_bytes(
            "short.macho",
            &[0xCF, 0xFA, 0xED, 0xFE],
            &CtorAuditPolicy::strict()
        )
        .is_err()
    );
    assert!(
        audit_ffi_library_path(
            Path::new("/nonexistent_zed_ctor_lib.so"),
            &CtorAuditPolicy::strict()
        )
        .is_err()
    );
}

#[test]
fn covers_elf_be_phdr_dynamic_tags_and_ar_error_paths() {
    // Big-endian ELF64 PT_DYNAMIC (no SHT_DYNAMIC): DT_FINI/INIT_ARRAY/FINI_ARRAY + OOB.
    let mut elf_be = vec![0u8; 64];
    elf_be[0..4].copy_from_slice(b"\x7fELF");
    elf_be[4] = 2;
    elf_be[5] = 2; // big-endian
    let dyn_off = 64u64;
    for &(tag, val) in &[(13u64, 0x10u64), (25, 0x20), (26, 0x30), (99, 1), (0, 0)] {
        elf_be.extend_from_slice(&tag.to_be_bytes());
        elf_be.extend_from_slice(&val.to_be_bytes());
    }
    let dyn_sz = elf_be.len() as u64 - dyn_off;
    let phoff = elf_be.len() as u64;
    let mut ph = [0u8; 56];
    ph[0..4].copy_from_slice(&2u32.to_be_bytes()); // PT_DYNAMIC
    ph[8..16].copy_from_slice(&dyn_off.to_be_bytes());
    ph[32..40].copy_from_slice(&dyn_sz.to_be_bytes());
    elf_be.extend_from_slice(&ph);
    let shoff = elf_be.len() as u64;
    let mut sh = [0u8; 64];
    sh[4..8].copy_from_slice(&14u32.to_be_bytes()); // SHT_INIT_ARRAY, nameless (shstrndx OOB)
    sh[32..40].copy_from_slice(&8u64.to_be_bytes());
    elf_be.extend_from_slice(&sh);
    elf_be[32..40].copy_from_slice(&phoff.to_be_bytes());
    elf_be[40..48].copy_from_slice(&shoff.to_be_bytes());
    elf_be[54..56].copy_from_slice(&56u16.to_be_bytes());
    elf_be[56..58].copy_from_slice(&1u16.to_be_bytes());
    elf_be[58..60].copy_from_slice(&64u16.to_be_bytes());
    elf_be[60..62].copy_from_slice(&1u16.to_be_bytes());
    elf_be[62..64].copy_from_slice(&99u16.to_be_bytes());
    let rep = audit_ffi_library_bytes("be.so", &elf_be, &CtorAuditPolicy::isolated()).unwrap();
    assert_eq!(rep.findings.len(), 4);
    assert!(rep.findings[0].detail.starts_with("SHT(14)"));

    // ELF64 error edges: bad endianness, bad shentsize, truncated shstrtab, truncated dynamic.
    let mut bad_end = vec![0u8; 64];
    bad_end[0..4].copy_from_slice(b"\x7fELF");
    bad_end[4] = 2;
    bad_end[5] = 9;
    assert!(audit_ffi_library_bytes("e.so", &bad_end, &CtorAuditPolicy::strict()).is_err());
    bad_end[5] = 1;
    bad_end[40..48].copy_from_slice(&64u64.to_le_bytes());
    bad_end[58..60].copy_from_slice(&32u16.to_le_bytes());
    bad_end[60..62].copy_from_slice(&1u16.to_le_bytes());
    assert!(audit_ffi_library_bytes("e2.so", &bad_end, &CtorAuditPolicy::strict()).is_err());

    let mut bad_shstr = synth_elf64(&[(".text", 1, &[0xC3])], &[]);
    let shoff_le = u64::from_le_bytes(bad_shstr[40..48].try_into().unwrap()) as usize;
    let shstr_idx = u16::from_le_bytes(bad_shstr[62..64].try_into().unwrap()) as usize;
    let ss_hdr = shoff_le + shstr_idx * 64;
    bad_shstr[ss_hdr + 32..ss_hdr + 40].copy_from_slice(&999_999u64.to_le_bytes());
    assert!(audit_ffi_library_bytes("e3.so", &bad_shstr, &CtorAuditPolicy::strict()).is_err());

    let mut bad_dyn = synth_elf64(&[(".text", 1, &[0xC3])], &[(12, 1)]);
    let shoff_d = u64::from_le_bytes(bad_dyn[40..48].try_into().unwrap()) as usize;
    bad_dyn[shoff_d + 2 * 64 + 32..shoff_d + 2 * 64 + 40]
        .copy_from_slice(&999_999u64.to_le_bytes());
    assert!(audit_ffi_library_bytes("e4.so", &bad_dyn, &CtorAuditPolicy::strict()).is_err());

    // Low-level helpers + ar header errors.
    assert_eq!(read_cstr(b"abc", 10), "");
    assert!(slice_at(&[0], 0, 2, "t").is_err() && slice_at(&[0], usize::MAX, 1, "o").is_err());
    assert!(audit_ffi_library_bytes("t.a", b"!<arch>\nshort", &CtorAuditPolicy::strict()).is_err());
    let mut bad_magic = b"!<arch>\n".to_vec();
    bad_magic.extend_from_slice(&[b' '; 60]);
    assert!(audit_ffi_library_bytes("m.a", &bad_magic, &CtorAuditPolicy::strict()).is_err());
    bad_magic[8 + 58] = 0x60;
    bad_magic[8 + 59] = 0x0A;
    assert!(audit_ffi_library_bytes("s.a", &bad_magic, &CtorAuditPolicy::strict()).is_err());
    let mut bad_utf8 = bad_magic.clone();
    bad_utf8[8] = 0xFF;
    assert!(audit_ffi_library_bytes("u.a", &bad_utf8, &CtorAuditPolicy::strict()).is_err());
    let mut bad_sz_utf8 = bad_magic.clone();
    bad_sz_utf8[8 + 48] = 0xFF;
    assert!(audit_ffi_library_bytes("u2.a", &bad_sz_utf8, &CtorAuditPolicy::strict()).is_err());
    let trunc_ar = synth_ar(&[("a.o/", &[0u8; 4])]);
    assert!(
        audit_ffi_library_bytes(
            "tr.a",
            &trunc_ar[..trunc_ar.len() - 2],
            &CtorAuditPolicy::strict()
        )
        .is_err()
    );
}

#[test]
fn covers_macho_pe32_raw_coff_long_names_and_truncations() {
    // Big-endian Mach-O 64 error cases (bad cmdsize, truncated section_64).
    let mut m_bad_cmd = vec![0u8; 40];
    m_bad_cmd[0..4].copy_from_slice(&[0xFE, 0xED, 0xFA, 0xCF]);
    m_bad_cmd[16..20].copy_from_slice(&1u32.to_be_bytes());
    m_bad_cmd[36..40].copy_from_slice(&4u32.to_be_bytes()); // cmdsize < 8
    assert!(audit_ffi_library_bytes("m1.dylib", &m_bad_cmd, &CtorAuditPolicy::strict()).is_err());

    let mut m_trunc_sect = vec![0u8; 32 + 72];
    m_trunc_sect[0..4].copy_from_slice(&[0xCF, 0xFA, 0xED, 0xFE]);
    m_trunc_sect[16..20].copy_from_slice(&1u32.to_le_bytes());
    m_trunc_sect[32..36].copy_from_slice(&0x19u32.to_le_bytes());
    m_trunc_sect[36..40].copy_from_slice(&72u32.to_le_bytes());
    m_trunc_sect[32 + 64..32 + 68].copy_from_slice(&1u32.to_le_bytes()); // nsects=1 but no room
    assert!(
        audit_ffi_library_bytes("m2.dylib", &m_trunc_sect, &CtorAuditPolicy::strict()).is_err()
    );

    // Raw COFF object (no MZ header) with long string-table section name `/4` -> `.CRT$XCU`.
    let mut coff = vec![0u8; 20];
    coff[0..2].copy_from_slice(&0x8664u16.to_le_bytes());
    coff[2..4].copy_from_slice(&1u16.to_le_bytes()); // nsects=1
    let sym_off = 20u32 + 40;
    coff[8..12].copy_from_slice(&sym_off.to_le_bytes());
    coff[12..16].copy_from_slice(&1u32.to_le_bytes()); // nsyms=1 (18 bytes)
    let mut sh = [0u8; 40];
    sh[0..2].copy_from_slice(b"/4");
    sh[8..12].copy_from_slice(&8u32.to_le_bytes());
    coff.extend_from_slice(&sh);
    coff.extend_from_slice(&[0u8; 18]); // 1 symbol entry
    coff.extend_from_slice(&16u32.to_le_bytes()); // strtab size header (4 bytes)
    coff.extend_from_slice(b".CRT$XCU\0");
    let err = audit_ffi_library_bytes("obj.obj", &coff, &CtorAuditPolicy::strict()).unwrap_err();
    assert!(err.to_string().contains(".CRT$XCU"));

    // PE32 (0x010B) with TLS directory + unknown magic (0x9999) + truncated PE section header.
    let mut pe32 = synth_pe64(&[(".text", 16)], None);
    let opt_off = 64 + 4 + 20;
    pe32[opt_off..opt_off + 2].copy_from_slice(&0x010Bu16.to_le_bytes());
    pe32[opt_off + 92..opt_off + 96].copy_from_slice(&16u32.to_le_bytes());
    let tls_off = opt_off + 96 + 9 * 8;
    pe32[tls_off..tls_off + 4].copy_from_slice(&0x3000u32.to_le_bytes());
    pe32[tls_off + 4..tls_off + 8].copy_from_slice(&24u32.to_le_bytes());
    let err32 = audit_ffi_library_bytes("p32.dll", &pe32, &CtorAuditPolicy::strict()).unwrap_err();
    assert!(err32.to_string().contains("IMAGE_DIRECTORY_ENTRY_TLS"));

    let mut pe_unk = synth_pe64(&[(".text", 16)], None);
    pe_unk[opt_off..opt_off + 2].copy_from_slice(&0x9999u16.to_le_bytes());
    assert!(audit_ffi_library_bytes("unk.dll", &pe_unk, &CtorAuditPolicy::strict()).is_ok());

    let pe_trunc = &pe_unk[..pe_unk.len() - 36];
    assert!(audit_ffi_library_bytes("trunc.dll", pe_trunc, &CtorAuditPolicy::strict()).is_err());
}

#[test]
fn catches_pe_term_tls_macho_dirty_fat_and_bsd_ar_names() {
    // PE/COFF: .CRT$XPA, .CRT$XTA, .CRT$XLA, .tls$ZZZ, .ctors.100, .dtors.100
    for sec in [
        ".CRT$XPA", ".CRT$XTA", ".CRT$XLA", ".tls$ZZZ", ".ctors.1", ".dtors.1",
    ] {
        let pe = synth_pe64(&[(".text", 16), (sec, 8)], None);
        let err = audit_ffi_library_bytes("t.dll", &pe, &CtorAuditPolicy::strict()).unwrap_err();
        assert!(err.to_string().contains(sec), "expected {sec} in {err}");
    }
    // Mach-O: S_THREAD_LOCAL_INIT_FUNCTION_POINTERS (0x15) & __DATA_DIRTY,__mod_init_func
    let m_tls = synth_macho64(&[("__DATA", "__thread_init", 8, 0x15)], None);
    assert!(audit_ffi_library_bytes("tls.dylib", &m_tls, &CtorAuditPolicy::strict()).is_err());
    let m_dirty = synth_macho64(&[("__DATA_DIRTY", "__mod_init_func", 8, 0x0)], None);
    assert!(audit_ffi_library_bytes("dirty.dylib", &m_dirty, &CtorAuditPolicy::strict()).is_err());

    // Mach-O Universal Fat 32-bit & 64-bit (clean, dirty, and empty error)
    let clean_m = synth_macho64(&[("__TEXT", "__text", 16, 0x0)], None);
    let mut fat32 = Vec::new();
    fat32.extend_from_slice(&[0xCA, 0xFE, 0xBA, 0xBE]);
    fat32.extend_from_slice(&2u32.to_be_bytes());
    let off1 = 8u32 + 40;
    let off2 = off1 + clean_m.len() as u32;
    for (off, len) in [(off1, clean_m.len() as u32), (off2, m_dirty.len() as u32)] {
        fat32.extend_from_slice(&[0u8; 8]);
        fat32.extend_from_slice(&off.to_be_bytes());
        fat32.extend_from_slice(&len.to_be_bytes());
        fat32.extend_from_slice(&0u32.to_be_bytes());
    }
    fat32.extend_from_slice(&clean_m);
    fat32.extend_from_slice(&m_dirty);
    let err_fat =
        audit_ffi_library_bytes("uni.dylib", &fat32, &CtorAuditPolicy::strict()).unwrap_err();
    assert!(err_fat.to_string().contains("__DATA_DIRTY"));

    let mut fat64 = Vec::new();
    fat64.extend_from_slice(&[0xCA, 0xFE, 0xBA, 0xBF]);
    fat64.extend_from_slice(&1u32.to_be_bytes());
    fat64.extend_from_slice(&[0u8; 8]);
    fat64.extend_from_slice(&40u64.to_be_bytes());
    fat64.extend_from_slice(&(clean_m.len() as u64).to_be_bytes());
    fat64.extend_from_slice(&[0u8; 8]);
    fat64.extend_from_slice(&clean_m);
    assert!(audit_ffi_library_bytes("u64.dylib", &fat64, &CtorAuditPolicy::strict()).is_ok());

    let mut fat_empty = vec![0xCA, 0xFE, 0xBA, 0xBE, 0, 0, 0, 0];
    assert!(audit_ffi_library_bytes("e.dylib", &fat_empty, &CtorAuditPolicy::strict()).is_err());
    fat_empty[7] = 1; // nfat=1 but truncated
    assert!(audit_ffi_library_bytes("e2.dylib", &fat_empty, &CtorAuditPolicy::strict()).is_err());

    // BSD/macOS extended ar member names (#1/<len>)
    let mut bsd_sym = b"__.SYMDEF SORTED\0\0\0\0".to_vec();
    bsd_sym.extend_from_slice(&[0u8; 8]);
    let mut bsd_obj = b"long_macos_member_name.o\0\0\0\0".to_vec();
    bsd_obj.extend_from_slice(&m_dirty);
    let bsd_ar = synth_ar(&[("#1/20", &bsd_sym), ("#1/28", &bsd_obj)]);
    let err_bsd =
        audit_ffi_library_bytes("mac.a", &bsd_ar, &CtorAuditPolicy::strict()).unwrap_err();
    assert!(err_bsd.to_string().contains("long_macos_member_name.o"));
    let bad_bsd = synth_ar(&[("#1/xyz", b"abc")]);
    assert!(audit_ffi_library_bytes("bad.a", &bad_bsd, &CtorAuditPolicy::strict()).is_err());

    // Overflowing ELF shdr offset fails closed without panic
    let mut ovf = synth_elf64(&[(".text", 1, &[0xC3])], &[]);
    ovf[40..48].copy_from_slice(&(u64::MAX - 8).to_le_bytes());
    assert!(audit_ffi_library_bytes("ovf.so", &ovf, &CtorAuditPolicy::strict()).is_err());
}

#[test]
fn ctor_audit_formats_invalid_magic_pe_strtab_overflow_and_bad_phdr() {
    let mut findings = Vec::new();
    assert!(super::formats::scan_macho64(&[0u8; 32], None, &mut findings).is_err());
    let mut pe = vec![0u8; 64];
    pe[0..2].copy_from_slice(&0x8664u16.to_le_bytes());
    pe[8..12].copy_from_slice(&1u32.to_le_bytes());
    pe[12..16].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(super::formats::scan_pe_coff(&pe, None, &mut findings).is_ok());
    assert!(
        super::formats::scan_elf64_phdrs(&[0u8; 64], 0, 16, 1, true, &[], None, &mut findings)
            .is_err()
    );
    assert!(
        super::formats::scan_elf64_phdrs(&[0u8; 64], 32, 56, 1, true, &[], None, &mut findings)
            .is_err()
    );
    let mut bad_dyn = vec![0u8; 64];
    bad_dyn[0..4].copy_from_slice(&2u32.to_le_bytes());
    bad_dyn[8..16].copy_from_slice(&128u64.to_le_bytes());
    bad_dyn[32..40].copy_from_slice(&32u64.to_le_bytes());
    assert!(
        super::formats::scan_elf64_phdrs(&bad_dyn, 0, 56, 1, true, &[], None, &mut findings)
            .is_err()
    );
    assert!(
        super::formats::scan_macho_fat(&[0xCA, 0xFE, 0xBA, 0xBE], None, &mut findings).is_err()
    );
}
