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
}
