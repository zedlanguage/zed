//! Integration tests and negative controls for the Binary-Level FFI Static
//! Constructor/Destructor Ban across `zed-codegen` and `zed-driver`.

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;

use zed_codegen::ffi_call::{BinaryFormat, CtorAuditPolicy, audit_ffi_library_bytes};
use zed_driver::manifest_caps::{
    audit_foreign_native_bytes, audit_foreign_native_library, parse_manifest_ffi_ctor_waivers,
};
use zed_resolve::PackageManifest;

fn synth_elf64_with_section(name: &str, sh_type: u32, payload: &[u8]) -> Vec<u8> {
    let mut shstrtab = vec![0u8];
    let n_off = shstrtab.len() as u32;
    shstrtab.extend_from_slice(name.as_bytes());
    shstrtab.push(0);
    let s_off = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".shstrtab\0");

    let mut buf = vec![0u8; 64];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;

    let d_off = buf.len() as u64;
    buf.extend_from_slice(payload);
    let str_off = buf.len() as u64;
    buf.extend_from_slice(&shstrtab);
    let shoff = buf.len() as u64;

    buf.extend_from_slice(&[0u8; 64]);
    let mut sh1 = [0u8; 64];
    sh1[0..4].copy_from_slice(&n_off.to_le_bytes());
    sh1[4..8].copy_from_slice(&sh_type.to_le_bytes());
    sh1[24..32].copy_from_slice(&d_off.to_le_bytes());
    sh1[32..40].copy_from_slice(&(payload.len() as u64).to_le_bytes());
    buf.extend_from_slice(&sh1);

    let mut sh2 = [0u8; 64];
    sh2[0..4].copy_from_slice(&s_off.to_le_bytes());
    sh2[4..8].copy_from_slice(&3u32.to_le_bytes());
    sh2[24..32].copy_from_slice(&str_off.to_le_bytes());
    sh2[32..40].copy_from_slice(&(shstrtab.len() as u64).to_le_bytes());
    buf.extend_from_slice(&sh2);

    buf[40..48].copy_from_slice(&shoff.to_le_bytes());
    buf[58..60].copy_from_slice(&64u16.to_le_bytes());
    buf[60..62].copy_from_slice(&3u16.to_le_bytes());
    buf[62..64].copy_from_slice(&2u16.to_le_bytes());
    buf
}

fn synth_macho64_mod_init(sz: u64) -> Vec<u8> {
    let mut buf = vec![0u8; 32];
    buf[0..4].copy_from_slice(&[0xCF, 0xFA, 0xED, 0xFE]);
    buf[16..20].copy_from_slice(&1u32.to_le_bytes());
    buf[20..24].copy_from_slice(&152u32.to_le_bytes());
    let mut seg = vec![0u8; 72];
    seg[0..4].copy_from_slice(&0x19u32.to_le_bytes());
    seg[4..8].copy_from_slice(&152u32.to_le_bytes());
    seg[64..68].copy_from_slice(&1u32.to_le_bytes());
    buf.extend_from_slice(&seg);
    let mut sect = [0u8; 80];
    sect[0..15].copy_from_slice(b"__mod_init_func");
    sect[16..22].copy_from_slice(b"__DATA");
    sect[40..48].copy_from_slice(&sz.to_le_bytes());
    sect[64..68].copy_from_slice(&0x09u32.to_le_bytes());
    buf.extend_from_slice(&sect);
    buf
}

fn synth_coff_crt_xcu(sz: u32) -> Vec<u8> {
    let mut buf = vec![0u8; 20];
    buf[0..2].copy_from_slice(&0x8664u16.to_le_bytes());
    buf[2..4].copy_from_slice(&1u16.to_le_bytes());
    let mut sh = [0u8; 40];
    sh[0..8].copy_from_slice(b".CRT$XCU");
    sh[8..12].copy_from_slice(&sz.to_le_bytes());
    sh[16..20].copy_from_slice(&sz.to_le_bytes());
    buf.extend_from_slice(&sh);
    buf
}

#[test]
fn driver_ffi_ctor_ban_rejects_elf_macho_pe_and_honors_isolate_and_manifest_waiver()
-> Result<(), Box<dyn std::error::Error>> {
    let elf_bad = synth_elf64_with_section(".init_array", 14, &[0u8; 8]);
    let macho_bad = synth_macho64_mod_init(8);
    let coff_bad = synth_coff_crt_xcu(8);

    // Rejected fail-closed by default.
    assert!(audit_foreign_native_bytes("libfoo.so", &elf_bad, false, None).is_err());
    assert!(audit_foreign_native_bytes("libfoo.dylib", &macho_bad, false, None).is_err());
    assert!(audit_foreign_native_bytes("foo.obj", &coff_bad, false, None).is_err());

    // Allowed when `isolate: true`.
    let r_iso = audit_foreign_native_bytes("libfoo.so", &elf_bad, true, None)?;
    assert!(r_iso.waived && r_iso.format == BinaryFormat::Elf64);

    // Allowed when explicitly waived in `zed.manifest` options.
    let manifest = PackageManifest {
        options: vec!["waive_ffi_ctors=libfoo.dylib".to_owned()],
        ..PackageManifest::default()
    };
    assert!(parse_manifest_ffi_ctor_waivers(&manifest.options).contains("libfoo.dylib"));
    let r_waived = audit_foreign_native_bytes("libfoo.dylib", &macho_bad, false, Some(&manifest))?;
    assert!(r_waived.waived && r_waived.format == BinaryFormat::MachO64);

    // Non-waived library still rejected under the same manifest.
    assert!(audit_foreign_native_bytes("libother.so", &elf_bad, false, Some(&manifest)).is_err());

    // Clean binaries with empty/absent ctor sections pass strictly.
    let elf_clean = synth_elf64_with_section(".init_array", 14, &[]);
    let macho_clean = synth_macho64_mod_init(0);
    let coff_clean = synth_coff_crt_xcu(0);
    assert!(!audit_ffi_library_bytes("ok.so", &elf_clean, &CtorAuditPolicy::strict())?.waived);
    assert!(!audit_ffi_library_bytes("ok.dylib", &macho_clean, &CtorAuditPolicy::strict())?.waived);
    assert!(!audit_ffi_library_bytes("ok.obj", &coff_clean, &CtorAuditPolicy::strict())?.waived);

    // On-disk path audit round-trip.
    let tmp: PathBuf = std::env::temp_dir().join("zed_driver_ctor_ban_test.o");
    fs::write(&tmp, &elf_bad)?;
    assert!(audit_foreign_native_library(&tmp, false, None).is_err());
    assert!(audit_foreign_native_library(&tmp, true, None)?.waived);
    let _ = fs::remove_file(&tmp);
    Ok(())
}
