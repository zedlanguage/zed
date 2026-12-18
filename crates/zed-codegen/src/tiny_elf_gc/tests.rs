//! Unit tests for `tiny_elf_gc` covering ELF64 section/symbol footprint auditing,
//! unused runtime symbol detection, budget enforcement, and linker GC flag hardening.

#![forbid(unsafe_code)]

use std::process::Command;

use object::write::{Object, Symbol, SymbolSection};
use object::{
    Architecture, BinaryFormat, Endianness, SectionKind, SymbolFlags, SymbolKind, SymbolScope,
};

use super::*;
use crate::LinkerKind;
use crate::static_syscall_elf::{
    MinimalStaticPlan, StaticElfArch, StaticWrite, emit_minimal_static_elf,
};

fn build_synthetic_elf_obj(
    extra_sections: &[(&str, SectionKind, &[u8])],
    symbols: &[(&str, bool)],
) -> Vec<u8> {
    let mut obj = Object::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
    let text_id = obj.add_section(Vec::new(), b".text".to_vec(), SectionKind::Text);
    obj.append_section_data(text_id, &[0xc3; 16], 16);
    let ro_id = obj.add_section(Vec::new(), b".rodata".to_vec(), SectionKind::ReadOnlyData);
    obj.append_section_data(ro_id, b"hello\0", 1);
    let data_id = obj.add_section(Vec::new(), b".data".to_vec(), SectionKind::Data);
    obj.append_section_data(data_id, &[1, 2, 3, 4], 4);
    for &(name, kind, payload) in extra_sections {
        let sid = obj.add_section(Vec::new(), name.as_bytes().to_vec(), kind);
        obj.append_section_data(sid, payload, 1);
    }
    for (idx, &(sym_name, is_undef)) in symbols.iter().enumerate() {
        let section = if is_undef {
            SymbolSection::Undefined
        } else {
            SymbolSection::Section(text_id)
        };
        obj.add_symbol(Symbol {
            name: sym_name.as_bytes().to_vec(),
            value: if is_undef { 0 } else { (idx as u64) * 2 },
            size: 2,
            kind: SymbolKind::Text,
            scope: SymbolScope::Linkage,
            weak: false,
            section,
            flags: SymbolFlags::None,
        });
    }
    obj.write().unwrap_or_default()
}

#[test]
fn linker_gc_profile_and_audit_flags_hardening() {
    let lld_prof = LinkerGcProfile::hardened(LinkerKind::Lld);
    let lld_flags = optimize_linker_flags(&lld_prof);
    let lld_refs: Vec<&str> = lld_flags.iter().map(String::as_str).collect();
    let audit = audit_linker_flags(&lld_refs, LinkerKind::Lld, true);
    assert!(audit.is_hardened(), "unexpected audit: {audit:?}");
    assert!(lld_refs.contains(&"-Wl,--icf=safe"));
    assert!(lld_refs.contains(&"-Wl,--gc-sections"));
    assert!(lld_refs.contains(&"-Wl,--as-needed"));
    assert!(lld_refs.contains(&"-Wl,--strip-all"));
    assert!(lld_refs.contains(&"-Wl,--build-id=none"));
    assert!(lld_refs.contains(&"-Wl,--no-eh-frame-hdr"));
    assert!(lld_refs.contains(&"-Wl,-z,noseparate-code"));

    let sys_prof = LinkerGcProfile::hardened(LinkerKind::SystemDriver);
    let sys_flags = optimize_linker_flags(&sys_prof);
    let sys_refs: Vec<&str> = sys_flags.iter().map(String::as_str).collect();
    assert!(!sys_refs.contains(&"-fuse-ld=lld"));
    assert!(audit_linker_flags(&sys_refs, LinkerKind::SystemDriver, true).is_hardened());

    let unstripped_audit = audit_linker_flags(
        &["-Wl,--gc-sections", "-Wl,--as-needed"],
        LinkerKind::SystemDriver,
        false,
    );
    assert!(unstripped_audit.is_hardened());

    let minimal_lld = LinkerGcProfile {
        linker: LinkerKind::Lld,
        strip_all: false,
        dead_strip: false,
        as_needed: false,
        icf_safe: false,
        drop_eh_frame_hdr: false,
        no_build_id: false,
        no_separate_code: false,
    };
    assert_eq!(optimize_linker_flags(&minimal_lld), vec!["-fuse-ld=lld"]);

    let minimal_sys = LinkerGcProfile {
        linker: LinkerKind::SystemDriver,
        ..minimal_lld
    };
    assert!(optimize_linker_flags(&minimal_sys).is_empty());

    let bad_args = [
        "-Wl,-rpath,/tmp",
        "-Wl,--rpath=/tmp",
        "-rdynamic",
        "-Wl,--export-dynamic",
        "-Wl,--no-gc-sections",
    ];
    let bad_audit = audit_linker_flags(&bad_args, LinkerKind::Lld, true);
    assert!(!bad_audit.is_hardened());
    assert_eq!(bad_audit.forbidden_found.len(), 5);
    assert!(!bad_audit.missing_required.is_empty());
}

#[test]
fn tier0_static_syscall_elf_passes_strict_budget() {
    let plan = MinimalStaticPlan {
        writes: vec![StaticWrite {
            fd: 1,
            bytes: b"hi\n".to_vec(),
        }],
        exit_code: 0,
    };
    let elf = emit_minimal_static_elf(&plan, StaticElfArch::X86_64);
    let budget = TinyElfBudget::for_tier(BinaryTier::Tier0StaticSyscall);
    let rep = verify_tiny_elf_budget(&elf, budget, Some(&[]));
    assert!(rep.is_ok(), "Tier-0 static ELF failed budget: {rep:?}");
    if let Ok(r) = rep {
        assert!(r.total_bytes < 4_096);
        assert!(!r.has_pt_interp);
        assert!(!r.has_pt_dynamic);
        assert!(r.is_clean_standalone());
        assert!(r.metadata_overhead_bytes() <= 64);
        assert_eq!(r.sections.eh_frame_bytes, 0);
    }
}

#[test]
fn section_breakdown_and_unused_rt_symbol_detection() {
    let bytes = build_synthetic_elf_obj(
        &[
            (".eh_frame", SectionKind::Metadata, &[0u8; 24]),
            (".debug_info", SectionKind::Debug, &[0u8; 12]),
            (".note.custom", SectionKind::Note, &[0u8; 8]),
        ],
        &[
            ("zed_rt_add", false),
            ("__zed_rt_unused_helper", false),
            ("zed_rt_undef_ext", true),
            ("rust_begin_unwind", false),
            ("zed_codegen_leak", false),
        ],
    );
    let rep = audit_tiny_elf_with_expected(&bytes, Some(&["zed_rt_add"]));
    assert!(rep.is_ok());
    let Ok(r) = rep else {
        return;
    };
    assert_eq!(r.sections.text_bytes, 16);
    assert_eq!(r.sections.rodata_bytes, 6);
    assert_eq!(r.sections.data_bytes, 4);
    assert_eq!(r.sections.eh_frame_bytes, 24);
    assert_eq!(r.sections.debug_bytes, 12);
    assert!(r.sections.strtab_bytes > 0);
    assert!(r.sections.symtab_bytes > 0);
    assert!(r.sections.other_bytes >= 8);
    assert!(!r.sections.largest_sections.is_empty());
    assert_eq!(
        r.defined_rt_symbols,
        vec!["__zed_rt_unused_helper", "zed_rt_add"]
    );
    assert_eq!(r.unused_rt_symbols, vec!["__zed_rt_unused_helper"]);
    assert_eq!(r.bloat_symbol_hits, vec!["rust_begin_unwind"]);
    assert_eq!(r.denylist_hits, vec!["zed_codegen_leak"]);
    assert!(!r.is_clean_standalone());
    assert!(r.metadata_overhead_bytes() >= 36);

    let unused_only = detect_unused_runtime_symbols(&bytes, &["zed_rt_add"]);
    assert_eq!(
        unused_only.ok(),
        Some(vec!["__zed_rt_unused_helper".to_owned()])
    );

    // Exercise every budget rejection branch deterministically.
    let mut b_size = TinyElfBudget::for_tier(BinaryTier::StandaloneDefault);
    b_size.max_total_bytes = 1;
    assert!(b_size.check(&r).is_err());

    let mut b_eh = TinyElfBudget::for_tier(BinaryTier::ScalarHelloWorld);
    b_eh.max_eh_frame_bytes = 4;
    assert!(b_eh.check(&r).is_err());

    let b_dbg = TinyElfBudget::for_tier(BinaryTier::CollectionProgram);
    assert!(b_dbg.check(&r).is_err());

    let mut clean_dbg = r.clone();
    clean_dbg.sections.debug_bytes = 0;
    clean_dbg.rpaths.push("/tmp/leak".to_owned());
    assert!(b_dbg.check(&clean_dbg).is_err());

    clean_dbg.rpaths.clear();
    assert!(b_dbg.check(&clean_dbg).is_err()); // denylist hit

    clean_dbg.denylist_hits.clear();
    clean_dbg.has_pt_dynamic = true;
    let mut b_static = TinyElfBudget::for_tier(BinaryTier::Tier0StaticSyscall);
    b_static.max_total_bytes = 1024 * 1024;
    b_static.max_eh_frame_bytes = 1024;
    assert!(b_static.check(&clean_dbg).is_err()); // forbid_dynamic

    clean_dbg.has_pt_dynamic = false;
    assert!(b_static.check(&clean_dbg).is_err()); // unused_rt_symbols cap

    clean_dbg.unused_rt_symbols.clear();
    assert!(b_static.check(&clean_dbg).is_ok());
}

#[test]
fn audit_real_cc_elf_and_malformed_inputs() {
    assert!(audit_tiny_elf(b"not-an-elf").is_err());
    assert_eq!(scan_elf64_phdr_flags(b"short"), (false, false));

    let mut fake_hdr = vec![0u8; 64];
    fake_hdr[0..5].copy_from_slice(b"\x7fELF\x02");
    fake_hdr[32..40].copy_from_slice(&64u64.to_le_bytes());
    fake_hdr[54..56].copy_from_slice(&2u16.to_le_bytes()); // phentsize < 4
    fake_hdr[56..58].copy_from_slice(&1u16.to_le_bytes());
    assert_eq!(scan_elf64_phdr_flags(&fake_hdr), (false, false));

    fake_hdr[54..56].copy_from_slice(&56u16.to_le_bytes()); // truncated phdr table
    assert_eq!(scan_elf64_phdr_flags(&fake_hdr), (false, false));

    // Compile a tiny C executable to verify real PT_INTERP / PT_DYNAMIC detection.
    let dir = std::env::temp_dir().join(format!("zed_tiny_elf_gc_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let src = dir.join("tiny.c");
    let bin = dir.join("tiny_bin");
    if std::fs::write(&src, "int main(void) { return 0; }\n").is_ok()
        && Command::new("cc")
            .arg(&src)
            .args(["-Wl,--gc-sections", "-Wl,--strip-all", "-o"])
            .arg(&bin)
            .status()
            .is_ok_and(|s| s.success())
        && let Ok(elf_bytes) = std::fs::read(&bin)
        && let Ok(rep) = audit_tiny_elf(&elf_bytes)
    {
        assert!(rep.has_pt_interp);
        assert!(rep.has_pt_dynamic);
        assert!(rep.is_clean_standalone());
        assert!(
            TinyElfBudget::for_tier(BinaryTier::ScalarHelloWorld)
                .check(&rep)
                .is_ok()
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}
