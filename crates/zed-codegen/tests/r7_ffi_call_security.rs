//! Sealed Object Boundary, ELF64 `DT_NEEDED` transitive closure, cryptographic
//! native-bundle lockfile, and `.note.zed.native` verification suite
//! (`R7-03a/foreign-call`, `design/05-04 §1.4`, `design/05-06 §§9.1(4), 10.1`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use object::write::{Object as WriteObject, StandardSegment, Symbol as WriteSymbol, SymbolSection};
use object::{
    Architecture, BinaryFormat, Endianness, SectionFlags, SectionKind, SymbolFlags, SymbolKind,
    SymbolScope, elf,
};
use zed_codegen::ffi_call::{
    FfiCallError, NATIVE_NOTE_SECTION, NativeAuditMode, NativeBundleLock, NativeLibraryArtifact,
    NativeNotePayload, NativePinEntry, ObjectSymbolRecord, SealedBoundaryPolicy, SymbolBinding,
    SymbolVisibility, audit_dt_needed_closure, audit_link_plan_paths, audit_sealed_elf_bytes,
    audit_sealed_object_symbols, build_native_note_elf_object, decode_native_note,
    encode_native_note, extract_and_verify_native_note, extract_elf_dt_needed, extract_elf_rpaths,
    format_native_bundle_lock, hash_native_bytes, is_system_libc, parse_native_bundle_lock,
};
use zed_hash::Digest;

/// Builds a minimal valid little-endian ELF64 shared object carrying `SHT_DYNAMIC`
/// with `DT_NEEDED` and optional `DT_RUNPATH` entries.
fn build_minimal_elf64_dynamic(needed: &[&str], runpath: Option<&str>) -> Vec<u8> {
    let mut dynstr = vec![0u8];
    let mut needed_offsets = Vec::with_capacity(needed.len());
    for s in needed {
        needed_offsets.push(dynstr.len() as u64);
        dynstr.extend_from_slice(s.as_bytes());
        dynstr.push(0);
    }
    let runpath_off = runpath.map(|rp| {
        let off = dynstr.len() as u64;
        dynstr.extend_from_slice(rp.as_bytes());
        dynstr.push(0);
        off
    });

    let mut dyn_bytes = Vec::new();
    for off in needed_offsets {
        dyn_bytes.extend_from_slice(&elf::DT_NEEDED.0.to_le_bytes());
        dyn_bytes.extend_from_slice(&off.to_le_bytes());
    }
    if let Some(off) = runpath_off {
        dyn_bytes.extend_from_slice(&elf::DT_RUNPATH.0.to_le_bytes());
        dyn_bytes.extend_from_slice(&off.to_le_bytes());
    }
    dyn_bytes.extend_from_slice(&elf::DT_NULL.0.to_le_bytes());
    dyn_bytes.extend_from_slice(&0u64.to_le_bytes());

    let mut shstrtab = vec![0u8];
    let sh_dynstr_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".dynstr\0");
    let sh_dynamic_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".dynamic\0");
    let sh_shstrtab_name = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".shstrtab\0");

    let mut img = vec![0u8; 64];
    let dynstr_off = img.len() as u64;
    img.extend_from_slice(&dynstr);
    while img.len() % 8 != 0 {
        img.push(0);
    }
    let dynamic_off = img.len() as u64;
    img.extend_from_slice(&dyn_bytes);
    let shstrtab_off = img.len() as u64;
    img.extend_from_slice(&shstrtab);
    while img.len() % 8 != 0 {
        img.push(0);
    }
    let shoff = img.len() as u64;

    img[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    img[4] = elf::ELFCLASS64.0;
    img[5] = elf::ELFDATA2LSB.0;
    img[6] = elf::EV_CURRENT.0;
    img[16..18].copy_from_slice(&elf::ET_DYN.0.to_le_bytes());
    img[18..20].copy_from_slice(&elf::EM_X86_64.0.to_le_bytes());
    img[20..24].copy_from_slice(&u32::from(elf::EV_CURRENT.0).to_le_bytes());
    img[40..48].copy_from_slice(&shoff.to_le_bytes());
    img[52..54].copy_from_slice(&64u16.to_le_bytes());
    img[58..60].copy_from_slice(&64u16.to_le_bytes());
    img[60..62].copy_from_slice(&4u16.to_le_bytes());
    img[62..64].copy_from_slice(&3u16.to_le_bytes());

    img.extend_from_slice(&[0u8; 64]);
    push_shdr64(
        &mut img,
        Shdr64Spec {
            name: sh_dynstr_name,
            kind: elf::SHT_STRTAB.0,
            flags: elf::SHF_ALLOC.0,
            offset: dynstr_off,
            size: dynstr.len() as u64,
            link: 0,
            align: 1,
            entsize: 0,
        },
    );
    push_shdr64(
        &mut img,
        Shdr64Spec {
            name: sh_dynamic_name,
            kind: elf::SHT_DYNAMIC.0,
            flags: elf::SHF_ALLOC.0,
            offset: dynamic_off,
            size: dyn_bytes.len() as u64,
            link: 1,
            align: 8,
            entsize: 16,
        },
    );
    push_shdr64(
        &mut img,
        Shdr64Spec {
            name: sh_shstrtab_name,
            kind: elf::SHT_STRTAB.0,
            flags: 0,
            offset: shstrtab_off,
            size: shstrtab.len() as u64,
            link: 0,
            align: 1,
            entsize: 0,
        },
    );
    img
}

struct Shdr64Spec {
    name: u32,
    kind: u32,
    flags: u64,
    offset: u64,
    size: u64,
    link: u32,
    align: u64,
    entsize: u64,
}

fn push_shdr64(img: &mut Vec<u8>, s: Shdr64Spec) {
    img.extend_from_slice(&s.name.to_le_bytes());
    img.extend_from_slice(&s.kind.to_le_bytes());
    img.extend_from_slice(&s.flags.to_le_bytes());
    img.extend_from_slice(&0u64.to_le_bytes());
    img.extend_from_slice(&s.offset.to_le_bytes());
    img.extend_from_slice(&s.size.to_le_bytes());
    img.extend_from_slice(&s.link.to_le_bytes());
    img.extend_from_slice(&0u32.to_le_bytes());
    img.extend_from_slice(&s.align.to_le_bytes());
    img.extend_from_slice(&s.entsize.to_le_bytes());
}

fn push_phdr64(img: &mut Vec<u8>, kind: u32, offset: u64, vaddr: u64, filesz: u64) {
    img.extend_from_slice(&kind.to_le_bytes());
    img.extend_from_slice(&elf::PF_R.0.to_le_bytes());
    img.extend_from_slice(&offset.to_le_bytes());
    img.extend_from_slice(&vaddr.to_le_bytes());
    img.extend_from_slice(&vaddr.to_le_bytes());
    img.extend_from_slice(&filesz.to_le_bytes());
    img.extend_from_slice(&filesz.to_le_bytes());
    img.extend_from_slice(&8u64.to_le_bytes());
}

/// Builds a stripped-section (`e_shnum == 0`) ELF64 binary with `PT_LOAD` + `PT_DYNAMIC`.
fn build_stripped_elf64_pt_dynamic(
    needed: &[&str],
    runpath: Option<&str>,
    base_vaddr: u64,
    include_strtab: bool,
    strsz_override: Option<u64>,
) -> Vec<u8> {
    let mut dynstr = vec![0u8];
    let mut needed_offs = Vec::with_capacity(needed.len());
    for s in needed {
        needed_offs.push(dynstr.len() as u64);
        dynstr.extend_from_slice(s.as_bytes());
        dynstr.push(0);
    }
    let runpath_off = runpath.map(|rp| {
        let off = dynstr.len() as u64;
        dynstr.extend_from_slice(rp.as_bytes());
        dynstr.push(0);
        off
    });
    let dynstr_off = 64u64 + 2 * 56;
    let mut padded_dynstr = dynstr.clone();
    while (dynstr_off as usize + padded_dynstr.len()) % 8 != 0 {
        padded_dynstr.push(0);
    }
    let dyn_off = dynstr_off + padded_dynstr.len() as u64;

    let mut dyn_bytes = Vec::new();
    if include_strtab {
        dyn_bytes.extend_from_slice(&elf::DT_STRTAB.0.to_le_bytes());
        dyn_bytes.extend_from_slice(&(base_vaddr + dynstr_off).to_le_bytes());
    }
    if let Some(sz) = strsz_override {
        dyn_bytes.extend_from_slice(&elf::DT_STRSZ.0.to_le_bytes());
        dyn_bytes.extend_from_slice(&sz.to_le_bytes());
    }
    for off in needed_offs {
        dyn_bytes.extend_from_slice(&elf::DT_NEEDED.0.to_le_bytes());
        dyn_bytes.extend_from_slice(&off.to_le_bytes());
    }
    if let Some(off) = runpath_off {
        dyn_bytes.extend_from_slice(&elf::DT_RUNPATH.0.to_le_bytes());
        dyn_bytes.extend_from_slice(&off.to_le_bytes());
    }
    dyn_bytes.extend_from_slice(&elf::DT_NULL.0.to_le_bytes());
    dyn_bytes.extend_from_slice(&0u64.to_le_bytes());

    let total_len = dyn_off + dyn_bytes.len() as u64;
    let mut img = vec![0u8; 64];
    img[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    img[4] = elf::ELFCLASS64.0;
    img[5] = elf::ELFDATA2LSB.0;
    img[6] = elf::EV_CURRENT.0;
    img[16..18].copy_from_slice(&elf::ET_DYN.0.to_le_bytes());
    img[18..20].copy_from_slice(&elf::EM_X86_64.0.to_le_bytes());
    img[20..24].copy_from_slice(&u32::from(elf::EV_CURRENT.0).to_le_bytes());
    img[32..40].copy_from_slice(&64u64.to_le_bytes());
    img[52..54].copy_from_slice(&64u16.to_le_bytes());
    img[54..56].copy_from_slice(&56u16.to_le_bytes());
    img[56..58].copy_from_slice(&2u16.to_le_bytes());
    push_phdr64(&mut img, elf::PT_LOAD.0, 0, base_vaddr, total_len);
    push_phdr64(
        &mut img,
        elf::PT_DYNAMIC.0,
        dyn_off,
        base_vaddr + dyn_off,
        dyn_bytes.len() as u64,
    );
    img.extend_from_slice(&padded_dynstr);
    img.extend_from_slice(&dyn_bytes);
    img
}

#[test]
fn sealed_object_boundary_on_real_elf_and_link_paths() -> Result<(), Box<dyn Error>> {
    let mut obj = WriteObject::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
    let text = obj.section_id(object::write::StandardSection::Text);
    obj.append_section_data(text, &[0xC3; 16], 16);

    for (name, val, sz, scope, section) in [
        (
            &b"my_c_api"[..],
            0,
            1,
            SymbolScope::Dynamic,
            SymbolSection::Section(text),
        ),
        (
            &b"zed_rt_alloc_bytes"[..],
            1,
            1,
            SymbolScope::Compilation,
            SymbolSection::Section(text),
        ),
        (
            &b"sqlite3_open"[..],
            0,
            0,
            SymbolScope::Dynamic,
            SymbolSection::Undefined,
        ),
        (
            &b"malloc"[..],
            0,
            0,
            SymbolScope::Dynamic,
            SymbolSection::Undefined,
        ),
    ] {
        obj.add_symbol(WriteSymbol {
            name: name.to_vec(),
            value: val,
            size: sz,
            kind: SymbolKind::Text,
            scope,
            weak: false,
            section,
            flags: SymbolFlags::None,
        });
    }
    let elf_bytes = obj.write()?;

    let policy = SealedBoundaryPolicy::with_standard_os_abi(
        ["my_c_api".to_owned()],
        ["sqlite3_open".to_owned()],
    );
    let rep = audit_sealed_elf_bytes(&elf_bytes, &policy)?;
    assert_eq!(rep.verified_exports, vec!["my_c_api".to_owned()]);
    assert_eq!(
        rep.verified_imports,
        vec!["malloc".to_owned(), "sqlite3_open".to_owned()]
    );
    assert!(rep.localized_internal_count >= 1);
    assert_ne!(rep.digest, Digest::ZERO);

    use SymbolBinding as B;
    use SymbolVisibility as V;
    let base_sym = ObjectSymbolRecord {
        name: "my_c_api".to_owned(),
        binding: B::Global,
        visibility: V::Default,
        is_defined: true,
    };
    let with = |n: &str, binding, visibility, is_defined| {
        vec![
            base_sym.clone(),
            ObjectSymbolRecord {
                name: n.to_owned(),
                binding,
                visibility,
                is_defined,
            },
        ]
    };
    assert_eq!(
        [
            B::Local.tag(),
            B::Global.tag(),
            B::Weak.tag(),
            B::Other(10).tag()
        ],
        [1, 2, 3, 4]
    );
    assert_eq!(
        [
            V::Default.tag(),
            V::Internal.tag(),
            V::Hidden.tag(),
            V::Protected.tag()
        ],
        [0, 1, 2, 3]
    );

    // Unlocalized global `zed_rt_*` (defined & undefined), hidden global, unexpected/missing export.
    let err = |syms: &[ObjectSymbolRecord], pol: &SealedBoundaryPolicy| {
        audit_sealed_object_symbols(syms, pol)
    };
    assert!(matches!(
        err(
            &with("zed_rt_heap_new", B::Global, V::Hidden, true),
            &policy
        ),
        Err(FfiCallError::UnlocalizedRuntimeSymbol { .. })
    ));
    assert!(matches!(
        err(&with("zed_aot_run", B::Global, V::Default, false), &policy),
        Err(FfiCallError::UnlocalizedRuntimeSymbol { .. })
    ));
    assert!(matches!(
        err(
            &with("internal_helper", B::Global, V::Hidden, true),
            &policy
        ),
        Err(FfiCallError::InsufficientLocalization { .. })
    ));
    assert!(matches!(
        err(&with("leaked_global", B::Global, V::Default, true), &policy),
        Err(FfiCallError::UnexpectedGlobalExport { .. })
    ));
    assert!(matches!(
        err(&[], &policy),
        Err(FfiCallError::MissingRequiredExport { .. })
    ));

    // Weak symbol override & non-standard binding rejected; undefined allowlist permitted;
    // defined `STB_WEAK` ALWAYS rejected even if allowlisted; weak `zed_rt_*` ALWAYS rejected (P0-3).
    let weak_undef = with("__cxa_finalize", B::Weak, V::Default, false);
    assert!(matches!(
        err(&weak_undef, &policy),
        Err(FfiCallError::WeakSymbolOverride { .. })
    ));
    let mut allow_weak = policy.clone();
    allow_weak
        .allowed_weak_os_symbols
        .insert("__cxa_finalize".to_owned());
    let weak_ok = audit_sealed_object_symbols(&weak_undef, &allow_weak)?;
    assert!(
        weak_ok
            .verified_imports
            .contains(&"__cxa_finalize".to_owned())
    );
    assert!(matches!(
        err(&with("__cxa_finalize", B::Weak, V::Default, true), &allow_weak),
        Err(FfiCallError::WeakSymbolOverride { ref symbol }) if symbol == "__cxa_finalize"
    ));
    let mut allow_rt_weak = allow_weak.clone();
    allow_rt_weak
        .allowed_weak_os_symbols
        .insert("zed_rt_alloc".to_owned());
    assert!(matches!(
        err(&with("zed_rt_alloc", B::Weak, V::Default, false), &allow_rt_weak),
        Err(FfiCallError::UnlocalizedRuntimeSymbol { ref symbol }) if symbol == "zed_rt_alloc"
    ));
    assert!(matches!(
        err(&with("os_sym", B::Other(13), V::Protected, true), &policy),
        Err(FfiCallError::WeakSymbolOverride { .. })
    ));
    assert!(matches!(
        err(
            &with("secret_backdoor", B::Global, V::Default, false),
            &policy
        ),
        Err(FfiCallError::UndeclaredImportSymbol { .. })
    ));
    assert!(matches!(
        err(
            &with("cranelift_codegen_internal", B::Local, V::Default, true),
            &policy
        ),
        Err(FfiCallError::CompilerSymbolLeak { .. })
    ));

    // Real ELF with leaked host `DT_RUNPATH` (including `$ORIGIN` boundary/Windows drive bypasses) rejected.
    let empty_policy = SealedBoundaryPolicy::default();
    for bad_rp in [
        "/tmp/staging/lib",
        "$ORIGIN_FAKE",
        "$ORIGIN:/home/alice/secret",
        "$ORIGIN/../../etc",
        "$ORIGIN/sub\\dir",
        "C:\\Users\\alice",
        "$ORIGIN:C:\\Users\\alice",
        "",
    ] {
        let bad_rpath_elf = build_minimal_elf64_dynamic(&["libc.so.6"], Some(bad_rp));
        assert!(
            matches!(
                audit_sealed_elf_bytes(&bad_rpath_elf, &empty_policy),
                Err(FfiCallError::HostPathLeak { .. })
            ),
            "expected HostPathLeak for DT_RUNPATH={bad_rp:?}"
        );
    }
    assert!(matches!(
        audit_sealed_elf_bytes(b"not-an-elf", &empty_policy),
        Err(FfiCallError::ElfFormat(_))
    ));
    // P0-3: corrupt non-UTF-8 ELF symbol name fails closed with `ElfFormat`.
    let mut bad_sym_elf = elf_bytes.clone();
    if let Some(pos) = bad_sym_elf.windows(8).position(|w| w == b"my_c_api") {
        bad_sym_elf[pos] = 0xFF;
    }
    assert!(matches!(
        zed_codegen::ffi_call::extract_elf_symbol_records(&bad_sym_elf),
        Err(FfiCallError::ElfFormat(_))
    ));

    // Cover ELF STB_WEAK + STV_HIDDEN/STV_INTERNAL/STV_PROTECTED + non-ELF Mach-O symbol extraction.
    let mut vis_obj = WriteObject::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
    let vis_text = vis_obj.section_id(object::write::StandardSection::Text);
    vis_obj.append_section_data(vis_text, &[0xC3; 8], 16);
    for (name, weak, other_vis) in [
        (&b"weak_fn"[..], true, elf::STV_DEFAULT),
        (&b"hid_fn"[..], false, elf::STV_HIDDEN),
        (&b"int_fn"[..], false, elf::STV_INTERNAL),
        (&b"prot_fn"[..], false, elf::STV_PROTECTED),
    ] {
        let bind = if weak { elf::STB_WEAK } else { elf::STB_GLOBAL };
        vis_obj.add_symbol(WriteSymbol {
            name: name.to_vec(),
            value: 0,
            size: 1,
            kind: SymbolKind::Text,
            scope: SymbolScope::Dynamic,
            weak,
            section: SymbolSection::Section(vis_text),
            flags: SymbolFlags::Elf {
                st_info: elf::SymbolInfo::new(bind, elf::STT_FUNC),
                st_other: elf::SymbolOther(other_vis.0),
            },
        });
    }
    let vis_bytes = vis_obj.write()?;
    let vis_recs = zed_codegen::ffi_call::extract_elf_symbol_records(&vis_bytes)?;
    assert!(
        vis_recs
            .iter()
            .any(|r| r.name == "weak_fn" && r.binding == SymbolBinding::Weak)
    );
    assert!(
        vis_recs
            .iter()
            .any(|r| r.name == "hid_fn" && r.visibility == SymbolVisibility::Hidden)
    );
    assert!(
        vis_recs
            .iter()
            .any(|r| r.name == "int_fn" && r.visibility == SymbolVisibility::Internal)
    );
    assert!(
        vis_recs
            .iter()
            .any(|r| r.name == "prot_fn" && r.visibility == SymbolVisibility::Protected)
    );

    let mut macho = WriteObject::new(
        BinaryFormat::MachO,
        Architecture::Aarch64,
        Endianness::Little,
    );
    let m_text = macho.section_id(object::write::StandardSection::Text);
    macho.append_section_data(m_text, &[0u8; 8], 4);
    for (name, scope, weak) in [
        (&b"_glob_sym"[..], SymbolScope::Dynamic, false),
        (&b"_loc_sym"[..], SymbolScope::Compilation, false),
        (&b"_weak_sym"[..], SymbolScope::Dynamic, true),
    ] {
        macho.add_symbol(WriteSymbol {
            name: name.to_vec(),
            value: 0,
            size: 4,
            kind: SymbolKind::Text,
            scope,
            weak,
            section: SymbolSection::Section(m_text),
            flags: SymbolFlags::None,
        });
    }
    let macho_bytes = macho.write()?;
    let macho_recs = zed_codegen::ffi_call::extract_elf_symbol_records(&macho_bytes)?;
    assert!(
        macho_recs
            .iter()
            .any(|r| r.binding == SymbolBinding::Global)
    );
    assert!(macho_recs.iter().any(|r| r.binding == SymbolBinding::Local));
    assert!(macho_recs.iter().any(|r| r.binding == SymbolBinding::Weak));

    // Also cover `extract_elf_dt_needed` on ELF32, non-ELF Mach-O, corrupt bytes, and non-UTF-8 `.dynstr`.
    let elf32_obj = WriteObject::new(BinaryFormat::Elf, Architecture::I386, Endianness::Little);
    assert!(extract_elf_dt_needed(&elf32_obj.write()?)?.is_empty());
    assert!(matches!(
        extract_elf_dt_needed(&macho_bytes),
        Err(FfiCallError::ElfFormat(_))
    ));
    assert!(matches!(
        extract_elf_dt_needed(b"not-elf"),
        Err(FfiCallError::ElfFormat(_))
    ));
    let mut bad_utf8_elf = build_minimal_elf64_dynamic(&["libbad.so"], None);
    if let Some(pos) = bad_utf8_elf.windows(9).position(|w| w == b"libbad.so") {
        bad_utf8_elf[pos] = 0xFF;
    }
    assert!(matches!(
        extract_elf_dt_needed(&bad_utf8_elf),
        Err(FfiCallError::ElfFormat(_))
    ));

    // Host-path leak audit on linker command arguments (clean + all P0-3 bypass vectors).
    let to_args = |xs: &[&str]| -> Vec<String> { xs.iter().map(|s| (*s).to_owned()).collect() };
    audit_link_plan_paths(&to_args(&[
        "-fuse-ld=lld",
        "-Wl,--gc-sections",
        "-Wl,-rpath,$ORIGIN/lib",
        "-Wl,-rpath=${ORIGIN}",
        "-Xlinker",
        "-rpath",
        "-Xlinker",
        "$ORIGIN",
        "-L/usr/lib",
        "-L/lib64",
        "-B/usr/lib64/gcc",
        "build/unit.o",
    ]))?;
    let bad_arg_cases: &[&[&str]] = &[
        &["-L", "/tmp/build"],
        &["-L"],
        &["-L", ""],
        &["-L/Users/alice/libs"],
        &["-L/lib_evil/x"],
        &["-L/lib/../home/alice"],
        &["-L/usr/lib/../../tmp/build"],
        &["-B/home/alice"],
        &["--library-path=/home/alice"],
        &["--sysroot=/opt/custom-sysroot"],
        &["-rpath", "$ORIGIN:/home/alice"],
        &["-rpath=/home/alice"],
        &["-Wl,-rpath,$ORIGIN:/home/alice/secret"],
        &["-Wl,-rpath=$ORIGIN:/tmp/x"],
        &["-Wl,--rpath=/home/alice"],
        &["-Wl,-R,/home/alice"],
        &["-Wl,-R/home/alice"],
        &["-Wl,-rpath-link=/tmp/x"],
        &["-Wl,-L/home/alice"],
        &["-Wl,--sysroot=/home/alice"],
        &["-Wl,--dynamic-linker=/opt/ld.so"],
        &["-Wl,-rpath,$ORIGIN/../lib"],
        &["-Wl,-rpath,$ORIGIN_FAKE"],
        &["-Wl,-rpath"],
        &["-Wl,,--gc-sections"],
        &["-Xlinker", "-rpath", "-Xlinker", "/home/alice"],
        &["C:\\dev\\libs\\foo.a"],
    ];
    for case in bad_arg_cases {
        assert!(
            matches!(
                audit_link_plan_paths(&to_args(case)),
                Err(FfiCallError::HostPathLeak { .. })
            ),
            "expected HostPathLeak for {case:?}"
        );
    }
    Ok(())
}

#[test]
fn native_bundle_lock_dt_needed_closure_and_elf_note_roundtrip() -> Result<(), Box<dyn Error>> {
    // Real ELF64 transitive `DT_NEEDED` diamond + cycle:
    // `libapp.so` -> `libmid.so`, `libc.so.6`
    // `libmid.so` -> `libleaf.so`, `libapp.so` (cycle!)
    // `libleaf.so` -> `libm.so.6`
    let app_elf = build_minimal_elf64_dynamic(&["libmid.so", "libc.so.6"], Some("$ORIGIN"));
    let mid_elf = build_minimal_elf64_dynamic(&["libleaf.so", "libapp.so"], None);
    let leaf_elf = build_minimal_elf64_dynamic(&["libm.so.6"], None);

    assert_eq!(
        extract_elf_dt_needed(&app_elf)?,
        vec!["libmid.so".to_owned(), "libc.so.6".to_owned()]
    );
    assert_eq!(extract_elf_rpaths(&app_elf)?, vec!["$ORIGIN".to_owned()]);
    assert!(is_system_libc("libc.so.6"));
    assert!(!is_system_libc("libmid.so"));

    let d_app = hash_native_bytes(&app_elf);
    let d_mid = hash_native_bytes(&mid_elf);
    let d_leaf = hash_native_bytes(&leaf_elf);

    let pins_text = format!(
        "# Mixed zed.pins lockfile\n\
         unit {d_app} app.main\n\n\
         native x86_64-linux libapp.so {}\n\
         native x86_64-linux libmid.so {}\n\
         native x86_64-linux libleaf.so {}\n",
        d_app.to_hex(),
        d_mid.to_hex(),
        d_leaf.to_hex(),
    );
    let lock = parse_native_bundle_lock(&pins_text)?;
    assert_eq!(lock.len(), 3);
    assert!(!lock.is_empty());
    assert_eq!(lock.entries().len(), 3);
    assert_eq!(lock.get("x86_64-linux", "libmid.so"), Some(d_mid));
    assert_eq!(
        parse_native_bundle_lock(&format_native_bundle_lock(&lock))?,
        lock
    );

    let mut artifacts = BTreeMap::new();
    artifacts.insert(
        "libapp.so".to_owned(),
        NativeLibraryArtifact::from_elf("libapp.so", app_elf),
    );
    artifacts.insert(
        "libmid.so".to_owned(),
        NativeLibraryArtifact::from_elf("libmid.so", mid_elf.clone()),
    );
    artifacts.insert(
        "libleaf.so".to_owned(),
        NativeLibraryArtifact::from_elf("libleaf.so", leaf_elf),
    );

    // Strict transitive closure audit succeeds and handles the cycle cleanly.
    let report = audit_dt_needed_closure(
        "x86_64-linux",
        &["libapp.so".to_owned(), "libapp.so".to_owned()],
        &artifacts,
        &lock,
        NativeAuditMode::Strict,
        true,
    )?;
    assert_eq!(report.entries.len(), 5);
    assert_ne!(report.closure_digest, Digest::ZERO);

    // Embed 32-byte closure digest in real ELF `.note.zed.native` section and verify.
    let note_payload = NativeNotePayload::new(report.closure_digest, true);
    assert!(note_payload.is_strict());
    let note_obj =
        build_native_note_elf_object(Architecture::X86_64, Endianness::Little, note_payload)?;
    let verified = extract_and_verify_native_note(&note_obj, report.closure_digest)?;
    assert_eq!(verified, note_payload);

    let be_payload = NativeNotePayload::new(report.closure_digest, false);
    assert!(!be_payload.is_strict());
    let be_bytes = encode_native_note(be_payload, Endianness::Big);
    assert_eq!(decode_native_note(&be_bytes, Endianness::Big)?, be_payload);

    // Negative note checks: wrong digest, writable/executable/non-ALLOC/wrong-sh_type, non-ELF, reserved flags.
    let note_obj32 =
        build_native_note_elf_object(Architecture::I386, Endianness::Little, note_payload)?;
    assert_eq!(
        extract_and_verify_native_note(&note_obj32, report.closure_digest)?,
        note_payload
    );
    let macho_non_elf = WriteObject::new(
        BinaryFormat::MachO,
        Architecture::Aarch64,
        Endianness::Little,
    )
    .write()?;
    assert!(matches!(
        extract_and_verify_native_note(&macho_non_elf, report.closure_digest),
        Err(FfiCallError::InvalidNativeNote(_))
    ));
    assert!(matches!(
        extract_and_verify_native_note(&note_obj, Digest::ZERO),
        Err(FfiCallError::InvalidNativeNote(_))
    ));
    assert!(matches!(
        extract_and_verify_native_note(&mid_elf, report.closure_digest),
        Err(FfiCallError::InvalidNativeNote(_))
    ));
    assert!(matches!(
        extract_and_verify_native_note(b"junk", report.closure_digest),
        Err(FfiCallError::ElfFormat(_))
    ));
    for (bad_type, bad_flags) in [
        (elf::SHT_PROGBITS, elf::SHF_ALLOC),
        (elf::SHT_NOTE, elf::SectionFlags(0)),
        (
            elf::SHT_NOTE,
            elf::SectionFlags(elf::SHF_ALLOC.0 | elf::SHF_WRITE.0),
        ),
        (
            elf::SHT_NOTE,
            elf::SectionFlags(elf::SHF_ALLOC.0 | elf::SHF_EXECINSTR.0),
        ),
    ] {
        let mut bad_obj =
            WriteObject::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
        let seg = bad_obj.segment_name(StandardSegment::Data).to_vec();
        let sec = bad_obj.add_section(
            seg,
            NATIVE_NOTE_SECTION.as_bytes().to_vec(),
            SectionKind::Note,
        );
        bad_obj.section_mut(sec).flags = SectionFlags::Elf {
            sh_type: bad_type,
            sh_flags: bad_flags,
        };
        bad_obj.append_section_data(
            sec,
            &encode_native_note(note_payload, Endianness::Little),
            4,
        );
        let raw = bad_obj.write()?;
        assert!(matches!(
            extract_and_verify_native_note(&raw, report.closure_digest),
            Err(FfiCallError::InvalidNativeNote(_))
        ));
    }

    let valid_le = encode_native_note(note_payload, Endianness::Little);
    assert!(decode_native_note(&valid_le[..10], Endianness::Little).is_err());
    for &(off, byte) in &[
        (0, 9),
        (4, 9),
        (8, 0),
        (12, b'X'),
        (16, b'X'),
        (20, 99),
        (22, 0x02),
    ] {
        let mut mutated = valid_le.clone();
        mutated[off] = byte;
        assert!(
            matches!(
                decode_native_note(&mutated, Endianness::Little),
                Err(FfiCallError::InvalidNativeNote(_))
            ),
            "expected InvalidNativeNote for byte mutation at {off}"
        );
    }

    // Strict mode rejects unpinned transitive `libleaf.so`; Default allows unpinned but still catches tampered pins.
    let mut partial_lock = NativeBundleLock::new();
    partial_lock.insert(NativePinEntry {
        target: "x86_64-linux".to_owned(),
        library: "libapp.so".to_owned(),
        digest: d_app,
    })?;
    partial_lock.insert(NativePinEntry {
        target: "x86_64-linux".to_owned(),
        library: "libmid.so".to_owned(),
        digest: d_mid,
    })?;
    assert!(matches!(
        audit_dt_needed_closure(
            "x86_64-linux",
            &["libapp.so".to_owned()],
            &artifacts,
            &partial_lock,
            NativeAuditMode::Strict,
            true,
        ),
        Err(FfiCallError::UnpinnedNativeLibrary { ref library, .. }) if library == "libleaf.so"
    ));
    let def_rep = audit_dt_needed_closure(
        "x86_64-linux",
        &["libapp.so".to_owned()],
        &artifacts,
        &partial_lock,
        NativeAuditMode::Default,
        true,
    )?;
    assert!(
        def_rep
            .entries
            .iter()
            .any(|e| e.soname == "libleaf.so" && !e.pinned)
    );

    // Tampered transitive `libmid.so` bytes caught by hash mismatch.
    let mut tampered_arts = artifacts.clone();
    tampered_arts.insert(
        "libmid.so".to_owned(),
        NativeLibraryArtifact::with_needed(
            "libmid.so",
            b"tampered!".to_vec(),
            vec!["libleaf.so".to_owned()],
        ),
    );
    assert!(matches!(
        audit_dt_needed_closure(
            "x86_64-linux",
            &["libapp.so".to_owned()],
            &tampered_arts,
            &lock,
            NativeAuditMode::Default,
            true,
        ),
        Err(FfiCallError::NativeHashMismatch { ref library, .. }) if library == "libmid.so"
    ));

    // Missing transitive library rejected.
    let mut missing_arts = artifacts;
    missing_arts.remove("libleaf.so");
    assert!(matches!(
        audit_dt_needed_closure(
            "x86_64-linux",
            &["libapp.so".to_owned()],
            &missing_arts,
            &lock,
            NativeAuditMode::Strict,
            true,
        ),
        Err(FfiCallError::MissingNativeLibrary { ref library, .. }) if library == "libleaf.so"
    ));

    // Lockfile parse error edges: wrong token count, bad target/lib, uppercase hex, duplicate.
    assert!(matches!(
        parse_native_bundle_lock("native x86_64-linux only_three\n"),
        Err(FfiCallError::MalformedNativePin { line: 1, .. })
    ));
    assert!(matches!(
        parse_native_bundle_lock(&format!("native ../bad liba.so {}\n", d_app.to_hex())),
        Err(FfiCallError::MalformedNativePin { line: 1, .. })
    ));
    assert!(matches!(
        parse_native_bundle_lock(&format!("native x86_64-linux /abs.so {}\n", d_app.to_hex())),
        Err(FfiCallError::MalformedNativePin { line: 1, .. })
    ));
    assert!(matches!(
        parse_native_bundle_lock(&format!(
            "native x86_64-linux liba.so {}\n",
            d_app.to_hex().to_ascii_uppercase()
        )),
        Err(FfiCallError::MalformedNativePin { line: 1, .. })
    ));
    assert!(matches!(
        parse_native_bundle_lock(&format!("native x86_64-linux . {}\n", d_app.to_hex())),
        Err(FfiCallError::MalformedNativePin { line: 1, .. })
    ));
    assert!(matches!(
        parse_native_bundle_lock(&format!(
            "native x86_64-linux liba.so {}\nnative x86_64-linux liba.so {}\n",
            d_app.to_hex(),
            d_mid.to_hex()
        )),
        Err(FfiCallError::DuplicateNativePin { .. })
    ));

    // P0-4: stripped-section (`e_shnum == 0`) ELF64 `PT_DYNAMIC` extraction & fail-closed checks.
    let stripped_ok = build_stripped_elf64_pt_dynamic(
        &["libsecret.so.1", "libc.so.6"],
        Some("$ORIGIN/lib"),
        0x40_0000,
        true,
        Some(48),
    );
    assert_eq!(
        extract_elf_dt_needed(&stripped_ok)?,
        vec!["libsecret.so.1".to_owned(), "libc.so.6".to_owned()]
    );
    assert_eq!(
        extract_elf_rpaths(&stripped_ok)?,
        vec!["$ORIGIN/lib".to_owned()]
    );
    let stripped_no_strsz =
        build_stripped_elf64_pt_dynamic(&["liba.so"], None, 0x20_0000, true, None);
    assert_eq!(
        extract_elf_dt_needed(&stripped_no_strsz)?,
        vec!["liba.so".to_owned()]
    );
    assert!(extract_elf_rpaths(&stripped_no_strsz)?.is_empty());

    // Stripped ELF64 with host `DT_RUNPATH` caught by `audit_sealed_elf_bytes`.
    let stripped_bad_rp = build_stripped_elf64_pt_dynamic(
        &["libc.so.6"],
        Some("/home/alice/leak"),
        0x40_0000,
        true,
        None,
    );
    assert!(matches!(
        audit_sealed_elf_bytes(&stripped_bad_rp, &SealedBoundaryPolicy::default()),
        Err(FfiCallError::HostPathLeak { .. })
    ));
    // Stripped ELF64 unpinned transitive `DT_NEEDED` caught by `audit_dt_needed_closure` `--strict`.
    let mut s_arts = BTreeMap::new();
    let d_stripped = hash_native_bytes(&stripped_ok);
    s_arts.insert(
        "libroot.so".to_owned(),
        NativeLibraryArtifact::from_elf("libroot.so", stripped_ok.clone()),
    );
    s_arts.insert(
        "libsecret.so.1".to_owned(),
        NativeLibraryArtifact::with_needed("libsecret.so.1", b"sec".to_vec(), Vec::new()),
    );
    let mut s_lock = NativeBundleLock::new();
    s_lock.insert(NativePinEntry {
        target: "x86_64-linux".to_owned(),
        library: "libroot.so".to_owned(),
        digest: d_stripped,
    })?;
    assert!(matches!(
        audit_dt_needed_closure(
            "x86_64-linux",
            &["libroot.so".to_owned()],
            &s_arts,
            &s_lock,
            NativeAuditMode::Strict,
            true,
        ),
        Err(FfiCallError::UnpinnedNativeLibrary { ref library, .. }) if library == "libsecret.so.1"
    ));

    // Malformed `PT_DYNAMIC` edge cases fail closed with `ElfFormat`.
    let no_strtab = build_stripped_elf64_pt_dynamic(&["libx.so"], None, 0x40_0000, false, None);
    assert!(matches!(
        extract_elf_dt_needed(&no_strtab),
        Err(FfiCallError::ElfFormat(_))
    ));
    let huge_strsz =
        build_stripped_elf64_pt_dynamic(&["libx.so"], None, 0x40_0000, true, Some(99_999));
    assert!(matches!(
        extract_elf_dt_needed(&huge_strsz),
        Err(FfiCallError::ElfFormat(_))
    ));
    let mut unmapped_vaddr = stripped_ok.clone();
    // Corrupt PT_LOAD p_vaddr (`64 + 16..64 + 24`) to 0x90_0000 so DT_STRTAB is unmapped.
    unmapped_vaddr[80..88].copy_from_slice(&0x90_0000u64.to_le_bytes());
    assert!(matches!(
        extract_elf_dt_needed(&unmapped_vaddr),
        Err(FfiCallError::ElfFormat(_))
    ));
    let mut bad_utf8_pt = stripped_ok.clone();
    if let Some(pos) = bad_utf8_pt.windows(14).position(|w| w == b"libsecret.so.1") {
        bad_utf8_pt[pos] = 0xFF;
    }
    assert!(matches!(
        extract_elf_dt_needed(&bad_utf8_pt),
        Err(FfiCallError::ElfFormat(_))
    ));
    let mut trunc_strtab =
        build_stripped_elf64_pt_dynamic(&["libx.so"], None, 0x40_0000, true, Some(4));
    assert!(matches!(
        extract_elf_dt_needed(&trunc_strtab),
        Err(FfiCallError::ElfFormat(_))
    ));
    // Corrupt PT_DYNAMIC p_filesz (`120 + 32..120 + 40`) to exceed file bounds.
    trunc_strtab[152..160].copy_from_slice(&0xFFFFu64.to_le_bytes());
    assert!(matches!(
        extract_elf_dt_needed(&trunc_strtab),
        Err(FfiCallError::ElfFormat(_))
    ));
    Ok(())
}
