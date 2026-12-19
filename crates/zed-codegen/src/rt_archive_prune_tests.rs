//! Unit tests for [`super`] ELF64 `ET_REL` panic/backtrace-root pruning.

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
    obj[62..64].copy_from_slice(&(if use_extended_hdr { 0xffffu16 } else { 1u16 }).to_le_bytes());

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
    bad_ovf.extend_from_slice(format!("{:<16}{:<32}{:<10}`\n", "a.o", "", usize::MAX).as_bytes());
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
    let shoff = u64_le(&e_shstr, 40) as usize;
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
fn prunes_eh_frame_comment_note_rustc_and_skips_oob_alloc_error_hook_section() {
    let names = [
        "",
        ".shstrtab",
        ".eh_frame",
        ".rela.eh_frame",
        ".comment",
        ".note.rustc",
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
    add_h(noffs[4], eh_off, 16);
    add_h(noffs[5], eh_off, 16);
    add_h(noffs[6], 999_999, 8);
    add_h(noffs[6], tiny_off, 1);
    add_h(999_999, eh_off, 4); // OOB sh_name -> cstr_at None
    assert_eq!(prune_elf64_rel_panic_roots(&mut obj), 4);
    assert!(cstr_at(b"no_nul", 0).is_none());
}

#[test]
fn recognizes_extended_diverging_panic_oom_backtrace_and_metadata_roots() {
    for name in [
        ".text._ZN4core9panicking9panic_fmt17h",
        ".text._ZN4core9panicking19assert_failed_inner17h",
        ".text.unlikely._RINvNtCs_4core9panicking13assert_failedyyEB4_",
        ".text.__rust_panic_cleanup",
        ".text._ZN4core6result13unwrap_failed17h",
        ".text._ZN4core6option13expect_failed17h",
        ".text._ZN4core3str16slice_error_fail17h",
        ".text.unlikely._RNvNtNtCs_4core5slice5index16slice_index_fail",
        ".text.unlikely._RNvNvNtCs_4core5slice20copy_from_slice_impl17len_mismatch_fail",
        ".text._ZN4core9panicking14panic_nounwind17h",
        ".text._ZN4core9panicking18panic_bounds_check17h",
        ".text.unlikely._RNvNtCsa_5alloc5alloc18handle_alloc_error",
        ".text.unlikely._RNvNtCsa_5alloc7raw_vec17capacity_overflow",
        ".text.unlikely._RNvNtCsa_5alloc7raw_vec12handle_error",
        ".text.unlikely._RNvNtCs6_3std5alloc8rust_oom",
        ".text.unlikely._RNvCs7_7___rustc26___rust_alloc_error_handler",
        ".text.unlikely._RNvNtNtCs_4core9panicking11panic_const24panic_const_add_overflow",
        ".text.unlikely._RNvNtNtNtCs_4core3num3imp14overflow_panic3add",
        ".text._RNvNtCs_3std9panicking15panic_with_hook",
        ".text._RNvNtCs_3std9panicking12default_hook",
    ] {
        assert!(is_prunable_panic_root(name), "expected prunable: {name}");
    }
    for keep in [
        ".text.zed_aot_run_pure_imm",
        ".text.zed_aot_run",
        ".text.main",
        ".text.zed_jit_prim_binary",
        ".text.format_word_canonical",
        // Monomorphized `core`/`alloc` generics whose Rust v0 mangling ends in an instantiating
        // crate suffix (`_9addr2line`, `_11miniz_oxide`, `_14rustc_demangle`, `_5gimli4read`)
        // plus fallible `hashbrown::Fallibility::capacity_overflow` must NEVER be pruned.
        ".text._RNvMs_NtCsa_5alloc3vecINtB4_3VechE7reserveCsd_9addr2line",
        ".text._RINvNtCsb_4core5slice20copy_from_slice_implhECsg_11miniz_oxide",
        ".text._RNvXs1g_NtCsb_4core3fmtRhNtB6_5Debug3fmtCs7_14rustc_demangle",
        ".text._RNvMNtCsj_9hashbrown3rawNtB2_11Fallibility17capacity_overflow",
    ] {
        assert!(!is_prunable_panic_root(keep), "must not prune: {keep}");
    }
    for meta in [
        ".eh_frame",
        ".rela.eh_frame",
        ".comment",
        ".note.rustc",
        ".gcc_except_table.foo",
        ".rela.gcc_except_table.foo",
    ] {
        assert!(is_prunable_metadata_section(meta), "expected meta: {meta}");
    }
    assert!(!is_prunable_metadata_section(".note.GNU-stack"));
    assert!(!is_prunable_metadata_section(".rodata"));
}

#[test]
fn shstrtab_bounds_prevent_bleed_into_adjacent_sections() {
    // Craft an ELF64 ET_REL where `.shstrtab` has size 1 (only leading NUL),
    // immediately followed in file bytes by `.text.rust_begin_unwind\0`.
    // A section whose `sh_name` points past `shstr_size` must NOT read into
    // adjacent payload bytes or patch the section.
    let mut obj = vec![0u8; 64];
    obj[..4].copy_from_slice(ELF_MAGIC);
    obj[4] = ELFCLASS64;
    obj[5] = ELFDATA2LSB;
    obj[16..18].copy_from_slice(&ET_REL.to_le_bytes());
    obj[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    let shstr_off = obj.len();
    obj.push(0); // shstr_size = 1
    let smuggled_off = obj.len() - shstr_off;
    obj.extend_from_slice(b".text.rust_begin_unwind\0");
    let text_off = obj.len();
    obj.extend_from_slice(&[0x90; 8]);
    let shoff = obj.len();
    obj[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    obj[58..60].copy_from_slice(&(SHDR64_MIN_SIZE as u16).to_le_bytes());
    obj[60..62].copy_from_slice(&3u16.to_le_bytes());
    obj[62..64].copy_from_slice(&1u16.to_le_bytes());
    let mut add_h = |noff: u32, off: usize, sz: usize| {
        let mut h = [0u8; SHDR64_MIN_SIZE];
        h[0..4].copy_from_slice(&noff.to_le_bytes());
        h[24..32].copy_from_slice(&(off as u64).to_le_bytes());
        h[32..40].copy_from_slice(&(sz as u64).to_le_bytes());
        obj.extend_from_slice(&h);
    };
    add_h(0, 0, 0);
    add_h(0, shstr_off, 1); // .shstrtab is strictly 1 byte
    add_h(smuggled_off as u32, text_off, 8); // sh_name points past shstr_size
    assert_eq!(prune_elf64_rel_panic_roots(&mut obj), 0);
    assert_eq!(&obj[text_off..text_off + 8], &[0x90; 8]);
}
