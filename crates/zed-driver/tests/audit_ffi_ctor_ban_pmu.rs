//! Binary-level FFI static constructor/destructor ban (`ELF`/`Mach-O`/`PE`),
//! deterministic `-MMD` transitive C-header dependency pinning, 4-way `< 1 MB`
//! stripped ELF parity, and Core-0 Hardware-PMU `1x -> 8x` scaling (`docs/TODO.md §10.2`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::ffi_ctor_audit::{
    BinaryFormat, CtorAuditPolicy, HeaderPinEntry, HeaderPinError, HeaderPinManifest,
    audit_ffi_binary_and_headers, audit_ffi_library_bytes, audit_ffi_library_path,
    compute_header_pin_aggregate, parse_mmd_depfile, pin_headers_from_depfile,
    pin_headers_via_cc_mmd, verify_header_pins,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::manifest_caps::{audit_foreign_native_bytes, parse_manifest_ffi_ctor_waivers};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_resolve::PackageManifest;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const STANDALONE_PARITY_SRC: &str = r#"
local sum_sq(n: int) -> int = loop i {
  initial acc: int = 0;
  while i < n;
  acc' = acc + i * i;
  acc'
};
main() -> int = sum_sq(12);
"#;

fn unique_tmp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!("zed_ffi_ctor_ban_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn synth_elf64_sections(sections: &[(&str, u32, &[u8])]) -> Vec<u8> {
    let mut shstrtab = vec![0u8];
    let mut name_offs = Vec::with_capacity(sections.len());
    for &(name, _, _) in sections {
        name_offs.push(shstrtab.len() as u32);
        shstrtab.extend_from_slice(name.as_bytes());
        shstrtab.push(0);
    }
    let shstr_off = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".shstrtab\0");

    let mut buf = vec![0u8; 64];
    buf[0..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    let mut data_offs = Vec::with_capacity(sections.len());
    for &(_, _, payload) in sections {
        data_offs.push(buf.len() as u64);
        buf.extend_from_slice(payload);
    }
    let str_file_off = buf.len() as u64;
    buf.extend_from_slice(&shstrtab);
    let shoff = buf.len() as u64;
    buf.extend_from_slice(&[0u8; 64]);
    for (idx, &(_, sh_type, payload)) in sections.iter().enumerate() {
        let mut sh = [0u8; 64];
        sh[0..4].copy_from_slice(&name_offs[idx].to_le_bytes());
        sh[4..8].copy_from_slice(&sh_type.to_le_bytes());
        sh[24..32].copy_from_slice(&data_offs[idx].to_le_bytes());
        sh[32..40].copy_from_slice(&(payload.len() as u64).to_le_bytes());
        buf.extend_from_slice(&sh);
    }
    let mut sh_str = [0u8; 64];
    sh_str[0..4].copy_from_slice(&shstr_off.to_le_bytes());
    sh_str[4..8].copy_from_slice(&3u32.to_le_bytes());
    sh_str[24..32].copy_from_slice(&str_file_off.to_le_bytes());
    sh_str[32..40].copy_from_slice(&(shstrtab.len() as u64).to_le_bytes());
    buf.extend_from_slice(&sh_str);

    buf[40..48].copy_from_slice(&shoff.to_le_bytes());
    buf[58..60].copy_from_slice(&64u16.to_le_bytes());
    buf[60..62].copy_from_slice(&((sections.len() + 2) as u16).to_le_bytes());
    buf[62..64].copy_from_slice(&((sections.len() + 1) as u16).to_le_bytes());
    buf
}

fn synth_macho64_sections(sections: &[(&str, &str, u64, u32)]) -> Vec<u8> {
    let cmdsize = (72 + sections.len() * 80) as u32;
    let mut buf = vec![0u8; 32];
    buf[0..4].copy_from_slice(&[0xCF, 0xFA, 0xED, 0xFE]);
    buf[16..20].copy_from_slice(&1u32.to_le_bytes());
    buf[20..24].copy_from_slice(&cmdsize.to_le_bytes());
    let mut seg = vec![0u8; 72];
    seg[0..4].copy_from_slice(&0x19u32.to_le_bytes());
    seg[4..8].copy_from_slice(&cmdsize.to_le_bytes());
    seg[64..68].copy_from_slice(&(sections.len() as u32).to_le_bytes());
    buf.extend_from_slice(&seg);
    for &(seg_name, sect_name, size, flags) in sections {
        let mut sect = [0u8; 80];
        let (sn, sg) = (sect_name.as_bytes(), seg_name.as_bytes());
        sect[..sn.len().min(16)].copy_from_slice(&sn[..sn.len().min(16)]);
        sect[16..16 + sg.len().min(16)].copy_from_slice(&sg[..sg.len().min(16)]);
        sect[40..48].copy_from_slice(&size.to_le_bytes());
        sect[64..68].copy_from_slice(&flags.to_le_bytes());
        buf.extend_from_slice(&sect);
    }
    buf
}

fn assert_linear_pmu(rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[pmu] {} {:?} {:.2}x b={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    Ok(())
}

#[test]
fn ffi_ctor_ban_real_cc_elf_and_synthetic_macho_waivers() -> TestRes {
    let dir = unique_tmp_dir("real_cc")?;
    let (bad_c, bad_o) = (dir.join("bad_ctor.c"), dir.join("bad_ctor.o"));
    let (clean_c, clean_o) = (dir.join("clean_lib.c"), dir.join("clean_lib.o"));
    fs::write(
        &bad_c,
        "static int side_effect = 0;\n\
         __attribute__((constructor)) static void bad_init(void) { side_effect = 1; }\n\
         int zed_probe(int x) { return x + side_effect; }\n",
    )?;
    fs::write(&clean_c, "int zed_add(int a, int b) { return a + b; }\n")?;
    for (src, obj) in [(&bad_c, &bad_o), (&clean_c, &clean_o)] {
        let st = Command::new("cc")
            .args(["-c", "-O2", "-o"])
            .arg(obj)
            .arg(src)
            .status()?;
        assert!(st.success(), "cc failed on {}", src.display());
    }
    assert!(audit_ffi_library_path(&bad_o, &CtorAuditPolicy::strict()).is_err());
    let iso = audit_ffi_library_path(&bad_o, &CtorAuditPolicy::isolated())?;
    assert!(iso.waived && iso.format == BinaryFormat::Elf64 && !iso.findings.is_empty());
    let mut waived_policy = CtorAuditPolicy::strict();
    waived_policy.waived_libs.insert("bad_ctor.o".to_owned());
    let waived = audit_ffi_library_path(&bad_o, &waived_policy)?;
    assert!(waived.waived && !waived.findings.is_empty());
    let ok = audit_ffi_library_path(&clean_o, &CtorAuditPolicy::strict())?;
    assert!(!ok.waived && ok.findings.is_empty() && ok.format == BinaryFormat::Elf64);
    for (sec, ty) in [
        (".init_array", 14u32),
        (".preinit_array", 16),
        (".ctors", 1),
        (".fini_array", 15),
        (".dtors", 1),
    ] {
        let elf = synth_elf64_sections(&[(sec, ty, &[0u8; 8])]);
        assert!(audit_ffi_library_bytes("libx.so", &elf, &CtorAuditPolicy::strict()).is_err());
    }

    let manifest = PackageManifest {
        options: vec!["waive_ffi_ctors=libmac.dylib".to_owned()],
        ..PackageManifest::default()
    };
    assert!(parse_manifest_ffi_ctor_waivers(&manifest.options).contains("libmac.dylib"));
    for (sect, flags) in [("__mod_init_func", 0x09u32), ("__mod_term_func", 0x0Au32)] {
        let macho = synth_macho64_sections(&[("__DATA_CONST", sect, 8, flags)]);
        assert!(audit_foreign_native_bytes("libmac.dylib", &macho, false, None).is_err());
        assert!(audit_foreign_native_bytes("libmac.dylib", &macho, true, None)?.waived);
        assert!(audit_foreign_native_bytes("libmac.dylib", &macho, false, Some(&manifest))?.waived);
    }

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn ffi_mmd_transitive_header_pinning_real_cc_and_tamper_rejection() -> TestRes {
    let dir = unique_tmp_dir("mmd_pin")?;
    let inc = dir.join("inc");
    fs::create_dir_all(&inc)?;
    let (leaf_h, mid_h) = (inc.join("leaf.h"), inc.join("mid.h"));
    let (root_c, clean_o) = (dir.join("root.c"), dir.join("root.o"));

    fs::write(&leaf_h, "#define ZED_LEAF_CONST 41\n")?;
    fs::write(
        &mid_h,
        "#include \"leaf.h\"\nstatic inline int zed_mid(int x) { return x + ZED_LEAF_CONST; }\n",
    )?;
    fs::write(
        &root_c,
        "#include \"mid.h\"\nint zed_entry(int x) { return zed_mid(x) + 1; }\n",
    )?;

    let st = Command::new("cc")
        .args(["-c", "-O2", "-I"])
        .arg(&inc)
        .arg("-o")
        .arg(&clean_o)
        .arg(&root_c)
        .status()?;
    assert!(st.success(), "cc failed on root.c");

    let pinned = pin_headers_via_cc_mmd(Path::new("cc"), &root_c, &[&inc], &dir)?;
    assert_eq!(pinned.target, "zed_ffi_unit.o");
    assert!(pinned.entries.iter().any(|e| e.path.ends_with("leaf.h")));
    assert!(pinned.entries.iter().any(|e| e.path.ends_with("mid.h")));
    assert_eq!(pinned.aggregate_blake3_hex.len(), 64);
    assert_eq!(
        pinned,
        pin_headers_via_cc_mmd(Path::new("cc"), &root_c, &[&inc], &dir)?
    );

    let dep_text = fs::read_to_string(dir.join("zed_ffi_headers.d"))?;
    let combined = audit_ffi_binary_and_headers(
        &clean_o,
        &CtorAuditPolicy::strict(),
        &dep_text,
        &dir,
        Some(&pinned),
    )?;
    assert!(!combined.binary.waived && combined.headers == pinned);

    let mut bad_agg = pinned.clone();
    bad_agg.aggregate_blake3_hex = "0".repeat(64);
    assert!(matches!(
        verify_header_pins(&bad_agg, &dep_text, &dir),
        Err(HeaderPinError::AggregateMismatch { .. })
    ));

    fs::write(&leaf_h, "#define ZED_LEAF_CONST 999\n")?;
    assert!(matches!(
        verify_header_pins(&pinned, &dep_text, &dir),
        Err(HeaderPinError::DigestMismatch { .. })
    ));
    assert!(
        audit_ffi_binary_and_headers(
            &clean_o,
            &CtorAuditPolicy::strict(),
            &dep_text,
            &dir,
            Some(&pinned),
        )
        .is_err()
    );

    fs::write(&leaf_h, "#define ZED_LEAF_CONST 41\n")?;
    let extra_h = inc.join("extra.h");
    fs::write(&extra_h, "#define ZED_EXTRA 7\n")?;
    let dep_extra = format!(
        "zed_ffi_unit.o: {} \\\r\n  {}\n",
        root_c.display(),
        extra_h.display()
    );
    assert!(matches!(
        verify_header_pins(&pinned, &dep_extra, &dir),
        Err(HeaderPinError::HeaderSetMismatch { .. })
    ));

    fs::write(dir.join("space hdr.h"), "/* s */\n")?;
    fs::write(dir.join("a$b.h"), "/* d */\n")?;
    let tricky_dep = "out\\:obj.o: space\\ hdr.h \\\r\n  a$$b.h \\\n  space\\ hdr.h\n";
    let (tgt, deps) = parse_mmd_depfile(tricky_dep)?;
    assert_eq!(tgt, "out\\:obj.o");
    assert_eq!(deps, vec!["a$b.h".to_owned(), "space hdr.h".to_owned()]);
    assert_eq!(pin_headers_from_depfile(tricky_dep, &dir)?.entries.len(), 2);

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn ffi_ctor_ban_4way_differential_and_stripped_elf_under_1mb() -> TestRes {
    let diff = verify_differential_with_mode(
        "ffi_ctor_4way",
        STANDALONE_PARITY_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(
        [
            diff.kernel_canonical.as_str(),
            diff.jit_pre_pe_canonical.as_str(),
            diff.jit_post_pe_canonical.as_str(),
            diff.aot_canonical.as_str(),
        ],
        ["int:506"; 4]
    );
    assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "ffi_ctor_4way",
        STANDALONE_PARITY_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    let jit_out = run_jit(
        &unit,
        &RunConfig {
            opt_level: OptLevel::Speed,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(jit_out.canonical, "int:506");
    assert_eq!(jit_out.live_objects, 0);

    let elf_p = std::env::temp_dir().join(format!("zed_ffi_ctor_4way_{}.bin", std::process::id()));
    let _ = fs::remove_file(&elf_p);
    let mut bcfg = BuildConfig::new(elf_p.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&elf_p)?;
    let _ = fs::remove_file(&elf_p);

    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    eprintln!(
        "[ffi_ctor_4way] canonical={} stripped_elf={} B debug_bytes={} live_objects=0",
        diff.aot_canonical, audit.total_bytes, audit.debug_bytes
    );
    Ok(())
}

#[test]
fn ffi_ctor_audit_and_mmd_core0_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let strict = CtorAuditPolicy::strict();

    assert_linear_pmu(&check_scaling(
        "elf64_ctor_audit_64_to_512",
        64,
        512,
        |n| {
            let names: Vec<String> = (0..n).map(|i| format!(".text.fn_{i}")).collect();
            let specs: Vec<(&str, u32, &[u8])> = names
                .iter()
                .map(|s| (s.as_str(), 1u32, &[0xC3u8][..]))
                .collect();
            synth_elf64_sections(&specs)
        },
        |elf| {
            black_box(audit_ffi_library_bytes("clean.so", elf, &strict).is_ok());
        },
    )?)?;

    assert_linear_pmu(&check_scaling(
        "macho64_ctor_audit_64_to_512",
        64,
        512,
        |n| {
            let names: Vec<String> = (0..n).map(|i| format!("__text_{i}")).collect();
            let specs: Vec<(&str, &str, u64, u32)> = names
                .iter()
                .map(|s| ("__TEXT", s.as_str(), 8u64, 0u32))
                .collect();
            synth_macho64_sections(&specs)
        },
        |macho| {
            black_box(audit_ffi_library_bytes("clean.dylib", macho, &strict).is_ok());
        },
    )?)?;

    assert_linear_pmu(&check_scaling(
        "mmd_depfile_parse_64_to_512",
        64,
        512,
        |n| {
            let mut s = String::from("unit.o:");
            for i in 0..n {
                s.push_str(&format!(" \\\n  inc/hdr_{i:04}.h"));
            }
            s.push('\n');
            s
        },
        |dep| {
            black_box(parse_mmd_depfile(dep).map_or(0, |(_, v)| v.len()));
        },
    )?)?;

    assert_linear_pmu(&check_scaling(
        "header_pin_agg_64_to_512",
        64,
        512,
        |n| HeaderPinManifest {
            target: "unit.o".to_owned(),
            entries: (0..n)
                .map(|i| HeaderPinEntry {
                    path: format!("inc/hdr_{i:04}.h"),
                    byte_len: 128 + i as u64,
                    blake3_hex: format!("{i:064x}"),
                })
                .collect(),
            aggregate_blake3_hex: String::new(),
        },
        |m| {
            black_box(compute_header_pin_aggregate(&m.target, &m.entries).len());
        },
    )?)?;

    let pol_rep = check_scaling(
        "ctor_policy_lookup_log",
        16,
        128,
        |n| {
            let mut p = CtorAuditPolicy::strict();
            for i in 0..n {
                p.waived_libs.insert(format!("libwaived_{i:04}.so"));
            }
            p
        },
        |p| {
            let mut hits = 0usize;
            for _ in 0..256 {
                if p.allows_library("libwaived_0007.so") {
                    hits += 1;
                }
            }
            black_box(hits);
        },
    )?;
    eprintln!(
        "[pmu] {} {:?} {:.2}x b={:?}",
        pol_rep.name, pol_rep.metric, pol_rep.work_ratio, pol_rep.bytes_ratio
    );
    pol_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    pol_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // All 3 fail-closed negative controls: WorkLimitExceeded, UnexpectedAllocation, UnexpectedZeroBytes.
    let quad = check_scaling(
        "neg_quad",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "neg_alloc",
        64,
        512,
        |n| n,
        |&n| {
            black_box((0..n as u64).collect::<Vec<u64>>().len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero_rep = check_scaling(
        "neg_zero_bytes",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(i as u64);
            }
            black_box(acc);
        },
    )?;
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));

    Ok(())
}
