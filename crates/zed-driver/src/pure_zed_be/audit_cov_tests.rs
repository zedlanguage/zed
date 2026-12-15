#![forbid(unsafe_code)]

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_codegen::{AotOutputMode, LinkerKind};

use crate::agent_targets_triples::ReleaseTargetTriple;
use crate::oracle::TempDirGuard;
use crate::pure_zed_be::{
    PureZedArch, PureZedCompilerInfo, PureZedCompilerOrigin, PureZedConfig, PureZedEntryAbi,
    PureZedObjectFormat, PureZedObjectOutput, audit_cross_binary, cache,
    compute_pure_zed_compiler_fingerprint, link,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn put_u16_le(b: &mut [u8], o: usize, v: u16) {
    b[o..o + 2].copy_from_slice(&v.to_le_bytes());
}
fn put_u32_le(b: &mut [u8], o: usize, v: u32) {
    b[o..o + 4].copy_from_slice(&v.to_le_bytes());
}
fn put_u32_be(b: &mut [u8], o: usize, v: u32) {
    b[o..o + 4].copy_from_slice(&v.to_be_bytes());
}
fn put_u64_le(b: &mut [u8], o: usize, v: u64) {
    b[o..o + 8].copy_from_slice(&v.to_le_bytes());
}

fn make_elf64_stub(
    mach: u16,
    phoff: u64,
    phent: u16,
    phnum: u16,
    p_flags: u32,
    p_align: u64,
) -> Vec<u8> {
    let mut b = vec![0u8; 256];
    b[..4].copy_from_slice(b"\x7fELF");
    b[4] = 2;
    b[5] = 1;
    put_u16_le(&mut b, 18, mach);
    put_u64_le(&mut b, 32, phoff);
    put_u16_le(&mut b, 54, phent);
    put_u16_le(&mut b, 56, phnum);
    if phnum > 0 && (phoff as usize) + 56 <= b.len() {
        let o = phoff as usize;
        put_u32_le(&mut b, o, 1); // PT_LOAD
        put_u32_le(&mut b, o + 4, p_flags);
        put_u64_le(&mut b, o + 8, 0);
        put_u64_le(&mut b, o + 32, 64);
        put_u64_le(&mut b, o + 48, p_align);
    }
    b
}

#[test]
fn audit_elf64_and_wasm_error_edges() {
    // Bad header / machine mismatch
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Linux, b"short").is_err());
    // Invalid program header table (phnum == 0)
    let e_ph0 = make_elf64_stub(62, 64, 56, 0, 5, 4096);
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Linux, &e_ph0).is_err());
    // Bad PT_LOAD alignment (arm64 requires 65536)
    let e_align = make_elf64_stub(183, 64, 56, 1, 5, 4096);
    assert!(audit_cross_binary(ReleaseTargetTriple::Aarch64Linux, &e_align).is_err());
    // Missing executable PT_LOAD (p_flags = 4, no PF_X)
    let e_noexec = make_elf64_stub(62, 64, 56, 1, 4, 4096);
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Linux, &e_noexec).is_err());
    // Invalid wasm header / missing WASI import
    assert!(
        audit_cross_binary(ReleaseTargetTriple::Wasm32Wasi, b"\x00asm\x01\x00\x00\x00").is_err()
    );
    assert!(
        audit_cross_binary(
            ReleaseTargetTriple::Wasm32Wasi,
            b"\x00asm\x01\x00\x00\x00wasi_snapshot_preview1"
        )
        .is_ok()
    );
}

fn make_macho_header(cpu: u32, ncmds: u32, sizeofcmds: u32, total: usize) -> Vec<u8> {
    let mut b = vec![0u8; total];
    put_u32_le(&mut b, 0, 0xFEED_FACF);
    put_u32_le(&mut b, 4, cpu);
    put_u32_le(&mut b, 16, ncmds);
    put_u32_le(&mut b, 20, sizeofcmds);
    b
}

#[test]
fn audit_macho64_error_edges() {
    let cpu_x64 = 0x0100_0007u32;
    let cpu_a64 = 0x0100_000Cu32;
    // Header / cputype mismatch
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Macos, b"bad").is_err());
    // Load commands OOB
    let m_oob = make_macho_header(cpu_x64, 1, 500, 64);
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Macos, &m_oob).is_err());
    // Truncated load command (ncmds=2, sizeofcmds=12, first cmd sz=8 -> second cmd off+8 > 32+12)
    let mut m_trunc = make_macho_header(cpu_x64, 2, 12, 64);
    put_u32_le(&mut m_trunc, 32, 0x99);
    put_u32_le(&mut m_trunc, 36, 8);
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Macos, &m_trunc).is_err());
    // Invalid load command size (sz < 8)
    let mut m_sz = make_macho_header(cpu_x64, 1, 16, 64);
    put_u32_le(&mut m_sz, 32, 0x19);
    put_u32_le(&mut m_sz, 36, 4);
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Macos, &m_sz).is_err());
    // Invalid LC_SEGMENT_64 (sz < 72)
    let mut m_seg = make_macho_header(cpu_a64, 1, 16, 64);
    put_u32_le(&mut m_seg, 32, 0x19);
    put_u32_le(&mut m_seg, 36, 16);
    assert!(audit_cross_binary(ReleaseTargetTriple::Aarch64Macos, &m_seg).is_err());
    // Invalid LC_MAIN (sz < 24)
    let mut m_main = make_macho_header(cpu_x64, 1, 16, 64);
    put_u32_le(&mut m_main, 32, 0x8000_0028);
    put_u32_le(&mut m_main, 36, 16);
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Macos, &m_main).is_err());
    // Missing LC_CODE_SIGNATURE
    let mut m_nocs = make_macho_header(cpu_x64, 1, 16, 64);
    put_u32_le(&mut m_nocs, 32, 0x99);
    put_u32_le(&mut m_nocs, 36, 16);
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Macos, &m_nocs).is_err());
    // Has LC_CODE_SIGNATURE but missing required segment/main/dylib
    let mut m_noreq = make_macho_header(cpu_x64, 1, 16, 256);
    put_u32_le(&mut m_noreq, 32, 0x1D);
    put_u32_le(&mut m_noreq, 36, 16);
    put_u32_le(&mut m_noreq, 40, 64);
    put_u32_le(&mut m_noreq, 44, 128);
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Macos, &m_noreq).is_err());

    // Build Mach-O with segment + main + dylib + codesig + fixups to hit fixups & codesig errors.
    let build_full = |fix_len: u32, fix_imp_off: u32, sym_ch: u8, cs_off: u32, cs_magic: u32| {
        let mut b = make_macho_header(cpu_x64, 5, 72 + 24 + 48 + 16 + 16, 512);
        let mut o = 32;
        // LC_SEGMENT_64 (72 bytes)
        put_u32_le(&mut b, o, 0x19);
        put_u32_le(&mut b, o + 4, 72);
        put_u64_le(&mut b, o + 24, 4096);
        put_u64_le(&mut b, o + 32, 4096);
        o += 72;
        // LC_MAIN (24 bytes)
        put_u32_le(&mut b, o, 0x8000_0028);
        put_u32_le(&mut b, o + 4, 24);
        put_u64_le(&mut b, o + 8, 64);
        o += 24;
        // LC_LOAD_DYLIB (48 bytes)
        put_u32_le(&mut b, o, 0x0C);
        put_u32_le(&mut b, o + 4, 48);
        let dylib = b"/usr/lib/libSystem.B.dylib";
        b[o + 16..o + 16 + dylib.len()].copy_from_slice(dylib);
        o += 48;
        // LC_DYLD_CHAINED_FIXUPS (16 bytes) at offset 256
        put_u32_le(&mut b, o, 0x8000_0034);
        put_u32_le(&mut b, o + 4, 16);
        put_u32_le(&mut b, o + 8, 256);
        put_u32_le(&mut b, o + 12, fix_len);
        o += 16;
        // LC_CODE_SIGNATURE (16 bytes)
        put_u32_le(&mut b, o, 0x1D);
        put_u32_le(&mut b, o + 4, 16);
        put_u32_le(&mut b, o + 8, cs_off);
        put_u32_le(&mut b, o + 12, 128);
        // Chained fixups payload at 256
        put_u32_le(&mut b, 256 + 8, fix_imp_off);
        put_u32_le(&mut b, 256 + 12, 32);
        put_u32_le(&mut b, 256 + 16, 1);
        put_u32_le(&mut b, 256 + 28, 0);
        b[256 + 32] = sym_ch;
        // CodeSignature magic
        if (cs_off as usize) + 24 < b.len() {
            put_u32_be(&mut b, cs_off as usize, cs_magic);
        }
        b
    };
    // Fixups OOB (len < 28)
    assert!(
        audit_cross_binary(
            ReleaseTargetTriple::X86_64Macos,
            &build_full(16, 28, b'_', 336, 0)
        )
        .is_err()
    );
    // Fixups table OOB (imp_off = 400)
    assert!(
        audit_cross_binary(
            ReleaseTargetTriple::X86_64Macos,
            &build_full(48, 400, b'_', 336, 0)
        )
        .is_err()
    );
    // Import missing leading '_'
    assert!(
        audit_cross_binary(
            ReleaseTargetTriple::X86_64Macos,
            &build_full(48, 28, b'x', 336, 0)
        )
        .is_err()
    );
    // LC_CODE_SIGNATURE unaligned (cs_off = 337)
    assert!(
        audit_cross_binary(
            ReleaseTargetTriple::X86_64Macos,
            &build_full(48, 28, b'_', 337, 0)
        )
        .is_err()
    );
    // CodeDirectory invalid magic
    assert!(
        audit_cross_binary(
            ReleaseTargetTriple::X86_64Macos,
            &build_full(48, 28, b'_', 336, 0xDEAD)
        )
        .is_err()
    );
    let mut m_ok = build_full(48, 28, b'_', 336, 0xFADE_0CC0);
    let cd = 336 + 20;
    put_u32_be(&mut m_ok, cd, 0xFADE_0C02);
    put_u32_be(&mut m_ok, cd + 32, 336);
    m_ok[cd + 36] = 32;
    m_ok[cd + 37] = 2;
    m_ok[cd + 39] = 12;
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Macos, &m_ok).is_ok());
}

fn make_pe_stub(
    mach: u16,
    sec_align: u32,
    nsecs: u16,
    include_rdata_pdata: bool,
    exc_sz: u32,
) -> Vec<u8> {
    let mut b = vec![0u8; 1024];
    b[..2].copy_from_slice(b"MZ");
    let pe = 0x80usize;
    put_u32_le(&mut b, 0x3C, pe as u32);
    b[pe..pe + 4].copy_from_slice(b"PE\0\0");
    put_u16_le(&mut b, pe + 4, mach);
    put_u16_le(&mut b, pe + 6, nsecs);
    put_u16_le(&mut b, pe + 20, 240);
    let opt = pe + 24;
    put_u16_le(&mut b, opt, 0x020B);
    put_u32_le(&mut b, opt + 32, sec_align);
    put_u32_le(&mut b, opt + 36, 512);
    put_u32_le(&mut b, opt + 136, 0x3000);
    put_u32_le(&mut b, opt + 140, exc_sz);
    let tbl = opt + 240;
    let specs: [(&[u8; 8], u32); 3] = [
        (b".text\0\0\0", 0x1000),
        (b".rdata\0\0", 0x2000),
        (b".pdata\0\0", 0x3000),
    ];
    for (i, (nm, va)) in specs.iter().enumerate() {
        if i >= usize::from(nsecs) {
            break;
        }
        let s = tbl + i * 40;
        if include_rdata_pdata || i == 0 {
            b[s..s + 8].copy_from_slice(*nm);
        } else {
            b[s..s + 8].copy_from_slice(b".other\0\0");
        }
        put_u32_le(&mut b, s + 8, 64);
        put_u32_le(&mut b, s + 12, *va);
        put_u32_le(&mut b, s + 16, 64);
        put_u32_le(&mut b, s + 20, 512);
    }
    b
}

#[test]
fn audit_pe32plus_error_edges() {
    // Missing MZ header
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Windows, b"no_mz").is_err());
    // Machine mismatch (x64 binary audited as arm64)
    let p_mach = make_pe_stub(0x8664, 4096, 3, true, 12);
    assert!(audit_cross_binary(ReleaseTargetTriple::Aarch64Windows, &p_mach).is_err());
    // Invalid section alignment
    let p_align = make_pe_stub(0x8664, 1024, 3, true, 12);
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Windows, &p_align).is_err());
    // Section table OOB (nsecs = 0)
    let p_n0 = make_pe_stub(0x8664, 4096, 0, true, 12);
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Windows, &p_n0).is_err());
    // Section VA alignment invalid
    let mut p_sva = make_pe_stub(0x8664, 4096, 3, true, 12);
    put_u32_le(&mut p_sva, 0x80 + 24 + 240 + 12, 0x1001);
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Windows, &p_sva).is_err());
    // Missing .rdata / .pdata
    let p_no_rp = make_pe_stub(0x8664, 4096, 3, false, 12);
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Windows, &p_no_rp).is_err());
    // Directory RVA/size mismatch (exc_sz = 0)
    let p_rva = make_pe_stub(0x8664, 4096, 3, true, 0);
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Windows, &p_rva).is_err());
    let mut p_ok = make_pe_stub(0x8664, 4096, 3, true, 12);
    put_u32_le(&mut p_ok, 0x80 + 24 + 120, 0x2000);
    assert!(audit_cross_binary(ReleaseTargetTriple::X86_64Windows, &p_ok).is_ok());
}

#[test]
fn cache_env_helpers_and_link_strip_and_lld_edges() -> TestRes {
    // Cover cache::nonempty_path_from_os, resolve_cache_dir_with, resolve_explicit_override_with
    assert_eq!(cache::nonempty_path_from_os(None), None);
    assert_eq!(cache::nonempty_path_from_os(Some(OsString::new())), None);
    assert_eq!(
        cache::nonempty_path_from_os(Some(OsString::from("/tmp/zed-cov-path"))),
        Some(PathBuf::from("/tmp/zed-cov-path"))
    );
    let cfg_default = PureZedConfig::default();
    let env_dir = PathBuf::from("/tmp/zed-env-cache-dir");
    assert_eq!(
        cache::resolve_cache_dir_with(&cfg_default, Some(env_dir.clone())),
        env_dir
    );

    let tmp = TempDirGuard::new("pure_zed_cov")?;
    let fake_shim = tmp.dir.join("rt_shim.c");
    fs::write(&fake_shim, "/* cov */\n")?;
    let exe_path = std::env::current_exe()?;
    let ov = cache::resolve_explicit_override_with(exe_path.clone(), Some(fake_shim.clone()))?;
    assert_eq!(ov.rt_shim_path.as_deref(), Some(fake_shim.as_path()));

    // Compile a tiny valid x86_64 ELF object defining `zed_main` to cover link::strip_elf_binary
    // and LinkerKind::Lld paths in link.rs without running stage1 bootstrap.
    let tiny_c = tmp.dir.join("tiny.c");
    let tiny_o = tmp.dir.join("tiny.o");
    fs::write(
        &tiny_c,
        "#include <stdint.h>\nint64_t zed_main(void) { return 42; }\n",
    )?;
    let cc_out = Command::new("cc")
        .args(["-c", "-O2", "-fPIC"])
        .arg(&tiny_c)
        .arg("-o")
        .arg(&tiny_o)
        .output()?;
    assert!(cc_out.status.success(), "cc -c failed");
    let obj_bytes = fs::read(&tiny_o)?;
    let obj = PureZedObjectOutput {
        bytes: obj_bytes,
        defined_symbols: vec!["zed_main".to_owned()],
        undefined_symbols: Vec::new(),
        arch: PureZedArch::X86_64,
        format: PureZedObjectFormat::Elf64,
        text_bytes: 16,
        rodata_bytes: 0,
        compiler_bin: Some(exe_path.clone()),
        compiler_origin: Some(PureZedCompilerOrigin::EnvOverride),
    };
    let compiler = PureZedCompilerInfo {
        compiler_bin: exe_path,
        origin: PureZedCompilerOrigin::EnvOverride,
        fingerprint: "cov".to_owned(),
        rt_shim_path: Some(fake_shim),
    };

    // 1. Strip path (covers link.rs:263 strip_elf_binary).
    let stripped_exe = tmp.dir.join("tiny_stripped");
    let strip_cfg = PureZedConfig {
        strip: true,
        output_mode: AotOutputMode::PrintResult,
        ..PureZedConfig::default()
    };
    let built = link::link_pure_zed_executable(
        &obj,
        PureZedEntryAbi::ScalarInt,
        &stripped_exe,
        &compiler,
        &strip_cfg,
    )?;
    assert!(built.stripped);
    let (stdout, _, code) = link::execute_native_binary(&stripped_exe, &[])?;
    assert_eq!(code, 0);
    assert_eq!(stdout.trim(), "42");
    let stripped_bytes = fs::read(&stripped_exe)?;
    audit_cross_binary(ReleaseTargetTriple::X86_64Linux, &stripped_bytes)?;

    // 2. LinkerKind::Lld paths in both exe link (L302) and shared library link (L418).
    let lld_exe = tmp.dir.join("tiny_lld");
    let lld_cfg = PureZedConfig {
        strip: false,
        linker: LinkerKind::Lld,
        output_mode: AotOutputMode::PrintResult,
        ..PureZedConfig::default()
    };
    let _ = link::link_pure_zed_executable(
        &obj,
        PureZedEntryAbi::ScalarInt,
        &lld_exe,
        &compiler,
        &lld_cfg,
    );
    let lld_so = tmp.dir.join("libtiny_lld.so");
    let _ = link::build_c_library_artifact(&obj, &lld_so, &compiler, &lld_cfg);
    Ok(())
}

#[test]
fn cache_and_link_remaining_inproc_edges() -> TestRes {
    let tmp = TempDirGuard::new("pz_inproc_edges")?;
    let exe_path = std::env::current_exe()?;
    let explicit_cd = tmp.dir.join("explicit_cd");
    let explicit_cfg = PureZedConfig {
        cache_dir: Some(explicit_cd.clone()),
        ..PureZedConfig::default()
    };
    let got_cd = cache::resolve_cache_dir_with(&explicit_cfg, None);
    assert_eq!(got_cd, explicit_cd);
    let def_cd = cache::resolve_cache_dir_with(&PureZedConfig::default(), None);
    assert!(!def_cd.as_os_str().is_empty());
    let no_shim = tmp.dir.join("no_shim.c");
    let _ = cache::resolve_explicit_override_with(exe_path, Some(no_shim))?;
    assert!(!cache::is_executable_file(&tmp.dir));

    let partial = tmp.dir.join("partial_root");
    for pkg in ["span", "intern", "hash", "ds", "syntax", "stage1_driver"] {
        fs::create_dir_all(partial.join("zed/selfhost").join(pkg))?;
    }
    fs::create_dir_all(partial.join("zed/backend/x64_full"))?;
    fs::create_dir_all(partial.join("zed/backend/arm64_full"))?;
    let p_os = partial.as_os_str();
    for rel in [
        "zed/selfhost/stage1_driver/main.zed",
        "zed/selfhost/stage1_driver/rt_shim.c",
        "zed/backend/x64_full/elf64.zed",
    ] {
        fs::write(partial.join(rel), "/* stub */\n")?;
        assert!(cache::discover_pure_zed_root_in_seeds(Some(p_os), &[]).is_err());
    }
    fs::write(
        partial.join("zed/backend/arm64_full/suite.zed"),
        "s() -> int = 0;\n",
    )?;
    assert!(cache::discover_pure_zed_root_in_seeds(Some(p_os), &[]).is_ok());

    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt as _;
        use std::os::unix::fs::{PermissionsExt as _, symlink};
        let span_dir = partial.join("zed/selfhost/span");
        fs::write(span_dir.join("real.zed"), "f() -> int = 1;\n")?;
        symlink(span_dir.join("real.zed"), span_dir.join("sym_file.zed"))?;
        symlink(span_dir.join("absent.zed"), span_dir.join("dangling.zed"))?;
        assert_eq!(compute_pure_zed_compiler_fingerprint(&partial)?.len(), 64);
        let non_utf8 = Path::new(std::ffi::OsStr::from_bytes(b"/tmp/zed_\xff"));
        let _ = cache::stage1_port_caps_scoped(&[non_utf8], &[Path::new(".")]);

        let stub_sh = tmp.dir.join("bad_obj.sh");
        fs::write(&stub_sh, "#!/bin/sh\nprintf 'not-elf' > \"$3\"\n")?;
        fs::set_permissions(&stub_sh, fs::Permissions::from_mode(0o755))?;
        let pkg_dir = tmp.dir.join("pkg_with_manifest");
        fs::create_dir_all(&pkg_dir)?;
        fs::write(pkg_dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
        let app_zed = pkg_dir.join("app.zed");
        fs::write(&app_zed, "main() -> int = 0;\n")?;
        let bad_emit_info = PureZedCompilerInfo {
            compiler_bin: stub_sh,
            origin: PureZedCompilerOrigin::EnvOverride,
            fingerprint: "cov".to_owned(),
            rt_shim_path: None,
        };
        assert!(link::emit_x64_object_hermetic(&app_zed, &bad_emit_info).is_err());
    }

    let false_info = PureZedCompilerInfo {
        compiler_bin: PathBuf::from("/bin/false"),
        origin: PureZedCompilerOrigin::EnvOverride,
        fingerprint: "cov".to_owned(),
        rt_shim_path: Some(tmp.dir.join("missing_rt_shim.c")),
    };
    assert!(link::emit_x64_object_hermetic(Path::new("/"), &false_info).is_err());
    assert!(link::resolve_rt_shim_path(&false_info, &tmp.dir)?.is_file());
    assert!(link::validate_x64_elf64_object(&[0u8; 64], &false_info).is_err());
    let mut elf32 = [0u8; 64];
    elf32[..4].copy_from_slice(b"\x7fELF");
    elf32[4] = 1;
    assert!(link::validate_x64_elf64_object(&elf32, &false_info).is_err());
    assert!(
        link::render_entry_harness_c(PureZedEntryAbi::ScalarBool, AotOutputMode::ExitCode).is_ok()
    );
    assert!(
        link::render_entry_harness_c(PureZedEntryAbi::Utf8Str, AotOutputMode::ExitCode).is_err()
    );
    Ok(())
}
