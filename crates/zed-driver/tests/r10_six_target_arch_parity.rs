//! Step 10B/10D 7-target cross-compilation (`{linux,macos,windows} x {x86_64,aarch64}` and
//! `wasm32-wasi`), structural container validation (ELF64, Mach-O 64 + `LC_CODE_SIGNATURE`,
//! PE32+ + `.pdata`/Exception Directory, WASM/WASI), `#noThreads` PE scheduler DCE, and
//! `zed/lib/arch/` platform parity (`arch_self_check() == 707`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::strategy::{SchedulerModel, TargetSpec as CgTargetSpec};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
    list_elf_symbols,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    ALL_RELEASE_TARGET_TRIPLES, BuildConfig, BuildEnv, CompileConfig, CrossBuildConfig,
    CrossLinkerSession, DiagFormat, MAX_STANDALONE_AOT_BYTES, PackageConfig, ReleaseTargetTriple,
    build_aot, build_cross_target_with_session, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, parse_explicit_release_triple, parse_release_target_triple,
    render_diagnostics, render_targets_report, validate_release_triple_request,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r10_6tgt_{tag}_{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const MULTI_FN_CROSS_APP: &str = r#"sum_range(n: int) -> int = loop i {
  initial .acc = 0;
  while i <= n;
  acc' = acc + i;
}.acc;

weighted_arr_sum(base: int) -> int {
  xs = [base, base + 10, base + 20, base + 30, base + 40];
  xs[0] + xs[1] + xs[2] + xs[3] + xs[4]
}

format_report(total: int, arr_total: int) -> Utf8String {
  mode = if ZED_TARGET_SINGLE_CORE then "st" else "mt";
  fs_tag = if ZED_TARGET_FREESTANDING then "fs" else "hosted";
  ZED_TARGET_OS ++ ":" ++ ZED_TARGET_ARCH ++ ":" ++ Utf8String(ZED_TARGET_PAGE_BYTES)
    ++ ":" ++ mode ++ ":" ++ fs_tag ++ ":sum=" ++ Utf8String(total)
    ++ ":arr=" ++ Utf8String(arr_total) ++ "\n"
}

main(m: MainArgs) -> int {
  total = sum_range(10);
  arr_total = weighted_arr_sum(10);
  m.stdout <- format_report(total, arr_total);
  0
}
"#;

fn u16_le(b: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}

fn u32_le(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

fn u32_be(b: &[u8], off: usize) -> u32 {
    u32::from_be_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

fn u64_le(b: &[u8], off: usize) -> u64 {
    let mut a = [0u8; 8];
    a.copy_from_slice(&b[off..off + 8]);
    u64::from_le_bytes(a)
}

fn find_bytes(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

fn verify_elf64_binary(bytes: &[u8], expected_machine: u16) -> TestRes {
    assert!(bytes.len() >= 64);
    assert_eq!(&bytes[0..4], b"\x7fELF");
    assert_eq!(bytes[4], 2);
    assert_eq!(bytes[5], 1);
    assert_eq!(u16_le(bytes, 18), expected_machine);

    let phoff = usize::try_from(u64_le(bytes, 32))?;
    let phentsize = usize::from(u16_le(bytes, 54));
    let phnum = usize::from(u16_le(bytes, 56));
    assert!(phnum >= 1 && phentsize >= 56);
    let mut load_count = 0usize;
    let mut has_exec_load = false;
    for i in 0..phnum {
        let off = phoff + i * phentsize;
        let p_type = u32_le(bytes, off);
        let p_flags = u32_le(bytes, off + 4);
        if p_type == 1 {
            load_count += 1;
            if (p_flags & 1) != 0 {
                has_exec_load = true;
            }
        }
    }
    assert!(load_count >= 1 && has_exec_load);

    let audit = check_standalone_elf(
        bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(bytes)?.is_empty());
    Ok(())
}

fn verify_macho64_binary(bytes: &[u8], expected_cputype: u32) -> TestRes {
    assert!(bytes.len() >= 32);
    assert_eq!(u32_le(bytes, 0), 0xFEED_FACF);
    assert_eq!(u32_le(bytes, 4), expected_cputype);
    let ncmds = u32_le(bytes, 16) as usize;
    let sizeofcmds = u32_le(bytes, 20) as usize;
    assert!(32 + sizeofcmds <= bytes.len());

    let (mut has_seg, mut has_main, mut has_dylib) = (false, false, false);
    let mut codesig: Option<(usize, usize)> = None;
    let mut off = 32usize;
    for _ in 0..ncmds {
        let cmd = u32_le(bytes, off);
        let cmdsize = u32_le(bytes, off + 4) as usize;
        assert!(cmdsize >= 8 && off + cmdsize <= 32 + sizeofcmds);
        match cmd {
            0x19 => has_seg = true,
            0x8000_0028 => has_main = true,
            0x0C => {
                if find_bytes(&bytes[off..off + cmdsize], b"/usr/lib/libSystem.B.dylib") {
                    has_dylib = true;
                }
            }
            0x1D => {
                let dataoff = u32_le(bytes, off + 8) as usize;
                let datasize = u32_le(bytes, off + 12) as usize;
                codesig = Some((dataoff, datasize));
            }
            _ => {}
        }
        off += cmdsize;
    }
    assert!(has_seg);
    assert!(has_main);
    assert!(has_dylib);
    let (cs_off, cs_len) = codesig.ok_or("missing LC_CODE_SIGNATURE")?;
    assert!(cs_len >= 12 && cs_off + cs_len <= bytes.len());
    assert_eq!(u32_be(bytes, cs_off), 0xFADE_0CC0);
    assert!(find_bytes(
        &bytes[cs_off..cs_off + cs_len],
        &0xFADE_0C02u32.to_be_bytes()
    ));
    assert!(find_bytes(bytes, b"_write") || find_bytes(bytes, b"_exit"));
    Ok(())
}

fn verify_pe32plus_binary(bytes: &[u8], expected_machine: u16) -> TestRes {
    assert!(bytes.len() >= 0x100);
    assert_eq!(&bytes[0..2], b"MZ");
    let pe_off = u32_le(bytes, 0x3C) as usize;
    assert_eq!(&bytes[pe_off..pe_off + 4], b"PE\0\0");
    let coff = pe_off + 4;
    assert_eq!(u16_le(bytes, coff), expected_machine);
    let num_secs = usize::from(u16_le(bytes, coff + 2));
    let opt_size = usize::from(u16_le(bytes, coff + 16));
    let opt = coff + 20;
    assert_eq!(u16_le(bytes, opt), 0x020B);

    let exc_rva = u32_le(bytes, opt + 112 + 3 * 8);
    let exc_size = u32_le(bytes, opt + 112 + 3 * 8 + 4);
    assert!(exc_rva > 0 && exc_size > 0);

    let sec_tbl = opt + opt_size;
    let (mut has_text, mut has_rdata, mut pdata_rva) = (false, false, 0u32);
    for i in 0..num_secs {
        let s = sec_tbl + i * 40;
        let name = &bytes[s..s + 8];
        let vaddr = u32_le(bytes, s + 12);
        let raw_sz = u32_le(bytes, s + 16);
        assert!(raw_sz > 0);
        if name.starts_with(b".text\0") {
            has_text = true;
        } else if name.starts_with(b".rdata\0") {
            has_rdata = true;
        } else if name.starts_with(b".pdata\0") {
            pdata_rva = vaddr;
        }
    }
    assert!(has_text && has_rdata && pdata_rva == exc_rva);
    Ok(())
}

fn verify_wasm_wasi_binary(bytes: &[u8]) -> TestRes {
    assert!(bytes.len() >= 16);
    assert_eq!(&bytes[0..8], b"\0asm\x01\0\0\0");
    assert!(find_bytes(bytes, b"wasi_snapshot_preview1"));
    Ok(())
}

#[test]
fn six_native_plus_wasi_cross_compile_and_structural_binary_audit() -> TestRes {
    let tmp = TempDirGuard::new("all7_struct")?;
    let entry = tmp.path().join("cross_app.zed");
    fs::write(&entry, MULTI_FN_CROSS_APP)?;
    let session = CrossLinkerSession::load()?;

    for &triple in ALL_RELEASE_TARGET_TRIPLES {
        let slug = triple.as_str();
        let out_path = tmp.path().join(format!("app_{slug}"));
        let cfg = CrossBuildConfig::for_triple(triple);
        let built = build_cross_target_with_session(&session, &entry, &out_path, &cfg)?;
        assert!(built.zero_external_sdk);
        assert_eq!(built.target_triple, triple);
        assert_eq!(built.format, triple.bin_format());
        assert!(built.size_bytes > 0 && built.size_bytes < MAX_STANDALONE_AOT_BYTES);

        let bytes = fs::read(&out_path)?;
        assert_eq!(bytes.len() as u64, built.size_bytes);
        match triple {
            ReleaseTargetTriple::X86_64Linux => {
                verify_elf64_binary(&bytes, 62)?;
                #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
                {
                    let run = Command::new(&out_path).output()?;
                    assert!(run.status.success());
                    assert_eq!(
                        String::from_utf8(run.stdout)?,
                        "linux:x86_64:4096:mt:hosted:sum=55:arr=150\n"
                    );
                }
            }
            ReleaseTargetTriple::Aarch64Linux => verify_elf64_binary(&bytes, 183)?,
            ReleaseTargetTriple::X86_64Macos => verify_macho64_binary(&bytes, 0x0100_0007)?,
            ReleaseTargetTriple::Aarch64Macos => verify_macho64_binary(&bytes, 0x0100_000C)?,
            ReleaseTargetTriple::X86_64Windows => verify_pe32plus_binary(&bytes, 0x8664)?,
            ReleaseTargetTriple::Aarch64Windows => verify_pe32plus_binary(&bytes, 0xAA64)?,
            ReleaseTargetTriple::Wasm32Wasi => verify_wasm_wasi_binary(&bytes)?,
        }
    }
    Ok(())
}

#[test]
fn pe_single_core_no_threads_strips_parallel_scheduler_symbols() -> TestRes {
    let sc_src = r#"main() -> int {
  base = if ZED_TARGET_SINGLE_CORE then 100 else 200;
  thr = if ZED_TARGET_HAS_THREADS then 1 else 0;
  fs = if ZED_TARGET_FREESTANDING then 10 else 0;
  base + thr + fs
}
"#;
    let sc_cg = CgTargetSpec::default()
        .single_core()
        .no_threads()
        .freestanding();
    let sc_env = BuildEnv::for_triple(ReleaseTargetTriple::X86_64Linux).with_codegen_spec(sc_cg);
    assert_eq!(
        sc_env.target.to_codegen_target_spec().scheduler(),
        SchedulerModel::SerialCooperative
    );
    let injected = sc_env
        .inject_s0_constants(sc_src)
        .ok_or("expected S0 injection")?;
    assert!(injected.contains("ZED_TARGET_SINGLE_CORE = true;"));
    assert!(injected.contains("ZED_TARGET_HAS_THREADS = false;"));
    assert!(injected.contains("ZED_TARGET_FREESTANDING = true;"));

    let unit = compile_source_with_mode("pe_sc", &injected, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let mt_env = BuildEnv::for_triple(ReleaseTargetTriple::X86_64Linux);
    assert_eq!(
        mt_env.target.to_codegen_target_spec().scheduler(),
        SchedulerModel::HeartbeatWorkStealing
    );
    let tmp = TempDirGuard::new("pe_sc_bin")?;
    let mut bcfg = BuildConfig::new(tmp.path().join("pe_sc_bin"));
    bcfg.strip = false;
    let built = build_aot(&unit, &bcfg)?;
    let elf = fs::read(&built.binary.path)?;
    let syms = list_elf_symbols(&elf)?;
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    assert_eq!(
        String::from_utf8(Command::new(&built.binary.path).output()?.stdout)?.trim(),
        "int:110"
    );
    for forbidden in [
        "zed_rt_par_",
        "zed_rt_sched_",
        "zed_rt_spawn",
        "pthread_create",
    ] {
        assert!(
            !syms.iter().any(|s| s.contains(forbidden)),
            "single-core #noThreads object must not reference `{forbidden}`"
        );
    }
    Ok(())
}

#[test]
fn arch_platform_matrix_and_s0_build_env_parity() -> TestRes {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/lib");
    let tmp = TempDirGuard::new("arch_matrix")?;
    fs::copy(root.join("zed.manifest"), tmp.path().join("zed.manifest"))?;
    let arch_dst = tmp.path().join("arch");
    fs::create_dir_all(&arch_dst)?;
    for entry in fs::read_dir(root.join("arch"))? {
        let p = entry?.path();
        if p.extension().is_some_and(|e| e == "zed") {
            fs::copy(&p, arch_dst.join(p.file_name().ok_or("fname")?))?;
        }
    }
    let drv = tmp.path().join("drv.zed");
    fs::write(
        &drv,
        "import arch.arch_test.{arch_self_check};\nmain() -> int = arch_self_check();\n",
    )?;
    let ws = load_workspace_from_file(
        &drv,
        &PackageConfig {
            syntax_mode: DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !ws.has_errors(),
        "{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode("arch_drv", &linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_int(), Some(707));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // S0 BuildEnv + ReleaseTargetTriple parity across all 7 targets.
    assert_eq!(
        ReleaseTargetTriple::X86_64Macos
            .target_spec()
            .page_size_bytes,
        4_096
    );
    assert_eq!(
        ReleaseTargetTriple::Aarch64Macos
            .target_spec()
            .page_size_bytes,
        16_384
    );
    for (idx, &t) in ALL_RELEASE_TARGET_TRIPLES.iter().enumerate() {
        assert_eq!(ReleaseTargetTriple::from_index(idx as u8), Some(t));
        assert_eq!(t.index() as usize, idx);
        assert_eq!(parse_release_target_triple(t.as_str()), Some(t));
        assert_eq!(parse_explicit_release_triple(t.as_str()), Some(t));
        assert!(!t.arch().is_empty() && !t.abi_profile().is_empty() && t.ptr_bits() >= 32);
        let env = BuildEnv::for_triple(t);
        assert!(env.is_hermetic());
        assert_eq!(env.digest(), BuildEnv::for_triple(t).digest());
        let cg = env.target.to_codegen_target_spec();
        if t == ReleaseTargetTriple::Wasm32Wasi {
            assert_eq!(cg.scheduler(), SchedulerModel::SerialCooperative);
            assert_eq!(t.default_extension(), Some("wasm"));
            assert!(!t.is_unix_executable());
            assert!(t.can_execute_on_host("x86_64", "linux"));
        } else if t.os() == "windows" {
            assert_eq!(t.default_extension(), Some("exe"));
            assert!(!t.is_unix_executable());
        } else {
            assert_eq!(t.default_extension(), None);
            assert!(t.is_unix_executable());
        }
        assert!(validate_release_triple_request(t, None).is_ok());
        assert!(validate_release_triple_request(t, Some("pure-zed")).is_ok());
    }
    assert_eq!(ReleaseTargetTriple::from_index(99), None);
    assert_eq!(parse_explicit_release_triple("cpu"), None);
    assert_eq!(parse_release_target_triple("no-such-triple"), None);
    assert!(
        validate_release_triple_request(ReleaseTargetTriple::X86_64Linux, Some("bogus")).is_err()
    );
    assert!(
        validate_release_triple_request(ReleaseTargetTriple::X86_64Linux, Some("cranelift"))
            .is_err()
    );
    let env_lx = BuildEnv::for_triple(ReleaseTargetTriple::X86_64Linux);
    assert_eq!(env_lx.inject_s0_constants("main() -> int = 1;\n"), None);
    assert_eq!(
        env_lx.inject_s0_constants("ZED_TARGET_OS = \"custom\";\nmain() -> int = 1;\n"),
        None
    );
    assert!(
        env_lx
            .inject_s0_constants("x = MY_ZED_TARGET_OS ++ ZED_TARGET_OS")
            .is_some()
    );
    assert!(!ReleaseTargetTriple::Aarch64Macos.can_execute_on_host("x86_64", "linux"));
    assert!(render_targets_report(true).contains("\"release_targets\":["));
    assert!(render_targets_report(false).contains("zero_external_sdk=true"));
    Ok(())
}
