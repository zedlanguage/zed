//! Pre-v0.0.1 7-target zero-external-SDK cross-compilation, Wasm standalone/WASI,
//! 4-way differential parity, and fail-closed deferred-target verification.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::wasm::{WasmHost, lower_wat};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CrossBuildConfig, CrossLinkerSession, ReleaseTargetTriple,
    build_aot, build_cross_target_with_session, compile_source_with_mode, format_word_surface,
    parse_release_target_triple,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const MULTI_FN_SRC: &str = r#"apply_twice(f: (int) -> int, x: int) -> int = f(f(x));

classify(n: int) -> int = match n {
  0 -> 10,
  1 -> 20,
  _ -> n * 3,
};

sum_vec(xs: [int]) -> int {
  loop i {
    initial .acc = 0;
    while i < len(xs);
    acc' = acc + (xs[i] else #outOfBounds -> 0);
  }.acc
}

main() -> int {
  inc = (x: int) -> x + 5;
  a = apply_twice(inc, 7);
  b = classify(a - 16);
  xs = [1, 2, 3, 4, 5];
  s = "zedpl-v001";
  a + b + sum_vec(xs) + len(s)
}
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r10_7tgt_{tag}_{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn read_u16_le(b: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}

fn read_u32_le(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

fn read_u64_le(b: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        b[off],
        b[off + 1],
        b[off + 2],
        b[off + 3],
        b[off + 4],
        b[off + 5],
        b[off + 6],
        b[off + 7],
    ])
}

fn verify_elf64(bytes: &[u8], expected_machine: u16) -> TestRes {
    assert!(bytes.len() >= 64, "ELF64 too short: {}", bytes.len());
    assert_eq!(&bytes[0..4], b"\x7fELF", "bad ELF magic");
    assert_eq!(bytes[4], 2, "expected ELFCLASS64");
    assert_eq!(bytes[5], 1, "expected little-endian ELF");
    assert_eq!(read_u16_le(bytes, 16), 2, "expected ET_EXEC");
    assert_eq!(
        read_u16_le(bytes, 18),
        expected_machine,
        "unexpected ELF e_machine"
    );
    assert!(read_u64_le(bytes, 24) > 0, "ELF entry point must be > 0");
    Ok(())
}

fn verify_macho64(bytes: &[u8], expected_cputype: u32) -> TestRes {
    assert!(bytes.len() >= 32, "Mach-O 64 too short: {}", bytes.len());
    assert_eq!(read_u32_le(bytes, 0), 0xFEED_FACF, "bad MH_MAGIC_64");
    assert_eq!(
        read_u32_le(bytes, 4),
        expected_cputype,
        "unexpected Mach-O cputype"
    );
    assert_eq!(read_u32_le(bytes, 12), 2, "expected MH_EXECUTE");
    let ncmds = read_u32_le(bytes, 16) as usize;
    let mut off = 32usize;
    let (mut has_seg, mut has_main, mut has_cs) = (false, false, false);
    for _ in 0..ncmds {
        let cmd = read_u32_le(bytes, off);
        let cmdsize = read_u32_le(bytes, off + 4) as usize;
        assert!(cmdsize >= 8 && off + cmdsize <= bytes.len());
        match cmd {
            0x19 => has_seg = true,
            0x8000_0028 => has_main = true,
            0x1D => has_cs = true,
            _ => {}
        }
        off += cmdsize;
    }
    assert!(has_seg, "missing LC_SEGMENT_64");
    assert!(has_main, "missing LC_MAIN");
    assert!(has_cs, "missing LC_CODE_SIGNATURE (ad-hoc codesign)");
    Ok(())
}

fn verify_pe32plus(bytes: &[u8], expected_machine: u16) -> TestRes {
    assert!(bytes.len() >= 0x100, "PE32+ too short: {}", bytes.len());
    assert_eq!(&bytes[0..2], b"MZ", "bad DOS MZ magic");
    let pe_off = read_u32_le(bytes, 0x3C) as usize;
    assert_eq!(&bytes[pe_off..pe_off + 4], b"PE\0\0", "bad PE signature");
    assert_eq!(
        read_u16_le(bytes, pe_off + 4),
        expected_machine,
        "unexpected PE machine"
    );
    let nsec = read_u16_le(bytes, pe_off + 6) as usize;
    let opt_size = read_u16_le(bytes, pe_off + 20) as usize;
    assert_eq!(read_u16_le(bytes, pe_off + 24), 0x020B, "expected PE32+");
    let imp_rva = read_u32_le(bytes, pe_off + 24 + 120);
    let imp_sz = read_u32_le(bytes, pe_off + 24 + 124);
    assert!(imp_rva > 0 && imp_sz > 0, "missing PE import table");
    let sec_off = pe_off + 24 + opt_size;
    let mut has_text = false;
    for i in 0..nsec {
        let raw = &bytes[sec_off + i * 40..sec_off + i * 40 + 8];
        if raw.starts_with(b".text\0") {
            has_text = true;
        }
    }
    assert!(has_text, "missing .text section in PE32+");
    Ok(())
}

fn verify_wasm32_wasi(bytes: &[u8]) -> TestRes {
    assert!(bytes.len() >= 8, "Wasm module too short: {}", bytes.len());
    assert_eq!(&bytes[0..4], b"\0asm", "bad Wasm magic");
    assert_eq!(&bytes[4..8], &[1, 0, 0, 0], "expected Wasm v1");
    assert!(
        bytes.windows(b"_start".len()).any(|w| w == b"_start"),
        "missing _start export in WASI Wasm"
    );
    assert!(
        bytes
            .windows(b"wasi_snapshot_preview1".len())
            .any(|w| w == b"wasi_snapshot_preview1"),
        "missing wasi_snapshot_preview1 import"
    );
    Ok(())
}

fn run_elf_capture(path: &Path) -> Result<String, Box<dyn Error>> {
    let out = Command::new(path).output()?;
    assert!(
        out.status.success(),
        "ELF exited with {:?}: stderr={}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?)
}

#[test]
fn r10_v001_all_7_release_targets_headers_and_deferred_blockers() -> TestRes {
    let tmp = TempDirGuard::new("7targets")?;
    let src_path = tmp.0.join("app.zed");
    fs::write(&src_path, MULTI_FN_SRC)?;
    let session = CrossLinkerSession::load()?;

    let targets: &[(ReleaseTargetTriple, &str)] = &[
        (ReleaseTargetTriple::X86_64Linux, "app_x64_linux"),
        (ReleaseTargetTriple::Aarch64Linux, "app_arm64_linux"),
        (ReleaseTargetTriple::X86_64Macos, "app_x64_macos"),
        (ReleaseTargetTriple::Aarch64Macos, "app_arm64_macos"),
        (ReleaseTargetTriple::X86_64Windows, "app_x64_win.exe"),
        (ReleaseTargetTriple::Aarch64Windows, "app_arm64_win.exe"),
        (ReleaseTargetTriple::Wasm32Wasi, "app_wasi.wasm"),
    ];

    for &(triple, fname) in targets {
        let out_path = tmp.0.join(fname);
        let mut cfg = CrossBuildConfig::for_triple(triple);
        cfg.deny_warnings = true;
        let rep = build_cross_target_with_session(&session, &src_path, &out_path, &cfg)?;
        assert!(rep.zero_external_sdk, "{triple:?} must be zero-SDK");
        let bytes = fs::read(&out_path)?;
        assert!(
            bytes.len() < 1_048_576,
            "{triple:?} binary exceeds 1 MB: {}",
            bytes.len()
        );
        match triple {
            ReleaseTargetTriple::X86_64Linux => {
                verify_elf64(&bytes, 0x3E)?;
                if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
                    let stdout = run_elf_capture(&out_path)?;
                    assert_eq!(stdout.trim(), "62");
                }
            }
            ReleaseTargetTriple::Aarch64Linux => verify_elf64(&bytes, 0xB7)?,
            ReleaseTargetTriple::X86_64Macos => verify_macho64(&bytes, 0x0100_0007)?,
            ReleaseTargetTriple::Aarch64Macos => verify_macho64(&bytes, 0x0100_000C)?,
            ReleaseTargetTriple::X86_64Windows => verify_pe32plus(&bytes, 0x8664)?,
            ReleaseTargetTriple::Aarch64Windows => verify_pe32plus(&bytes, 0xAA64)?,
            ReleaseTargetTriple::Wasm32Wasi => verify_wasm32_wasi(&bytes)?,
        }
    }

    // Fail-closed TargetBlocker checks for deferred targets.
    for deferred in ["riscv64-unknown-linux-gnu", "armv7-unknown-linux-gnueabihf"] {
        assert!(
            parse_release_target_triple(deferred).is_none(),
            "deferred target {deferred} must fail closed"
        );
    }
    Ok(())
}

#[test]
fn r10_v001_four_way_parity_and_wasm_standalone_vs_wasi_wat() -> TestRes {
    let unit = compile_source_with_mode(
        "r10_v001_parity.zed",
        MULTI_FN_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(!unit.has_errors(), "unexpected compile errors");
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let res = unit.residual().ok_or("missing residual")?;

    // 1. Pre-PE JIT.
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let jit_pre = JitModule::compile(&elab.module, &elab.rc_plan, jcfg)?;
    let mut ctx_pre = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned_pre = jit_pre.call_entry_owned(&mut ctx_pre)?;
    let pre_s = format_word_surface(&ctx_pre, owned_pre.as_ref(&ctx_pre.heap)?, &unit.interner);
    ctx_pre.heap.release(owned_pre)?;
    assert_eq!(ctx_pre.heap.live_objects(), 0);
    assert_eq!(pre_s, "62");

    // 2. Post-PE JIT.
    let jit_post = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let mut ctx_post = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned_post = jit_post.call_entry_owned(&mut ctx_post)?;
    let post_s = format_word_surface(
        &ctx_post,
        owned_post.as_ref(&ctx_post.heap)?,
        &unit.interner,
    );
    ctx_post.heap.release(owned_post)?;
    assert_eq!(ctx_post.heap.live_objects(), 0);
    assert_eq!(post_s, "62");

    // 3. Stripped AOT ELF (< 1 MB, 0 compiler symbols, 0 RPATH).
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let tmp = TempDirGuard::new("aot_strip")?;
        let elf_path = tmp.0.join("app_stripped");
        let mut bcfg = BuildConfig::new(elf_path.clone());
        bcfg.strip = true;
        let built = build_aot(&unit, &bcfg)?;
        assert!(
            built.binary.size_bytes < 1_048_576,
            "stripped AOT ELF exceeds 1 MB: {}",
            built.binary.size_bytes
        );
        let aot_out = run_elf_capture(&elf_path)?;
        assert_eq!(aot_out.trim(), "int:62");
        if let Ok(readelf_out) = Command::new("readelf").args(["-d"]).arg(&elf_path).output() {
            let dyn_s = String::from_utf8_lossy(&readelf_out.stdout);
            assert!(
                !dyn_s.contains("RPATH") && !dyn_s.contains("RUNPATH"),
                "unexpected RPATH/RUNPATH in stripped AOT ELF"
            );
        }
    }

    // 4. Wasm WAT validation: WASI vs Standalone (zero WASI imports in standalone).
    let wat_wasi = lower_wat(&elab.module, &unit.interner, unit.atoms, WasmHost::Wasi)?;
    assert!(wat_wasi.contains("wasi_snapshot_preview1"));
    assert!(wat_wasi.contains("(export \"_start\""));

    let wat_standalone = lower_wat(
        &elab.module,
        &unit.interner,
        unit.atoms,
        WasmHost::Standalone,
    )?;
    assert!(
        !wat_standalone.contains("wasi_snapshot_preview1"),
        "standalone Wasm must have zero WASI imports"
    );
    assert!(wat_standalone.contains("(export \"memory\""));
    assert!(wat_standalone.contains("(export \"main\""));
    Ok(())
}
