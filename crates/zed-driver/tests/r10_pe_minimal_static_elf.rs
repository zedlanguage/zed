//! End-to-end tests for the PE-driven Minimal-Runtime Static-Syscall Linux ELF64 fast path:
//! - Zero-dependency `< 1 KB` static ELF64 (zero `PT_INTERP`, zero `PT_DYNAMIC`, zero `libc.so.6`)
//! - S0 PE constant-folded expressions, multi-write coalescing, stderr, exit codes, large payloads
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`)
//! - Fail-closed negative controls (dynamic `m.args`, `strip = false`)
//! - Byte-for-byte lockstep parity between Rust `static_syscall_elf.rs` and pure-Zed
//!   `zed/selfhost/codegen/static_syscall_elf.zed` for both `x86_64` and `aarch64`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, MinimalStaticPlan, StaticElfArch, StaticWrite, check_standalone_elf,
    emit_minimal_static_elf,
};
use zed_driver::{
    AotOutputMode, BuildConfig, CompileConfig, OracleConfig, PortCaps, RunConfig, SyntaxMode,
    build_aot, compile_source_with_mode, run_jit, verify_cli_differential_with_mode,
    verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-r10-static-elf-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn elf_has_phdr_type(bytes: &[u8], target_type: u32) -> bool {
    let (Some(phoff_b), Some(phent_b), Some(phnum_b)) = (
        bytes.get(32..40).and_then(|s| <[u8; 8]>::try_from(s).ok()),
        bytes.get(54..56).and_then(|s| <[u8; 2]>::try_from(s).ok()),
        bytes.get(56..58).and_then(|s| <[u8; 2]>::try_from(s).ok()),
    ) else {
        return false;
    };
    if bytes.get(0..4) != Some(b"\x7fELF".as_slice()) {
        return false;
    }
    let phoff = u64::from_le_bytes(phoff_b) as usize;
    let phentsize = u16::from_le_bytes(phent_b) as usize;
    let phnum = u16::from_le_bytes(phnum_b) as usize;
    for i in 0..phnum {
        let off = phoff + i * phentsize;
        if let Some(pt_b) = bytes
            .get(off..off + 4)
            .and_then(|s| <[u8; 4]>::try_from(s).ok())
            && u32::from_le_bytes(pt_b) == target_type
        {
            return true;
        }
    }
    false
}

fn build_cli_exe(
    src: &str,
    exe: &Path,
    strip: bool,
    output_mode: AotOutputMode,
) -> Result<Vec<u8>, Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "static_elf_case.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let mut bcfg = BuildConfig::new(exe.to_path_buf());
    bcfg.strip = strip;
    bcfg.emit_dwarf = !strip;
    bcfg.output_mode = output_mode;
    bcfg.port_caps = PortCaps {
        stdout: true,
        stderr: true,
        ..PortCaps::default()
    };
    let _built = build_aot(&unit, &bcfg)?;
    Ok(fs::read(exe)?)
}

fn assert_pure_static_elf(bytes: &[u8], max_bytes: usize) -> TestRes {
    assert!(
        bytes.len() <= max_bytes,
        "expected static ELF <= {max_bytes} B, got {} B",
        bytes.len()
    );
    assert!(
        !elf_has_phdr_type(bytes, 3),
        "static ELF must not have PT_INTERP"
    );
    assert!(
        !elf_has_phdr_type(bytes, 2),
        "static ELF must not have PT_DYNAMIC"
    );
    let summary = check_standalone_elf(bytes, COMPILER_SYMBOL_DENYLIST, Some(max_bytes as u64))?;
    assert_eq!(summary.debug_bytes, 0);
    assert_eq!(summary.symbol_count, 0);
    Ok(())
}

#[test]
fn hello_world_emits_tiny_static_elf_and_four_way_parity() -> TestRes {
    let src = "main(m: MainArgs) {\n    m.stdout <- \"Hello, World!\\n\";\n}\n";
    let tmp = TmpDir::new("hello")?;
    let exe = tmp.0.join("hello_static");
    let bytes = build_cli_exe(src, &exe, true, AotOutputMode::PrintResult)?;
    assert_pure_static_elf(&bytes, 1024)?;

    let out = Command::new(&exe).output()?;
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(out.stdout, b"Hello, World!\n");
    assert!(out.stderr.is_empty());

    if let Ok(ldd) = Command::new("ldd").arg(&exe).output() {
        let combined = format!(
            "{}{}",
            String::from_utf8_lossy(&ldd.stdout),
            String::from_utf8_lossy(&ldd.stderr)
        );
        assert!(
            !combined.contains("libc.so") && !combined.contains("libgcc_s.so"),
            "unexpected dynamic dependency in ldd output: {combined}"
        );
    }

    let rep = verify_cli_differential_with_mode(
        "pe_static_hello",
        src,
        &["./hello_static"],
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.aot_stdout, b"Hello, World!\n");
    assert!(rep.aot_stderr.is_empty());
    assert_eq!(rep.exit_code, 0);
    assert_eq!(rep.aot_stdout, out.stdout);
    Ok(())
}

#[test]
fn pe_folded_multi_write_stderr_exit_code_and_large_payload() -> TestRes {
    let tmp = TmpDir::new("variants")?;

    // 1. S0 PE constant-folded arithmetic + interpolation.
    let fold_src = "main(m: MainArgs) {\n    x = 6 * 7;\n    m.stdout <- \"ans=${x}\\n\";\n}\n";
    let fold_exe = tmp.0.join("fold_static");
    let fold_bytes = build_cli_exe(fold_src, &fold_exe, true, AotOutputMode::PrintResult)?;
    assert_pure_static_elf(&fold_bytes, 1024)?;
    let fold_out = Command::new(&fold_exe).output()?;
    assert_eq!(fold_out.status.code(), Some(0));
    assert_eq!(fold_out.stdout, b"ans=42\n");
    assert!(fold_out.stderr.is_empty());

    // 2. Multi-write coalescing + stderr + non-zero exit code.
    let multi_src = "\
main(m: MainArgs) -> int {
    m.stdout <- \"alpha-\";
    m.stdout <- \"beta\\n\";
    m.stderr <- \"warn\\n\";
    7
}
";
    let multi_exe = tmp.0.join("multi_static");
    let multi_bytes = build_cli_exe(multi_src, &multi_exe, true, AotOutputMode::PrintResult)?;
    assert_pure_static_elf(&multi_bytes, 1024)?;
    let multi_out = Command::new(&multi_exe).output()?;
    assert_eq!(multi_out.status.code(), Some(7));
    assert_eq!(multi_out.stdout, b"alpha-beta\n");
    assert_eq!(multi_out.stderr, b"warn\n");
    let multi_rep = verify_cli_differential_with_mode(
        "pe_static_multi",
        multi_src,
        &["./multi_static"],
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(multi_rep.exit_code, 7);
    assert_eq!(multi_rep.aot_stdout, b"alpha-beta\n");
    assert_eq!(multi_rep.aot_stderr, b"warn\n");

    // 3. Empty stdout CLI program.
    let empty_src = "main(m: MainArgs) -> int { 0 }\n";
    let empty_exe = tmp.0.join("empty_static");
    let empty_bytes = build_cli_exe(empty_src, &empty_exe, true, AotOutputMode::PrintResult)?;
    assert_pure_static_elf(&empty_bytes, 600)?;
    let empty_out = Command::new(&empty_exe).output()?;
    assert_eq!(empty_out.status.code(), Some(0));
    assert!(empty_out.stdout.is_empty());
    assert!(empty_out.stderr.is_empty());

    // 4. Large constant payload (> 4 KiB).
    let big_str = "Z".repeat(8192);
    let big_src = format!("main(m: MainArgs) {{\n    m.stdout <- \"{big_str}\";\n}}\n");
    let big_exe = tmp.0.join("big_static");
    let big_bytes = build_cli_exe(&big_src, &big_exe, true, AotOutputMode::PrintResult)?;
    assert_pure_static_elf(&big_bytes, 9216)?;
    let big_out = Command::new(&big_exe).output()?;
    assert_eq!(big_out.status.code(), Some(0));
    assert_eq!(big_out.stdout, big_str.as_bytes());
    Ok(())
}

#[test]
fn zero_arg_and_fail_closed_negative_controls() -> TestRes {
    let tmp = TmpDir::new("neg")?;

    // 1. 0-arg `main() -> int = 42` in PrintResult mode emits tiny static ELF printing `int:42\n`.
    let z0_src = "main() -> int = 42;\n";
    let z0_exe = tmp.0.join("zero_arg_static");
    let z0_bytes = build_cli_exe(z0_src, &z0_exe, true, AotOutputMode::PrintResult)?;
    assert_pure_static_elf(&z0_bytes, 1024)?;
    let z0_out = Command::new(&z0_exe).output()?;
    assert_eq!(z0_out.status.code(), Some(0));
    assert_eq!(z0_out.stdout, b"int:42\n");
    let z0_rep = verify_differential("pe_static_z0", z0_src, &OracleConfig::default())?;
    assert_eq!(z0_rep.aot_canonical, "int:42");

    // 2. Dynamic `m.args[1]` read MUST fail closed to normal AOT ELF and still work identically.
    let dyn_src = "\
main(m: MainArgs) {
    arg = m.args[1] else #outOfBounds -> \"fallback\";
    m.stdout <- arg;
    m.stdout <- \"\\n\";
}
";
    let dyn_exe = tmp.0.join("dyn_args");
    let dyn_bytes = build_cli_exe(dyn_src, &dyn_exe, true, AotOutputMode::PrintResult)?;
    assert!(
        elf_has_phdr_type(&dyn_bytes, 3) || dyn_bytes.len() > 4096,
        "dynamic m.args program must fall back to full runtime AOT ELF"
    );
    let dyn_out = Command::new(&dyn_exe).arg("hello-arg").output()?;
    assert_eq!(dyn_out.status.code(), Some(0));
    assert_eq!(dyn_out.stdout, b"hello-arg\n");

    // 3. `strip = false` bypasses the minimal static fast path so debug/symbols are preserved.
    let hello_src = "main(m: MainArgs) {\n    m.stdout <- \"unstripped\\n\";\n}\n";
    let unstripped_exe = tmp.0.join("unstripped_hello");
    let unstripped_bytes = build_cli_exe(
        hello_src,
        &unstripped_exe,
        false,
        AotOutputMode::PrintResult,
    )?;
    assert!(
        unstripped_bytes.len() > 4096,
        "unstripped build must keep full runtime + symbols"
    );
    let unstripped_out = Command::new(&unstripped_exe).output()?;
    assert_eq!(unstripped_out.status.code(), Some(0));
    assert_eq!(unstripped_out.stdout, b"unstripped\n");
    Ok(())
}

fn parse_surface_byte_vec(surface: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let trimmed = surface.trim();
    let inner = trimmed
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| format!("expected byte array surface, got {trimmed}"))?;
    if inner.trim().is_empty() {
        return Ok(Vec::new());
    }
    inner
        .split(',')
        .map(|tok| {
            let v: i64 = tok.trim().parse()?;
            Ok(u8::try_from(v)?)
        })
        .collect()
}

#[test]
fn pure_zed_selfhost_mirror_matches_rust_byte_for_byte_x86_64_and_aarch64() -> TestRes {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let zed_path = manifest_dir.join("../../zed/selfhost/codegen/static_syscall_elf.zed");
    let mirror_src = fs::read_to_string(&zed_path)?;

    let plan = MinimalStaticPlan {
        writes: vec![
            StaticWrite {
                fd: 1,
                bytes: b"Hello, World!\n".to_vec(),
            },
            StaticWrite {
                fd: 2,
                bytes: b"err-line\n".to_vec(),
            },
        ],
        exit_code: 7,
    };

    for (arch_tag, rust_arch) in [
        ("#x86_64", StaticElfArch::X86_64),
        ("#aarch64", StaticElfArch::Aarch64),
    ] {
        let driver = format!(
            concat!(
                "\n{src}\n\n",
                "main() -> [int] {{\n",
                "  w0 = push_static_write([], 1, [72, 101, 108, 108, 111, 44, 32]);\n",
                "  w1 = push_static_write(w0, 1, [87, 111, 114, 108, 100, 33, 10]);\n",
                "  w2 = push_static_write(w1, 2, [101, 114, 114, 45, 108, 105, 110, 101, 10]);\n",
                "  emit_minimal_static_elf(",
                "MinimalStaticPlan(writes: w2, exit_code: 7), {arch})\n",
                "}}\n",
            ),
            src = mirror_src,
            arch = arch_tag
        );
        let unit = compile_source_with_mode(
            "static_syscall_elf_parity.zed",
            &driver,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors(),
            "selfhost mirror compile errors:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
        let res = run_jit(&unit, &RunConfig::default(), None)?;
        assert_eq!(res.live_objects, 0);
        let zed_bytes = parse_surface_byte_vec(&res.surface)?;
        let rust_bytes = emit_minimal_static_elf(&plan, rust_arch);
        assert_eq!(
            zed_bytes, rust_bytes,
            "pure-Zed static_syscall_elf.zed diverged from Rust for {arch_tag}"
        );
    }
    Ok(())
}

#[test]
fn pipeline_aot_error_paths_fail_closed() -> TestRes {
    let tmp = TmpDir::new("err_paths")?;
    let bad_unit = compile_source_with_mode(
        "bad.zed",
        "main() -> int = undefined_ident;\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(bad_unit.has_errors());
    let mut cfg_bad = BuildConfig::new(tmp.0.join("bad_exe"));
    cfg_bad.strip = true;
    assert!(build_aot(&bad_unit, &cfg_bad).is_err());
    cfg_bad.strip = false;
    assert!(build_aot(&bad_unit, &cfg_bad).is_err());

    let ok_unit = compile_source_with_mode(
        "ok.zed",
        "main(m: MainArgs) {\n    m.stdout <- \"ok\\n\";\n}\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!ok_unit.has_errors());
    let mut cfg_dir = BuildConfig::new(tmp.0.clone());
    cfg_dir.strip = true;
    cfg_dir.port_caps = PortCaps {
        stdout: true,
        stderr: true,
        ..PortCaps::default()
    };
    assert!(build_aot(&ok_unit, &cfg_dir).is_err());
    cfg_dir.strip = false;
    assert!(build_aot(&ok_unit, &cfg_dir).is_err());
    assert!(zed_driver::size_source("bad.zed", "main() -> int = undefined_ident;\n").is_err());

    let blocker = tmp.0.join("regular_file");
    fs::write(&blocker, b"x")?;
    let mut cfg_parent = BuildConfig::new(blocker.join("nested").join("exe"));
    cfg_parent.strip = true;
    cfg_parent.port_caps = cfg_dir.port_caps.clone();
    assert!(build_aot(&ok_unit, &cfg_parent).is_err());

    let huge = format!(
        "main(m: MainArgs) {{\n    m.stdout <- \"{}\";\n}}\n",
        "A".repeat(1_050_000)
    );
    let huge_unit = compile_source_with_mode(
        "huge.zed",
        &huge,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!huge_unit.has_errors());
    let mut cfg_huge = BuildConfig::new(tmp.0.join("huge_exe"));
    cfg_huge.strip = true;
    cfg_huge.port_caps = cfg_dir.port_caps;
    assert!(build_aot(&huge_unit, &cfg_huge).is_err());
    let huge_obj = zed_driver::emit_aot_object(&huge_unit, &cfg_huge)?;
    assert!(zed_driver::link_aot_object(&huge_obj, &cfg_huge).is_err());
    Ok(())
}
