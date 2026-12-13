//! Shared helpers and binary-container verifiers for `r10_cross_target_cli_parity`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, ReleaseTargetTriple, audit_cross_binary,
    parse_explicit_release_triple, parse_release_target_triple,
};

pub type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_cross_cli_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn locate_or_build_zedc() -> Result<PathBuf, Box<dyn Error>> {
    if let Ok(p) = std::env::var("CARGO_BIN_EXE_zedc") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Ok(pb);
        }
    }
    let exe = std::env::current_exe()?;
    for anc in exe.ancestors().skip(1) {
        let cand = anc.join("zedc");
        if cand.is_file() {
            return Ok(cand);
        }
    }
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out = Command::new("cargo")
        .current_dir(&root)
        .args(["build", "--offline", "-p", "zedc", "--bin", "zedc"])
        .output()?;
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let target_dir = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("build/cargo"));
    let cand = target_dir.join("debug/zedc");
    assert!(cand.is_file(), "missing zedc at {}", cand.display());
    Ok(cand)
}

pub fn run_zedc(
    zedc: &Path,
    cwd: &Path,
    args: &[&str],
    zero_path: bool,
) -> Result<Output, Box<dyn Error>> {
    let mut cmd = Command::new(zedc);
    cmd.current_dir(cwd).args(args);
    if zero_path {
        cmd.env("PATH", "/nonexistent");
    }
    Ok(cmd.output()?)
}

pub fn find_subslice(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

pub fn json_str_field<'a>(json: &'a str, key: &str) -> Option<&'a str> {
    let needle = format!("\"{key}\":\"");
    let start = json.find(&needle)? + needle.len();
    let end = json[start..].find('"')?;
    Some(&json[start..start + end])
}

pub fn json_num_field(json: &str, key: &str) -> Option<u64> {
    let needle = format!("\"{key}\":");
    let start = json.find(&needle)? + needle.len();
    let end = json[start..]
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(json.len() - start);
    json[start..start + end].parse().ok()
}

pub const APP_MAIN_ARGS_SRC: &str = r#"sum_sq(n: int) -> int = loop i {
  initial .acc = 0;
  while i <= n;
  acc' = acc + i * i;
}.acc;

tag_msg(prefix: Utf8String, total: int) -> Utf8String = prefix ++ "=" ++ Utf8String(total) ++ "\n";

main(m: MainArgs) -> int {
  total = sum_sq(10);
  m.stdout <- tag_msg("sum_sq", total);
  m.stderr <- "audit:ok\n";
  42
}
"#;

pub const PURE_PARITY_SRC: &str = r#"sum_sq(n: int) -> int = loop i {
  initial .acc = 0;
  while i <= n;
  acc' = acc + i * i;
}.acc;

main() -> int = sum_sq(10) + 15;
"#;

pub fn verify_target_binary(triple: ReleaseTargetTriple, bin: &Path, bytes: &[u8]) -> TestRes {
    audit_cross_binary(triple, bytes)?;
    match triple {
        ReleaseTargetTriple::X86_64Linux => verify_linux_elf(bin, bytes, 62, true),
        ReleaseTargetTriple::Aarch64Linux => verify_linux_elf(bin, bytes, 183, false),
        ReleaseTargetTriple::X86_64Macos => verify_macho(bytes, 0x0100_0007),
        ReleaseTargetTriple::Aarch64Macos => verify_macho(bytes, 0x0100_000C),
        ReleaseTargetTriple::X86_64Windows => verify_pe(bytes, 0x8664),
        ReleaseTargetTriple::Aarch64Windows => verify_pe(bytes, 0xAA64),
        ReleaseTargetTriple::Wasm32Wasi => verify_wasm(bin, bytes),
    }
}

fn verify_linux_elf(bin: &Path, bytes: &[u8], want_mach: u16, run_native: bool) -> TestRes {
    assert_eq!(&bytes[0..4], b"\x7fELF");
    assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), want_mach);
    let sum = check_standalone_elf(
        bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(sum.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(extract_elf_rpaths(bytes)?.is_empty());
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    if run_native {
        let out = Command::new(bin).output()?;
        assert_eq!(out.status.code(), Some(42));
        assert_eq!(String::from_utf8(out.stdout)?, "sum_sq=385\n");
        assert_eq!(String::from_utf8(out.stderr)?, "audit:ok\n");
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    let _ = (bin, run_native);
    Ok(())
}

fn verify_macho(bytes: &[u8], want_cpu: u32) -> TestRes {
    assert_eq!(u32::from_le_bytes(bytes[0..4].try_into()?), 0xFEED_FACF);
    assert_eq!(u32::from_le_bytes(bytes[4..8].try_into()?), want_cpu);
    assert!(find_subslice(bytes, b"/usr/lib/libSystem.B.dylib"));
    assert!(
        bytes
            .windows(4)
            .any(|w| u32::from_be_bytes([w[0], w[1], w[2], w[3]]) == 0xFADE_0CC0)
    );
    assert!(
        bytes
            .windows(4)
            .any(|w| u32::from_be_bytes([w[0], w[1], w[2], w[3]]) == 0xFADE_0C02)
    );
    Ok(())
}

fn verify_pe(bytes: &[u8], want_mach: u16) -> TestRes {
    assert_eq!(&bytes[0..2], b"MZ");
    let off = u32::from_le_bytes(bytes[0x3c..0x40].try_into()?) as usize;
    assert_eq!(&bytes[off..off + 4], b"PE\0\0");
    assert_eq!(
        u16::from_le_bytes([bytes[off + 4], bytes[off + 5]]),
        want_mach
    );
    assert_eq!(
        u16::from_le_bytes([bytes[off + 24], bytes[off + 25]]),
        0x020B
    );
    assert!(find_subslice(bytes, b"kernel32.dll"));
    assert!(find_subslice(bytes, b"GetStdHandle") && find_subslice(bytes, b"WriteFile"));
    assert!(find_subslice(bytes, b".pdata") && find_subslice(bytes, b".reloc"));
    Ok(())
}

fn verify_wasm(bin: &Path, bytes: &[u8]) -> TestRes {
    assert_eq!(&bytes[0..8], b"\x00asm\x01\x00\x00\x00");
    assert!(find_subslice(bytes, b"wasi_snapshot_preview1"));
    assert!(find_subslice(bytes, b"fd_write") && find_subslice(bytes, b"proc_exit"));
    assert!(find_subslice(bytes, b"_start") && find_subslice(bytes, b"memory"));
    if let Ok(st) = Command::new("wasm-validate").arg(bin).status() {
        assert!(st.success(), "wasm-validate rejected emitted WASI binary");
    }
    if let Ok(out) = Command::new("wasmtime").arg(bin).output() {
        assert_eq!(out.status.code(), Some(42));
        assert_eq!(String::from_utf8(out.stdout)?, "sum_sq=385\n");
        assert_eq!(String::from_utf8(out.stderr)?, "audit:ok\n");
    }
    Ok(())
}

pub fn assert_all_aliases() {
    use ReleaseTargetTriple as T;
    let aliases = [
        ("x86_64-unknown-linux-gnu", T::X86_64Linux),
        ("x86_64-unknown-linux-musl", T::X86_64Linux),
        ("linux-x86_64", T::X86_64Linux),
        ("aarch64-unknown-linux-gnu", T::Aarch64Linux),
        ("aarch64-unknown-linux-musl", T::Aarch64Linux),
        ("linux-aarch64", T::Aarch64Linux),
        ("x86_64-apple-darwin", T::X86_64Macos),
        ("macos-x86_64", T::X86_64Macos),
        ("aarch64-apple-darwin", T::Aarch64Macos),
        ("macos-aarch64", T::Aarch64Macos),
        ("x86_64-pc-windows-msvc", T::X86_64Windows),
        ("x86_64-pc-windows-gnu", T::X86_64Windows),
        ("windows-x86_64", T::X86_64Windows),
        ("aarch64-pc-windows-msvc", T::Aarch64Windows),
        ("windows-aarch64", T::Aarch64Windows),
        ("wasm32-wasip1", T::Wasm32Wasi),
        ("wasi", T::Wasm32Wasi),
    ];
    for (alias, want) in aliases {
        assert_eq!(parse_release_target_triple(alias), Some(want));
        assert_eq!(parse_explicit_release_triple(alias), Some(want));
    }
    assert_eq!(parse_release_target_triple("wasm"), Some(T::Wasm32Wasi));
    assert_eq!(parse_explicit_release_triple("wasm"), None);
}
