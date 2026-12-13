//! Pure-Zed post-link `MOp` certificate checker & 1-bit `#secret` constant-time trace verifier
//! parity, hygiene, `llvm-mc` oracle, and stripped AOT ELF (`< 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`) tests (`zed/backend/mop_verify/`, `docs/TODO.md` §6.2).

use std::error::Error;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, emit_module_object,
    link_executable,
};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, SyntaxMode,
    compile_source_with_mode, inspect_elf64, link_workspace_to_source, load_workspace_from_file,
    run_workspace_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::Decl;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

use super::lemire::{Staged, TestRes, dot_cfg, repo, zed_files};

fn mop_verify_dir() -> PathBuf {
    repo().join("zed/backend/mop_verify")
}

/// Runs `entry_src` through 4-way differential parity plus stripped ELF `< 1 MB` / 0-compiler-symbol
/// / 0-rpath / `live_objects() == 0` audits.
pub(crate) fn four_way_audited(
    tag: &str,
    dirs: &[(PathBuf, &str)],
    entry_src: &str,
) -> Result<String, Box<dyn Error>> {
    let (_ws, entry) = Staged::new(tag, dirs, entry_src)?;
    let jit_out = run_workspace_jit(&entry, dot_cfg(), &RunConfig::default(), None)?;
    assert_eq!(
        jit_out.live_objects, 0,
        "[{tag}] Perceus RC leak: {} live objects",
        jit_out.live_objects
    );
    let loaded = load_workspace_from_file(&entry, &dot_cfg())?;
    assert!(!loaded.has_errors(), "[{tag}] workspace errors");
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "[{tag}] kernel != pre-PE JIT"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "[{tag}] pre-PE != post-PE JIT"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "[{tag}] post-PE JIT != AOT ELF"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    audit_stripped_elf(tag, &linked, &rep.aot_canonical)?;
    Ok(rep.aot_canonical)
}

fn audit_stripped_elf(tag: &str, linked_src: &str, expected: &str) -> TestRes {
    let unit = compile_source_with_mode(
        tag,
        linked_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "[{tag}] compile errors");
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    let tmp = std::env::temp_dir().join(format!("zed-mop-elf-{tag}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)?;
    let exe_path = tmp.join(tag);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&linked.path)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let info = inspect_elf64(&elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !low.contains(bad),
                "[{tag}] compiler symbol `{sym}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "[{tag}] non-empty host rpaths in stripped AOT ELF"
    );
    let run = Command::new(&linked.path).output()?;
    let _ = fs::remove_dir_all(&tmp);
    assert!(
        run.status.success(),
        "[{tag}] AOT execution failed: {run:?}"
    );
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);
    Ok(())
}

#[test]
fn mop_verify_hygiene_canon_fmt_portcaps_and_loc_limits() -> TestRes {
    let dir = mop_verify_dir();
    let files = zed_files(&dir)?;
    assert!(
        files.len() >= 9,
        "expected >= 9 pure-Zed files in zed/backend/mop_verify/, found {}",
        files.len()
    );
    let banned = [
        concat!("TO", "DO"),
        concat!("FIX", "ME"),
        concat!("/ho", "me/"),
        concat!("/Use", "rs/"),
    ];
    for (idx, path) in files.iter().enumerate() {
        let rel = path.strip_prefix(&dir)?.display().to_string();
        let src = fs::read_to_string(path)?;
        assert!(src.starts_with("//!"), "{rel}: missing module `//!` doc");
        assert!(
            src.lines().count() <= 500,
            "{rel}: {} lines > 500",
            src.lines().count()
        );
        for (lno, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{rel}:{}: line > 110 cols ({})",
                lno + 1,
                line.chars().count()
            );
            assert!(
                !line.contains("else _ ->"),
                "{rel}:{}: forbidden wildcard `else _ ->`",
                lno + 1
            );
        }
        for tok in banned {
            assert!(!src.contains(tok), "{rel}: contains banned token `{tok}`");
        }
        assert!(
            !src.lines().any(|l| {
                let code = l.split("//").next().unwrap_or(l);
                code.contains(" port(") || code.trim_start().starts_with("port(")
            }),
            "{rel}: pure verifier must declare zero ambient capabilities (`PortCaps = []`)"
        );
        let fid = FileId(u32::try_from(idx + 1)?);
        let mut int = Interner::new();
        let parsed = parse_module_with_mode(fid, &src, &mut int, SyntaxMode::DotAssign);
        assert!(parsed.errors.is_empty(), "{rel}: {:?}", parsed.errors);
        for decl_id in parsed.top_decls {
            if matches!(parsed.arena.decl(decl_id), Some(Decl::Function { .. })) {
                let sp = parsed.arena.decl_span(decl_id).ok_or("missing span")?;
                let loc = src[sp.start.as_usize()..sp.end.as_usize()].lines().count();
                assert!(loc <= 80, "{rel}: function exceeds 80 LOC ({loc})");
            }
        }
        let fmt1 = format_source_canonical_with_mode(fid, &src, SyntaxMode::DotAssign)?;
        assert_eq!(src, fmt1.formatted, "{rel}: CanonFmt(DotAssign) drift");
        let fmt2 =
            format_source_canonical_with_mode(FileId(0), &fmt1.formatted, SyntaxMode::DotAssign)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "{rel}: CanonFmt not idempotent"
        );
    }
    // Manifest must exist and stay capability-free (ignoring `//` comments).
    let manifest = fs::read_to_string(dir.join("zed.manifest"))?;
    let manifest_code: String = manifest
        .lines()
        .map(|l| l.split("//").next().unwrap_or(l))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(manifest_code.contains("version") && !manifest_code.contains("capabilities"));
    Ok(())
}

const MOP_VERIFY_DRIVER: &str = r#"//! 4-way differential driver exercising the entire pure-Zed `mop_verify` suite.
import bench.{
  mv_bench_build_a64_check,
  mv_bench_build_cert,
  mv_bench_build_x64_ct,
  mv_bench_run_a64_check,
  mv_bench_run_cert_roundtrip,
  mv_bench_run_x64_ct,
};
import controls.{mv_check_controls, mv_check_x64, mv_ct_controls};
import suite.{mv_a64_roundtrip, mv_cert_roundtrip, mv_x64_roundtrip};

main() -> (int, int, int, int, int, int, int, int, int) {
  a64_rt = mv_a64_roundtrip();
  x64_rt = mv_x64_roundtrip();
  cert_rt = mv_cert_roundtrip(64);
  chk_a64 = mv_check_controls();
  chk_x64 = mv_check_x64();
  ct = mv_ct_controls();
  b_a64 = mv_bench_run_a64_check(mv_bench_build_a64_check(32));
  b_x64 = mv_bench_run_x64_ct(mv_bench_build_x64_ct(8));
  b_cert = mv_bench_run_cert_roundtrip(mv_bench_build_cert(32));
  (a64_rt, x64_rt, cert_rt, chk_a64, chk_x64, ct, b_a64, b_x64, b_cert)
}
"#;

#[test]
fn mop_verify_four_way_differential_and_stripped_aot_elf_under_1mb() -> TestRes {
    let dirs = [(mop_verify_dir(), "")];
    let canon = four_way_audited("mop_verify_full", &dirs, MOP_VERIFY_DRIVER)?;
    // Parse the 9-tuple canonical result `tuple:(int:...,int:...)`.
    let inner = canon
        .strip_prefix("tuple:(")
        .and_then(|s| s.strip_suffix(')'))
        .ok_or_else(|| format!("unexpected canonical tuple: {canon}"))?;
    let vals: Vec<i64> = inner
        .split(',')
        .map(|tok| {
            tok.trim()
                .strip_prefix("int:")
                .ok_or_else(|| format!("expected int token, got {tok}"))
                .and_then(|n| n.parse::<i64>().map_err(|e| e.to_string()))
        })
        .collect::<Result<Vec<_>, _>>()?;
    assert_eq!(vals.len(), 9, "got {vals:?}");
    // 1. A64 computed roundtrip: 18 samples (18 * 1000 + accepted_flips > 18000).
    assert!(vals[0] >= 18_000, "a64 roundtrip failed: {}", vals[0]);
    // 2. x86-64 computed roundtrip: 16 samples (16 * 1000 + accepted_flips > 16000).
    assert!(vals[1] >= 16_000, "x64 roundtrip failed: {}", vals[1]);
    // 3. Certificate codec roundtrip + 5 negative controls (> 500 bytes).
    assert!(vals[2] > 500, "cert roundtrip failed: {}", vals[2]);
    // 4. A64 memory-safety positive + 8 negative controls (4 accesses, 9 edges -> 409).
    assert_eq!(vals[3], 409, "mv_check_controls failed: {}", vals[3]);
    // 5. x86-64 memory-safety + CT positive & negative controls (digest 2031).
    assert_eq!(vals[4], 2031, "mv_check_x64 failed: {}", vals[4]);
    // 6. A64 1-bit #secret CT positive, negative controls, and dynamic trace oracles (1111).
    assert_eq!(vals[5], 1111, "mv_ct_controls failed: {}", vals[5]);
    // 7. Bench A64 (32 insts -> 31 mem accesses, 31 edges -> 3100031).
    assert_eq!(vals[6], 3_100_031, "bench a64 failed: {}", vals[6]);
    // 8. Bench x64 CT (8 blocks * 4 + ret = 33 mops, 8 secret cmov selects -> 330008).
    assert_eq!(vals[7], 330_008, "bench x64 ct failed: {}", vals[7]);
    // 9. Bench cert roundtrip (32 mops -> > 200 bytes).
    assert!(vals[8] > 200, "bench cert failed: {}", vals[8]);
    Ok(())
}

fn disassemble_llvm_mc(
    triple: &str,
    extra_args: &[&str],
    hex_bytes: &str,
) -> Result<String, Box<dyn Error>> {
    let mut cmd = Command::new("/usr/bin/llvm-mc");
    cmd.args(["--disassemble", &format!("--triple={triple}")])
        .args(extra_args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd.spawn()?;
    child
        .stdin
        .take()
        .ok_or("no llvm-mc stdin")?
        .write_all(hex_bytes.as_bytes())?;
    let out = child.wait_with_output()?;
    assert!(
        out.status.success() && out.stderr.is_empty(),
        "llvm-mc ({triple}) rejected emitted bytes:\nstderr={}\nstdout={}",
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout)
    );
    Ok(String::from_utf8(out.stdout)?)
}

fn parse_int_array_surface(surface: &str) -> Result<Vec<i64>, Box<dyn Error>> {
    let trimmed = surface
        .trim()
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| format!("expected array surface, got: {surface}"))?;
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    trimmed
        .split(',')
        .map(|tok| tok.trim().parse::<i64>().map_err(Into::into))
        .collect()
}

fn verify_a64_llvm_mc(dirs: &[(PathBuf, &str)]) -> TestRes {
    let a64_driver =
        "import suite.{mv_a64_sample_words};\nmain() -> [int] = mv_a64_sample_words();\n";
    let (_ws1, entry1) = Staged::new("a64_oracle", dirs, a64_driver)?;
    let out1 = run_workspace_jit(&entry1, dot_cfg(), &RunConfig::default(), None)?;
    assert_eq!(out1.live_objects, 0);
    let words = parse_int_array_surface(&out1.surface)?;
    assert_eq!(words.len(), 18);
    let a64_hex: Vec<String> = words
        .iter()
        .flat_map(|&w| (w as u32).to_le_bytes())
        .map(|b| format!("0x{b:02x}"))
        .collect();
    let a64_asm = disassemble_llvm_mc(
        "aarch64-unknown-linux-gnu",
        &["--mattr=+dit"],
        &a64_hex.join(" "),
    )?;
    for mnemonic in [
        "add\tx1, x2, #4095",
        "sub\tx30, x0, #0",
        "add\tx3, x4, x4, lsl #1",
        "mul\tx5, x6, x7",
        "ldr\tx8, [x9, #32760]",
        "str\tx10, [x11, #8]",
        "cmp\tx12, x13",
        "csel\tx14, x15, x16",
        "b.le",
        "b.ne",
        "\tb\t",
        "\tbl\t",
        "\tret",
        "brk\t#0xffff",
        "mov\tx17, #4660",
        "msr\tDIT, #1",
        "msr\tDIT, #0",
    ] {
        assert!(
            a64_asm.contains(mnemonic),
            "llvm-mc AArch64 missing `{mnemonic}`:\n{a64_asm}"
        );
    }
    Ok(())
}

fn verify_x64_llvm_mc(dirs: &[(PathBuf, &str)]) -> TestRes {
    let x64_driver =
        "import suite.{mv_x64_sample_bytes};\nmain() -> [int] = mv_x64_sample_bytes();\n";
    let (_ws2, entry2) = Staged::new("x64_oracle", dirs, x64_driver)?;
    let out2 = run_workspace_jit(&entry2, dot_cfg(), &RunConfig::default(), None)?;
    assert_eq!(out2.live_objects, 0);
    let bytes = parse_int_array_surface(&out2.surface)?;
    assert!(
        bytes.len() >= 50,
        "unexpected x64 byte count: {}",
        bytes.len()
    );
    let x64_hex: Vec<String> = bytes
        .iter()
        .map(|&b| format!("0x{:02x}", b as u8))
        .collect();
    let x64_asm = disassemble_llvm_mc("x86_64-unknown-linux-gnu", &[], &x64_hex.join(" "))?;
    for mnemonic in [
        "movq\t%r15, %rax",
        "addq\t%rbx, %r9",
        "imulq\t%rcx, %r12",
        "leaq\t(%rax,%rax,2), %rax",
        "leaq\t-128(%r12,%r15,8), %r13",
        "movq\t127(%rsp), %rcx",
        "movq\t-8(%r13), %r8",
        "movq\t%r14, 16(%r12)",
        "cmpq\t%rdi, %rsi",
        "cmovneq\t%r11, %r10",
        "jg",
        "jmp",
        "callq",
        "retq",
        "ud2",
    ] {
        assert!(
            x64_asm.contains(mnemonic),
            "llvm-mc x86-64 missing `{mnemonic}`:\n{x64_asm}"
        );
    }
    Ok(())
}

#[test]
fn mop_verify_computed_encoders_match_llvm_mc_x64_and_aarch64_oracles() -> TestRes {
    let dirs = [(mop_verify_dir(), "")];
    verify_a64_llvm_mc(&dirs)?;
    verify_x64_llvm_mc(&dirs)
}

/// Ensures the standalone `zed/backend/mop_verify/` package has zero dependencies outside itself.
#[test]
fn mop_verify_package_is_hermetic_and_zero_compiler_dep() -> TestRes {
    let dir = mop_verify_dir();
    let names: Vec<String> = zed_files(&dir)?
        .iter()
        .filter_map(|p| {
            p.file_stem()
                .and_then(std::ffi::OsStr::to_str)
                .map(str::to_owned)
        })
        .collect();
    for path in zed_files(&dir)? {
        let src = fs::read_to_string(&path)?;
        for line in src.lines() {
            if let Some(rest) = line.trim().strip_prefix("import ") {
                let head = rest.split(['.', ' ']).next().unwrap_or("");
                assert!(
                    names.iter().any(|n| n == head),
                    "{}: non-hermetic import `{head}` (allowed: {names:?})",
                    Path::new(&path).display()
                );
            }
        }
    }
    Ok(())
}
