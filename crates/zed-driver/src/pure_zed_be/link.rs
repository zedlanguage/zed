//! Hermetic pure-Zed `emit-obj` subprocess invocation, C99 entry harness synthesis,
//! native executable & C library linking, stripping, and standalone ELF auditing.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotOutputMode, COMPILER_SYMBOL_DENYLIST, ElfSectionSummary, LinkerKind, check_standalone_elf,
    inspect_elf_summary,
};

use crate::oracle::TempDirGuard;
use crate::pure_zed_be::{
    PureZedArch, PureZedBeError, PureZedBuildOutput, PureZedCLibOutput, PureZedCompilerInfo,
    PureZedConfig, PureZedEntryAbi, PureZedObjectFormat, PureZedObjectOutput, be_io,
};
use crate::{MAX_STANDALONE_AOT_BYTES, inspect_elf64};

const EMBEDDED_RT_SHIM_C: &str = include_str!("../../../../zed/selfhost/stage1_driver/rt_shim.c");
const EM_X86_64: u16 = 62;

const HARNESS_MAIN_ARGS: &str = "#include <stdint.h>\n\
extern void s1_init_argv(int argc, char **argv);\n\
extern int64_t zed_main(int64_t m);\n\
int main(int argc, char **argv) { s1_init_argv(argc, argv); return (int)zed_main(0); }\n";

const HARNESS_MAIN_ARGS_SILENT: &str = "#include <stdint.h>\n\
extern void s1_init_argv(int argc, char **argv);\n\
extern int64_t zed_main(int64_t m);\n\
int main(int argc, char **argv) { s1_init_argv(argc, argv); (void)zed_main(0); return 0; }\n";

const HARNESS_PRINT_INT: &str = "#include <stdint.h>\n#include <stdio.h>\n\
extern int64_t zed_main(void);\n\
int main(void) { printf(\"%lld\\n\", (long long)zed_main()); return 0; }\n";

const HARNESS_PRINT_BOOL: &str = "#include <stdint.h>\n#include <stdio.h>\n\
extern int64_t zed_main(void);\n\
int main(void) { puts(zed_main() ? \"true\" : \"false\"); return 0; }\n";

const HARNESS_PRINT_F64: &str = "#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n\
extern double zed_main(void);\n\
int main(void) {\n\
    double v = zed_main();\n\
    uint64_t b = 0; memcpy(&b, &v, sizeof(b));\n\
    uint64_t ex = (b >> 52) & 0x7FFULL;\n\
    uint64_t fr = b & 0xFFFFFFFFFFFFFULL;\n\
    if (ex == 0x7FFULL) puts(fr != 0 ? \"NaN\" : ((b >> 63) ? \"-inf\" : \"inf\"));\n\
    else printf(\"%.17g\\n\", v);\n\
    return 0;\n\
}\n";

const HARNESS_PRINT_STR: &str = "#include <stdint.h>\n#include <stdio.h>\n\
typedef struct S1Str { int64_t len; uint8_t bytes[]; } S1Str;\n\
extern int64_t zed_main(void);\n\
int main(void) {\n\
    const S1Str *s = (const S1Str *)(uintptr_t)zed_main();\n\
    putchar('\"');\n\
    if (s != NULL) {\n\
        for (int64_t i = 0; i < s->len; ++i) {\n\
            uint8_t c = s->bytes[i];\n\
            if (c == '\"') fputs(\"\\\\\\\"\", stdout);\n\
            else if (c == '\\\\') fputs(\"\\\\\\\\\", stdout);\n\
            else if (c == '\\n') fputs(\"\\\\n\", stdout);\n\
            else if (c == '\\r') fputs(\"\\\\r\", stdout);\n\
            else if (c == '\\t') fputs(\"\\\\t\", stdout);\n\
            else putchar((int)c);\n\
        }\n\
    }\n\
    puts(\"\\\"\");\n\
    return 0;\n\
}\n";

const HARNESS_PRINT_UNIT: &str = "#include <stdint.h>\n#include <stdio.h>\n\
extern int64_t zed_main(void);\n\
int main(void) { (void)zed_main(); puts(\"()\"); return 0; }\n";

const HARNESS_SILENT_F64: &str =
    "extern double zed_main(void);\nint main(void) { (void)zed_main(); return 0; }\n";

const HARNESS_SILENT_I64: &str = "#include <stdint.h>\n\
extern int64_t zed_main(void);\nint main(void) { (void)zed_main(); return 0; }\n";

const HARNESS_EXIT_I64: &str = "#include <stdint.h>\n\
extern int64_t zed_main(void);\nint main(void) { return (int)zed_main(); }\n";

pub(crate) fn invoke_hermetic_emit_obj(
    compiler_bin: &Path,
    cwd: &Path,
    entry_file: &Path,
    out_obj: &Path,
) -> Result<(), PureZedBeError> {
    let res = Command::new(compiler_bin)
        .current_dir(cwd)
        .env_clear()
        .env("PATH", "/nonexistent")
        .arg("emit-obj")
        .arg(entry_file)
        .arg(out_obj)
        .output()
        .map_err(|e| {
            PureZedBeError::CompilerNotFound(format!(
                "failed to execute pure-zed compiler `{}`: {e}",
                compiler_bin.display()
            ))
        })?;
    if !res.status.success() {
        let code = res.status.code().unwrap_or(-1);
        let stderr = String::from_utf8_lossy(&res.stderr).trim().to_owned();
        let detail = if stderr.is_empty() {
            String::from_utf8_lossy(&res.stdout).trim().to_owned()
        } else {
            stderr
        };
        return Err(PureZedBeError::PureZedEmitFailed {
            exit_code: code,
            stderr: detail,
        });
    }
    if !out_obj.is_file() {
        return Err(PureZedBeError::PureZedEmitFailed {
            exit_code: 0,
            stderr: format!(
                "compiler succeeded without creating `{}`",
                out_obj.display()
            ),
        });
    }
    Ok(())
}

pub(crate) fn emit_x64_object_hermetic(
    entry_file: &Path,
    compiler: &PureZedCompilerInfo,
) -> Result<PureZedObjectOutput, PureZedBeError> {
    let canon_entry = fs::canonicalize(entry_file).map_err(be_io)?;
    let pkg_root = crate::discover_package_root(&canon_entry);
    let cwd = pkg_root
        .as_deref()
        .or_else(|| canon_entry.parent().filter(|p| !p.as_os_str().is_empty()))
        .unwrap_or_else(|| Path::new("."));
    let tmp = TempDirGuard::new("pure_zed_obj")?;
    let out_obj = tmp.dir.join("module.o");
    invoke_hermetic_emit_obj(&compiler.compiler_bin, cwd, &canon_entry, &out_obj)?;
    let bytes = fs::read(&out_obj).map_err(be_io)?;
    validate_x64_elf64_object(&bytes, compiler)
}

pub(crate) fn link_err(err: zed_codegen::CodegenError) -> PureZedBeError {
    PureZedBeError::LinkFailed(err.to_string())
}

fn elf_audit_err(err: Box<dyn Error>) -> PureZedBeError {
    PureZedBeError::ElfAuditFailed(err.to_string())
}

fn run_err(err: Box<dyn Error>) -> PureZedBeError {
    PureZedBeError::RunFailed(err.to_string())
}

pub(crate) fn validate_x64_elf64_object(
    bytes: &[u8],
    compiler: &PureZedCompilerInfo,
) -> Result<PureZedObjectOutput, PureZedBeError> {
    validate_x64_elf64_inner(bytes, compiler).map_err(elf_audit_err)
}

fn validate_x64_elf64_inner(
    bytes: &[u8],
    compiler: &PureZedCompilerInfo,
) -> Result<PureZedObjectOutput, Box<dyn Error>> {
    if bytes.len() < 64 || &bytes[..4] != b"\x7fELF" || bytes[4] != 2 {
        return Err("pure-zed emit-obj output is not a valid 64-bit ELF object".into());
    }
    let machine = u16::from_le_bytes([bytes[18], bytes[19]]);
    if machine != EM_X86_64 {
        return Err(
            format!("expected EM_X86_64 ({EM_X86_64}) object, got e_machine={machine}").into(),
        );
    }
    let info = inspect_elf64(bytes)?;
    let summary = inspect_elf_summary(bytes).unwrap_or_default();
    Ok(PureZedObjectOutput {
        bytes: bytes.to_vec(),
        arch: PureZedArch::X86_64,
        format: PureZedObjectFormat::Elf64,
        compiler_bin: Some(compiler.compiler_bin.clone()),
        compiler_origin: Some(compiler.origin),
        defined_symbols: info.defined.into_iter().map(|s| s.name).collect(),
        undefined_symbols: info.undefined,
        text_bytes: summary.text_bytes,
        rodata_bytes: summary.rodata_bytes,
    })
}

pub(crate) fn render_entry_harness_c(
    abi: PureZedEntryAbi,
    mode: AotOutputMode,
) -> Result<&'static str, PureZedBeError> {
    match (abi, mode) {
        (PureZedEntryAbi::MainArgsExit, AotOutputMode::PrintResult | AotOutputMode::ExitCode) => {
            Ok(HARNESS_MAIN_ARGS)
        }
        (PureZedEntryAbi::MainArgsExit, AotOutputMode::Silent) => Ok(HARNESS_MAIN_ARGS_SILENT),
        (PureZedEntryAbi::ScalarInt, AotOutputMode::PrintResult) => Ok(HARNESS_PRINT_INT),
        (PureZedEntryAbi::ScalarBool, AotOutputMode::PrintResult) => Ok(HARNESS_PRINT_BOOL),
        (PureZedEntryAbi::ScalarF64, AotOutputMode::PrintResult) => Ok(HARNESS_PRINT_F64),
        (PureZedEntryAbi::Utf8Str, AotOutputMode::PrintResult) => Ok(HARNESS_PRINT_STR),
        (PureZedEntryAbi::Unit, AotOutputMode::PrintResult) => Ok(HARNESS_PRINT_UNIT),
        (PureZedEntryAbi::ScalarF64, AotOutputMode::Silent) => Ok(HARNESS_SILENT_F64),
        (
            PureZedEntryAbi::ScalarInt
            | PureZedEntryAbi::ScalarBool
            | PureZedEntryAbi::Utf8Str
            | PureZedEntryAbi::Unit
            | PureZedEntryAbi::Opaque,
            AotOutputMode::Silent,
        ) => Ok(HARNESS_SILENT_I64),
        (PureZedEntryAbi::ScalarInt | PureZedEntryAbi::ScalarBool, AotOutputMode::ExitCode) => {
            Ok(HARNESS_EXIT_I64)
        }
        (PureZedEntryAbi::Unit, AotOutputMode::ExitCode) => Ok(HARNESS_SILENT_I64),
        (other, m) => Err(PureZedBeError::UnsupportedEntrySignature(format!(
            "cannot emit C entry shim for return class {other:?} under output mode {m:?}"
        ))),
    }
}

pub(crate) fn link_pure_zed_executable(
    obj: &PureZedObjectOutput,
    entry_abi: PureZedEntryAbi,
    output_path: &Path,
    compiler: &PureZedCompilerInfo,
    config: &PureZedConfig,
) -> Result<PureZedBuildOutput, PureZedBeError> {
    if !obj.defined_symbols.iter().any(|s| s == "zed_main") {
        return Err(PureZedBeError::MissingEntry);
    }
    let harness_c = render_entry_harness_c(entry_abi, config.output_mode)?;
    ensure_parent_dir(output_path)?;
    let (tmp, obj_path) = stage_obj_in_tmp("pure_zed_link", "user.o", &obj.bytes)?;
    let main_c = tmp.dir.join("entry_main.c");
    write_temp_file(&main_c, harness_c.as_bytes())?;

    let need_shim = entry_abi == PureZedEntryAbi::MainArgsExit || !obj.undefined_symbols.is_empty();
    let shim = if need_shim {
        Some(resolve_rt_shim_path(compiler, &tmp.dir)?)
    } else {
        None
    };
    invoke_cc_link_exe(
        &main_c,
        shim.as_deref(),
        &obj_path,
        output_path,
        config.linker,
    )?;
    if config.strip {
        strip_elf_binary(output_path)?;
    }
    let summary = audit_standalone_elf_file(
        output_path,
        config.strip.then_some(MAX_STANDALONE_AOT_BYTES),
        config.strip,
    )?;
    Ok(PureZedBuildOutput {
        output_path: output_path.to_path_buf(),
        size_bytes: summary.total_bytes,
        object_bytes: obj.bytes.len(),
        text_bytes: summary.text_bytes,
        rodata_bytes: summary.rodata_bytes,
        debug_bytes: summary.debug_bytes,
        stripped: config.strip,
        compiler_bin: compiler.compiler_bin.clone(),
        compiler_origin: compiler.origin,
    })
}

fn invoke_cc_link_exe(
    main_c: &Path,
    shim: Option<&Path>,
    obj_path: &Path,
    output_path: &Path,
    linker: LinkerKind,
) -> Result<(), PureZedBeError> {
    let mut cmd = Command::new("cc");
    cmd.args([
        "-O2",
        "-std=c99",
        "-no-pie",
        "-fno-strict-aliasing",
        "-ffunction-sections",
        "-fdata-sections",
        "-Wl,--gc-sections",
        "-Wl,--build-id=none",
    ]);
    if linker == LinkerKind::Lld {
        cmd.arg("-fuse-ld=lld");
    }
    cmd.arg(main_c);
    if let Some(s) = shim {
        cmd.arg(s);
    }
    run_tool_checked(cmd.arg(obj_path).arg("-o").arg(output_path))
}

pub(crate) fn audit_standalone_elf_file(
    path: &Path,
    max_bytes: Option<u64>,
    require_zero_debug: bool,
) -> Result<ElfSectionSummary, PureZedBeError> {
    let bytes = fs::read(path).map_err(be_io)?;
    audit_standalone_elf_bytes(&bytes, max_bytes, require_zero_debug)
}

pub(crate) fn audit_standalone_elf_bytes(
    bytes: &[u8],
    max_bytes: Option<u64>,
    require_zero_debug: bool,
) -> Result<ElfSectionSummary, PureZedBeError> {
    audit_standalone_elf_inner(bytes, max_bytes, require_zero_debug).map_err(elf_audit_err)
}

fn audit_standalone_elf_inner(
    bytes: &[u8],
    max_bytes: Option<u64>,
    require_zero_debug: bool,
) -> Result<ElfSectionSummary, Box<dyn Error>> {
    let _info = inspect_elf64(bytes)?;
    let summary = check_standalone_elf(bytes, COMPILER_SYMBOL_DENYLIST, max_bytes)?;
    if require_zero_debug && summary.debug_bytes != 0 {
        return Err(format!("stripped ELF retains {} debug bytes", summary.debug_bytes).into());
    }
    let rpaths = extract_elf_rpaths(bytes).unwrap_or_default();
    if !rpaths.is_empty() {
        return Err(format!(
            "linked executable contains disallowed RPATH/RUNPATH: {}",
            rpaths.join(", ")
        )
        .into());
    }
    Ok(summary)
}

pub(crate) fn build_c_library_artifact(
    obj: &PureZedObjectOutput,
    output_path: &Path,
    compiler: &PureZedCompilerInfo,
    config: &PureZedConfig,
) -> Result<PureZedCLibOutput, PureZedBeError> {
    ensure_parent_dir(output_path)?;
    let ext = output_path
        .extension()
        .and_then(|e| e.to_str())
        .unwrap_or("");
    if ext.eq_ignore_ascii_case("o") {
        fs::write(output_path, &obj.bytes).map_err(be_io)?;
    } else if ext.eq_ignore_ascii_case("a") {
        build_static_archive(obj, output_path, compiler)?;
    } else {
        build_shared_library(obj, output_path, compiler, config.linker)?;
    }
    let size_bytes = fs::metadata(output_path).map_err(be_io)?.len();
    Ok(PureZedCLibOutput {
        output_path: output_path.to_path_buf(),
        size_bytes,
        defined_symbols: obj.defined_symbols.clone(),
        compiler_bin: compiler.compiler_bin.clone(),
        compiler_origin: compiler.origin,
    })
}

pub(crate) fn build_static_archive(
    obj: &PureZedObjectOutput,
    output_path: &Path,
    compiler: &PureZedCompilerInfo,
) -> Result<(), PureZedBeError> {
    let (tmp, user_o) = stage_obj_in_tmp("pure_zed_clib_a", "zed_unit.o", &obj.bytes)?;
    let mut members: Vec<PathBuf> = vec![user_o];
    if !obj.undefined_symbols.is_empty() {
        let shim_c = resolve_rt_shim_path(compiler, &tmp.dir)?;
        let shim_o = tmp.dir.join("rt_shim.o");
        let mut cc = Command::new("cc");
        cc.args(["-O2", "-std=c99", "-fno-strict-aliasing", "-c"])
            .arg(&shim_c)
            .arg("-o")
            .arg(&shim_o);
        run_tool_checked(&mut cc)?;
        members.push(shim_o);
    }
    let _ = fs::remove_file(output_path);
    let mut ar = Command::new("ar");
    ar.arg("rcs").arg(output_path).args(&members);
    run_tool_checked(&mut ar)
}

fn build_shared_library(
    obj: &PureZedObjectOutput,
    output_path: &Path,
    compiler: &PureZedCompilerInfo,
    linker: LinkerKind,
) -> Result<(), PureZedBeError> {
    let (tmp, user_o) = stage_obj_in_tmp("pure_zed_clib_so", "zed_unit.o", &obj.bytes)?;
    let mut cmd = Command::new("cc");
    cmd.args([
        "-shared",
        "-O2",
        "-std=c99",
        "-fPIC",
        "-fno-strict-aliasing",
        "-Wl,--build-id=none",
    ]);
    if linker == LinkerKind::Lld {
        cmd.arg("-fuse-ld=lld");
    }
    cmd.arg(&user_o);
    if !obj.undefined_symbols.is_empty() {
        cmd.arg(resolve_rt_shim_path(compiler, &tmp.dir)?);
    }
    run_tool_checked(cmd.arg("-o").arg(output_path))
}

pub(crate) fn strip_elf_binary(path: &Path) -> Result<(), PureZedBeError> {
    let mut cmd = Command::new("strip");
    cmd.arg("--strip-all").arg(path);
    run_tool_checked(&mut cmd)
}

pub(crate) fn execute_native_binary(
    exe_path: &Path,
    cli_args: &[String],
) -> Result<(String, String, i32), PureZedBeError> {
    execute_native_inner(exe_path, cli_args).map_err(run_err)
}

fn execute_native_inner(
    exe_path: &Path,
    cli_args: &[String],
) -> Result<(String, String, i32), Box<dyn Error>> {
    let out = Command::new(exe_path).args(cli_args).output()?;
    let stdout = String::from_utf8(out.stdout)?;
    let stderr = String::from_utf8(out.stderr)?;
    Ok((stdout, stderr, out.status.code().unwrap_or(-1)))
}

pub(crate) fn run_tool_checked(cmd: &mut Command) -> Result<(), PureZedBeError> {
    let out = cmd.output().map_err(be_io)?;
    if !out.status.success() {
        return Err(PureZedBeError::LinkFailed(
            String::from_utf8_lossy(&out.stderr).trim().to_owned(),
        ));
    }
    Ok(())
}

pub(crate) fn resolve_rt_shim_path(
    compiler: &PureZedCompilerInfo,
    scratch_dir: &Path,
) -> Result<PathBuf, PureZedBeError> {
    if let Some(p) = &compiler.rt_shim_path
        && p.is_file()
    {
        return Ok(p.clone());
    }
    let fallback = scratch_dir.join("rt_shim.c");
    write_temp_file(&fallback, EMBEDDED_RT_SHIM_C.as_bytes())?;
    Ok(fallback)
}

fn stage_obj_in_tmp(
    tag: &str,
    obj_name: &str,
    bytes: &[u8],
) -> Result<(TempDirGuard, PathBuf), PureZedBeError> {
    let tmp = TempDirGuard::new(tag)?;
    let obj_path = tmp.dir.join(obj_name);
    write_temp_file(&obj_path, bytes)?;
    Ok((tmp, obj_path))
}

pub(crate) fn write_temp_file(path: &Path, data: &[u8]) -> Result<(), PureZedBeError> {
    fs::write(path, data).map_err(be_io)
}

fn ensure_parent_dir(path: &Path) -> Result<(), PureZedBeError> {
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(be_io)?;
    }
    Ok(())
}
