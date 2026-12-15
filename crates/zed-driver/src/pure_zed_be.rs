//! Release-grade Pure-Zed native backend cutover (`R9-02c/pure-zed-be`).
//!
//! Wires the audited pure-Zed self-hosted compiler (`zed/selfhost/stage1_driver/` +
//! `zed/backend/x64_full/`) and ARM64 backend (`zed/backend/arm64_full/`) into
//! `zed-driver` with strict fail-closed semantics and **zero silent fallback** to
//! Cranelift or LLVM.

#![forbid(unsafe_code)]

pub(crate) mod arm64;
#[cfg(test)]
mod audit_cov_tests;
pub(crate) mod cache;
#[cfg(test)]
mod cache_link_tests;
mod cross;
pub mod fixpoint;
pub(crate) mod link;
pub(crate) mod private_dir;
#[cfg(test)]
mod security_tests;
#[cfg(test)]
mod tests;

use std::fs;
use std::path::{Path, PathBuf};

use thiserror::Error;
use zed_codegen::{AotOutputMode, LinkerKind};
use zed_syntax::SyntaxMode;
use zed_types::TypeNode;

use crate::oracle::TempDirGuard;
use crate::{CompiledUnit, DiagFormat, DriverError, PackageConfig, compile_workspace_file};

pub use arm64::emit_pure_zed_arm64_object;
pub(crate) use cache::is_executable_file;
pub use cache::{compute_pure_zed_compiler_fingerprint, discover_pure_zed_root};
pub use cross::{
    CrossBuildConfig, CrossBuildOutput, CrossLinkerSession, CrossRunOutput, audit_cross_binary,
    build_cross_target, build_cross_target_with_session, run_cross_target_binary,
};
pub use fixpoint::{
    BootstrapFixpointAttestation, attest_stage2_stage3_bytes, attest_stage2_stage3_files,
};

/// Environment variable pointing directly to a standalone `stage1`/`stage2`/`stage3`
/// pure-Zed compiler binary (zero Rust/Cranelift dependency when set).
pub const ENV_PURE_ZED_BACKEND_BIN: &str = "ZED_PURE_ZED_BACKEND_BIN";
/// Optional environment variable overriding the `zed/` repository root lookup.
pub const ENV_PURE_ZED_ROOT: &str = "ZED_PURE_ZED_ROOT";
/// Alias environment variable overriding the `zed/` repository root lookup.
pub const ENV_PURE_BE_ROOT_ALIAS: &str = "ZED_PURE_BE_ROOT";
/// Optional opt-in (`"1"`) allowing `current_dir()` to take precedence for root discovery.
pub const ENV_PURE_ZED_ALLOW_CWD_ROOT: &str = "ZED_PURE_ZED_ALLOW_CWD_ROOT";
/// Optional environment variable overriding the content-hashed compiler cache directory.
pub const ENV_PURE_ZED_CACHE_DIR: &str = "ZED_PURE_ZED_CACHE_DIR";
/// Optional environment variable pointing directly to `rt_shim.c`.
pub const ENV_PURE_ZED_RT_SHIM: &str = "ZED_PURE_ZED_RT_SHIM";

/// Target CPU architecture for pure-Zed native code generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PureZedArch {
    /// Linux x86-64 via `zed/selfhost/stage1_driver/` + `zed/backend/x64_full/`.
    X86_64,
    /// AArch64 (ARM64) via `zed/backend/arm64_full/`.
    Aarch64,
}

impl PureZedArch {
    /// Canonical lowercase CLI/display slug for this architecture.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
        }
    }
}

/// Relocatable object file format emitted by the pure-Zed native backends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PureZedObjectFormat {
    /// Relocatable 64-bit ELF object (`.o`).
    Elf64,
    /// Relocatable 64-bit Mach-O object (`.o`, ARM64).
    MachO64,
}

impl PureZedObjectFormat {
    /// Canonical lowercase CLI/display slug for this object format.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Elf64 => "elf64",
            Self::MachO64 => "macho64",
        }
    }
}

/// Provenance describing how the standalone pure-Zed compiler binary was obtained.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PureZedCompilerOrigin {
    /// Loaded directly from explicit override (`compiler_bin_override` or `ZED_PURE_ZED_BACKEND_BIN`).
    EnvOverride,
    /// Reused an already-cached content-hashed `stage1` binary.
    CachedStage1,
    /// Compiled `stage1` once and stored it atomically in the content-hashed cache.
    BuiltStage1,
    /// Reused an already-cached self-compiled `stage2` binary (zero Rust runtime).
    CachedStage2,
    /// Self-compiled `stage2` from `stage1` and stored it atomically in the cache.
    BootstrappedStage2,
}

/// Resolved standalone pure-Zed compiler binary and metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PureZedCompilerInfo {
    /// Executable path of the standalone pure-Zed compiler binary.
    pub compiler_bin: PathBuf,
    /// Provenance of the binary (`EnvOverride`, cached, built, or bootstrapped `stage2`).
    pub origin: PureZedCompilerOrigin,
    /// Deterministic BLAKE3 fingerprint of the compiler sources, or `"env-override"`.
    pub fingerprint: String,
    /// Optional resolved path to `zed/selfhost/stage1_driver/rt_shim.c`.
    pub rt_shim_path: Option<PathBuf>,
}

/// Entrypoint ABI class detected during Step 1 frontend checking.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PureZedEntryAbi {
    /// `main(m: MainArgs) -> int`: receives POSIX `argc`/`argv` and returns exit status.
    MainArgsExit,
    /// `main() -> int` (including refined `int[..]`).
    ScalarInt,
    /// `main() -> bool`.
    ScalarBool,
    /// `main() -> f64`.
    ScalarF64,
    /// `main() -> Utf8String`.
    Utf8Str,
    /// `main() -> ()`.
    Unit,
    /// Composite or non-scalar return type (allowed in `--emit-obj` / `Silent` mode only).
    Opaque,
}

/// Summary returned by Step 1 frontend validation before invoking pure-Zed codegen.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PureZedFrontendSummary {
    /// Number of compilation units loaded in the workspace.
    pub unit_count: usize,
    /// Detected `main` entry ABI, or `None` for library modules without `main`.
    pub entry_abi: Option<PureZedEntryAbi>,
}

/// Configuration for the pure-Zed native backend pipeline.
#[derive(Clone, Debug)]
pub struct PureZedConfig {
    /// Target architecture (`X86_64` default, or `Aarch64` for object emission).
    pub arch: PureZedArch,
    /// Object format (`Elf64` default, or `MachO64` for `Aarch64`).
    pub object_format: PureZedObjectFormat,
    /// Runs `strip --strip-all` on release executables and enforces `< 1 MB`.
    pub strip: bool,
    /// Output/exit-code protocol for the generated C99 `main` entrypoint shim.
    pub output_mode: AotOutputMode,
    /// Enforces `zed.pins` verification during Step 1 frontend check.
    pub verify_pins: bool,
    /// Fails closed when Step 1 emits any warning diagnostic.
    pub deny_warnings: bool,
    /// Explicit programmatic override for the standalone pure-Zed compiler binary.
    pub compiler_bin_override: Option<PathBuf>,
    /// Optional explicit directory for the BLAKE3 content-hashed compiler cache.
    pub cache_dir: Option<PathBuf>,
    /// When `true`, self-compiles and caches `stage2` from `stage1` before emitting user code.
    pub bootstrap_stage2: bool,
    /// Verifies `stage2 == stage3` byte-for-byte fixpoint and writes BLAKE3 sidecar.
    pub verify_stage3_fixpoint: bool,
    /// Preferred host linker driver (`Lld` when `ld.lld` is available, else `cc`).
    pub linker: LinkerKind,
}

impl Default for PureZedConfig {
    fn default() -> Self {
        Self {
            arch: PureZedArch::X86_64,
            object_format: PureZedObjectFormat::Elf64,
            strip: true,
            output_mode: AotOutputMode::PrintResult,
            verify_pins: false,
            deny_warnings: false,
            compiler_bin_override: None,
            cache_dir: None,
            bootstrap_stage2: false,
            verify_stage3_fixpoint: true,
            linker: LinkerKind::detect(),
        }
    }
}

/// Emitted relocatable native object produced by [`emit_pure_zed_object`] or
/// [`emit_pure_zed_arm64_object`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PureZedObjectOutput {
    /// Raw relocatable ELF64 or Mach-O 64 object bytes.
    pub bytes: Vec<u8>,
    /// Target architecture of the emitted object.
    pub arch: PureZedArch,
    /// Object container format (`Elf64` or `MachO64`).
    pub format: PureZedObjectFormat,
    /// Standalone compiler binary used to emit this object (for x86-64 `emit-obj`).
    pub compiler_bin: Option<PathBuf>,
    /// Compiler binary provenance (when emitted via the standalone x86-64 compiler).
    pub compiler_origin: Option<PureZedCompilerOrigin>,
    /// Defined global symbols in the emitted object.
    pub defined_symbols: Vec<String>,
    /// Undefined external symbols referenced by the emitted object.
    pub undefined_symbols: Vec<String>,
    /// Size of the `.text`/`__text` section in bytes.
    pub text_bytes: u64,
    /// Size of the `.rodata`/`__const` section in bytes.
    pub rodata_bytes: u64,
}

/// Metadata returned after linking and auditing a standalone pure-Zed executable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PureZedBuildOutput {
    /// Path of the linked native ELF executable on disk.
    pub output_path: PathBuf,
    /// Final executable file size in bytes.
    pub size_bytes: u64,
    /// Intermediate pure-Zed `.o` object size in bytes.
    pub object_bytes: usize,
    /// Executable `.text` section size in bytes.
    pub text_bytes: u64,
    /// Executable `.rodata` section size in bytes.
    pub rodata_bytes: u64,
    /// Executable `.debug_*` byte count (`0` when stripped).
    pub debug_bytes: u64,
    /// Whether `strip --strip-all` was applied.
    pub stripped: bool,
    /// Standalone pure-Zed compiler binary that emitted the `.o`.
    pub compiler_bin: PathBuf,
    /// Provenance of the standalone pure-Zed compiler binary.
    pub compiler_origin: PureZedCompilerOrigin,
}

/// Metadata returned after building a standalone pure-Zed C library (`.a`, `.so`, or `.o`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PureZedCLibOutput {
    /// Path of the emitted C library artifact on disk.
    pub output_path: PathBuf,
    /// Final artifact size in bytes.
    pub size_bytes: u64,
    /// Exported defined symbols from the pure-Zed object.
    pub defined_symbols: Vec<String>,
    /// Standalone pure-Zed compiler binary that emitted the `.o`.
    pub compiler_bin: PathBuf,
    /// Provenance of the standalone pure-Zed compiler binary.
    pub compiler_origin: PureZedCompilerOrigin,
}

/// Captured stdout, stderr, and exit status from [`run_pure_zed_native_binary`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PureZedRunOutput {
    /// Captured UTF-8 stdout emitted by the executed native binary.
    pub stdout: String,
    /// Captured UTF-8 stderr emitted by the executed native binary.
    pub stderr: String,
    /// Process exit status code (`0` on success).
    pub exit_code: i32,
    /// Size of the temporary stripped standalone ELF executable in bytes.
    pub binary_size_bytes: u64,
    /// Standalone pure-Zed compiler binary that emitted the `.o`.
    pub compiler_bin: PathBuf,
    /// Provenance of the standalone pure-Zed compiler binary.
    pub compiler_origin: PureZedCompilerOrigin,
}

/// Fail-closed typed error enum for the pure-Zed native backend pipeline.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PureZedBeError {
    /// Upstream `zed-driver` pipeline failure.
    #[error(transparent)]
    Driver(Box<DriverError>),
    /// Step 1 frontend parse/type/effect/safety check rejected the program before codegen.
    #[error("pure-zed frontend check failed with {error_count} diagnostic(s):\n{rendered}")]
    CompileFailed {
        /// Number of error or denied-warning diagnostics.
        error_count: usize,
        /// Rendered diagnostic output.
        rendered: String,
    },
    /// Standalone pure-Zed compiler binary or source tree could not be located/validated.
    #[error("pure-zed compiler unavailable: {0}")]
    CompilerNotFound(String),
    /// Hermetic pure-Zed `emit-obj` subprocess failed (no silent fallback to Cranelift).
    #[error("pure-zed emit-obj failed (exit {exit_code}): {stderr}")]
    PureZedEmitFailed {
        /// Subprocess exit code (`-1` if terminated by signal).
        exit_code: i32,
        /// Diagnostic stderr captured from the pure-Zed compiler.
        stderr: String,
    },
    /// Target architecture/format combination is unsupported (no silent fallback).
    #[error("unsupported pure-zed target/format: {0}")]
    UnsupportedTargetFormat(String),
    /// Program lacks a `main` entrypoint required for building/running an executable.
    #[error("pure-zed executable build requires a `main` entry function")]
    MissingEntry,
    /// `main` signature or return type is incompatible with the requested output mode.
    #[error("unsupported pure-zed entry signature: {0}")]
    UnsupportedEntrySignature(String),
    /// Host C driver, archiver, linker, or `strip` invocation failed.
    #[error("pure-zed native link failed: {0}")]
    LinkFailed(String),
    /// Linked ELF failed standalone hygiene (`< 1 MB`, `0` compiler symbols, `0` RPATHs).
    #[error("pure-zed ELF audit failed: {0}")]
    ElfAuditFailed(String),
    /// Executed native binary failed to spawn or emitted invalid UTF-8 output.
    #[error("pure-zed execution error: {0}")]
    RunFailed(String),
    /// ARM64 pure-Zed object emission or validation failed.
    #[error("pure-zed arm64_full emission failed: {0}")]
    Arm64EmitFailed(String),
    /// Filesystem or subprocess I/O error.
    #[error("pure-zed I/O error: {0}")]
    Io(String),
}

impl From<DriverError> for PureZedBeError {
    fn from(err: DriverError) -> Self {
        Self::Driver(Box::new(err))
    }
}

pub(crate) fn be_io(err: std::io::Error) -> PureZedBeError {
    PureZedBeError::Io(err.to_string())
}

/// Step 1: Runs full Zed frontend parse/check (`DotAssign`) and fails closed on any
/// error (or warning when `config.deny_warnings` is set) before invoking pure-Zed codegen.
pub fn check_pure_zed_entry_frontend(
    entry_file: &Path,
    config: &PureZedConfig,
) -> Result<PureZedFrontendSummary, PureZedBeError> {
    let pkg_cfg = PackageConfig {
        verify_pins: config.verify_pins,
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = compile_workspace_file(entry_file, pkg_cfg)?;
    if ws.has_errors() {
        return Err(PureZedBeError::CompileFailed {
            error_count: ws.diagnostics.error_count(),
            rendered: ws.render_diagnostics(DiagFormat::Plain),
        });
    }
    if config.deny_warnings && ws.diagnostics.warning_count() > 0 {
        return Err(PureZedBeError::CompileFailed {
            error_count: ws.diagnostics.warning_count(),
            rendered: ws.render_diagnostics(DiagFormat::Plain),
        });
    }
    let unit = ws.require_compiled()?;
    let entry_abi = detect_entry_abi(unit)?;
    Ok(PureZedFrontendSummary {
        unit_count: ws.unit_count(),
        entry_abi,
    })
}

pub(crate) fn detect_entry_abi(
    unit: &CompiledUnit,
) -> Result<Option<PureZedEntryAbi>, PureZedBeError> {
    let Some(main_sym) = unit.interner.get("main") else {
        return Ok(None);
    };
    let mut main_fn = None;
    for (def_id, info) in unit.staged.resolved.defs.iter_enumerated() {
        if info.is_top
            && info.name == main_sym
            && let Some(fn_ty) = unit.staged.typed.def_type(def_id)
            && let Some(TypeNode::Fn { params, ret, .. }) = unit.staged.typed.arena.get(fn_ty)
        {
            main_fn = Some((params.len(), *ret));
            break;
        }
    }
    let Some((arity, ret_id)) = main_fn else {
        return Ok(None);
    };
    match arity {
        1 => Ok(Some(PureZedEntryAbi::MainArgsExit)),
        0 => {
            let abi = match unit.staged.typed.arena.get(ret_id) {
                Some(TypeNode::Int(_)) => PureZedEntryAbi::ScalarInt,
                Some(TypeNode::Bool | TypeNode::BoolLit(_)) => PureZedEntryAbi::ScalarBool,
                Some(TypeNode::Float(_)) => PureZedEntryAbi::ScalarF64,
                Some(TypeNode::Utf8String) => PureZedEntryAbi::Utf8Str,
                Some(TypeNode::Unit) => PureZedEntryAbi::Unit,
                _ => PureZedEntryAbi::Opaque,
            };
            Ok(Some(abi))
        }
        n => Err(PureZedBeError::UnsupportedEntrySignature(format!(
            "`main` has {n} parameters (expected 0 or 1 `MainArgs`)"
        ))),
    }
}

/// Step 2: Resolves an explicit `ZED_PURE_ZED_BACKEND_BIN` override or builds/reuses
/// the BLAKE3 content-hashed standalone pure-Zed compiler binary.
pub fn discover_or_build_pure_zed_compiler(
    config: &PureZedConfig,
) -> Result<PureZedCompilerInfo, PureZedBeError> {
    cache::discover_or_build_compiler(config)
}

/// Steps 1–3: Frontend-checks `entry_file` and emits a relocatable native `.o` via the
/// standalone pure-Zed compiler (`X86_64` hermetic `emit-obj`) or `zed/backend/arm64_full/`.
pub fn emit_pure_zed_object(
    entry_file: &Path,
    config: &PureZedConfig,
) -> Result<PureZedObjectOutput, PureZedBeError> {
    let _summary = check_pure_zed_entry_frontend(entry_file, config)?;
    match (config.arch, config.object_format) {
        (PureZedArch::X86_64, PureZedObjectFormat::Elf64) => {
            let compiler = discover_or_build_pure_zed_compiler(config)?;
            link::emit_x64_object_hermetic(entry_file, &compiler)
        }
        (PureZedArch::X86_64, PureZedObjectFormat::MachO64) => {
            Err(PureZedBeError::UnsupportedTargetFormat(
                "x86_64 pure-zed backend emits ELF64 only (Mach-O 64 requires AArch64)".to_owned(),
            ))
        }
        (PureZedArch::Aarch64, fmt) => emit_pure_zed_arm64_object(fmt),
    }
}

/// Steps 1–5: Frontend-checks `entry_file`, emits an x86-64 ELF64 `.o` hermetically via
/// the standalone pure-Zed compiler, links C99 `rt_shim.c`, strips release binaries, and
/// audits standalone ELF hygiene (`< 1 MB`, `0` compiler symbols, `0` RPATHs) without Cranelift.
pub fn build_pure_zed_native_aot(
    entry_file: &Path,
    output_path: &Path,
    config: &PureZedConfig,
) -> Result<PureZedBuildOutput, PureZedBeError> {
    if config.arch != PureZedArch::X86_64 || config.object_format != PureZedObjectFormat::Elf64 {
        return Err(PureZedBeError::UnsupportedTargetFormat(format!(
            concat!(
                "executable linking requires x86_64 ELF64 (got {}/{}); ",
                "use emit_pure_zed_object for cross-arch objects"
            ),
            config.arch.as_str(),
            config.object_format.as_str(),
        )));
    }
    let summary = check_pure_zed_entry_frontend(entry_file, config)?;
    let entry_abi = summary.entry_abi.ok_or(PureZedBeError::MissingEntry)?;
    let compiler = discover_or_build_pure_zed_compiler(config)?;
    let obj = link::emit_x64_object_hermetic(entry_file, &compiler)?;
    link::link_pure_zed_executable(&obj, entry_abi, output_path, &compiler, config)
}

/// Builds a standalone C library artifact (`.a`, `.so`, or `.o`) from `entry_file`
/// strictly via the pure-Zed native backend with zero silent fallback to Cranelift.
pub fn build_pure_zed_c_library(
    entry_file: &Path,
    output_path: &Path,
    config: &PureZedConfig,
) -> Result<PureZedCLibOutput, PureZedBeError> {
    if config.arch != PureZedArch::X86_64 || config.object_format != PureZedObjectFormat::Elf64 {
        return Err(PureZedBeError::UnsupportedTargetFormat(
            "pure-zed c-library builds require x86_64 ELF64".to_owned(),
        ));
    }
    let _summary = check_pure_zed_entry_frontend(entry_file, config)?;
    let compiler = discover_or_build_pure_zed_compiler(config)?;
    let obj = link::emit_x64_object_hermetic(entry_file, &compiler)?;
    link::build_c_library_artifact(&obj, output_path, &compiler, config)
}

/// Builds `entry_file` through [`build_pure_zed_native_aot`] into a temporary directory
/// and executes the resulting standalone native ELF with `cli_args`.
pub fn run_pure_zed_native_binary(
    entry_file: &Path,
    cli_args: &[String],
    config: &PureZedConfig,
) -> Result<PureZedRunOutput, PureZedBeError> {
    let tmp = TempDirGuard::new("pure_zed_run")?;
    let exe_path = tmp.dir.join("pure_zed_app");
    let built = build_pure_zed_native_aot(entry_file, &exe_path, config)?;
    let out = link::execute_native_binary(&exe_path, cli_args)?;
    let _ = fs::remove_file(&exe_path);
    Ok(PureZedRunOutput {
        stdout: out.0,
        stderr: out.1,
        exit_code: out.2,
        binary_size_bytes: built.size_bytes,
        compiler_bin: built.compiler_bin,
        compiler_origin: built.compiler_origin,
    })
}
