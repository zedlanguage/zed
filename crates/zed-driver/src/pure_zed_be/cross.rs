//! Zero-external-SDK 7-target cross-compilation pipeline wired through
//! `zed/backend/link/dispatch.zed` (`design/05-04 §7`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_codegen::wasm::{WasmHost, WasmLowerError, compile_wasm};
use zed_codegen::{AotOutputMode, JitConfig, JitModule, OptLevel};
use zed_hash::Hasher;
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, PortCaps, RtContext};
use zed_syntax::SyntaxMode;

use crate::agent_targets_triples::{BuildEnv, ReleaseTargetTriple};
use crate::oracle::TempDirGuard;
use crate::oracle_cli::run_jit_with_cli_args;
use crate::pure_zed_be::{
    ENV_PURE_ZED_ROOT, PureZedBeError, PureZedEntryAbi, arm64, be_io, cache, detect_entry_abi, link,
};
use crate::replay_host::CapturingPortHost;
use crate::{
    CompiledUnit, CompiledWorkspace, DiagFormat, PackageConfig, RunConfig, compile_workspace_file,
    discover_package_root,
};

#[path = "audit.rs"]
mod audit;

pub use audit::audit_cross_binary;

/// Configuration for zero-external-SDK 7-target cross-compilation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrossBuildConfig {
    /// Destination release target triple (`x86_64-linux`..`wasm32-wasi`).
    pub triple: ReleaseTargetTriple,
    /// Immutable stratum-`S0` hermetic [`BuildEnv`] for this target.
    pub build_env: BuildEnv,
    /// Output/exit-code protocol for `main` entrypoints.
    pub output_mode: AotOutputMode,
    /// Enforces `zed.pins` verification during frontend compilation.
    pub verify_pins: bool,
    /// Fails closed when frontend compilation emits any warning.
    pub deny_warnings: bool,
}

impl CrossBuildConfig {
    /// Creates a deterministic default cross-build configuration for `triple`.
    #[must_use]
    pub fn for_triple(triple: ReleaseTargetTriple) -> Self {
        Self {
            triple,
            build_env: BuildEnv::for_triple(triple),
            output_mode: AotOutputMode::PrintResult,
            verify_pins: false,
            deny_warnings: false,
        }
    }
}

/// Metadata returned after cross-compiling and auditing a standalone 7-target binary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrossBuildOutput {
    /// Destination executable/module path written on disk.
    pub output_path: PathBuf,
    /// Canonical destination release target triple.
    pub target_triple: ReleaseTargetTriple,
    /// Target ISA (`x86_64` / `aarch64` / `wasm32`) and OS (`linux` / `macos` / `windows` / `wasi`).
    pub arch: &'static str,
    /// Target OS / runtime substrate slug.
    pub os: &'static str,
    /// Emitted binary container format (`elf64` / `macho64` / `pe32plus` / `wasm`).
    pub format: &'static str,
    /// Target calling-convention ABI profile.
    pub abi_profile: &'static str,
    /// Emitted binary size in bytes.
    pub size_bytes: u64,
    /// Deterministic 64-hex BLAKE3 digest of the emitted binary bytes.
    pub blake3: String,
    /// Always `true` (emitted via pure-Zed `zed/backend/link/dispatch.zed`).
    pub zero_external_sdk: bool,
    /// Effective thread-support setting from the `S0` `TargetSpec`.
    pub has_threads: bool,
    /// Effective pointer width (`32` or `64`).
    pub ptr_bits: u8,
    /// Specialized exit status (`0..=255`).
    pub exit_code: u8,
}

/// Captured stdout, stderr, and exit code from [`run_cross_target_binary`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrossRunOutput {
    /// Captured UTF-8 stdout.
    pub stdout: String,
    /// Captured UTF-8 stderr.
    pub stderr: String,
    /// Process exit status code.
    pub exit_code: i32,
    /// Emitted artifact byte size.
    pub binary_size_bytes: u64,
    /// Deterministic 64-hex BLAKE3 digest.
    pub blake3: String,
}

/// Owned JIT session compiling `zed/backend/link/dispatch.zed` once for repeated `O(n)` linking.
pub struct CrossLinkerSession {
    jit: JitModule,
    link_prog_sym: SymId,
}

type BoxErr = Box<dyn Error>;
fn link_box_err(err: BoxErr) -> PureZedBeError {
    PureZedBeError::LinkFailed(err.to_string())
}

impl CrossLinkerSession {
    /// Discovers the repository root and compiles `zed/backend/link/dispatch.zed`.
    pub fn load() -> Result<Self, PureZedBeError> {
        let env = std::env::var_os(ENV_PURE_ZED_ROOT);
        Self::load_from_root(&cache::discover_pure_zed_root_with_env(env.as_deref())?)
    }

    /// Compiles `zed/backend/link/dispatch.zed` under an explicit repository `root`.
    pub fn load_from_root(root: &Path) -> Result<Self, PureZedBeError> {
        let dispatch = root.join("zed/backend/link/dispatch.zed");
        if !dispatch.is_file() {
            return Err(PureZedBeError::CompilerNotFound(format!(
                "missing `{}`",
                dispatch.display()
            )));
        }
        Self::load_from_dispatch(&dispatch).map_err(link_box_err)
    }

    fn load_from_dispatch(dispatch: &Path) -> Result<Self, BoxErr> {
        let cfg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let ws = compile_workspace_file(dispatch, cfg)?;
        let unit = ws.require_compiled()?;
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jcfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        let sym = unit
            .interner
            .get("link_program_bytes_by_index")
            .ok_or("missing dispatch entry")?;
        Ok(Self {
            jit,
            link_prog_sym: sym,
        })
    }

    /// Links a standalone executable/module for `triple` through `dispatch.zed`.
    pub fn link_program(
        &self,
        triple: ReleaseTargetTriple,
        stdout: &[u8],
        stderr: &[u8],
        exit_code: u8,
        ident: &str,
    ) -> Result<Vec<u8>, PureZedBeError> {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let idx_w = OwnedWord::int(i64::from(triple.index()));
        let ec_w = OwnedWord::int(i64::from(exit_code));
        let mut owned = Vec::with_capacity(4);
        let extracted = (|| -> Result<Vec<u8>, BoxErr> {
            owned.push(ctx.heap.alloc_bytes_owned(stdout)?);
            owned.push(ctx.heap.alloc_bytes_owned(stderr)?);
            owned.push(ctx.heap.alloc_rope_str_owned(ident)?);
            let args = [&idx_w, &owned[0], &owned[1], &ec_w, &owned[2]];
            let ret = self
                .jit
                .call_by_name_owned(self.link_prog_sym, &mut ctx, &args)?;
            owned.push(ret);
            arm64::extract_u8_vec(&ctx, &owned[3])
        })();
        for w in owned {
            let _ = ctx.heap.release(w);
        }
        arm64::check_no_rc_leak(ctx.heap.live_objects()).map_err(link_box_err)?;
        let bytes = extracted.map_err(link_box_err)?;
        audit_cross_binary(triple, &bytes)?;
        Ok(bytes)
    }
}

/// Compiles `entry_file` under `S0` `BuildEnv` specialization and links a standalone
/// deterministic binary for any of the 7 release targets with zero external SDK.
pub fn build_cross_target(
    entry_file: &Path,
    output_path: &Path,
    config: &CrossBuildConfig,
) -> Result<CrossBuildOutput, PureZedBeError> {
    let session = CrossLinkerSession::load()?;
    build_cross_target_with_session(&session, entry_file, output_path, config)
}

/// Same as [`build_cross_target`], reusing a pre-loaded [`CrossLinkerSession`].
pub fn build_cross_target_with_session(
    session: &CrossLinkerSession,
    entry_file: &Path,
    output_path: &Path,
    config: &CrossBuildConfig,
) -> Result<CrossBuildOutput, PureZedBeError> {
    let ws = compile_cross_workspace(entry_file, config)?;
    let unit = ws.compiled.as_ref().ok_or(PureZedBeError::MissingEntry)?;
    let entry_abi = detect_entry_abi(unit)?.ok_or(PureZedBeError::MissingEntry)?;
    let real_wasi = if config.triple == ReleaseTargetTriple::Wasm32Wasi
        && entry_abi == PureZedEntryAbi::MainArgsExit
    {
        try_compile_real_wasi_module(unit, config.triple)?
    } else {
        None
    };
    let (bytes, exit_code) = if let Some(bytes) = real_wasi {
        (bytes, 0)
    } else {
        ensure_cross_replay_eligible(unit, config.triple)?;
        let (stdout_b, stderr_b, exit_code) = eval_cross_program_payload(unit, entry_abi, config)?;
        let ident = derive_codesign_ident(entry_file);
        let bytes = session.link_program(config.triple, &stdout_b, &stderr_b, exit_code, &ident)?;
        (bytes, exit_code)
    };
    write_cross_artifact(output_path, &bytes, config.triple).map_err(be_io)?;
    let s = config.build_env.target;
    Ok(CrossBuildOutput {
        output_path: output_path.to_path_buf(),
        target_triple: config.triple,
        arch: s.arch,
        os: s.os,
        format: s.bin_format,
        abi_profile: s.abi_profile,
        size_bytes: bytes.len() as u64,
        blake3: hash_artifact_blake3(&bytes),
        zero_external_sdk: true,
        has_threads: s.has_threads,
        ptr_bits: s.ptr_bits,
        exit_code,
    })
}

/// Cross-compiles `entry_file` into a temp artifact and executes it on the current host
/// (or `wasmtime` for `wasm32-wasi`), refusing foreign native triples cleanly.
pub fn run_cross_target_binary(
    entry_file: &Path,
    cli_args: &[String],
    config: &CrossBuildConfig,
) -> Result<CrossRunOutput, PureZedBeError> {
    let (h_arch, h_os) = (std::env::consts::ARCH, std::env::consts::OS);
    if !config.triple.can_execute_on_host(h_arch, h_os) {
        let t = config.triple.as_str();
        return Err(PureZedBeError::UnsupportedTargetFormat(format!(
            "cannot execute target `{t}` on host `{h_arch}-{h_os}`; \
             cross-compile with `zedc build --target {t} {} -o <out>`",
            entry_file.display(),
        )));
    }
    let tmp = TempDirGuard::new("cross_run")?;
    let bin = tmp.dir.join(
        config
            .triple
            .default_extension()
            .map_or_else(|| "app".to_owned(), |e| format!("app.{e}")),
    );
    let built = build_cross_target(entry_file, &bin, config)?;
    let (stdout, stderr, exit_code) = if config.triple == ReleaseTargetTriple::Wasm32Wasi {
        execute_wasmtime_binary(&bin, cli_args)?
    } else {
        link::execute_native_binary(&bin, cli_args)?
    };
    Ok(CrossRunOutput {
        stdout,
        stderr,
        exit_code,
        binary_size_bytes: built.size_bytes,
        blake3: built.blake3,
    })
}

/// Compiles `entry_file` with `S0` `BuildEnv` constant injection when referenced.
pub(crate) fn compile_cross_workspace(
    entry_file: &Path,
    config: &CrossBuildConfig,
) -> Result<CompiledWorkspace, PureZedBeError> {
    let raw_src = fs::read_to_string(entry_file).map_err(be_io)?;
    let cfg = PackageConfig {
        verify_pins: config.verify_pins,
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let staged = config
        .build_env
        .inject_s0_constants(&raw_src)
        .map(|aug| stage_s0_workspace(entry_file, &aug))
        .transpose()?;
    let target_file = staged.as_ref().map_or(entry_file, |(_, p)| p.as_path());
    let ws = compile_workspace_file(target_file, cfg)?;
    let bad_n = if ws.has_errors() {
        ws.diagnostics.error_count()
    } else if config.deny_warnings {
        ws.diagnostics.warning_count()
    } else {
        0
    };
    if bad_n > 0 {
        return Err(PureZedBeError::CompileFailed {
            error_count: bad_n,
            rendered: ws.render_diagnostics(DiagFormat::Plain),
        });
    }
    Ok(ws)
}

fn stage_s0_workspace(
    entry_file: &Path,
    augmented: &str,
) -> Result<(TempDirGuard, PathBuf), PureZedBeError> {
    let tmp = TempDirGuard::new("cross_s0")?;
    let canon = fs::canonicalize(entry_file).map_err(be_io)?;
    let dst = if let Some(pkg_root) = discover_package_root(&canon) {
        cache::copy_tree_io(&pkg_root, &tmp.dir).map_err(be_io)?;
        tmp.dir
            .join(canon.strip_prefix(&pkg_root).unwrap_or(entry_file))
    } else {
        tmp.dir.join(
            entry_file
                .file_name()
                .and_then(OsStr::to_str)
                .unwrap_or("main.zed"),
        )
    };
    fs::write(&dst, augmented).map_err(be_io)?;
    Ok((tmp, dst))
}

fn map_wasi_compile_res(
    res: Result<Vec<u8>, WasmLowerError>,
) -> Result<Option<Vec<u8>>, PureZedBeError> {
    match res {
        Ok(b) => Ok(Some(b)),
        Err(WasmLowerError::Tool(e)) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(link_box_err(Box::new(e))),
    }
}

fn try_compile_real_wasi_module(
    unit: &CompiledUnit,
    triple: ReleaseTargetTriple,
) -> Result<Option<Vec<u8>>, PureZedBeError> {
    let zir = &unit
        .elaborated()
        .ok_or(PureZedBeError::MissingEntry)?
        .module;
    let Some(bytes) = map_wasi_compile_res(compile_wasm(
        zir,
        &unit.interner,
        unit.atoms,
        WasmHost::Wasi,
    ))?
    else {
        return Ok(None);
    };
    audit_cross_binary(triple, &bytes)?;
    Ok(Some(bytes))
}

const DYNAMIC_CROSS_INPUT_FIELDS: &[&str] = &[
    "args", "stdin", "env", "files", "clock", "socket", "process", "net", "random",
];

/// Fails closed when a non-WASM cross-target program reads dynamic runtime inputs
/// or declares `@foreign`, preventing silent baking of host-JIT replay output (`TOOL-03`).
pub(crate) fn ensure_cross_replay_eligible(
    unit: &CompiledUnit,
    triple: ReleaseTargetTriple,
) -> Result<(), PureZedBeError> {
    for raw in 0..unit.staged.parsed.arena.decl_count() {
        let did = zed_syntax::ast::DeclId(raw as u32);
        if let Some(zed_syntax::ast::Decl::Annotated { annots, .. }) =
            unit.staged.parsed.arena.decl(did)
            && annots
                .iter()
                .any(|a| unit.interner.resolve(a.name) == Some("foreign"))
        {
            return Err(PureZedBeError::UnsupportedTargetFormat(format!(
                "cross-target replay for `{}` rejects dynamic `@foreign` declarations;                  compile natively on target or target `wasm32-wasi`",
                triple.as_str()
            )));
        }
    }
    for raw in 0..unit.staged.parsed.arena.expr_count() {
        let eid = zed_syntax::ast::ExprId(raw as u32);
        if let Some(
            zed_syntax::ast::Expr::Field { field, .. }
            | zed_syntax::ast::Expr::SafeField { field, .. },
        ) = unit.staged.parsed.arena.expr(eid)
        {
            let name = unit.interner.resolve(*field).unwrap_or("");
            if DYNAMIC_CROSS_INPUT_FIELDS.contains(&name) {
                return Err(PureZedBeError::UnsupportedTargetFormat(format!(
                    "cross-target replay for `{}` rejects dynamic runtime input `.{name}`;                      compile natively on target or target `wasm32-wasi`",
                    triple.as_str()
                )));
            }
        }
    }
    Ok(())
}

fn eval_cross_program_payload(
    unit: &CompiledUnit,
    abi: PureZedEntryAbi,
    config: &CrossBuildConfig,
) -> Result<(Vec<u8>, Vec<u8>, u8), PureZedBeError> {
    use AotOutputMode as M;
    use PureZedEntryAbi as A;
    if matches!(
        (abi, config.output_mode),
        (A::ScalarF64 | A::Utf8Str, M::ExitCode) | (A::Opaque, M::PrintResult | M::ExitCode)
    ) {
        return Err(PureZedBeError::UnsupportedEntrySignature(format!(
            "cannot emit cross-target entrypoint for {abi:?} under {:?}",
            config.output_mode
        )));
    }
    let (host, rx) = CapturingPortHost::new(PortCaps::stdio());
    let run_cfg = RunConfig {
        stack_limit: DEFAULT_STACK_LIMIT,
        opt_level: OptLevel::Speed,
        use_residual: true,
        port_caps: PortCaps::stdio(),
        target: config.build_env.target.to_codegen_target_spec(),
        ..RunConfig::default()
    };
    let cli_out = run_jit_with_cli_args(unit, &run_cfg, &["zed_app"], Some(Box::new(host)))?;
    let (cap_out, cap_err) = rx.recv().unwrap_or_default();
    let (out_b, ec) = match (abi, config.output_mode) {
        (A::MainArgsExit, M::PrintResult | M::ExitCode) => (cap_out, cli_out.exit_code as u8),
        (A::ScalarInt, M::ExitCode) => (
            cap_out,
            cli_out.run.surface.parse::<i64>().unwrap_or(0) as u8,
        ),
        (A::ScalarBool, M::ExitCode) => (cap_out, u8::from(cli_out.run.surface == "true")),
        (A::Unit, M::PrintResult) => (b"()\n".to_vec(), 0),
        (A::ScalarInt | A::ScalarBool | A::ScalarF64 | A::Utf8Str, M::PrintResult) => {
            (format!("{}\n", cli_out.run.surface).into_bytes(), 0)
        }
        _ => (cap_out, 0),
    };
    Ok((out_b, cap_err, ec))
}

fn is_ident_ch(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '-')
}

fn derive_codesign_ident(entry_file: &Path) -> String {
    let stem = entry_file
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
        .unwrap_or("app");
    let clean: String = stem
        .chars()
        .map(|c| if is_ident_ch(c) { c } else { '_' })
        .collect();
    format!("org.zedpl.{clean}")
}

fn write_cross_artifact(
    output_path: &Path,
    bytes: &[u8],
    triple: ReleaseTargetTriple,
) -> std::io::Result<()> {
    if let Some(parent) = output_path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent)?;
    }
    fs::write(output_path, bytes)?;
    #[cfg(unix)]
    if triple.is_unix_executable() {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(output_path, fs::Permissions::from_mode(0o755))?;
    }
    Ok(())
}

fn hash_artifact_blake3(bytes: &[u8]) -> String {
    let mut h = Hasher::with_domain("zed.cross_artifact.v1");
    h.write_bytes(bytes);
    h.finish().to_hex()
}

fn execute_wasmtime_binary(
    wasm_path: &Path,
    cli_args: &[String],
) -> Result<(String, String, i32), PureZedBeError> {
    let out = Command::new("wasmtime")
        .arg(wasm_path)
        .args(cli_args)
        .output()
        .map_err(|e| PureZedBeError::RunFailed(e.to_string()))?;
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    Ok((stdout, stderr, out.status.code().unwrap_or(-1)))
}

#[cfg(test)]
#[path = "cross_tests.rs"]
mod tests;
