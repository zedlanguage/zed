//! Standalone native ELF AOT build configuration and linking helpers for
//! [`crate::pipeline`].

#![forbid(unsafe_code)]

use std::fs::{self, OpenOptions};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::strategy::TargetSpec;
use zed_codegen::{
    AotObject, AotOutputMode, COMPILER_SYMBOL_DENYLIST, DwarfSummary, LinkConfig, LinkedBinary,
    LinkerKind, OptLevel, OptStats, RuntimeArchiveConfig, StaticElfArch, check_standalone_elf,
    detect_minimal_static_plan, emit_minimal_static_elf, link_executable,
};
use zed_rt::{DEFAULT_STACK_LIMIT, ExitReclaimPolicy, MainLimits, PortCaps};

use crate::DriverError;
use crate::oracle::fuel_bridge::emit_aot_for_unit;
use crate::oracle::tree_shake_bridge::{emit_aot_shaken_consuming, emit_aot_shaken_with_module};
use crate::pipeline::CompiledUnit;

/// Configuration for standalone native ELF AOT builds via [`build_aot`].
#[derive(Clone, Debug)]
pub struct BuildConfig {
    /// Destination executable path on disk.
    pub output_path: PathBuf,
    /// Strips symbol and debug sections (`--strip-all`) for minimal `< 1 MB` binaries.
    pub strip: bool,
    /// Emits DWARF5 line-program debug sections into the intermediate ELF object.
    pub emit_dwarf: bool,
    /// Cranelift backend optimization level (`Fast` or `Speed`).
    pub opt_level: OptLevel,
    /// Enables proof-driven lowering optimizations in `zed-codegen`.
    pub enable_proof_opts: bool,
    /// Maximum runtime recursion depth baked into `zed_aot_run`.
    pub stack_limit: u32,
    /// Runtime port capabilities baked into the executable.
    pub port_caps: PortCaps,
    /// Deterministic resource limits baked into the executable grant table.
    pub main_limits: MainLimits,
    /// Output/exit-code protocol for the generated C `main` shim.
    pub output_mode: AotOutputMode,
    /// Normal-exit heap reclamation policy (`FullTeardownVerify` vs `ExitNoFreePure`).
    pub exit_reclaim: ExitReclaimPolicy,
    /// DWARF5 compilation directory (`DW_AT_comp_dir`).
    pub comp_dir: String,
    /// Native linker driver (`Lld` auto-detected when available).
    pub linker: LinkerKind,
    /// Standalone runtime static archive build/cache configuration.
    pub archive: RuntimeArchiveConfig,
    /// Target specialization (`--single-core` / `--no-threads` / `--freestanding`).
    pub target: TargetSpec,
}

impl BuildConfig {
    /// Creates a default stripped LLD build configuration targeting `output_path`.
    #[must_use]
    pub fn new(output_path: impl Into<PathBuf>) -> Self {
        Self {
            output_path: output_path.into(),
            strip: true,
            emit_dwarf: true,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            stack_limit: DEFAULT_STACK_LIMIT,
            port_caps: PortCaps::default(),
            main_limits: MainLimits::unbounded(),
            output_mode: AotOutputMode::PrintResult,
            exit_reclaim: ExitReclaimPolicy::FullTeardownVerify,
            comp_dir: ".".to_owned(),
            linker: LinkerKind::detect(),
            archive: RuntimeArchiveConfig::default(),
            target: TargetSpec::default(),
        }
    }
}

/// Metadata produced by [`build_aot`].
#[derive(Clone, Debug)]
pub struct BuildOutput {
    /// Linked native executable metadata (path, byte size, strip flag, cache hit).
    pub binary: LinkedBinary,
    /// Size of the intermediate relocatable `.o` object in bytes.
    pub object_bytes: usize,
    /// Proof-driven optimization counters collected during AOT lowering.
    pub opt_stats: OptStats,
    /// Emitted DWARF5 debug-line summary.
    pub debug_summary: DwarfSummary,
}

/// Emits a relocatable x86_64 ELF object (`.o`) with DWARF5 line tables for `unit`.
pub fn emit_aot_object(
    unit: &CompiledUnit,
    config: &BuildConfig,
) -> Result<AotObject, DriverError> {
    let (module, rc_plan) = unit.select_zir(true)?;
    emit_aot_for_unit(unit, module, rc_plan, config)
}

/// Emits a relocatable ELF object for `unit` and returns the post-shake [`zed_zir::ZirModule`]
/// when executable tree-shaking compacted `FuncId` indices.
pub(crate) fn emit_aot_object_with_shaken(
    unit: &CompiledUnit,
    config: &BuildConfig,
) -> Result<(AotObject, Option<zed_zir::ZirModule>), DriverError> {
    let (module, rc_plan) = unit.select_zir(true)?;
    emit_aot_shaken_with_module(unit, module, rc_plan, config)
}

fn staging_output_path(dest: &Path) -> PathBuf {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let stem = dest
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("zedc_out");
    let tmp_name = format!(".{stem}.zedc-tmp-{pid}-{seq}");
    match dest.parent().filter(|p| !p.as_os_str().is_empty()) {
        Some(parent) => parent.join(tmp_name),
        None => PathBuf::from(tmp_name),
    }
}

fn validate_aot_output_path(dest: &Path) -> Result<(), DriverError> {
    if dest.as_os_str().is_empty() {
        return Err(crate::io_err("AOT output path must be non-empty"));
    }
    if let Ok(md) = fs::symlink_metadata(dest) {
        if md.file_type().is_symlink() {
            return Err(crate::io_err(
                "refusing to overwrite symlink AOT output path",
            ));
        }
        if md.is_dir() {
            return Err(crate::io_err("AOT output path is an existing directory"));
        }
    }
    Ok(())
}

fn finalize_staged_executable(tmp_path: &Path, dest: &Path) -> Result<(), DriverError> {
    if let Err(err) = validate_aot_output_path(dest) {
        let _ = fs::remove_file(tmp_path);
        return Err(err);
    }
    match fs::symlink_metadata(tmp_path) {
        Ok(md) if !md.file_type().is_symlink() && md.is_file() => {}
        Ok(_) => {
            let _ = fs::remove_file(tmp_path);
            return Err(crate::io_err(
                "refusing non-regular or symlinked AOT staging path",
            ));
        }
        Err(err) => return Err(crate::io_err(err)),
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let perms = fs::Permissions::from_mode(0o755);
        if let Err(err) = fs::set_permissions(tmp_path, perms) {
            let _ = fs::remove_file(tmp_path);
            return Err(crate::io_err(err));
        }
    }
    if let Err(err) = fs::rename(tmp_path, dest) {
        let _ = fs::remove_file(tmp_path);
        return Err(crate::io_err(err));
    }
    Ok(())
}

/// Links `obj` via LLVM LLD into a staging path, verifies standalone ELF hygiene
/// (`< 1 MB` stripped), and atomically publishes `config.output_path`.
pub fn link_aot_object(obj: &AotObject, config: &BuildConfig) -> Result<BuildOutput, DriverError> {
    validate_aot_output_path(&config.output_path)?;
    let tmp_path = staging_output_path(&config.output_path);
    if fs::symlink_metadata(&tmp_path).is_ok() {
        return Err(crate::io_err("refusing pre-existing AOT staging path"));
    }
    let link_cfg = LinkConfig {
        output_path: tmp_path.clone(),
        strip: config.strip,
        linker: config.linker,
        archive: config.archive.clone(),
    };
    let mut binary = match link_executable(obj, &link_cfg) {
        Ok(b) => b,
        Err(err) => {
            let _ = fs::remove_file(&tmp_path);
            return Err(err.into());
        }
    };
    if let Err(err) =
        crate::agent_elf::verify_standalone_aot_hygiene(&obj.bytes, &binary.path, config.strip)
    {
        let _ = fs::remove_file(&binary.path);
        return Err(err);
    }
    finalize_staged_executable(&binary.path, &config.output_path)?;
    binary.path = config.output_path.clone();
    Ok(BuildOutput {
        binary,
        object_bytes: obj.bytes.len(),
        opt_stats: obj.opt_stats,
        debug_summary: obj.debug_summary,
    })
}

fn try_build_minimal_static_elf(
    unit: &CompiledUnit,
    config: &BuildConfig,
) -> Result<Option<BuildOutput>, DriverError> {
    if !config.strip {
        return Ok(None);
    }
    let Some(arch) = StaticElfArch::host_linux() else {
        return Ok(None);
    };
    let (module, _) = unit.select_zir(true)?;
    let Some(plan) = detect_minimal_static_plan(
        module,
        &unit.atoms,
        &config.port_caps,
        &config.main_limits,
        config.output_mode,
    ) else {
        return Ok(None);
    };
    let bytes = emit_minimal_static_elf(&plan, arch);
    let max_bytes = crate::oracle::MAX_STANDALONE_AOT_BYTES.saturating_sub(1);
    check_standalone_elf(&bytes, COMPILER_SYMBOL_DENYLIST, Some(max_bytes))?;
    validate_aot_output_path(&config.output_path)?;
    if let Some(parent) = config
        .output_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
    {
        fs::create_dir_all(parent).map_err(crate::io_err)?;
    }
    let tmp_path = staging_output_path(&config.output_path);
    let write_res = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp_path)
        .and_then(|mut f| f.write_all(&bytes));
    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(crate::io_err(err));
    }
    finalize_staged_executable(&tmp_path, &config.output_path)?;
    Ok(Some(BuildOutput {
        binary: LinkedBinary {
            path: config.output_path.clone(),
            size_bytes: bytes.len() as u64,
            linker_used: config.linker,
            stripped: true,
            archive_cache_hit: true,
        },
        object_bytes: bytes.len(),
        opt_stats: OptStats::default(),
        debug_summary: DwarfSummary::default(),
    }))
}

/// Consumes `unit`, releasing dead frontend/staging arenas before AOT object emission.
pub fn emit_aot_object_consuming(
    unit: CompiledUnit,
    config: &BuildConfig,
) -> Result<AotObject, DriverError> {
    emit_aot_shaken_consuming(unit, config)
}

/// Emits a DWARF5 ELF object for `unit` and links a standalone executable (`< 1 MB`).
pub fn build_aot(unit: &CompiledUnit, config: &BuildConfig) -> Result<BuildOutput, DriverError> {
    if let Some(output) = try_build_minimal_static_elf(unit, config)? {
        return Ok(output);
    }
    link_aot_object(&emit_aot_object(unit, config)?, config)
}

/// Consumes `unit`, releasing dead frontend/staging arenas before Cranelift AOT emission
/// and releasing the residual module before linking (`cargo`/`rustc`).
pub fn build_aot_consuming(
    unit: CompiledUnit,
    config: &BuildConfig,
) -> Result<BuildOutput, DriverError> {
    if let Some(output) = try_build_minimal_static_elf(&unit, config)? {
        return Ok(output);
    }
    let obj = emit_aot_object_consuming(unit, config)?;
    link_aot_object(&obj, config)
}

#[cfg(test)]
mod tests {
    use super::{finalize_staged_executable, staging_output_path};
    use std::path::Path;

    #[test]
    fn staging_output_path_handles_bare_filename_and_missing_tmp()
    -> Result<(), Box<dyn std::error::Error>> {
        let p = staging_output_path(Path::new("bare_bin"));
        assert!(p.parent().is_none_or(|d| d.as_os_str().is_empty()));
        assert!(p.to_string_lossy().contains(".bare_bin.zedc-tmp-"));
        let err = finalize_staged_executable(
            Path::new("/nonexistent_zed_staging_dir/tmp_file"),
            Path::new("/nonexistent_zed_staging_dir/dest_file"),
        );
        assert!(err.is_err());
        {
            let mut u = crate::compile_source(
                "empty_cov.zed",
                "main() -> int = 1;\n",
                crate::CompileConfig::default(),
            )?;
            u.staged.elaborated = None;
            u.staged.residual = None;
            let cfg = crate::BuildConfig::new("/tmp/zed_never_written_cov_bin");
            assert!(super::emit_aot_object(&u, &cfg).is_err());
            assert!(super::emit_aot_object_with_shaken(&u, &cfg).is_err());
            assert!(super::build_aot(&u, &cfg).is_err());
            assert!(
                crate::oracle_cli::run_jit_with_cli_args(
                    &u,
                    &crate::RunConfig::default(),
                    &[],
                    None
                )
                .is_err()
            );
            let rc = crate::RunConfig {
                use_residual: false,
                ..Default::default()
            };
            assert!(crate::oracle_cli::run_jit_with_cli_args(&u, &rc, &[], None).is_err());
        }
        Ok(())
    }

    #[test]
    fn workspace_ext_env_override_and_fallback_display() {
        let base = std::env::temp_dir().join(format!("zed_ws_ext_env_{}", std::process::id()));
        let lib = base.join("custom_libzed");
        let _ = std::fs::remove_dir_all(&base);
        let _ = std::fs::create_dir_all(&lib);
        let _ = std::fs::write(lib.join("zed.manifest"), "");
        let found =
            crate::workspace_ext::discover_libzed_root_with_env(&base, Some(lib.as_os_str()));
        assert_eq!(found, std::fs::canonicalize(&lib).ok());
        let missing = crate::workspace_ext::discover_libzed_root_with_env(
            &base,
            Some(std::ffi::OsStr::new("/nonexistent_zed_libzed_xyz")),
        );
        assert!(missing.is_none());
        let none_found = crate::workspace_ext::discover_libzed_root_with_env(
            &base,
            Some(std::ffi::OsStr::new("")),
        );
        assert!(none_found.is_none());
        let disp = crate::workspace_ext::expected_dep_display(
            std::path::Path::new("/"),
            &[
                "libzed".to_owned(),
                "src".to_owned(),
                "core".to_owned(),
                "m".to_owned(),
            ],
        );
        assert!(
            disp.ends_with("core/m.zed")
                && (disp.contains("libzed") || std::env::var_os("ZED_LIBZED_DIR").is_some())
        );
        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn pipeline_aot_error_and_unstripped_paths() -> Result<(), Box<dyn std::error::Error>> {
        let base = std::env::temp_dir().join(format!("zed_paot_cov_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let dir_dest = base.join("existing_dir");
        let _ = std::fs::create_dir_all(&dir_dest);

        // 1. Existing directory dest and symlinked staging tmp_path both fail closed and clean up.
        let tmp_f = base.join("staged_tmp");
        let _ = std::fs::write(&tmp_f, b"x");
        assert!(finalize_staged_executable(&tmp_f, &dir_dest).is_err());
        assert!(!tmp_f.exists());
        #[cfg(unix)]
        {
            let target = base.join("real_target");
            let _ = std::fs::write(&target, b"keep");
            let sym_tmp = base.join("sym_tmp");
            let _ = std::os::unix::fs::symlink(&target, &sym_tmp);
            assert!(finalize_staged_executable(&sym_tmp, &base.join("out_bin")).is_err());
            assert_eq!(std::fs::read(&target).unwrap_or_default(), b"keep");
        }

        // 2. link_aot_object fails closed on empty/invalid object bytes.
        let bad_obj = super::AotObject {
            bytes: Vec::new(),
            opt_stats: super::OptStats::default(),
            debug_summary: super::DwarfSummary::default(),
            share_stats: Default::default(),
        };
        assert!(
            super::link_aot_object(&bad_obj, &super::BuildConfig::new(base.join("o"))).is_err()
        );

        // 3. try_build_minimal_static_elf: strip=false returns None; dest=existing dir fails.
        {
            let u = crate::compile_source(
                "min_cov.zed",
                "main() -> int = 42;\n",
                crate::CompileConfig::default(),
            )?;
            let mut cfg_unstrip = super::BuildConfig::new(base.join("unstripped_bin"));
            cfg_unstrip.strip = false;
            assert!(matches!(
                super::try_build_minimal_static_elf(&u, &cfg_unstrip),
                Ok(None)
            ));
            let cfg_dir = super::BuildConfig::new(&dir_dest);
            assert!(super::try_build_minimal_static_elf(&u, &cfg_dir).is_err());
            let min_out = base.join("nested_min").join("ok_bin");
            assert!(super::build_aot(&u, &super::BuildConfig::new(&min_out)).is_ok());
            assert!(min_out.exists());
        }
        {
            let u_nonmin = crate::compile_source(
                "nonmin_cov.zed",
                "main(xs: [int]) -> int = xs.len;\n",
                crate::CompileConfig::default(),
            )?;
            let cfg_nm = super::BuildConfig::new(base.join("nm_bin"));
            assert!(matches!(
                super::try_build_minimal_static_elf(&u_nonmin, &cfg_nm),
                Ok(None)
            ));
        }
        let _ = std::fs::remove_dir_all(&base);
        Ok(())
    }
}

#[cfg(test)]
#[path = "pipeline_aot_audit_tests.rs"]
mod pipeline_aot_audit_tests;

#[cfg(test)]
#[path = "med_drv_internal_cov_tests.rs"]
mod med_drv_internal_cov_tests;
