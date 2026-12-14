//! Standalone native ELF AOT build configuration and linking helpers for
//! [`crate::pipeline`].

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;

use zed_codegen::strategy::TargetSpec;
use zed_codegen::{
    AotObject, AotOutputMode, COMPILER_SYMBOL_DENYLIST, DwarfSummary, LinkConfig, LinkedBinary,
    LinkerKind, OptLevel, OptStats, RuntimeArchiveConfig, StaticElfArch, check_standalone_elf,
    detect_minimal_static_plan, emit_minimal_static_elf, link_executable,
};
use zed_rt::{DEFAULT_STACK_LIMIT, ExitReclaimPolicy, MainLimits, PortCaps};

use crate::DriverError;
use crate::oracle::fuel_bridge::emit_aot_for_unit;
use crate::oracle::tree_shake_bridge::emit_aot_shaken_with_module;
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

/// Links `obj` via LLVM LLD and verifies standalone ELF hygiene (`< 1 MB` stripped).
pub fn link_aot_object(obj: &AotObject, config: &BuildConfig) -> Result<BuildOutput, DriverError> {
    let link_cfg = LinkConfig {
        output_path: config.output_path.clone(),
        strip: config.strip,
        linker: config.linker,
        archive: config.archive.clone(),
    };
    let binary = link_executable(obj, &link_cfg)?;
    if let Err(err) =
        crate::agent_elf::verify_standalone_aot_hygiene(&obj.bytes, &binary.path, config.strip)
    {
        let _ = fs::remove_file(&binary.path);
        return Err(err);
    }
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
    if let Some(parent) = config
        .output_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
    {
        fs::create_dir_all(parent).map_err(crate::io_err)?;
    }
    fs::write(&config.output_path, &bytes).map_err(crate::io_err)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let perms = fs::Permissions::from_mode(0o755);
        fs::set_permissions(&config.output_path, perms).map_err(crate::io_err)?;
    }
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

/// Emits a DWARF5 ELF object for `unit` and links a standalone executable (`< 1 MB`).
pub fn build_aot(unit: &CompiledUnit, config: &BuildConfig) -> Result<BuildOutput, DriverError> {
    if let Some(output) = try_build_minimal_static_elf(unit, config)? {
        return Ok(output);
    }
    link_aot_object(&emit_aot_object(unit, config)?, config)
}
