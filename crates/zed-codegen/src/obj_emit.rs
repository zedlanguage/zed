//! Cranelift [`ObjectModule`] relocatable x86_64 ELF emission (`R1-08b` `obj-emit`).
//!
//! Reuses `R1-08a`'s verified SSA register lowering and `proof-opts` pass to emit
//! PIC ELF `.o` objects with `.rodata` constant pools, an optional C `main` entry
//! shim invoking `zed_aot_run`, and DWARF5 line-program debug sections.

use cranelift_module::default_libcall_names;
use cranelift_object::{ObjectBuilder, ObjectModule};
use object::{Object, ObjectSection, ObjectSymbol, SectionKind};
use zed_intern::Interner;
pub use zed_rt::ExitReclaimPolicy;
use zed_rt::{MainLimits, PortCaps};
use zed_span::SourceMap;
use zed_zir::{ModuleRcPlan, ShareRoots, ShareStats, ZirModule};

use crate::abi_map::{AtomTable, declare_rt_symbols};
use crate::dwarf5::DwarfSummary;
use crate::dwarf5::frame::UnwindObjectModule;
use crate::obj_emit_main::{
    define_atoms_rodata, emit_dwarf_if_enabled, emit_main_shim_if_requested,
};
use crate::proof_opts::{OptStats, analyze_module_opts};
use crate::ssa_lower::{LowerOpts, lower_module_inner};
use crate::ssa_lower_fuel::FuelLimits;
use crate::strategy::TargetSpec;
use crate::tail_call::prepare_module_with_overrides;
use crate::{CodegenError, OptLevel, backend_err};

/// Execution output protocol for AOT-compiled standalone executables.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum AotOutputMode {
    /// Executes entry function silently, checks zero RC leaks, returns `0` (or `2` on leak).
    Silent = 0,
    /// Prints canonical `format_word_canonical` of the returned `Word` to `stdout`.
    #[default]
    PrintResult = 1,
    /// Uses an integer return value as process exit code (`0` for `Unit`, `1` for failure atoms).
    ExitCode = 2,
}

/// Configuration for [`emit_module_object`].
#[derive(Clone, Debug)]
pub struct AotConfig {
    /// Cranelift backend optimization level (`Fast` or `Speed`).
    pub opt_level: OptLevel,
    /// Enables proof-driven lowering optimizations (`proof-opts`).
    pub enable_proof_opts: bool,
    /// Built-in failure atom IDs and `stderr` port symbol baked into `.rodata`.
    pub atoms: AtomTable,
    /// Emits DWARF5 `.debug_info`/`.debug_line` sections mapping PCs to [`SourceMap`] spans.
    pub emit_dwarf: bool,
    /// Emits an exported C `main() -> i32` calling `zed_aot_run`.
    pub emit_main: bool,
    /// Runtime stack recursion limit passed to `zed_aot_run`.
    pub stack_limit: u32,
    /// Capability grants attached to `StdPortHost` inside the executable.
    pub port_caps: PortCaps,
    /// Deterministic resource limits (`MainLimits`) embedded into the executable.
    pub main_limits: MainLimits,
    /// Output/exit-code protocol for the generated `main` entrypoint.
    pub output_mode: AotOutputMode,
    /// DWARF5 compilation directory (`DW_AT_comp_dir`).
    pub comp_dir: String,
    /// Object module logical name (`DW_AT_name` fallback).
    pub module_name: String,
    /// Target specialization (`--single-core` / `--no-threads` / `--freestanding`
    /// select `SerialCooperative` lowering with zero scheduler runtime calls).
    pub target: TargetSpec,
}

impl Default for AotConfig {
    fn default() -> Self {
        Self {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::default(),
            emit_dwarf: true,
            emit_main: true,
            stack_limit: 1024,
            port_caps: PortCaps::default(),
            main_limits: MainLimits::unbounded(),
            output_mode: AotOutputMode::PrintResult,
            comp_dir: ".".to_owned(),
            module_name: "zed_unit".to_owned(),
            target: TargetSpec::default(),
        }
    }
}

/// Emitted relocatable x86_64 ELF object file plus compilation metadata.
#[derive(Clone, Debug)]
pub struct AotObject {
    /// Raw ELF `.o` bytes ready for LLD linking or DWARF5 inspection.
    pub bytes: Vec<u8>,
    /// Proof-driven optimization counters collected during lowering.
    pub opt_stats: OptStats,
    /// Summary of emitted DWARF5 debug entries (zeros when `emit_dwarf == false`).
    pub debug_summary: DwarfSummary,
    /// Summary counters for the verified [`zed_zir::SharePlan`] lowered into AOT code.
    pub share_stats: ShareStats,
}

/// Encodes [`PortCaps`] into a compact C-ABI bitmask passed to `zed_aot_run`.
#[must_use]
pub const fn encode_port_caps(caps: &PortCaps) -> i32 {
    let mut bits: i32 = 0;
    if caps.stdin {
        bits |= 1 << 0;
    }
    if caps.stdout {
        bits |= 1 << 1;
    }
    if caps.stderr {
        bits |= 1 << 2;
    }
    if caps.clock {
        bits |= 1 << 3;
    }
    if caps.log {
        bits |= 1 << 4;
    }
    if caps.pmu {
        bits |= 1 << 5;
    }
    bits
}

/// Decodes a C-ABI capability bitmask produced by [`encode_port_caps`] back into [`PortCaps`].
#[must_use]
pub fn decode_port_caps(bits: i32) -> PortCaps {
    crate::rt_cli::scalar_port_caps(bits)
}

/// Byte-size breakdown of an emitted ELF relocatable `.o` or linked executable.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ElfSectionSummary {
    /// Total bytes across executable `.text*` sections.
    pub text_bytes: u64,
    /// Total bytes across read-only data (`.rodata*`) sections.
    pub rodata_bytes: u64,
    /// Total bytes across DWARF `.debug_*` sections.
    pub debug_bytes: u64,
    /// Total ELF image size in bytes.
    pub total_bytes: u64,
    /// Number of non-empty static and dynamic symbols.
    pub symbol_count: usize,
}

/// Lists all static and dynamic symbol names defined or referenced in an ELF image.
pub fn list_elf_symbols(elf_bytes: &[u8]) -> Result<Vec<String>, CodegenError> {
    let file = object::File::parse(elf_bytes).map_err(backend_err)?;
    let mut out = Vec::new();
    for sym in file.symbols().chain(file.dynamic_symbols()) {
        if let Ok(name) = sym.name()
            && !name.is_empty()
        {
            out.push(name.to_owned());
        }
    }
    Ok(out)
}

/// Symbol substrings forbidden in standalone AOT executables and runtime archives.
///
/// Note: checks `"gimli5write"` / `"gimli::write"` rather than bare `"gimli"` because
/// Rust's prebuilt `libstd` embeds an internal `gimli::read` (`5gimli4read` / `gimli.*.cgu.0`)
/// backtrace reader; `zed-aot-rt` has zero `gimli` Cargo dependency and zero `gimli::write` symbols.
pub const COMPILER_SYMBOL_DENYLIST: &[&str] = &[
    "cranelift",
    "zed_kernel",
    "zed_check",
    "zed_zir",
    "zed_syntax",
    "zed_types",
    "zed_stage",
    "zed_opt",
    "zed_verify",
    "zed_domains",
    "zed_resolve",
    "zed_parser",
    "zed_codegen",
    "gimli5write",
    "gimli::write",
    "emit_dwarf5",
];

/// Verifies that `elf_bytes` is a valid ELF image containing zero symbols matching
/// `denylist` and (when `max_bytes` is `Some`) staying strictly below `max_bytes`.
pub fn check_standalone_elf(
    elf_bytes: &[u8],
    denylist: &[&str],
    max_bytes: Option<u64>,
) -> Result<ElfSectionSummary, CodegenError> {
    let file = object::File::parse(elf_bytes).map_err(backend_err)?;
    let total_bytes = u64::try_from(elf_bytes.len()).map_err(backend_err)?;
    let sum = summarize_parsed_elf(&file, total_bytes);
    if let Some(limit) = max_bytes
        && sum.total_bytes >= limit
    {
        return Err(CodegenError::Backend(format!(
            "ELF size {} bytes reaches or exceeds budget {} bytes",
            sum.total_bytes, limit
        )));
    }
    if matches!(file, object::File::Elf64(_) | object::File::Elf32(_)) {
        let rpaths = crate::ffi_call::extract_elf_rpaths(elf_bytes).map_err(backend_err)?;
        if !rpaths.is_empty() {
            return Err(CodegenError::Backend(format!(
                "standalone ELF leaked DT_RPATH/DT_RUNPATH entries: {}",
                rpaths.join(", ")
            )));
        }
    }
    let hits = find_disallowed_in_file(&file, denylist);
    if !hits.is_empty() {
        return Err(CodegenError::Backend(format!(
            "disallowed symbols linked into standalone ELF: {}",
            hits.join(", ")
        )));
    }
    Ok(sum)
}

fn summarize_parsed_elf(file: &object::File<'_>, total_bytes: u64) -> ElfSectionSummary {
    let mut sum = ElfSectionSummary {
        total_bytes,
        ..ElfSectionSummary::default()
    };
    for sec in file.sections() {
        let len = sec.size();
        if sec.name().is_ok_and(|n| n.starts_with(".debug_")) {
            sum.debug_bytes = sum.debug_bytes.saturating_add(len);
        } else {
            match sec.kind() {
                SectionKind::Text => sum.text_bytes = sum.text_bytes.saturating_add(len),
                SectionKind::ReadOnlyData
                | SectionKind::ReadOnlyDataWithRel
                | SectionKind::ReadOnlyString => {
                    sum.rodata_bytes = sum.rodata_bytes.saturating_add(len);
                }
                _ => {}
            }
        }
    }
    for sym in file.symbols().chain(file.dynamic_symbols()) {
        if sym.name().is_ok_and(|n| !n.is_empty()) {
            sum.symbol_count += 1;
        }
    }
    sum
}

/// Summarizes code, read-only data, debug section sizes, and symbol count for an ELF image.
pub fn inspect_elf_summary(elf_bytes: &[u8]) -> Result<ElfSectionSummary, CodegenError> {
    let file = object::File::parse(elf_bytes).map_err(backend_err)?;
    let total_bytes = u64::try_from(elf_bytes.len()).map_err(backend_err)?;
    Ok(summarize_parsed_elf(&file, total_bytes))
}

/// Returns every symbol in `elf_bytes` whose lowercase name contains any entry in
/// `disallowed_substrings` (used to verify zero compiler/kernel linkage in AOT binaries).
pub fn find_disallowed_symbols(
    elf_bytes: &[u8],
    disallowed_substrings: &[&str],
) -> Result<Vec<String>, CodegenError> {
    let file = object::File::parse(elf_bytes).map_err(backend_err)?;
    Ok(find_disallowed_in_file(&file, disallowed_substrings))
}

fn find_disallowed_in_file(file: &object::File<'_>, denylist: &[&str]) -> Vec<String> {
    let needles: Vec<String> = denylist.iter().map(|s| s.to_ascii_lowercase()).collect();
    let mut hits = Vec::new();
    for sym in file.symbols().chain(file.dynamic_symbols()) {
        if let Ok(name) = sym.name()
            && !name.is_empty()
            && needles
                .iter()
                .any(|b| name.to_ascii_lowercase().contains(b.as_str()))
        {
            hits.push(name.to_owned());
        }
    }
    hits
}

/// Verifies `rc_plan`, runs `proof-opts`, lowers `module` to a PIC Cranelift
/// [`ObjectModule`], optionally appends an exported C `main` entry shim and
/// DWARF5 line tables, and returns the emitted relocatable ELF `.o` bytes.
pub fn emit_module_object(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    sources: Option<&SourceMap>,
    names: Option<&Interner>,
    config: &AotConfig,
) -> Result<AotObject, CodegenError> {
    let ov = AotEmitOverrides::default();
    emit_module_object_inner(module, rc_plan, sources, names, config, ov).map(|(obj, _)| obj)
}

/// Emits a relocatable ELF `.o` object with explicit [`ShareRoots`].
pub fn emit_module_object_with_share_roots(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    sources: Option<&SourceMap>,
    names: Option<&Interner>,
    config: &AotConfig,
    share_roots: &ShareRoots,
) -> Result<AotObject, CodegenError> {
    let ov = AotEmitOverrides {
        share_roots: Some(share_roots),
        ..AotEmitOverrides::default()
    };
    emit_module_object_inner(module, rc_plan, sources, names, config, ov).map(|(obj, _)| obj)
}

/// Emits a relocatable ELF `.o` object with per-function runtime `@fuel(n)` budgets
/// lowered into zero-allocation native stack counters (`#fuelExhausted` on exhaustion).
pub fn emit_module_object_with_fuel(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    sources: Option<&SourceMap>,
    names: Option<&Interner>,
    config: &AotConfig,
    fuel_limits: &FuelLimits,
) -> Result<AotObject, CodegenError> {
    let ov = AotEmitOverrides {
        fuel_limits: Some(fuel_limits),
        ..AotEmitOverrides::default()
    };
    emit_module_object_inner(module, rc_plan, sources, names, config, ov).map(|(obj, _)| obj)
}

/// Emits a relocatable PIC ELF `.o` object alongside an ISA-gated
/// [`crate::ssa_vec_backends::BackendKernelBundle`] (`simd`, `quant_simd`,
/// `approx_math`, `abi_dual`, `ssa_par_fork`), returning the object and its
/// verified [`crate::ssa_vec_backends::VecBackendSummary`].
pub fn emit_module_object_with_backends(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    sources: Option<&SourceMap>,
    names: Option<&Interner>,
    config: &AotConfig,
    backends: &crate::ssa_vec_backends::BackendKernelBundle,
) -> Result<(AotObject, crate::ssa_vec_backends::VecBackendSummary), CodegenError> {
    let ov = AotEmitOverrides {
        backends: Some(backends),
        ..AotEmitOverrides::default()
    };
    emit_module_object_inner(module, rc_plan, sources, names, config, ov)
}

/// Emits a relocatable ELF `.o` object with an explicit standalone AOT normal-exit
/// reclamation policy ([`ExitReclaimPolicy::ExitNoFreePure`] or [`ExitReclaimPolicy::FullTeardownVerify`]).
pub fn emit_module_object_with_exit_reclaim(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    sources: Option<&SourceMap>,
    names: Option<&Interner>,
    config: &AotConfig,
    exit_reclaim: ExitReclaimPolicy,
) -> Result<AotObject, CodegenError> {
    let ov = AotEmitOverrides {
        exit_reclaim: Some(exit_reclaim),
        ..AotEmitOverrides::default()
    };
    emit_module_object_inner(module, rc_plan, sources, names, config, ov).map(|(obj, _)| obj)
}

/// Emits a relocatable ELF `.o` object with both `@fuel(n)` budgets and an explicit
/// standalone AOT [`ExitReclaimPolicy`].
pub fn emit_module_object_with_fuel_and_exit_reclaim(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    sources: Option<&SourceMap>,
    names: Option<&Interner>,
    config: &AotConfig,
    fuel_limits: &FuelLimits,
    exit_reclaim: ExitReclaimPolicy,
) -> Result<AotObject, CodegenError> {
    let ov = AotEmitOverrides {
        fuel_limits: Some(fuel_limits),
        exit_reclaim: Some(exit_reclaim),
        ..AotEmitOverrides::default()
    };
    emit_module_object_inner(module, rc_plan, sources, names, config, ov).map(|(obj, _)| obj)
}

#[derive(Clone, Copy, Default)]
struct AotEmitOverrides<'a> {
    share_roots: Option<&'a ShareRoots>,
    fuel_limits: Option<&'a FuelLimits>,
    backends: Option<&'a crate::ssa_vec_backends::BackendKernelBundle>,
    exit_reclaim: Option<ExitReclaimPolicy>,
}

fn emit_module_object_inner(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    sources: Option<&SourceMap>,
    names: Option<&Interner>,
    config: &AotConfig,
    ov: AotEmitOverrides<'_>,
) -> Result<(AotObject, crate::ssa_vec_backends::VecBackendSummary), CodegenError> {
    let fe = config.atoms.fuel_exhausted;
    let prep = prepare_module_with_overrides(module, rc_plan, ov.share_roots, ov.fuel_limits, fe)?;
    let (zir, rc) = (prep.zir(), prep.rc());
    let mut opt_plan = analyze_module_opts(zir, rc, config.enable_proof_opts);

    let isa = crate::ssa_vec_backends::isa_for_module_with_backends(
        config.opt_level,
        true,
        zir,
        ov.backends,
    )?;
    let mut builder = ObjectBuilder::new(isa, config.module_name.clone(), default_libcall_names())?;
    builder.per_function_section(true);
    let mut obj_mod = UnwindObjectModule::new(ObjectModule::new(builder), config.emit_dwarf);
    let rt = declare_rt_symbols(&mut obj_mod)?;
    let atoms_did = define_atoms_rodata(&mut obj_mod, config.atoms)?;

    let remapped_b = crate::tail_call::tree_shake_cg::remap_backend_bundle_opt(
        prep.prepared.shake_remap(),
        ov.backends,
    );
    let lower_opts = LowerOpts {
        atoms_data: Some(atoms_did),
        names,
        record_debug: config.emit_dwarf,
        share_roots: prep.share(ov.share_roots),
        strict_share: true,
        fuel_limits: prep.fuel(ov.fuel_limits),
        backends: remapped_b.as_ref().or(ov.backends),
        par_lowering: config.target.par_lowering(),
        ..LowerOpts::default()
    };
    let (mut lowered, _, _) = lower_module_inner(
        zir,
        rc,
        &opt_plan,
        &mut obj_mod,
        rt,
        config.atoms,
        lower_opts,
    )?;
    opt_plan.stats.contified_lambdas = prep.prepared.contify_stats().lambdas_contified;
    opt_plan.stats.tail_calls_lowered = lowered.tail_calls_lowered;
    opt_plan.stats.linalg_kernels_lowered = lowered.linalg_kernels_lowered;
    let exit_reclaim = ov
        .exit_reclaim
        .unwrap_or(ExitReclaimPolicy::FullTeardownVerify);
    emit_main_shim_if_requested(
        zir,
        rc,
        &opt_plan,
        names,
        config,
        exit_reclaim,
        &mut obj_mod,
        &mut lowered,
    )?;

    finish_object_product(obj_mod, opt_plan.stats, lowered, sources, config)
}

fn finish_object_product(
    obj_mod: UnwindObjectModule,
    opt_stats: OptStats,
    lowered: crate::ssa_lower::LoweredModule,
    sources: Option<&SourceMap>,
    config: &AotConfig,
) -> Result<(AotObject, crate::ssa_vec_backends::VecBackendSummary), CodegenError> {
    let (mut product, cie, unwinds) = obj_mod.finish();
    let debug_summary = emit_dwarf_if_enabled(
        &mut product,
        &lowered.debug_funcs,
        sources,
        config,
        cie,
        &unwinds,
    )?;
    let bytes = product.emit().map_err(backend_err)?;
    Ok((
        AotObject {
            bytes,
            opt_stats,
            debug_summary,
            share_stats: lowered.share_stats,
        },
        lowered.vec_backends,
    ))
}
