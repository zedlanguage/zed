//! Cranelift [`ObjectModule`] relocatable x86_64 ELF emission (`R1-08b` `obj-emit`).
//!
//! Reuses `R1-08a`'s verified SSA register lowering and `proof-opts` pass to emit
//! PIC ELF `.o` objects with `.rodata` constant pools, an optional C `main` entry
//! shim invoking `zed_aot_run`, and DWARF5 line-program debug sections.

use cranelift_codegen::ir::{InstBuilder, SourceLoc, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataDescription, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use object::{Object, ObjectSection, ObjectSymbol, SectionKind};
use zed_intern::Interner;
use zed_rt::PortCaps;
use zed_span::{SourceMap, Span};
use zed_zir::{ModuleRcPlan, ShareRoots, ShareStats, ZirModule};

use crate::abi_map::{AtomTable, aot_run_sig, declare_rt_symbols, make_sig};
use crate::dwarf5::frame::UnwindObjectModule;
use crate::dwarf5::{DwarfSummary, emit_dwarf5_sections_with_cfi};
use crate::proof_opts::{OptStats, analyze_module_opts};
use crate::ssa_entry::extract_compiled_debug;
use crate::ssa_lower::{FuncDebugInfo, LowerOpts, lower_module_inner};
use crate::ssa_lower_fuel::{FuelLimits, widen_zir_for_fuel};
use crate::tail_call::prepare_module_for_codegen;
use crate::{CodegenError, OptLevel, backend_err, host_isa_pic};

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
    /// Output/exit-code protocol for the generated `main` entrypoint.
    pub output_mode: AotOutputMode,
    /// DWARF5 compilation directory (`DW_AT_comp_dir`).
    pub comp_dir: String,
    /// Object module logical name (`DW_AT_name` fallback).
    pub module_name: String,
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
            output_mode: AotOutputMode::PrintResult,
            comp_dir: ".".to_owned(),
            module_name: "zed_unit".to_owned(),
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
    bits
}

/// Decodes a C-ABI capability bitmask produced by [`encode_port_caps`] back into [`PortCaps`].
#[must_use]
pub fn decode_port_caps(bits: i32) -> PortCaps {
    PortCaps {
        stdin: (bits & (1 << 0)) != 0,
        stdout: (bits & (1 << 1)) != 0,
        stderr: (bits & (1 << 2)) != 0,
        clock: (bits & (1 << 3)) != 0,
        ..PortCaps::default()
    }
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
    let sum = summarize_parsed_elf(&file, elf_bytes.len() as u64);
    if let Some(limit) = max_bytes
        && sum.total_bytes >= limit
    {
        return Err(CodegenError::Backend(format!(
            "ELF size {} bytes reaches or exceeds budget {} bytes",
            sum.total_bytes, limit
        )));
    }
    let mut hits = Vec::new();
    for sym in file.symbols().chain(file.dynamic_symbols()) {
        if let Ok(name) = sym.name()
            && !name.is_empty()
        {
            let lower = name.to_ascii_lowercase();
            if denylist.iter().any(|bad| lower.contains(bad)) {
                hits.push(name.to_owned());
            }
        }
    }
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
            sum.debug_bytes += len;
            continue;
        }
        match sec.kind() {
            SectionKind::Text => sum.text_bytes += len,
            SectionKind::ReadOnlyData
            | SectionKind::ReadOnlyDataWithRel
            | SectionKind::ReadOnlyString => sum.rodata_bytes += len,
            _ => {}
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
    Ok(summarize_parsed_elf(&file, elf_bytes.len() as u64))
}

/// Returns every symbol in `elf_bytes` whose lowercase name contains any entry in
/// `disallowed_substrings` (used to verify zero compiler/kernel linkage in AOT binaries).
pub fn find_disallowed_symbols(
    elf_bytes: &[u8],
    disallowed_substrings: &[&str],
) -> Result<Vec<String>, CodegenError> {
    let syms = list_elf_symbols(elf_bytes)?;
    let mut hits = Vec::new();
    for sym in syms {
        let lower = sym.to_ascii_lowercase();
        if disallowed_substrings.iter().any(|bad| lower.contains(bad)) {
            hits.push(sym);
        }
    }
    Ok(hits)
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
    emit_module_object_inner(module, rc_plan, sources, names, config, None, None)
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
    emit_module_object_inner(
        module,
        rc_plan,
        sources,
        names,
        config,
        Some(share_roots),
        None,
    )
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
    emit_module_object_inner(
        module,
        rc_plan,
        sources,
        names,
        config,
        None,
        Some(fuel_limits),
    )
}

fn emit_module_object_inner(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    sources: Option<&SourceMap>,
    names: Option<&Interner>,
    config: &AotConfig,
    share_roots: Option<&ShareRoots>,
    fuel_limits: Option<&FuelLimits>,
) -> Result<AotObject, CodegenError> {
    let prepared = prepare_module_for_codegen(module, rc_plan)?;
    let widened_zir = fuel_limits
        .filter(|f| !f.is_empty())
        .map(|f| widen_zir_for_fuel(prepared.zir(), f, config.atoms.fuel_exhausted));
    let zir = widened_zir.as_ref().unwrap_or_else(|| prepared.zir());
    let rc = prepared.rc();
    let mut opt_plan = analyze_module_opts(zir, rc, config.enable_proof_opts);

    let isa = host_isa_pic(config.opt_level)?;
    let mut builder = ObjectBuilder::new(isa, config.module_name.clone(), default_libcall_names())?;
    builder.per_function_section(true);
    let mut obj_mod = UnwindObjectModule::new(ObjectModule::new(builder), config.emit_dwarf);
    let rt = declare_rt_symbols(&mut obj_mod)?;

    let atoms_did = define_atoms_rodata(&mut obj_mod, config.atoms)?;

    let lower_opts = LowerOpts {
        atoms_data: Some(atoms_did),
        names,
        record_debug: config.emit_dwarf,
        share_roots,
        strict_share: true,
        fuel_limits,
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
    opt_plan.stats.contified_lambdas = prepared.contify_stats().lambdas_contified;
    opt_plan.stats.tail_calls_lowered = lowered.tail_calls_lowered;

    if config.emit_main {
        let entry_meta = zir
            .entry
            .and_then(|fid| lowered.funcs.get(fid).copied())
            .ok_or(CodegenError::MissingEntry)?;
        if let Some(main_dbg) =
            emit_main_shim(&mut obj_mod, entry_meta.wrapper_id, entry_meta.span, config)?
        {
            lowered.debug_funcs.push(main_dbg);
        }
    }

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
    Ok(AotObject {
        bytes,
        opt_stats: opt_plan.stats,
        debug_summary,
        share_stats: lowered.share_stats,
    })
}

fn emit_dwarf_if_enabled(
    product: &mut cranelift_object::ObjectProduct,
    debug_funcs: &[crate::ssa_lower::FuncDebugInfo],
    sources: Option<&SourceMap>,
    config: &AotConfig,
    cie: Option<gimli::write::CommonInformationEntry>,
    unwinds: &zed_hash::FastHashMap<
        cranelift_module::FuncId,
        cranelift_codegen::isa::unwind::systemv::UnwindInfo,
    >,
) -> Result<DwarfSummary, CodegenError> {
    if !config.emit_dwarf {
        return Ok(DwarfSummary::default());
    }
    emit_dwarf5_sections_with_cfi(
        product,
        debug_funcs,
        sources,
        &config.comp_dir,
        &config.module_name,
        cie,
        unwinds,
    )
}

fn define_atoms_rodata<M: Module>(
    obj_mod: &mut M,
    atoms: AtomTable,
) -> Result<cranelift_module::DataId, CodegenError> {
    let atoms_did = obj_mod.declare_data("zed_atoms_table", Linkage::Local, false, false)?;
    let mut atoms_desc = DataDescription::new();
    atoms_desc.set_align(std::mem::align_of::<AtomTable>() as u64);
    atoms_desc.define(atoms.to_le_bytes().to_vec().into_boxed_slice());
    obj_mod.define_data(atoms_did, &atoms_desc)?;
    Ok(atoms_did)
}

fn emit_main_shim<M: Module>(
    obj_mod: &mut M,
    entry_wrapper: cranelift_module::FuncId,
    entry_span: Span,
    config: &AotConfig,
) -> Result<Option<FuncDebugInfo>, CodegenError> {
    if decode_port_caps(encode_port_caps(&config.port_caps)) != config.port_caps {
        return Err(CodegenError::UnencodableCaps);
    }
    let run_sig = aot_run_sig(obj_mod);
    let run_id = obj_mod.declare_function("zed_aot_run", Linkage::Import, &run_sig)?;

    let main_sig = make_sig(obj_mod, &[], &[types::I32]);
    let main_id = obj_mod.declare_function("main", Linkage::Export, &main_sig)?;

    let target_cfg = obj_mod.target_config();
    let mut ctx = obj_mod.make_context();
    ctx.func.signature = main_sig;
    let span_table = if entry_span.is_synthetic() {
        Vec::new()
    } else {
        vec![entry_span]
    };
    let mut fb_ctx = FunctionBuilderContext::new();
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
        if !span_table.is_empty() {
            builder.set_srcloc(SourceLoc::new(0));
        }
        let entry = builder.create_block();
        builder.switch_to_block(entry);
        builder.seal_block(entry);

        let wrap_ref = obj_mod.declare_func_in_func(entry_wrapper, builder.func);
        let run_ref = obj_mod.declare_func_in_func(run_id, builder.func);
        let entry_addr = builder.ins().func_addr(types::I64, wrap_ref);
        let stack_v = builder
            .ins()
            .iconst(types::I32, i64::from(config.stack_limit));
        let caps_v = builder
            .ins()
            .iconst(types::I32, i64::from(encode_port_caps(&config.port_caps)));
        let mode_v = builder.ins().iconst(types::I32, config.output_mode as i64);
        let call = builder
            .ins()
            .call(run_ref, &[entry_addr, stack_v, caps_v, mode_v]);
        let code = builder.inst_results(call)[0];
        builder.ins().return_(&[code]);
        builder.finalize(target_cfg);
    }

    obj_mod.define_function(main_id, &mut ctx)?;
    let dbg = if config.emit_dwarf {
        extract_compiled_debug(main_id, "main".to_owned(), entry_span, &span_table, &ctx)
    } else {
        None
    };
    obj_mod.clear_context(&mut ctx);
    Ok(dbg)
}
