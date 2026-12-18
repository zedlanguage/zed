//! Memory-lean AOT build and check-only workspace compilation that drops multi-unit
//! AST/resolution arenas immediately after linking.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use zed_check::IntrinsicCheckConfig;
use zed_codegen::AtomTable;
use zed_intern::Interner;
use zed_kernel::BuiltinAtoms;
use zed_span::{FileId, SourceMap};
use zed_stage::compile_unit_interleaved_with_taint_and_hook;
use zed_syntax::SyntaxMode;

use super::{
    CompiledWorkspace, link_workspace_to_source_mapped, try_single_file_fast_path, ws_uses_prelude,
};
use crate::DriverError;
use crate::diag_bridge::collect_unit_diagnostics;
use crate::middle_end::{MiddleEndLevel, MiddleEndReport};
use crate::pipeline::{CompileConfig, CompiledUnit};
use crate::unit_link_map::remap_compiled_unit_spans_with_sources;
use crate::workspace_fs::{read_unit_source, source_has_imports};
use crate::workspace_loader::{
    LoadedWorkspace, PackageConfig, discover_package_root, load_workspace_with_overlays_opts,
};

fn into_build_sources(ws: LoadedWorkspace) -> (SourceMap, Option<FileId>, SyntaxMode, bool) {
    let entry_fid = ws.units.get(ws.entry_unit.index()).map(|u| u.file_id);
    let use_prelude = ws_uses_prelude(&ws);
    (ws.sources, entry_fid, ws.syntax_mode, use_prelude)
}

pub(super) fn compiled_unit_count(unit: Option<&CompiledUnit>) -> usize {
    unit.map_or(1, |u| {
        u.sources
            .files()
            .iter()
            .filter(|f| f.name().ends_with(".zed"))
            .count()
            .max(1)
    })
}

/// Compiles `entry_file` for AOT builds, dropping multi-unit [`LoadedWorkspace`]
/// arenas immediately after linking (before `Check <-> PE` and middle-end passes).
pub fn compile_workspace_for_build(
    entry_file: &Path,
    config: PackageConfig,
) -> Result<(CompiledWorkspace, crate::RuntimePolicy), DriverError> {
    let mut cfg = CompileConfig {
        stage_limits: config.stage_limits,
        use_prelude: true,
        middle_end: config.middle_end,
    };
    let empty = BTreeMap::new();
    if let Some(cw) = try_single_file_fast_path(entry_file, &config, &empty, cfg, false)? {
        let policy = crate::derive_workspace_runtime_policy(&cw);
        return Ok((cw, policy));
    }
    let ws = load_workspace_with_overlays_opts(entry_file, &config, &empty, false)?;
    let policy = crate::manifest_caps::derive_loaded_workspace_policy(&ws);
    if ws.has_errors() {
        let diagnostics = ws.diagnostics.clone();
        return Ok((
            CompiledWorkspace {
                workspace: Some(ws),
                linked_source: None,
                compiled: None,
                diagnostics,
            },
            policy,
        ));
    }
    let mut parallel_units = 0;
    let (linked, mut span_map) = link_workspace_to_source_mapped(
        &ws,
        config.link_workers,
        ws.syntax_mode,
        &mut parallel_units,
    );
    let (ws_sources, entry_fid, syntax_mode, use_prelude) = into_build_sources(ws);
    cfg.use_prelude = use_prelude;
    let name = entry_file.display().to_string();
    let mut unit = crate::compile_source_with_mode(&name, &linked, cfg, syntax_mode)?;
    drop(linked);
    unit.staged.staging.parallel_link_units = parallel_units;
    remap_compiled_unit_spans_with_sources(&mut span_map, ws_sources, entry_fid, &mut unit);
    drop(span_map);
    let diagnostics = unit.diagnostics.clone();
    Ok((
        CompiledWorkspace {
            workspace: None,
            linked_source: None,
            compiled: Some(unit),
            diagnostics,
        },
        policy,
    ))
}

fn try_single_file_check_fast_path(
    entry_file: &Path,
    config: &PackageConfig,
    cfg: CompileConfig,
) -> Result<Option<CompiledWorkspace>, DriverError> {
    let empty = BTreeMap::new();
    let canon = fs::canonicalize(entry_file).unwrap_or_else(|_| entry_file.to_path_buf());
    let source = read_unit_source(&empty, &canon, entry_file)?;
    if discover_package_root(entry_file).is_some()
        || config.verify_pins
        || source_has_imports(&source)
    {
        return Ok(None);
    }
    let name = entry_file.display().to_string();
    let unit = compile_source_for_check(&name, source, cfg, config.syntax_mode)?;
    let diagnostics = unit.diagnostics.clone();
    Ok(Some(CompiledWorkspace {
        workspace: None,
        linked_source: None,
        compiled: Some(unit),
        diagnostics,
    }))
}

fn compile_source_for_check(
    file_name: &str,
    source: String,
    config: CompileConfig,
    mode: SyntaxMode,
) -> Result<CompiledUnit, DriverError> {
    let prepared = crate::prelude::prepare_source_with_mode(&source, config.use_prelude, mode);
    let prelude_used = prepared.prelude_used;
    let trusted_prelude_start = prepared.trusted_prelude_start;
    let effective = prepared.source.into_owned();
    drop(source);
    let mut sources = SourceMap::new();
    let file_id = sources
        .add_file_raw(file_name, &effective)
        .map_err(crate::io_err)?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let _kernel_atoms = BuiltinAtoms::from_interner(&mut interner);
    let icfg = IntrinsicCheckConfig {
        allow_intrinsic_decls: false,
        trusted_prelude_start,
    };
    let mut proof_discharge = crate::proof_discharge::ProofDischargeReport::default();
    let mut staged = compile_unit_interleaved_with_taint_and_hook(
        file_id,
        &effective,
        icfg,
        &mut interner,
        config.stage_limits,
        mode,
        None,
        &mut |p, r, t, s| {
            proof_discharge = crate::proof_discharge::discharge_residual_obligations(p, r, t, s);
        },
    )?;
    drop(effective);
    let diagnostics = collect_unit_diagnostics(&staged, &interner);
    if !diagnostics.has_errors() {
        crate::ad_lower::lower_staged_ad_sites(&mut staged, &interner, Some(&sources))?;
    }
    staged.elaborated = None;
    staged.residual = None;
    Ok(CompiledUnit {
        sources,
        file_id,
        interner,
        atoms,
        staged,
        diagnostics,
        prelude_used,
        pre_spec_trace_order_cert: None,
        trace_order_cert: None,
        middle_end: Some(MiddleEndReport {
            level: MiddleEndLevel::Off,
            skipped: Some("check-only lean path"),
            ..MiddleEndReport::default()
        }),
        proof_discharge,
        egraph_certs: Vec::new(),
    })
}

/// Checks `entry_file` via the memory-lean check-only path, dropping multi-unit
/// [`LoadedWorkspace`] AST/resolution arenas immediately after linked-source
/// assembly and skipping redundant middle-end optimization, RC re-planning, and
/// DDG certificate passes while preserving identical diagnostics, spans,
/// `max_check_executions`, warning counts, and `unit_count()`.
pub fn compile_workspace_for_check(
    entry_file: &Path,
    config: PackageConfig,
) -> Result<CompiledWorkspace, DriverError> {
    let mut cfg = CompileConfig {
        stage_limits: config.stage_limits,
        use_prelude: true,
        middle_end: MiddleEndLevel::Off,
    };
    if let Some(cw) = try_single_file_check_fast_path(entry_file, &config, cfg)? {
        return Ok(cw);
    }
    let empty = BTreeMap::new();
    let ws = load_workspace_with_overlays_opts(entry_file, &config, &empty, false)?;
    if ws.has_errors() {
        let diagnostics = ws.diagnostics.clone();
        return Ok(CompiledWorkspace {
            workspace: Some(ws),
            linked_source: None,
            compiled: None,
            diagnostics,
        });
    }
    let mut parallel_units = 0;
    let (linked, mut span_map) = link_workspace_to_source_mapped(
        &ws,
        config.link_workers,
        ws.syntax_mode,
        &mut parallel_units,
    );
    let (ws_sources, entry_fid, syntax_mode, use_prelude) = into_build_sources(ws);
    cfg.use_prelude = use_prelude;
    let name = entry_file.display().to_string();
    let mut unit = compile_source_for_check(&name, linked, cfg, syntax_mode)?;
    unit.staged.staging.parallel_link_units = parallel_units;
    remap_compiled_unit_spans_with_sources(&mut span_map, ws_sources, entry_fid, &mut unit);
    drop(span_map);
    let diagnostics = unit.diagnostics.clone();
    Ok(CompiledWorkspace {
        workspace: None,
        linked_source: None,
        compiled: Some(unit),
        diagnostics,
    })
}

#[cfg(test)]
#[path = "build_tests.rs"]
mod tests;
