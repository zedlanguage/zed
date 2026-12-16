//! Memory-lean AOT workspace compilation that drops multi-unit arenas after linking.

use std::collections::BTreeMap;
use std::path::Path;

use zed_span::{FileId, SourceMap};
use zed_syntax::SyntaxMode;

use super::{
    CompiledWorkspace, link_workspace_to_source_mapped, try_single_file_fast_path, ws_uses_prelude,
};
use crate::DriverError;
use crate::pipeline::CompileConfig;
use crate::unit_link_map::remap_compiled_unit_spans_with_sources;
use crate::workspace_loader::{LoadedWorkspace, PackageConfig, load_workspace_with_overlays_opts};

fn into_build_sources(ws: LoadedWorkspace) -> (SourceMap, Option<FileId>, SyntaxMode, bool) {
    let entry_fid = ws.units.get(ws.entry_unit.index()).map(|u| u.file_id);
    let use_prelude = ws_uses_prelude(&ws);
    (ws.sources, entry_fid, ws.syntax_mode, use_prelude)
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

#[cfg(test)]
#[path = "build_tests.rs"]
mod tests;
