//! Package-wide atomic semantic editing coordinating sorted advisory locks,
//! sibling caller updates for exported `--rename` and `--add-param`, and
//! pre-write workspace overlay verification.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use zed_intern::Interner;
use zed_resolve::{DefId, extract_all_imports_from_ast};
use zed_span::FileId;
use zed_syntax::ast::ExprId;

use crate::agent_edit::{EditOp, EditOptions, EditOutput};
use crate::agent_edit_ops::{
    EditPlanCtx, plan_add_param, plan_rename, plan_replace_decl, select_decl_for_edit,
};
pub(crate) use crate::agent_edit_sel::{SibCaptureCheck, verify_sibling_rename_capture};
use crate::agent_edit_sel::{build_callee_call_spans, build_ws_local_selected_map};
use crate::agent_edit_sib::{plan_sibling_add_param, plan_sibling_rename};
use crate::agent_handles::{DeclEntry, extract_decl_entries};
use crate::agent_json::hash_source_hex;
use crate::diag_bridge::DiagFormat;
use crate::pipeline::{CompileConfig, compile_source, format_source};
use crate::unit_link::{compile_workspace_file_mapped, compile_workspace_with_overlays};
use crate::unit_link_map::apply_edits_tracked;
use crate::workspace_fs::{
    acquire_sorted_path_locks, apply_non_overlapping_edits, atomic_write_batch,
};
use crate::workspace_loader::{PackageConfig, unit_path_from_file};
use crate::{DriverError, io_err};

/// Executes a locked, workspace-aware semantic edit on `path` inside `pkg_root`.
pub(crate) fn edit_package_file(
    path: &Path,
    pkg_root: &Path,
    opts: &EditOptions,
) -> Result<EditOutput, DriverError> {
    let canon_path = fs::canonicalize(path).map_err(io_err)?;
    let canon_root = fs::canonicalize(pkg_root).map_err(io_err)?;
    let mut pkg_files = discover_own_package_zed_files(&canon_root);
    if !pkg_files.contains(&canon_path) {
        pkg_files.push(canon_path.clone());
    }
    let _locks = acquire_sorted_path_locks(&pkg_files)?;

    let source = fs::read_to_string(&canon_path).map_err(io_err)?;
    let old_hash = hash_source_hex(&source);
    let expected = opts.expect_hash.trim().to_ascii_lowercase();
    if old_hash != expected {
        return Err(DriverError::Runtime(format!(
            "hash mismatch for `{}`: expected {expected}, actual {old_hash}",
            path.display()
        )));
    }

    let name = path.display().to_string();
    let (decls, op_tag, edits) = plan_package_local_edits(&canon_path, &name, &source, &opts.op)?;
    let mut total_edits = edits.len();
    let rewritten = apply_non_overlapping_edits(&source, edits);
    let formatted = format_source(&name, &rewritten)?.formatted;

    let mut overlays = BTreeMap::new();
    overlays.insert(canon_path.clone(), formatted.clone());

    let importers = if canon_path.extension().is_some_and(|e| e == "zed") {
        let target_dotted = unit_path_from_file(&canon_root, &canon_path)
            .map_err(DriverError::Runtime)?
            .join(".");
        let imps = find_importing_siblings(&pkg_files, &canon_path, &target_dotted);
        total_edits +=
            stage_sibling_updates(&imps, &target_dotted, &decls, &opts.op, &mut overlays)?;
        imps
    } else {
        Vec::new()
    };

    let (written, error_count, warning_count, diagnostics_json) =
        verify_and_publish_overlays(&canon_path, &importers, &overlays, opts)?;

    Ok(EditOutput {
        file: name,
        old_hash,
        new_hash: hash_source_hex(&formatted),
        op: op_tag,
        edits_applied: total_edits,
        written,
        dry_run: opts.dry_run,
        error_count,
        warning_count,
        formatted,
        diagnostics_json,
    })
}

fn verify_and_publish_overlays(
    canon_path: &Path,
    importers: &[PathBuf],
    overlays: &BTreeMap<PathBuf, String>,
    opts: &EditOptions,
) -> Result<(bool, usize, usize, String), DriverError> {
    let (checked_ws, _) =
        compile_workspace_with_overlays(canon_path, PackageConfig::default(), overlays)?;
    let error_count = checked_ws.diagnostics.error_count();
    let warning_count = checked_ws.diagnostics.warning_count();
    let diagnostics_json = checked_ws.render_diagnostics(DiagFormat::Json);
    if error_count > 0 && !opts.force {
        return Err(DriverError::CompileFailed {
            error_count,
            rendered: checked_ws.render_diagnostics(DiagFormat::Plain),
        });
    }
    if !opts.force {
        verify_sibling_workspaces(importers, overlays)?;
    }
    let written = if opts.dry_run {
        false
    } else {
        let batch: Vec<(&Path, &[u8])> = overlays
            .iter()
            .map(|(file_path, text)| (file_path.as_path(), text.as_bytes()))
            .collect();
        atomic_write_batch(&batch)?;
        true
    };
    Ok((written, error_count, warning_count, diagnostics_json))
}

type LocalEditPlan = (Vec<DeclEntry>, &'static str, Vec<(usize, usize, String)>);

fn plan_package_local_edits(
    canon_path: &Path,
    name: &str,
    source: &str,
    op: &EditOp,
) -> Result<LocalEditPlan, DriverError> {
    let unit = compile_source(name, source, CompileConfig::default())?;
    let ws_sel = compile_workspace_file_mapped(canon_path, PackageConfig::default())
        .ok()
        .and_then(|(ws, span_map)| {
            ws.workspace.as_ref().map(|loaded| {
                let entry_fid = loaded.units[loaded.entry_unit.index()].file_id;
                build_ws_local_selected_map(
                    ws.compiled.as_ref(),
                    span_map.as_ref(),
                    entry_fid,
                    &unit.staged.resolved,
                )
            })
        })
        .filter(|m| !m.is_empty());
    let callee_spans = ws_sel
        .as_ref()
        .map(|_| build_callee_call_spans(&unit.staged.parsed.arena));
    plan_unit_edits_inner(&unit, source, op, ws_sel.as_ref(), callee_spans.as_ref())
}

pub(crate) fn plan_local_unit_edits(
    name: &str,
    source: &str,
    op: &EditOp,
) -> Result<LocalEditPlan, DriverError> {
    let unit = compile_source(name, source, CompileConfig::default())?;
    plan_unit_edits_inner(&unit, source, op, None, None)
}

fn plan_unit_edits_inner(
    unit: &crate::pipeline::CompiledUnit,
    source: &str,
    op: &EditOp,
    ws_selected: Option<&BTreeMap<(usize, usize), Option<DefId>>>,
    callee_call_spans: Option<&BTreeMap<ExprId, (usize, usize)>>,
) -> Result<LocalEditPlan, DriverError> {
    let Some(sf) = unit.sources.get(unit.file_id) else {
        return Err(DriverError::Runtime("missing source file entry".to_owned()));
    };
    let decls = extract_decl_entries(
        &unit.staged.parsed.arena,
        &unit.staged.parsed.top_decls,
        &unit.interner,
        sf,
        source.len(),
    );
    let ctx = EditPlanCtx {
        source,
        arena: &unit.staged.parsed.arena,
        decls: &decls,
        resolved: &unit.staged.resolved,
        typed: &unit.staged.typed,
        interner: &unit.interner,
        ws_selected,
        callee_call_spans,
    };
    let (op_tag, edits) = match op {
        EditOp::ReplaceDecl { name: sel, body } => (
            "replace-decl",
            plan_replace_decl(&decls, sel, body, source.len())?,
        ),
        EditOp::Rename { old, new } => ("rename", plan_rename(&ctx, old, new)?),
        EditOp::AddParam {
            func,
            param_name,
            param_type,
            default_expr,
        } => (
            "add-param",
            plan_add_param(&ctx, func, param_name, param_type, default_expr)?,
        ),
    };
    Ok((decls, op_tag, edits))
}

pub(crate) fn verify_sibling_workspaces(
    importers: &[PathBuf],
    overlays: &BTreeMap<PathBuf, String>,
) -> Result<(), DriverError> {
    for sib in importers {
        let (ws, _) = compile_workspace_with_overlays(sib, PackageConfig::default(), overlays)?;
        if ws.has_errors() {
            return Err(DriverError::CompileFailed {
                error_count: ws.diagnostics.error_count(),
                rendered: ws.render_diagnostics(DiagFormat::Plain),
            });
        }
    }
    Ok(())
}

pub(crate) fn stage_sibling_updates(
    importers: &[PathBuf],
    target_dotted: &str,
    target_decls: &[DeclEntry],
    op: &EditOp,
    overlays: &mut BTreeMap<PathBuf, String>,
) -> Result<usize, DriverError> {
    let mut added = 0usize;
    match op {
        EditOp::Rename { old, new } => {
            if !is_exported_symbol(target_decls, old) {
                return Ok(0);
            }
            for sib in importers {
                let edits = plan_sibling_rename(sib, target_dotted, old, new)?;
                if edits.is_empty() {
                    continue;
                }
                added += edits.len();
                let raw = read_sibling_source(sib)?;
                let (rewritten, _, runs) = apply_edits_tracked(&raw, edits.clone(), &[]);
                verify_sibling_rename_capture(
                    &SibCaptureCheck {
                        sib,
                        target_dotted,
                        old,
                        new,
                        rewritten: &rewritten,
                        edits: &edits,
                        runs: &runs,
                    },
                    overlays,
                )?;
                format_and_stage_sibling(sib, &rewritten, overlays)?;
            }
        }
        EditOp::AddParam {
            func, default_expr, ..
        } => {
            let entry = select_decl_for_edit(target_decls, func)?;
            if entry.local {
                return Ok(0);
            }
            let decl_span = (!entry.span.is_synthetic())
                .then_some((entry.span.start.as_usize(), entry.span.end.as_usize()));
            for sib in importers {
                let edits = plan_sibling_add_param(
                    sib,
                    target_dotted,
                    &entry.name,
                    decl_span,
                    default_expr,
                )?;
                if edits.is_empty() {
                    continue;
                }
                added += edits.len();
                let raw = read_sibling_source(sib)?;
                let rewritten = apply_non_overlapping_edits(&raw, edits);
                format_and_stage_sibling(sib, &rewritten, overlays)?;
            }
        }
        EditOp::ReplaceDecl { .. } => {}
    }
    Ok(added)
}

pub(crate) fn read_sibling_source(sib: &Path) -> Result<String, DriverError> {
    fs::read_to_string(sib).map_err(io_err)
}

pub(crate) fn format_and_stage_sibling(
    sib: &Path,
    rewritten: &str,
    overlays: &mut BTreeMap<PathBuf, String>,
) -> Result<(), DriverError> {
    let fmt = format_source(&sib.display().to_string(), rewritten)?.formatted;
    overlays.insert(sib.to_path_buf(), fmt);
    Ok(())
}

fn is_exported_symbol(decls: &[DeclEntry], selector: &str) -> bool {
    let bare = selector.split_once('.').map_or(selector, |(_, m)| m);
    decls
        .iter()
        .any(|d| !d.local && (d.name == selector || d.name == bare))
}

pub(crate) fn discover_own_package_zed_files(pkg_root: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut stack = vec![pkg_root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            let p = entry.path();
            if ft.is_dir() {
                if p != pkg_root && p.join("zed.manifest").is_file() {
                    continue;
                }
                stack.push(p);
            } else if ft.is_file() && p.extension().is_some_and(|e| e == "zed") {
                files.push(fs::canonicalize(&p).unwrap_or(p));
            }
        }
    }
    files.sort();
    files.dedup();
    files
}

pub(crate) fn find_importing_siblings(
    pkg_files: &[PathBuf],
    canon_target: &Path,
    target_dotted: &str,
) -> Vec<PathBuf> {
    let mut importers = Vec::new();
    for sib in pkg_files {
        if sib == canon_target {
            continue;
        }
        let Ok(src) = fs::read_to_string(sib) else {
            continue;
        };
        let mut interner = Interner::new();
        let parsed = zed_syntax::parse_module(FileId(0), &src, &mut interner);
        let imports = extract_all_imports_from_ast(&parsed.arena, &parsed.top_decls);
        let imports_target = imports.iter().any(|spec| {
            let dotted: String = spec
                .path
                .iter()
                .map(|&s| interner.resolve_or_empty(s))
                .collect::<Vec<_>>()
                .join(".");
            dotted == target_dotted
        });
        if imports_target {
            importers.push(sib.clone());
        }
    }
    importers
}
