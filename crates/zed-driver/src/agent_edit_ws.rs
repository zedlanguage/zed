//! Package-wide atomic semantic editing with sorted advisory locks, sibling
//! caller updates, and pre-write workspace overlay verification.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::ErrorKind;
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
use crate::{
    DriverError,
    agent_json::hash_source_hex,
    diag_bridge::DiagFormat,
    io_err,
    pipeline::{CompileConfig, compile_source, format_source},
    unit_link::compile_workspace_with_overlays,
    unit_link_map::apply_edits_tracked,
    workspace_fs::{acquire_sorted_path_locks, apply_non_overlapping_edits, atomic_write_batch},
    workspace_loader::{PackageConfig, resolve_unit_file, unit_path_from_file},
};

/// Executes a locked, workspace-aware semantic edit on `path` inside `pkg_root`.
pub(crate) fn edit_package_file(
    path: &Path,
    pkg_root: &Path,
    opts: &EditOptions,
) -> Result<EditOutput, DriverError> {
    let (canon_path, canon_root) =
        crate::agent_edit::canonicalize_confined_edit_target(path, pkg_root)?;
    let mut pkg_files = discover_own_package_zed_files_checked(&canon_root)?;
    if !pkg_files.contains(&canon_path) {
        pkg_files.push(canon_path.clone());
    }
    let _locks = acquire_sorted_path_locks(&pkg_files)?;
    let source = crate::workspace_fs::read_to_string_nofollow(&canon_path).map_err(io_err)?;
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
    let (mut total_edits, formatted) = (
        edits.len(),
        format_source(&name, &apply_non_overlapping_edits(&source, edits))?.formatted,
    );
    let mut overlays = BTreeMap::from([(canon_path.clone(), formatted.clone())]);
    let is_zed = [path, canon_path.as_path()]
        .into_iter()
        .any(|p| p.extension().is_some_and(|e| e == "zed"));
    let importers = if is_zed {
        ensure_valid_unit_path(path, &canon_path, &canon_root)?;
        let by_sib = find_importing_siblings_by_canon(&pkg_files, &canon_root, &canon_path)?;
        total_edits += stage_multi_alias_sibling_updates(&by_sib, &decls, &opts.op, &mut overlays)?;
        by_sib.into_keys().collect()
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
    if !opts.force {
        if error_count > 0 {
            return Err(DriverError::CompileFailed {
                error_count,
                rendered: checked_ws.render_diagnostics(DiagFormat::Plain),
            });
        }
        verify_sibling_workspaces(importers, overlays)?;
    }
    if !opts.dry_run {
        let batch: Vec<_> = overlays
            .iter()
            .map(|(p, t)| (p.as_path(), t.as_bytes()))
            .collect();
        atomic_write_batch(&batch)?;
    }
    Ok((!opts.dry_run, error_count, warning_count, diagnostics_json))
}

type LocalEditPlan = (Vec<DeclEntry>, &'static str, Vec<(usize, usize, String)>);

fn plan_package_local_edits(
    canon_path: &Path,
    name: &str,
    source: &str,
    op: &EditOp,
) -> Result<LocalEditPlan, DriverError> {
    let unit = compile_source(name, source, CompileConfig::default())?;
    let ws_sel =
        compile_workspace_with_overlays(canon_path, PackageConfig::default(), &BTreeMap::new())
            .ok()
            .and_then(|(ws, span_map)| {
                let loaded = ws.workspace.as_ref()?;
                let entry_fid = loaded.units[loaded.entry_unit.index()].file_id;
                let map = build_ws_local_selected_map(
                    ws.compiled.as_ref(),
                    span_map.as_ref(),
                    entry_fid,
                    &unit.staged.resolved,
                );
                (!map.is_empty()).then_some(map)
            });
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
    let st = &unit.staged;
    let decls = extract_decl_entries(
        &st.parsed.arena,
        &st.parsed.top_decls,
        &unit.interner,
        sf,
        source.len(),
    );
    let ctx = EditPlanCtx {
        source,
        arena: &st.parsed.arena,
        decls: &decls,
        resolved: &st.resolved,
        typed: &st.typed,
        interner: &unit.interner,
        ws_selected,
        callee_call_spans,
    };
    let (op_tag, edits) = match op {
        EditOp::ReplaceDecl { name, body } => (
            "replace-decl",
            plan_replace_decl(&decls, name, body, source.len())?,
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

#[cfg(test)]
pub(crate) fn stage_sibling_updates(
    importers: &[PathBuf],
    target_dotted: &str,
    target_decls: &[DeclEntry],
    op: &EditOp,
    overlays: &mut BTreeMap<PathBuf, String>,
) -> Result<usize, DriverError> {
    let by_sib = importers
        .iter()
        .map(|s| (s.clone(), vec![target_dotted.to_owned()]))
        .collect();
    stage_multi_alias_sibling_updates(&by_sib, target_decls, op, overlays)
}

fn stage_multi_alias_sibling_updates(
    by_sib: &BTreeMap<PathBuf, Vec<String>>,
    target_decls: &[DeclEntry],
    op: &EditOp,
    overlays: &mut BTreeMap<PathBuf, String>,
) -> Result<usize, DriverError> {
    match op {
        EditOp::Rename { old, new } => {
            stage_multi_alias_rename(by_sib, target_decls, old, new, overlays)
        }
        EditOp::AddParam {
            func, default_expr, ..
        } => stage_multi_alias_add_param(by_sib, target_decls, func, default_expr, overlays),
        EditOp::ReplaceDecl { .. } => Ok(0),
    }
}

fn stage_multi_alias_rename(
    by_sib: &BTreeMap<PathBuf, Vec<String>>,
    target_decls: &[DeclEntry],
    old: &str,
    new: &str,
    overlays: &mut BTreeMap<PathBuf, String>,
) -> Result<usize, DriverError> {
    let bare = old.split_once('.').map_or(old, |(_, m)| m);
    if !target_decls
        .iter()
        .any(|d| !d.local && (d.name == old || d.name == bare))
    {
        return Ok(0);
    }
    let mut added = 0usize;
    for (sib, dotteds) in by_sib {
        let (mut all_edits, mut seen, mut per_alias) = (
            Vec::new(),
            BTreeSet::new(),
            Vec::with_capacity(dotteds.len()),
        );
        for td in dotteds {
            let td_edits = plan_sibling_rename(sib, td, old, new)?;
            all_edits.extend(td_edits.iter().filter(|e| seen.insert((e.0, e.1))).cloned());
            per_alias.push((td.as_str(), td_edits));
        }
        if all_edits.is_empty() {
            continue;
        }
        added += all_edits.len();
        let raw = read_sibling_source(sib)?;
        let (rewritten, _, runs) = apply_edits_tracked(&raw, all_edits, &[]);
        for (td, edits) in &per_alias {
            let chk = SibCaptureCheck {
                sib,
                target_dotted: td,
                old,
                new,
                rewritten: &rewritten,
                edits,
                runs: &runs,
            };
            verify_sibling_rename_capture(&chk, overlays)?;
        }
        format_and_stage_sibling(sib, &rewritten, overlays)?;
    }
    Ok(added)
}

fn stage_multi_alias_add_param(
    by_sib: &BTreeMap<PathBuf, Vec<String>>,
    target_decls: &[DeclEntry],
    func: &str,
    default_expr: &str,
    overlays: &mut BTreeMap<PathBuf, String>,
) -> Result<usize, DriverError> {
    let entry = select_decl_for_edit(target_decls, func)?;
    if entry.local {
        return Ok(0);
    }
    let decl_span = (!entry.span.is_synthetic())
        .then_some((entry.span.start.as_usize(), entry.span.end.as_usize()));
    let mut added = 0usize;
    for (sib, dotteds) in by_sib {
        let (mut all_edits, mut seen) = (Vec::new(), BTreeSet::new());
        for td in dotteds {
            let eds = plan_sibling_add_param(sib, td, &entry.name, decl_span, default_expr)?;
            all_edits.extend(eds.into_iter().filter(|e| seen.insert((e.0, e.1))));
        }
        if all_edits.is_empty() {
            continue;
        }
        added += all_edits.len();
        let rewritten = apply_non_overlapping_edits(&read_sibling_source(sib)?, all_edits);
        format_and_stage_sibling(sib, &rewritten, overlays)?;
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

fn discover_is_dangling(p: &Path, e: &std::io::Error) -> bool {
    e.kind() == ErrorKind::NotFound
        && p.symlink_metadata()
            .is_ok_and(|m| m.file_type().is_symlink())
}

pub(crate) fn discover_own_package_zed_files_checked(
    pkg_root: &Path,
) -> Result<Vec<PathBuf>, DriverError> {
    let canon_root = fs::canonicalize(pkg_root).map_err(io_err)?;
    let (mut visited_dirs, mut stack, mut files) = (
        BTreeSet::from([canon_root.clone()]),
        vec![canon_root.clone()],
        Vec::new(),
    );
    while let Some(dir) = stack.pop() {
        for entry in fs::read_dir(&dir).map_err(io_err)? {
            let p = entry.map_err(io_err)?.path();
            let canon_p = match fs::canonicalize(&p) {
                Ok(c) => c,
                Err(e) if discover_is_dangling(&p, &e) => continue,
                Err(e) => return Err(io_err(e)),
            };
            let is_dir = canon_p.is_dir();
            let dir_check = if is_dir {
                Some(canon_p.as_path())
            } else {
                canon_p.parent()
            };
            if !canon_p.starts_with(&canon_root) || is_nested_package_path(dir_check, &canon_root) {
                continue;
            }
            if is_dir {
                if visited_dirs.insert(canon_p) {
                    stack.push(p);
                }
            } else if p.extension().is_some_and(|e| e == "zed") && canon_p.is_file() {
                files.push(canon_p);
            }
        }
    }
    files.sort();
    files.dedup();
    Ok(files)
}

#[cfg(test)]
pub(crate) fn discover_own_package_zed_files(pkg_root: &Path) -> Vec<PathBuf> {
    discover_own_package_zed_files_checked(pkg_root).unwrap_or_default()
}

fn ensure_valid_unit_path(
    path: &Path,
    canon_path: &Path,
    canon_root: &Path,
) -> Result<(), DriverError> {
    if let Some((p, n)) = path.parent().zip(path.file_name())
        && let Ok(cp) = fs::canonicalize(p)
        && unit_path_from_file(canon_root, &cp.join(n)).is_ok()
    {
        return Ok(());
    }
    unit_path_from_file(canon_root, canon_path)
        .map(|_| ())
        .map_err(DriverError::Runtime)
}

fn sibling_import_paths(sib: &Path) -> Result<Vec<Vec<String>>, DriverError> {
    let src = fs::read_to_string(sib).map_err(io_err)?;
    let mut interner = Interner::new();
    let p = zed_syntax::parse_module(FileId(0), &src, &mut interner);
    let specs = extract_all_imports_from_ast(&p.arena, &p.top_decls);
    let resolve = |s: &zed_resolve::ImportSpec| -> Vec<String> {
        s.path
            .iter()
            .map(|&id| interner.resolve_or_empty(id).to_owned())
            .collect()
    };
    Ok(specs.iter().map(resolve).collect())
}

fn is_nested_package_path(mut cur: Option<&Path>, canon_root: &Path) -> bool {
    while let Some(d) = cur.filter(|&d| d != canon_root) {
        if d.join("zed.manifest").is_file() {
            return true;
        }
        cur = d.parent();
    }
    false
}

/// Matches siblings' dotted imports to `canon_target` by canonical path,
/// skipping only `NotFound` targets and propagating other I/O errors.
fn find_importing_siblings_by_canon(
    pkg_files: &[PathBuf],
    canon_root: &Path,
    canon_target: &Path,
) -> Result<BTreeMap<PathBuf, Vec<String>>, DriverError> {
    let mut by_sib: BTreeMap<PathBuf, Vec<String>> = BTreeMap::new();
    for sib in pkg_files.iter().filter(|s| s.as_path() != canon_target) {
        let mut matched = BTreeSet::new();
        for segs in sibling_import_paths(sib)? {
            match fs::canonicalize(resolve_unit_file(canon_root, &segs)) {
                Ok(c) if c == canon_target => _ = matched.insert(segs.join(".")),
                Ok(_) => {}
                Err(e) if e.kind() == ErrorKind::NotFound => {}
                Err(e) => return Err(io_err(e)),
            }
        }
        if !matched.is_empty() {
            by_sib.insert(sib.clone(), matched.into_iter().collect());
        }
    }
    Ok(by_sib)
}

#[cfg(test)]
pub(crate) fn find_importing_siblings(
    pkg_files: &[PathBuf],
    canon_target: &Path,
    target_dotted: &str,
) -> Vec<PathBuf> {
    let matches = |s: &PathBuf| {
        s.as_path() != canon_target
            && sibling_import_paths(s)
                .is_ok_and(|ps| ps.iter().any(|p| p.join(".") == target_dotted))
    };
    pkg_files.iter().filter(|s| matches(s)).cloned().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::oracle::TempDirGuard;

    #[test]
    fn find_importing_siblings_and_discovery_errors() {
        if let Ok(tmp) = TempDirGuard::new("agent_edit_ws_sib") {
            let (t, a) = (tmp.dir.join("b.zed"), tmp.dir.join("a.zed"));
            let _ = fs::write(&t, "f() -> int = 1;\n");
            let _ = fs::write(&a, "import b.{f};\nmain() -> int = f();\n");
            assert_eq!(
                find_importing_siblings(&[t.clone(), a.clone()], &t, "b"),
                vec![a]
            );
            assert!(discover_own_package_zed_files_checked(&t).is_err());
        }
    }
}
