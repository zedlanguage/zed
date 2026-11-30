//! Filesystem package-root discovery, unit path mapping, and manifest loading
//! helpers backing [`crate::workspace_loader`].

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use zed_diag::DiagBag;
use zed_resolve::{PackageManifest, is_valid_zed_name, parse_manifest};
use zed_span::{FileId, SourceMap};

use crate::workspace_diags::manifest_error_to_doc;
use crate::{DriverError, io_err};

/// Walks upward from `start` to locate the nearest directory containing `zed.manifest`.
#[must_use]
pub fn discover_package_root(start: &Path) -> Option<PathBuf> {
    let mut cur = if start.is_dir() {
        start.to_path_buf()
    } else {
        start.parent()?.to_path_buf()
    };
    loop {
        if cur.join("zed.manifest").is_file() {
            return Some(cur);
        }
        if !cur.pop() {
            return None;
        }
    }
}

/// Maps a `.zed` file path under `root` to its validated dotted unit path segments.
pub fn unit_path_from_file(root: &Path, file: &Path) -> Result<Vec<String>, String> {
    let rel = file.strip_prefix(root).map_err(|_| {
        format!(
            "`{}` is outside package root `{}`",
            file.display(),
            root.display()
        )
    })?;
    let mut segs = Vec::new();
    let comps: Vec<_> = rel.components().collect();
    if comps.is_empty() {
        return Err(format!("empty unit path for `{}`", file.display()));
    }
    for (idx, comp) in comps.iter().enumerate() {
        let part = comp.as_os_str().to_string_lossy();
        let name = if idx + 1 == comps.len() {
            part.strip_suffix(".zed").unwrap_or(&part)
        } else {
            &part
        };
        if !is_valid_zed_name(name) {
            return Err(format!(
                "invalid unit path segment `{name}` in `{}`",
                file.display()
            ));
        }
        segs.push(name.to_owned());
    }
    Ok(segs)
}

/// Computes the filesystem path `<root>/<seg0>/<seg1>.zed` for a dotted unit path.
#[must_use]
pub fn resolve_unit_file(root: &Path, segs: &[String]) -> PathBuf {
    let mut p = root.to_path_buf();
    for (idx, seg) in segs.iter().enumerate() {
        if idx + 1 == segs.len() {
            p.push(format!("{seg}.zed"));
        } else {
            p.push(seg);
        }
    }
    p
}

pub(crate) type LoadedManifest = (Option<PackageManifest>, Option<FileId>, Option<String>);

pub(crate) fn load_root_manifest(
    package_root: Option<&Path>,
    sources: &mut SourceMap,
    diagnostics: &mut DiagBag,
) -> Result<LoadedManifest, DriverError> {
    let Some(root) = package_root else {
        return Ok((None, None, None));
    };
    let manifest_path = root.join("zed.manifest");
    let text = fs::read_to_string(&manifest_path).map_err(io_err)?;
    let fid = sources
        .add_file_raw(manifest_path.display().to_string(), &text)
        .map_err(io_err)?;
    match parse_manifest(fid, &text) {
        Ok(m) => Ok((Some(m), Some(fid), Some(text))),
        Err(errs) => {
            for e in &errs {
                diagnostics.push(manifest_error_to_doc(e));
            }
            Ok((None, Some(fid), Some(text)))
        }
    }
}

pub(crate) fn record_dependency_package(
    root_pkg: Option<&Path>,
    unit_pkg_root: &Path,
    dep_roots: &mut BTreeMap<String, PathBuf>,
    dep_manifests: &mut BTreeMap<PathBuf, PackageManifest>,
    sources: &mut SourceMap,
    diagnostics: &mut DiagBag,
) -> Result<(), DriverError> {
    if let Some(root) = root_pkg
        && let Ok(rel_pkg) = unit_pkg_root.strip_prefix(root)
    {
        let dep_key = rel_pkg
            .components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join(".");
        if !dep_key.is_empty() {
            dep_roots.insert(dep_key, unit_pkg_root.to_path_buf());
        }
    }
    if !dep_manifests.contains_key(unit_pkg_root) {
        let dep_mpath = unit_pkg_root.join("zed.manifest");
        let dsrc = fs::read_to_string(&dep_mpath).map_err(io_err)?;
        let dfid = sources
            .add_file_raw(dep_mpath.display().to_string(), &dsrc)
            .map_err(io_err)?;
        match parse_manifest(dfid, &dsrc) {
            Ok(dm) => {
                dep_manifests.insert(unit_pkg_root.to_path_buf(), dm);
            }
            Err(errs) => {
                for e in &errs {
                    diagnostics.push(manifest_error_to_doc(e));
                }
            }
        }
    }
    Ok(())
}

pub(crate) fn compute_entry_unit_path(
    package_root: Option<&Path>,
    abs_entry: &Path,
) -> Vec<String> {
    if let Some(root) = package_root
        && let Ok(segs) = unit_path_from_file(root, abs_entry)
    {
        return segs;
    }
    let stem = abs_entry
        .file_stem()
        .map_or_else(|| "main".to_owned(), |s| s.to_string_lossy().into_owned());
    vec![stem]
}

pub(crate) fn discover_all_zed_units(root: &Path) -> Vec<String> {
    let mut found = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            let path = entry.path();
            if ft.is_dir() {
                stack.push(path);
            } else if ft.is_file()
                && path.extension().is_some_and(|e| e == "zed")
                && let Ok(segs) = unit_path_from_file(root, &path)
            {
                found.push(segs.join("."));
            }
        }
    }
    found.sort();
    found
}

pub(crate) fn find_ident_offset(slice: &str, ident: &str) -> Option<usize> {
    let mut offset = 0usize;
    let bytes = slice.as_bytes();
    while offset < bytes.len() {
        let rel = slice[offset..].find(ident)?;
        let pos = offset + rel;
        let before_ok = pos == 0 || !is_ident_byte(bytes[pos - 1]);
        let after_pos = pos + ident.len();
        let after_ok = after_pos >= bytes.len() || !is_ident_byte(bytes[after_pos]);
        if before_ok && after_ok {
            return Some(pos);
        }
        offset = pos + 1;
    }
    None
}

const fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

pub(crate) fn push_valid_edit(
    source: &str,
    start: usize,
    end: usize,
    replacement: String,
    edits: &mut Vec<(usize, usize, String)>,
) {
    if start <= end && end <= source.len() {
        edits.push((start, end, replacement));
    }
}

pub(crate) fn apply_non_overlapping_edits(
    source: &str,
    mut edits: Vec<(usize, usize, String)>,
) -> String {
    if edits.is_empty() {
        return source.to_owned();
    }
    edits.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| b.1.cmp(&a.1)));
    let extra: usize = edits.iter().map(|(_, _, r)| r.len()).sum();
    let mut out = String::with_capacity(source.len().saturating_add(extra));
    let mut cursor = 0usize;
    for (s, e, rep) in edits {
        if s < cursor {
            continue;
        }
        out.push_str(&source[cursor..s]);
        out.push_str(&rep);
        cursor = e;
    }
    out.push_str(&source[cursor..]);
    out
}

pub(crate) fn source_has_imports(source: &str) -> bool {
    let mut interner = zed_intern::Interner::new();
    let parsed = zed_syntax::parse_module(FileId(0), source, &mut interner);
    !zed_resolve::extract_all_imports_from_ast(&parsed.arena, &parsed.top_decls).is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn covers_fs_ident_and_edit_helpers() {
        assert_eq!(find_ident_offset("foo_bar foo", "foo"), Some(8));
        assert_eq!(find_ident_offset("foobar", "foo"), None);
        assert_eq!(apply_non_overlapping_edits("abc", Vec::new()), "abc");
        let patched = apply_non_overlapping_edits(
            "abcdef",
            vec![
                (1, 2, "X".to_owned()),
                (1, 4, "LONG".to_owned()),
                (2, 3, "SKIP".to_owned()),
            ],
        );
        assert_eq!(patched, "aLONGef");
        assert_eq!(
            compute_entry_unit_path(None, Path::new("/")),
            vec!["main".to_owned()]
        );
        assert!(discover_package_root(Path::new("/")).is_none());
        assert!(discover_all_zed_units(Path::new("/nonexistent_zed_dir_xyz")).is_empty());
    }
}
