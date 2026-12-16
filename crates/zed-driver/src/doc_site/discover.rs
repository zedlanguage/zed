//! Deterministic whole-codebase `.zed` file and `zed.manifest` package
//! discovery for `zedc doc` (`R9-04c` `ZedDoc`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use zed_resolve::parse_manifest;
use zed_span::FileId;

use crate::{DriverError, discover_package_root, io_err};

#[derive(Clone, Debug)]
pub(super) struct DiscoveredSource {
    pub(super) pkg: String,
    pub(super) mod_path: String,
    pub(super) rel_path: String,
    pub(super) disk_path: PathBuf,
}

/// Recursively discovers `.zed` files under `root` (or accepts a single file)
/// in deterministic lexicographic order, grouping by nearest `zed.manifest`.
pub(super) fn discover_doc_sources(root: &Path) -> Result<Vec<DiscoveredSource>, DriverError> {
    let meta = fs::metadata(root).map_err(io_err)?;
    if meta.is_file() {
        return Ok(vec![discover_single_file(root)]);
    }
    if !meta.is_dir() {
        return Err(io_err("path is neither a regular file nor a directory"));
    }
    let (manifests, zed_files) = walk_dir_tree(root)?;
    let fallback_pkg = manifests
        .get(root)
        .cloned()
        .unwrap_or_else(|| default_pkg_name(root));
    let mut out = Vec::with_capacity(zed_files.len());
    for file in zed_files {
        let (pkg, base) = nearest_manifest_for(&file, root, &manifests, &fallback_pkg);
        let mod_path = compute_mod_path(&file, Some(base));
        let rel_path = file
            .strip_prefix(root)
            .unwrap_or(&file)
            .to_string_lossy()
            .replace('\\', "/");
        out.push(DiscoveredSource {
            pkg,
            mod_path,
            rel_path,
            disk_path: file,
        });
    }
    out.sort_by(|a, b| (&a.pkg, &a.mod_path, &a.rel_path).cmp(&(&b.pkg, &b.mod_path, &b.rel_path)));
    Ok(out)
}

fn discover_single_file(root: &Path) -> DiscoveredSource {
    let pkg_root = discover_package_root(root);
    let pkg = pkg_root
        .as_deref()
        .and_then(read_manifest_pkg_name)
        .unwrap_or_else(|| default_pkg_name(root));
    let mod_path = compute_mod_path(root, pkg_root.as_deref());
    let rel_path = root
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or(&mod_path)
        .to_owned();
    DiscoveredSource {
        pkg,
        mod_path,
        rel_path,
        disk_path: root.to_path_buf(),
    }
}

fn walk_dir_tree(root: &Path) -> Result<(BTreeMap<PathBuf, String>, Vec<PathBuf>), DriverError> {
    let mut manifests = BTreeMap::new();
    let mut zed_files = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let mut entries: Vec<PathBuf> = fs::read_dir(&dir)
            .map_err(io_err)?
            .filter_map(|res| res.ok().map(|e| e.path()))
            .collect();
        entries.sort();
        for path in entries {
            let Ok(md) = fs::symlink_metadata(&path) else {
                continue;
            };
            if md.file_type().is_symlink() {
                continue;
            }
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if md.is_dir() {
                if !name.starts_with('.') && name != "build" && name != "target" {
                    stack.push(path);
                }
            } else if md.is_file() {
                if name == "zed.manifest"
                    && let Some(pkg) = read_manifest_pkg_name(&dir)
                {
                    manifests.insert(dir.clone(), pkg);
                } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
                    zed_files.push(path);
                }
            }
        }
    }
    zed_files.sort();
    Ok((manifests, zed_files))
}

fn nearest_manifest_for<'a>(
    file: &'a Path,
    root: &'a Path,
    manifests: &'a BTreeMap<PathBuf, String>,
    fallback_pkg: &str,
) -> (String, &'a Path) {
    let mut cur = file.parent();
    while let Some(dir) = cur {
        if let Some(pkg) = manifests.get(dir) {
            return (pkg.clone(), dir);
        }
        if dir == root {
            break;
        }
        cur = dir.parent();
    }
    (fallback_pkg.to_owned(), root)
}

fn read_manifest_pkg_name(dir: &Path) -> Option<String> {
    let path = dir.join("zed.manifest");
    let md = fs::symlink_metadata(&path).ok()?;
    if md.file_type().is_symlink() || !md.is_file() {
        return None;
    }
    let text = fs::read_to_string(&path).ok()?;
    for line in text.lines() {
        let trimmed = line.trim();
        let val = trimmed
            .strip_prefix("package")
            .or_else(|| trimmed.strip_prefix("name"))
            .and_then(|r| r.trim_start().strip_prefix('='));
        if let Some(raw) = val {
            let cleaned = raw
                .trim()
                .trim_end_matches(';')
                .trim()
                .trim_matches('"')
                .trim();
            if !cleaned.is_empty() {
                return Some(sanitize_segment(cleaned));
            }
        }
    }
    if let Ok(manifest) = parse_manifest(FileId(0), &text)
        && let Some(cp) = manifest.cprefix
        && !cp.trim().is_empty()
    {
        return Some(sanitize_segment(cp.trim()));
    }
    Some(default_pkg_name(dir))
}

fn default_pkg_name(path: &Path) -> String {
    let target = if path.is_file() {
        path.parent().unwrap_or(path)
    } else {
        path
    };
    let stem = target
        .file_name()
        .and_then(|n| n.to_str())
        .filter(|s| !s.is_empty())
        .unwrap_or("root");
    sanitize_segment(stem)
}

fn compute_mod_path(file: &Path, base_dir: Option<&Path>) -> String {
    let rel = base_dir
        .and_then(|b| file.strip_prefix(b).ok())
        .unwrap_or_else(|| Path::new(file.file_name().unwrap_or(file.as_os_str())));
    let mut segs = Vec::new();
    for comp in rel.components() {
        let s = comp.as_os_str().to_string_lossy();
        let trimmed = s.strip_suffix(".zed").unwrap_or(&s);
        if !trimmed.is_empty() && trimmed != "." && trimmed != "src" {
            segs.push(sanitize_segment(trimmed));
        }
    }
    if segs.is_empty() {
        "main".to_owned()
    } else {
        segs.join(".")
    }
}

fn sanitize_segment(raw: &str) -> String {
    let s: String = raw
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if s.is_empty() { "mod".to_owned() } else { s }
}
