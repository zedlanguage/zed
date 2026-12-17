//! Shared test staging and DotAssign workspace linking helpers for `UMP-1B` Pure-Zed backend tests.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_ump_be_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub fn stage_backend_driver(
    backend_subpath: &str,
    tag: &str,
    driver_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let src_dir = repo_root().join(backend_subpath);
    let tmp = TempDirGuard::new(tag)?;
    fs::copy(
        src_dir.join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    let mut files = Vec::new();
    for entry in fs::read_dir(&src_dir)? {
        let p = entry?.path();
        if p.extension().is_some_and(|e| e == "zed") {
            files.push(p);
        }
    }
    files.sort();
    for p in files {
        let fname = p.file_name().ok_or("missing file name")?;
        fs::copy(&p, tmp.path().join(fname))?;
    }
    let entry = tmp.path().join("_ump_driver.zed");
    fs::write(&entry, driver_src)?;
    Ok((tmp, entry))
}

pub fn link_and_compile_dot(
    tag: &str,
    entry: &Path,
) -> Result<(String, CompiledUnit), Box<dyn Error>> {
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(entry, &cfg)?;
    assert!(
        !ws.has_errors(),
        "[{tag}] workspace errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok((linked, unit))
}
