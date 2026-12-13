//! Regression driver for `zed/selfhost/stage1_driver/audit_regressions.zed`.
#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use zed_driver::{RunConfig, run_tests_file};

type TestRes = Result<(), Box<dyn Error>>;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let nanos = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
        let dir = std::env::temp_dir().join(format!("{tag}_{}_{nanos}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn copy_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let path = entry?.path();
        let name = path.file_name().ok_or("missing file name")?;
        let target = dst.join(name);
        if path.is_dir() {
            copy_tree(&path, &target)?;
        } else {
            fs::copy(&path, &target)?;
        }
    }
    Ok(())
}

fn stage_stage1_workspace(tag: &str) -> Result<TempDirGuard, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let selfhost = root.join("zed/selfhost");
    fs::copy(
        selfhost.join("stage1_driver/zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for pkg in ["span", "intern", "hash", "ds", "syntax", "stage1_driver"] {
        copy_tree(&selfhost.join(pkg), &tmp.path().join(pkg))?;
    }
    let _ = fs::remove_file(tmp.path().join("stage1_driver/zed.manifest"));
    for entry in fs::read_dir(root.join("zed/backend/x64_full"))? {
        let p = entry?.path();
        if p.extension().is_some_and(|e| e == "zed") {
            let name = p.file_name().ok_or("missing file name")?;
            fs::copy(&p, tmp.path().join(name))?;
        }
    }
    Ok(tmp)
}

#[test]
fn stage1_driver_audit_regressions() -> TestRes {
    let ws = stage_stage1_workspace("zed_stage1_audit_reg")?;
    let entry = ws.path().join("stage1_driver/audit_regressions.zed");
    let report = run_tests_file(&entry, &RunConfig::default())?;
    assert_eq!(report.failed, 0, "stage1 regressions failed: {report:?}");
    assert_eq!(report.passed, 2, "expected 2 passing stage1 regressions");
    Ok(())
}
