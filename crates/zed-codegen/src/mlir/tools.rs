//! Isolated tool invocations and atomic publication of validated artifacts.
#![forbid(unsafe_code)]
use super::{MlirLowerError as Error, graph::Result};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};
static SERIAL: AtomicU64 = AtomicU64::new(0);
pub(crate) struct Scratch(pub PathBuf);
impl Scratch {
    pub fn new(parent: &Path) -> Result<Self> {
        loop {
            let dir = parent.join(format!(
                ".zed-lower-{}-{}",
                std::process::id(),
                SERIAL.fetch_add(1, Ordering::Relaxed)
            ));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&dir) {
                Ok(()) => return Ok(Self(dir)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e.into()),
            }
        }
    }
    pub fn for_output(path: &Path) -> Result<Self> {
        Self::new(
            path.parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new(".")),
        )
    }
    pub fn write(&self, name: &str, text: &str) -> Result<()> {
        Ok(fs::write(self.0.join(name), text)?)
    }
    pub fn tool(&self, bin: &str, args: &[&str]) -> Result<()> {
        let out = Command::new(bin)
            .current_dir(&self.0)
            .args(args)
            .output()
            .map_err(|e| Error::Tool(format!("{bin}: {e}")))?;
        if !out.status.success() {
            return Err(Error::Tool(format!(
                "{bin} ({}): {}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            )));
        }
        Ok(())
    }
    pub fn publish(&self, path: &Path) -> Result<()> {
        Ok(fs::rename(self.0.join("artifact"), path)?)
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn scratch_preserves_existing_entries_and_reports_io_failures() {
        let parent = Scratch::new(&std::env::temp_dir()).expect("private test directory");
        let next = SERIAL.load(Ordering::Relaxed);
        let reserved = parent
            .0
            .join(format!(".zed-lower-{}-{next}", std::process::id()));
        fs::create_dir(&reserved).expect("reserve the candidate directory");
        let work = Scratch::new(&parent.0).expect("use a fresh directory");
        assert_ne!(work.0, reserved);
        assert!(reserved.is_dir());
        assert!(work.write("absent/file", "source").is_err());
        assert!(work.publish(&parent.0.join("out")).is_err());
        assert!(work.tool("true", &[]).is_ok());
        assert!(work.tool("false", &[]).is_err());
        assert!(Scratch::new(Path::new("/nonexistent_zed_mlir_dir/sub")).is_err());
        let bare = Scratch::for_output(Path::new("bare_artifact")).expect("bare output");
        assert!(bare.0.is_dir());
    }
}
