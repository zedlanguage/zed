//! Optimization level and system linker selection types for `zed-codegen`.

#![forbid(unsafe_code)]

use std::path::Path;

/// Cranelift optimization level.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OptLevel {
    /// Fast compilation for developer edit-run loops (`opt_level = none`).
    Fast,
    /// Optimized code generation for release and benchmarks (`opt_level = speed`).
    Speed,
}

/// System linker selected for AOT executable linking.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LinkerKind {
    /// LLVM LLD (`-fuse-ld=lld`).
    Lld,
    /// Default system C compiler driver linker (`cc`).
    SystemDriver,
}

impl LinkerKind {
    /// Selects `ld.lld` when available on `PATH`, falling back to the system driver.
    #[must_use]
    pub fn detect() -> Self {
        Self::detect_in_paths(std::env::var_os("PATH").as_deref())
    }

    pub(crate) fn detect_in_paths(paths: Option<&std::ffi::OsStr>) -> Self {
        let has_lld = paths.is_some_and(|p| {
            std::env::split_paths(p).any(|dir| Path::new(&dir).join("ld.lld").is_file())
        });
        if has_lld {
            Self::Lld
        } else {
            Self::SystemDriver
        }
    }
}
