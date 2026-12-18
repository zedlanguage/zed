//! Deterministic linker GC and dead-strip flag optimization and auditing (`§9.5`).

#![forbid(unsafe_code)]

use crate::LinkerKind;

/// Linker GC and dead-strip profile for standalone AOT executable linking.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkerGcProfile {
    /// Linker backend (`Lld` vs `SystemDriver`).
    pub linker: LinkerKind,
    /// Emit `-Wl,--strip-all`.
    pub strip_all: bool,
    /// Emit `-Wl,--gc-sections`.
    pub dead_strip: bool,
    /// Emit `-Wl,--as-needed`.
    pub as_needed: bool,
    /// Emit `-Wl,--icf=safe` when using `LinkerKind::Lld`.
    pub icf_safe: bool,
    /// Emit `-Wl,--no-eh-frame-hdr`.
    pub drop_eh_frame_hdr: bool,
    /// Emit `-Wl,--build-id=none`.
    pub no_build_id: bool,
    /// Emit `-Wl,-z,noseparate-code`.
    pub no_separate_code: bool,
}

impl LinkerGcProfile {
    /// Returns the fully hardened minimal-size linker GC profile for `linker`.
    #[must_use]
    pub const fn hardened(linker: LinkerKind) -> Self {
        Self {
            linker,
            strip_all: true,
            dead_strip: true,
            as_needed: true,
            icf_safe: matches!(linker, LinkerKind::Lld),
            drop_eh_frame_hdr: true,
            no_build_id: true,
            no_separate_code: true,
        }
    }
}

/// Deterministic audit result for a linker command-line argument list.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LinkerFlagAudit {
    /// Required GC/strip flags missing from the inspected linker argument list.
    pub missing_required: Vec<String>,
    /// Forbidden flags (such as `-rpath` or `-rdynamic`) found in the argument list.
    pub forbidden_found: Vec<String>,
}

impl LinkerFlagAudit {
    /// Returns `true` when all required flags are present and zero forbidden flags appear.
    #[must_use]
    pub fn is_hardened(&self) -> bool {
        self.missing_required.is_empty() && self.forbidden_found.is_empty()
    }
}

/// Emits the canonical deterministic linker GC flag list for `profile`.
#[must_use]
pub fn optimize_linker_flags(profile: &LinkerGcProfile) -> Vec<String> {
    let mut flags = Vec::with_capacity(8);
    if profile.linker == LinkerKind::Lld {
        flags.push("-fuse-ld=lld".to_owned());
        if profile.icf_safe {
            flags.push("-Wl,--icf=safe".to_owned());
        }
    }
    if profile.dead_strip {
        flags.push("-Wl,--gc-sections".to_owned());
    }
    if profile.as_needed {
        flags.push("-Wl,--as-needed".to_owned());
    }
    if profile.strip_all {
        flags.push("-Wl,--strip-all".to_owned());
    }
    if profile.no_build_id {
        flags.push("-Wl,--build-id=none".to_owned());
    }
    if profile.drop_eh_frame_hdr {
        flags.push("-Wl,--no-eh-frame-hdr".to_owned());
    }
    if profile.no_separate_code {
        flags.push("-Wl,-z,noseparate-code".to_owned());
    }
    flags
}

/// Audits `args` for required linker GC / dead-strip flags and forbidden RPATH/export flags.
#[must_use]
pub fn audit_linker_flags(args: &[&str], linker: LinkerKind, stripped: bool) -> LinkerFlagAudit {
    let mut required = vec!["-Wl,--gc-sections", "-Wl,--as-needed"];
    if linker == LinkerKind::Lld {
        required.push("-fuse-ld=lld");
        required.push("-Wl,--icf=safe");
    }
    if stripped {
        required.push("-Wl,--strip-all");
        required.push("-Wl,--no-eh-frame-hdr");
    }
    let missing_required = required
        .into_iter()
        .filter(|req| !args.contains(req))
        .map(str::to_owned)
        .collect();
    let forbidden_found = args
        .iter()
        .copied()
        .filter(|arg| is_forbidden_linker_flag(arg))
        .map(str::to_owned)
        .collect();
    LinkerFlagAudit {
        missing_required,
        forbidden_found,
    }
}

fn is_forbidden_linker_flag(arg: &str) -> bool {
    arg.contains("-rpath")
        || arg.contains("--rpath")
        || arg == "-rdynamic"
        || arg.contains("--export-dynamic")
        || arg.contains("--no-gc-sections")
}
