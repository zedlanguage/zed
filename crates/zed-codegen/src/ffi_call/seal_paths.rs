//! Host-path leak auditing for cross-target linker command lines and ELF
//! `DT_RPATH` / `DT_RUNPATH` entries (`design/05-06 §9.1(4)`, `R7-03a/foreign-call`).

#![forbid(unsafe_code)]

use super::error::FfiCallError;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ValueKind {
    Path,
    RpathList,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PendingArg {
    None,
    Value(ValueKind),
    Xlinker,
}

/// Audits cross-target linker invocation arguments for leaked host filesystem
/// paths (`-L`, `-B`, `-R`, `-rpath`, `-rpath-link`, `--library-path`,
/// `--sysroot`, `--dynamic-linker`, `-Wl,...`, `-Xlinker`, `..` escapes, and
/// Windows drive prefixes, `design/05-06 §9.1(4)`).
pub fn audit_link_plan_paths(args: &[String]) -> Result<(), FfiCallError> {
    let mut pending = PendingArg::None;
    let mut pending_flag = "";
    for arg in args {
        let s = arg.as_str();
        if pending == PendingArg::Xlinker {
            pending = PendingArg::None;
            audit_single_token(s, s, &mut pending, &mut pending_flag, false)?;
            continue;
        }
        if let PendingArg::Value(kind) = pending {
            pending = PendingArg::None;
            if s == "-Xlinker" {
                // Allow `-Xlinker -rpath -Xlinker <val>` by preserving value expectation.
                pending = PendingArg::Value(kind);
                continue;
            }
            audit_pending_value(kind, s, s)?;
            continue;
        }
        if s == "-Xlinker" {
            pending = PendingArg::Xlinker;
            pending_flag = s;
            continue;
        }
        if let Some(wl_rest) = s.strip_prefix("-Wl,") {
            audit_wl_subtokens(wl_rest, s)?;
            continue;
        }
        audit_single_token(s, s, &mut pending, &mut pending_flag, false)?;
    }
    if pending != PendingArg::None {
        return Err(FfiCallError::HostPathLeak {
            arg: pending_flag.to_owned(),
            reason: "dangling linker path flag missing value",
        });
    }
    Ok(())
}

fn audit_wl_subtokens(wl_rest: &str, full_arg: &str) -> Result<(), FfiCallError> {
    let mut pending = PendingArg::None;
    let mut pending_flag = "";
    for token in wl_rest.split(',') {
        if let PendingArg::Value(kind) = pending {
            pending = PendingArg::None;
            audit_pending_value(kind, token, full_arg)?;
            continue;
        }
        audit_single_token(token, full_arg, &mut pending, &mut pending_flag, true)?;
    }
    if pending != PendingArg::None {
        return Err(FfiCallError::HostPathLeak {
            arg: full_arg.to_owned(),
            reason: "dangling linker path flag inside `-Wl,` missing value",
        });
    }
    Ok(())
}

fn strip_linker_path_prefixes(mut raw: &str) -> &str {
    loop {
        if let Some(rest) = raw
            .strip_prefix(':')
            .or_else(|| raw.strip_prefix('='))
            .or_else(|| raw.strip_prefix("$SYSROOT"))
            .or_else(|| raw.strip_prefix("${SYSROOT}"))
        {
            raw = rest;
        } else {
            return raw;
        }
    }
}

fn audit_pending_value(kind: ValueKind, val: &str, full_arg: &str) -> Result<(), FfiCallError> {
    match kind {
        ValueKind::Path => {
            let cleaned = strip_linker_path_prefixes(val);
            if cleaned.is_empty() || cleaned == "/" {
                return Err(FfiCallError::HostPathLeak {
                    arg: full_arg.to_owned(),
                    reason: "empty or root-only linker path flag value forbidden",
                });
            }
            check_host_path_token(cleaned, full_arg)
        }
        ValueKind::RpathList => audit_rpath_list(val, full_arg),
    }
}

fn audit_single_token<'a>(
    tok: &'a str,
    full_arg: &str,
    pending: &mut PendingArg,
    pending_flag: &mut &'a str,
    inside_wl: bool,
) -> Result<(), FfiCallError> {
    if tok.starts_with('@') {
        return Err(FfiCallError::HostPathLeak {
            arg: full_arg.to_owned(),
            reason: "linker response file `@...` forbidden in sealed link plan",
        });
    }
    if matches!(
        tok,
        "-L" | "--library-path"
            | "-l"
            | "--library"
            | "--sysroot"
            | "-isysroot"
            | "-syslibroot"
            | "-B"
            | "-F"
            | "-T"
            | "--script"
            | "--version-script"
            | "--dynamic-list"
            | "-dynamic-linker"
            | "--dynamic-linker"
    ) {
        *pending = PendingArg::Value(ValueKind::Path);
        *pending_flag = tok;
        return Ok(());
    }
    if matches!(
        tok,
        "-rpath" | "--rpath" | "-R" | "--just-symbols" | "-rpath-link" | "--rpath-link"
    ) {
        *pending = PendingArg::Value(ValueKind::RpathList);
        *pending_flag = tok;
        return Ok(());
    }
    if let Some(rest) = tok.strip_prefix("-R") {
        return audit_rpath_list(rest, full_arg);
    }
    if let Some((flag, val)) = tok.split_once('=') {
        if matches!(
            flag,
            "-rpath" | "--rpath" | "--just-symbols" | "-rpath-link" | "--rpath-link"
        ) {
            return audit_rpath_list(val, full_arg);
        }
        return audit_pending_value(ValueKind::Path, val, full_arg);
    }
    for short_path in ["-L", "-B", "-F", "-T", "-l:"] {
        if let Some(rest) = tok.strip_prefix(short_path) {
            return audit_pending_value(ValueKind::Path, rest, full_arg);
        }
    }
    if inside_wl && tok.is_empty() {
        return Err(FfiCallError::HostPathLeak {
            arg: full_arg.to_owned(),
            reason: "empty token inside `-Wl,` linker argument forbidden",
        });
    }
    check_host_path_token(tok, full_arg)
}

/// Audits a colon-separated `DT_RPATH` / `DT_RUNPATH` / `-rpath` search list.
///
/// Checks Windows drive-letter prefixes BEFORE splitting on `:`, enforces exact
/// `$ORIGIN` / `$ORIGIN/` boundaries, rejects empty segments (CWD search),
/// rejects `..` traversal and backslashes, and enforces the system library
/// prefix allowlist on every non-`$ORIGIN` entry.
pub(super) fn audit_rpath_list(raw: &str, full_arg: &str) -> Result<(), FfiCallError> {
    if contains_windows_drive_path(raw) {
        return Err(FfiCallError::HostPathLeak {
            arg: full_arg.to_owned(),
            reason: "Windows drive path leaked into rpath",
        });
    }
    for segment in raw.split(':') {
        if segment.is_empty() {
            return Err(FfiCallError::HostPathLeak {
                arg: full_arg.to_owned(),
                reason: "empty rpath segment (CWD search) forbidden",
            });
        }
        if segment.contains('\\') {
            return Err(FfiCallError::HostPathLeak {
                arg: full_arg.to_owned(),
                reason: "backslash separator forbidden in rpath",
            });
        }
        if has_dotdot_segment(segment) {
            return Err(FfiCallError::HostPathLeak {
                arg: full_arg.to_owned(),
                reason: "path traversal segment `..` forbidden in rpath",
            });
        }
        if let Some(tail) = segment
            .strip_prefix("$ORIGIN")
            .or_else(|| segment.strip_prefix("${ORIGIN}"))
        {
            if !tail.is_empty() && !tail.starts_with('/') {
                return Err(FfiCallError::HostPathLeak {
                    arg: full_arg.to_owned(),
                    reason: "invalid `$ORIGIN` boundary in rpath",
                });
            }
            continue;
        }
        if !segment.starts_with('/') {
            return Err(FfiCallError::HostPathLeak {
                arg: full_arg.to_owned(),
                reason: "relative rpath segment (CWD search) forbidden",
            });
        }
        check_host_path_token(segment, full_arg)?;
    }
    Ok(())
}

pub(super) fn check_host_path_token(path: &str, full_arg: &str) -> Result<(), FfiCallError> {
    let cleaned = strip_linker_path_prefixes(path);
    if !path.is_empty() && (cleaned.is_empty() || cleaned == "/") {
        return Err(FfiCallError::HostPathLeak {
            arg: full_arg.to_owned(),
            reason: "empty or root-only sysroot-prefixed linker path forbidden",
        });
    }
    if contains_windows_drive_path(cleaned) {
        return Err(FfiCallError::HostPathLeak {
            arg: full_arg.to_owned(),
            reason: "Windows drive path leaked into link plan",
        });
    }
    if has_dotdot_segment(cleaned) {
        return Err(FfiCallError::HostPathLeak {
            arg: full_arg.to_owned(),
            reason: "path traversal segment `..` forbidden in link plan",
        });
    }
    if cleaned.starts_with('/') && !is_allowed_system_lib_path(cleaned) {
        return Err(FfiCallError::HostPathLeak {
            arg: full_arg.to_owned(),
            reason: "absolute host filesystem path leaked into link plan",
        });
    }
    Ok(())
}

fn is_allowed_system_lib_path(path: &str) -> bool {
    const ALLOWED: &[&str] = &["/lib", "/lib64", "/usr/lib", "/usr/lib64"];
    ALLOWED.iter().any(|&prefix| {
        path == prefix
            || path
                .strip_prefix(prefix)
                .is_some_and(|rest| rest.starts_with('/'))
    })
}

fn has_dotdot_segment(path: &str) -> bool {
    path.split(['/', '\\']).any(|seg| seg == "..")
}

fn contains_windows_drive_path(raw: &str) -> bool {
    let bytes = raw.as_bytes();
    if bytes.len() < 3 {
        return false;
    }
    for i in 0..=(bytes.len() - 3) {
        let at_boundary = i == 0 || bytes[i - 1] == b':';
        if at_boundary
            && bytes[i].is_ascii_alphabetic()
            && bytes[i + 1] == b':'
            && matches!(bytes[i + 2], b'\\' | b'/')
        {
            return true;
        }
    }
    false
}
