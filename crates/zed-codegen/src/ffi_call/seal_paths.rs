//! Host-path leak auditing for cross-target linker command lines and ELF
//! `DT_RPATH` / `DT_RUNPATH` entries (`design/05-06 §9.1(4)`, `R7-03a/foreign-call`).

#![forbid(unsafe_code)]

use super::error::FfiCallError;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ValueKind {
    Path,
    InterpPath,
    RpathList,
    YDirList,
}

/// Audits cross-target linker invocation arguments for leaked host filesystem
/// paths (`-L`, `-B`, `-F`, `-T`, `-l:`, `-I`, `-o`, `-R`, `-Y`, `-YP,`, `-h`,
/// `-f`, `-P`, `-c`, `-isysroot`, `-rpath`, `-rpath-link`, `-just-symbols`,
/// `--library-path`, `--sysroot`, `--dynamic-linker`, `-Wl,...`, `-Xlinker`,
/// `--for-linker`, `--linker-option`, `..` escapes, `@rsp` files, backslashes,
/// and Windows drive prefixes, `design/05-06 §9.1(4)`).
pub fn audit_link_plan_paths(args: &[String]) -> Result<(), FfiCallError> {
    let flat = unfold_linker_tokens(args)?;
    let mut pending: Option<(ValueKind, &str)> = None;
    for (tok, full_arg) in flat {
        if let Some((kind, _)) = pending.take() {
            audit_pending_value(kind, tok, full_arg)?;
            // Dual-reading defense against flag-arity desynchronization: if a
            // value token itself begins with `-`, also audit it as a flag so an
            // unknown preceding option cannot mask a following `-rpath`/`-Y`.
            if !tok.starts_with('-') {
                continue;
            }
        }
        audit_single_token(tok, full_arg, &mut pending)?;
    }
    if let Some((_, flag_arg)) = pending {
        return Err(FfiCallError::HostPathLeak {
            arg: flag_arg.to_owned(),
            reason: "dangling linker path flag missing value",
        });
    }
    Ok(())
}

/// Unfolds all driver-to-linker forwarding wrappers (`-Xlinker <tok>`,
/// `-Xlinker=<tok>`, `--for-linker <tok>`, `--for-linker=<tok>`,
/// `--linker-option <tok>`, `--linker-option=<tok>`, and `-Wl,<t1>,<t2>,...`)
/// into one flat linker token stream before stateful auditing.
fn unfold_linker_tokens<'a>(args: &'a [String]) -> Result<Vec<(&'a str, &'a str)>, FfiCallError> {
    let mut out = Vec::with_capacity(args.len());
    let mut expect_forwarded: Option<&'a str> = None;
    for arg in args {
        let s = arg.as_str();
        check_no_control_bytes(s, s)?;
        if let Some(flag) = expect_forwarded.take() {
            if s.is_empty() {
                return Err(FfiCallError::HostPathLeak {
                    arg: flag.to_owned(),
                    reason: "empty forwarded linker wrapper argument forbidden",
                });
            }
            out.push((s, s));
            continue;
        }
        if s.is_empty() {
            return Err(FfiCallError::HostPathLeak {
                arg: s.to_owned(),
                reason: "empty linker argument token forbidden",
            });
        }
        if matches!(s, "-Xlinker" | "--for-linker" | "--linker-option") {
            expect_forwarded = Some(s);
            continue;
        }
        if let Some(rest) = s
            .strip_prefix("-Xlinker=")
            .or_else(|| s.strip_prefix("--for-linker="))
            .or_else(|| s.strip_prefix("--linker-option="))
        {
            if rest.is_empty() {
                return Err(FfiCallError::HostPathLeak {
                    arg: s.to_owned(),
                    reason: "empty forwarded linker wrapper argument forbidden",
                });
            }
            out.push((rest, s));
            continue;
        }
        if let Some(wl_rest) = s.strip_prefix("-Wl,") {
            for sub in wl_rest.split(',') {
                if sub.is_empty() {
                    return Err(FfiCallError::HostPathLeak {
                        arg: s.to_owned(),
                        reason: "empty token inside `-Wl,` linker argument forbidden",
                    });
                }
                out.push((sub, s));
            }
            continue;
        }
        out.push((s, s));
    }
    if let Some(flag) = expect_forwarded {
        return Err(FfiCallError::HostPathLeak {
            arg: flag.to_owned(),
            reason: "dangling linker forwarding flag missing value",
        });
    }
    Ok(out)
}

fn strip_linker_path_prefixes(mut raw: &str) -> (&str, bool) {
    let mut stripped_sysroot = false;
    loop {
        if let Some(rest) = raw.strip_prefix(':') {
            raw = rest;
        } else if let Some(rest) = raw
            .strip_prefix('=')
            .or_else(|| raw.strip_prefix("$SYSROOT"))
            .or_else(|| raw.strip_prefix("${SYSROOT}"))
        {
            stripped_sysroot = true;
            raw = rest;
        } else {
            return (raw, stripped_sysroot);
        }
    }
}

fn audit_pending_value(kind: ValueKind, val: &str, full_arg: &str) -> Result<(), FfiCallError> {
    check_no_control_bytes(val, full_arg)?;
    match kind {
        ValueKind::Path | ValueKind::InterpPath => {
            if val.starts_with('@') {
                return Err(FfiCallError::HostPathLeak {
                    arg: full_arg.to_owned(),
                    reason: "linker response file `@...` forbidden in sealed link plan",
                });
            }
            if kind == ValueKind::InterpPath && !val.starts_with('/') {
                return Err(FfiCallError::HostPathLeak {
                    arg: full_arg.to_owned(),
                    reason: concat!(
                        "relative or prefixed dynamic linker interpreter path ",
                        "forbidden in sealed link plan",
                    ),
                });
            }
            let (cleaned, stripped_sysroot) = strip_linker_path_prefixes(val);
            if cleaned.is_empty() || (stripped_sysroot && !cleaned.starts_with('/')) {
                return Err(FfiCallError::HostPathLeak {
                    arg: full_arg.to_owned(),
                    reason: "empty or relative sysroot-prefixed linker path value forbidden",
                });
            }
            check_host_path_token(cleaned, full_arg)?;
            audit_token_pieces(cleaned, full_arg)
        }
        ValueKind::RpathList => audit_rpath_list(val, full_arg),
        ValueKind::YDirList => audit_rpath_list(val.strip_prefix("P,").unwrap_or(val), full_arg),
    }
}

const INTERP_VALUE_FLAGS: &str = "-dynamic-linker --dynamic-linker -I";

const PATH_VALUE_FLAGS: &str = concat!(
    "-L --library-path -l --library --sysroot -isysroot -syslibroot -B -F -T ",
    "--script --version-script --dynamic-list -o --output -h -soname --soname ",
    "-f --auxiliary -P --audit --depaudit --filter -c --mri-script",
);

const RPATH_VALUE_FLAGS: &str =
    "-rpath --rpath -R -just-symbols --just-symbols -rpath-link --rpath-link";

const JOINED_PATH_PREFIXES: &[&str] = &[
    "-isysroot",
    "-L",
    "-B",
    "-F",
    "-T",
    "-l:",
    "-o",
    "-h",
    "-f",
    "-P",
    "-c",
];

fn in_words(words: &str, tok: &str) -> bool {
    words.split(' ').any(|w| w == tok)
}

fn classify_flag(flag: &str) -> Option<ValueKind> {
    if in_words(INTERP_VALUE_FLAGS, flag) {
        return Some(ValueKind::InterpPath);
    }
    if in_words(RPATH_VALUE_FLAGS, flag) {
        return Some(ValueKind::RpathList);
    }
    if in_words(PATH_VALUE_FLAGS, flag) {
        return Some(ValueKind::Path);
    }
    if let Some(stem) = flag.strip_prefix("--")
        && stem.len() >= 2
    {
        return classify_long_stem(stem, true);
    }
    if let Some(stem) = flag.strip_prefix('-')
        && !flag.starts_with("--")
        && stem.len() >= 3
    {
        return classify_long_stem(stem, false);
    }
    None
}

fn classify_long_stem(stem: &str, double_dash: bool) -> Option<ValueKind> {
    if "dynamic-linker".starts_with(stem) {
        return Some(ValueKind::InterpPath);
    }
    if "rpath rpath-link just-symbols"
        .split(' ')
        .any(|f| f.starts_with(stem))
    {
        return Some(ValueKind::RpathList);
    }
    const SINGLE_PATH: &str = "soname isysroot syslibroot";
    const DOUBLE_PATH: &str = concat!(
        "library-path library sysroot script version-script dynamic-list ",
        "output soname auxiliary audit depaudit filter mri-script",
    );
    let list = if double_dash {
        DOUBLE_PATH
    } else {
        SINGLE_PATH
    };
    list.split(' ')
        .any(|f| f.starts_with(stem))
        .then_some(ValueKind::Path)
}

fn audit_single_token<'a>(
    tok: &'a str,
    full_arg: &'a str,
    pending: &mut Option<(ValueKind, &'a str)>,
) -> Result<(), FfiCallError> {
    if tok.starts_with('@') {
        return Err(FfiCallError::HostPathLeak {
            arg: full_arg.to_owned(),
            reason: "linker response file `@...` forbidden in sealed link plan",
        });
    }
    if tok == "-Y" {
        *pending = Some((ValueKind::YDirList, full_arg));
        return Ok(());
    }
    if let Some(kind) = classify_flag(tok) {
        *pending = Some((kind, full_arg));
        return Ok(());
    }
    if let Some(rest) = tok.strip_prefix("-R") {
        return audit_rpath_list(rest, full_arg);
    }
    if let Some(rest) = tok.strip_prefix("-Y") {
        return audit_pending_value(ValueKind::YDirList, rest, full_arg);
    }
    if let Some(rest) = tok.strip_prefix("-I") {
        return audit_pending_value(ValueKind::InterpPath, rest, full_arg);
    }
    for joined in JOINED_PATH_PREFIXES {
        if let Some(rest) = tok.strip_prefix(joined) {
            return audit_pending_value(ValueKind::Path, rest, full_arg);
        }
    }
    if let Some((flag, val)) = tok.split_once('=') {
        if !flag.starts_with('-') {
            return Err(FfiCallError::HostPathLeak {
                arg: full_arg.to_owned(),
                reason: "bare non-option linker token containing `=` forbidden in sealed link plan",
            });
        }
        if !flag.contains(['/', '\\', ':']) {
            return match classify_flag(flag) {
                Some(ValueKind::InterpPath) => {
                    audit_pending_value(ValueKind::InterpPath, val, full_arg)
                }
                Some(ValueKind::RpathList) => audit_rpath_list(val, full_arg),
                _ => audit_pending_value(ValueKind::Path, val, full_arg),
            };
        }
    }
    check_host_path_token(tok, full_arg)?;
    audit_token_pieces(tok, full_arg)
}

/// Defense-in-depth audit splitting compound payloads on `=`, `,`, `;`, and `:`
/// while checking Windows drive prefixes per `=`/`,`/`;` piece before `:` splitting
/// (preventing false positives on colon-separated system paths like `/usr/lib/a:/usr/lib/b`).
fn audit_token_pieces(raw: &str, full_arg: &str) -> Result<(), FfiCallError> {
    for piece in raw.split(['=', ',', ';']) {
        if piece.is_empty() {
            continue;
        }
        if piece.contains('\\') {
            return Err(FfiCallError::HostPathLeak {
                arg: full_arg.to_owned(),
                reason: "backslash path separator forbidden in link plan",
            });
        }
        if contains_windows_drive_path(piece) {
            return Err(FfiCallError::HostPathLeak {
                arg: full_arg.to_owned(),
                reason: "Windows drive path leaked into link plan",
            });
        }
        for seg in piece.split(':') {
            if seg.is_empty() {
                continue;
            }
            if seg.starts_with('@') {
                return Err(FfiCallError::HostPathLeak {
                    arg: full_arg.to_owned(),
                    reason: "linker response file `@...` forbidden in sealed link plan",
                });
            }
            check_host_path_token(seg, full_arg)?;
            if seg.starts_with('-')
                && let Some(slash) = seg.find('/')
            {
                check_host_path_token(&seg[slash..], full_arg)?;
            }
        }
    }
    Ok(())
}

/// Audits a colon-separated `DT_RPATH` / `DT_RUNPATH` / `-rpath` search list.
///
/// Checks Windows drive-letter prefixes BEFORE splitting on `:`, enforces exact
/// `$ORIGIN` / `$ORIGIN/` boundaries, rejects empty segments (CWD search),
/// rejects `..` traversal and backslashes, and enforces the system library
/// prefix allowlist on every non-`$ORIGIN` entry.
pub(super) fn audit_rpath_list(raw: &str, full_arg: &str) -> Result<(), FfiCallError> {
    check_no_control_bytes(raw, full_arg)?;
    if raw.contains(';') {
        return Err(FfiCallError::HostPathLeak {
            arg: full_arg.to_owned(),
            reason: "semicolon separator forbidden in rpath",
        });
    }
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
    let (cleaned, stripped_sysroot) = strip_linker_path_prefixes(path);
    if !path.is_empty()
        && (cleaned.is_empty() || cleaned == "/" || (stripped_sysroot && !cleaned.starts_with('/')))
    {
        return Err(FfiCallError::HostPathLeak {
            arg: full_arg.to_owned(),
            reason: "empty, root-only, or relative sysroot-prefixed linker path forbidden",
        });
    }
    if cleaned.contains('\\') {
        return Err(FfiCallError::HostPathLeak {
            arg: full_arg.to_owned(),
            reason: "backslash path separator forbidden in link plan",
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
    if path.contains([';', ',', '=', ':', '\\']) {
        return false;
    }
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

fn check_no_control_bytes(raw: &str, full_arg: &str) -> Result<(), FfiCallError> {
    if raw.chars().any(char::is_control) {
        return Err(FfiCallError::HostPathLeak {
            arg: full_arg.to_owned(),
            reason: "control character forbidden in linker argument or rpath",
        });
    }
    Ok(())
}

fn contains_windows_drive_path(raw: &str) -> bool {
    let bytes = raw.as_bytes();
    if bytes.len() < 2 {
        return false;
    }
    for i in 0..=(bytes.len() - 2) {
        if bytes[i].is_ascii_alphabetic() && bytes[i + 1] == b':' {
            let next = bytes.get(i + 2).copied();
            if next == Some(b'\\') {
                return true;
            }
            let at_boundary = i == 0 || bytes[i - 1] == b':';
            let joined_flag_drive =
                i >= 2 && raw.starts_with('-') && !raw[..i].contains(['/', ':']);
            let non_origin_slash = next == Some(b'/')
                && !raw[..i].contains(['/', ':'])
                && !raw.starts_with("$ORIGIN:")
                && !raw.starts_with("${ORIGIN}:");
            if at_boundary || joined_flag_drive || non_origin_slash {
                return true;
            }
        }
    }
    false
}
