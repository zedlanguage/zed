//! Pure inline watch probes (`//> expr`) for [`super::LspWorkspaceSession`]
//! (`design/06-01 §1.5`).
//!
//! Cached by `BLAKE3(unit_alpha_hash || mode || expr)` and strictly restricted to
//! pure expressions (impure external port calls fail closed with `#capDenied`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::{Digest, Domain, Hasher};
use zed_rt::PortCaps;
use zed_syntax::SyntaxMode;
use zed_zir::NodeKind;

use crate::live_eval::{EvalCap, LiveEvalError, compile_source_to_zir, interpret_zir};
use crate::pipeline::{CompileConfig, RunConfig, compile_source_with_mode, run_jit};

/// Execution verdict for a single tool-only `//> expr` pure watch probe.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WatchProbeStatus {
    /// Evaluated cleanly under pure `EvalCap` (`live_objects() == 0`).
    Ok {
        /// Canonical value representation (`int:42`, `bool:true`, ...).
        canonical: String,
        /// Human-readable surface value (`42`, `true`, ...).
        surface: String,
    },
    /// Rejected fail-closed because the probe referenced impure ports or capabilities.
    RejectedImpure {
        /// Failure explanation (`#capDenied`).
        reason: String,
    },
    /// Rejected because the probe failed syntax, type checking, or runtime evaluation.
    EvalError {
        /// Error detail.
        reason: String,
    },
}

/// Result record for one `//> <expr>` watch probe comment in a document.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WatchProbeResult {
    /// 0-based source line of the `//>` comment.
    pub line: usize,
    /// Trimmed probe expression text after `//>`.
    pub expr: String,
    /// Content-addressed cache key `BLAKE3(unit_alpha || mode || expr)`.
    pub cache_key: Digest,
    /// `true` when served directly from the session watch cache.
    pub cache_hit: bool,
    /// Pure evaluation or fail-closed rejection status.
    pub status: WatchProbeStatus,
}

/// Evaluates all tool-only pure `//> <expr>` watch probes in `source`, caching results
/// by `BLAKE3(unit_alpha_hash || mode || expr)` and failing closed on impure expressions.
pub fn eval_pure_watch_probes(
    source: &str,
    unit_alpha_hash: Digest,
    cache: &mut BTreeMap<Digest, WatchProbeStatus>,
    mode: SyntaxMode,
) -> Vec<WatchProbeResult> {
    let probes = extract_watch_probe_lines(source);
    if probes.is_empty() {
        return Vec::new();
    }
    let helper_src = strip_main_for_watch(source);
    let mut results = Vec::with_capacity(probes.len());
    for (line, expr) in probes {
        let mut h = Hasher::new(Domain::Zir);
        h.write_str("zed.lsp.watch_probe.v1");
        h.write_bytes(unit_alpha_hash.as_bytes());
        h.write_u8(u8::from(mode == SyntaxMode::DotAssign));
        h.write_str(&expr);
        let cache_key = h.finish();
        if let Some(cached) = cache.get(&cache_key) {
            results.push(WatchProbeResult {
                line,
                expr,
                cache_key,
                cache_hit: true,
                status: cached.clone(),
            });
            continue;
        }
        let status = eval_single_pure_watch(&helper_src, &expr, mode);
        cache.insert(cache_key, status.clone());
        results.push(WatchProbeResult {
            line,
            expr,
            cache_key,
            cache_hit: false,
            status,
        });
    }
    results
}

fn eval_single_pure_watch(helper_src: &str, expr: &str, mode: SyntaxMode) -> WatchProbeStatus {
    let wrapped = format!("{helper_src}\nmain() = {expr};\n");
    if mode == SyntaxMode::DotAssign {
        let cap = EvalCap::pure(1, "lsp-watch-probe");
        return match compile_source_to_zir(&cap, &wrapped) {
            Ok(artifact) => match interpret_zir(&cap, &artifact, &[]) {
                Ok(val) => {
                    let canonical = match artifact.format_value_canonical(&val) {
                        Ok(s) => s,
                        Err(_) => format!("{val:?}"),
                    };
                    let surface = format_watch_surface(&val, &canonical);
                    WatchProbeStatus::Ok { canonical, surface }
                }
                Err(e) => classify_live_eval_err(e),
            },
            Err(e) => classify_live_eval_err(e),
        };
    }
    match eval_dot_assign_watch(&wrapped, mode) {
        Ok(status) => status,
        Err(e) => WatchProbeStatus::EvalError {
            reason: e.to_string(),
        },
    }
}

fn eval_dot_assign_watch(
    wrapped: &str,
    mode: SyntaxMode,
) -> Result<WatchProbeStatus, crate::DriverError> {
    let compiled =
        compile_source_with_mode("watch_probe.zed", wrapped, CompileConfig::default(), mode)?;
    if compiled.has_errors() {
        return Ok(WatchProbeStatus::EvalError {
            reason: compiled.render_diagnostics(crate::DiagFormat::Plain),
        });
    }
    let has_port = compiled.elaborated().is_some_and(|e| {
        e.module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::PortCall { .. }))
    });
    if has_port {
        return Ok(WatchProbeStatus::RejectedImpure {
            reason: "#capDenied: watch probes must be pure".to_owned(),
        });
    }
    let run_cfg = RunConfig {
        port_caps: PortCaps::deny_all(),
        ..RunConfig::default()
    };
    let out = run_jit(&compiled, &run_cfg, None)?;
    Ok(WatchProbeStatus::Ok {
        canonical: out.canonical,
        surface: out.surface,
    })
}

fn classify_live_eval_err(err: LiveEvalError) -> WatchProbeStatus {
    match err {
        LiveEvalError::CapDenied { reason } => WatchProbeStatus::RejectedImpure { reason },
        other => WatchProbeStatus::EvalError {
            reason: other.to_string(),
        },
    }
}

fn format_watch_surface(val: &zed_kernel::Value, canonical: &str) -> String {
    match val {
        zed_kernel::Value::Int(n) => n.to_string(),
        zed_kernel::Value::Bool(b) => b.to_string(),
        zed_kernel::Value::Str(s) => format!("\"{s}\""),
        zed_kernel::Value::Unit => "()".to_owned(),
        _ => canonical.to_owned(),
    }
}

fn extract_watch_probe_lines(source: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    for (line_idx, line) in source.lines().enumerate() {
        if let Some(rest) = line.trim_start().strip_prefix("//>") {
            let expr = rest.trim();
            if !expr.is_empty() {
                out.push((line_idx, expr.to_owned()));
            }
        }
    }
    out
}

fn strip_main_for_watch(source: &str) -> String {
    let mut out = String::with_capacity(source.len());
    let mut skip = false;
    let mut brace_depth = 0i32;
    let mut paren_depth = 0i32;
    let mut block_comment = 0usize;
    let mut saw_brace = false;
    let mut has_eq_body = false;
    for line in source.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("//>") {
            continue;
        }
        if !skip && block_comment == 0 && trimmed.starts_with("main(") {
            skip = true;
            brace_depth = 0;
            paren_depth = 0;
            saw_brace = false;
            has_eq_body = false;
        }
        if skip {
            let last_code = scan_main_line(
                line.as_bytes(),
                &mut brace_depth,
                &mut paren_depth,
                &mut block_comment,
                &mut saw_brace,
                &mut has_eq_body,
            );
            let ended = block_comment == 0
                && brace_depth <= 0
                && if has_eq_body {
                    last_code == Some(b';')
                } else {
                    saw_brace || last_code == Some(b';')
                };
            if ended {
                skip = false;
            }
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn scan_main_line(
    bytes: &[u8],
    brace_depth: &mut i32,
    paren_depth: &mut i32,
    block_comment: &mut usize,
    saw_brace: &mut bool,
    has_eq_body: &mut bool,
) -> Option<u8> {
    let mut i = 0usize;
    let mut last_code: Option<u8> = None;
    while i < bytes.len() {
        if *block_comment > 0 {
            if bytes.get(i..i + 2) == Some(b"/*") {
                *block_comment += 1;
                i += 2;
            } else if bytes.get(i..i + 2) == Some(b"*/") {
                *block_comment -= 1;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if bytes.get(i..i + 2) == Some(b"//") {
            break;
        }
        if bytes.get(i..i + 2) == Some(b"/*") {
            *block_comment += 1;
            i += 2;
            continue;
        }
        let b = bytes[i];
        if b == b'"' {
            last_code = Some(b'"');
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i = (i + 2).min(bytes.len());
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        match b {
            b'(' => *paren_depth += 1,
            b')' => *paren_depth -= 1,
            b'{' => {
                *saw_brace = true;
                *brace_depth += 1;
            }
            b'}' => *brace_depth -= 1,
            b'=' if *paren_depth == 0
                && !*saw_brace
                && bytes.get(i + 1) != Some(&b'=')
                && bytes.get(i + 1) != Some(&b'>')
                && !matches!(
                    i.checked_sub(1).and_then(|p| bytes.get(p)),
                    Some(b'=' | b'!' | b'<' | b'>')
                ) =>
            {
                *has_eq_body = true;
            }
            _ => {}
        }
        if !b.is_ascii_whitespace() {
            last_code = Some(b);
        }
        i += 1;
    }
    last_code
}

#[cfg(test)]
#[path = "watch_tests.rs"]
mod tests;
