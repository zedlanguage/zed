//! Tool-only pure watch probes (`//> expr`): extraction, fail-closed purity
//! enforcement, α-invariant ZIR hash caching, batched `O(N log N)` evaluation,
//! and deterministic 1-click promote-to-`test { ... }` row generation
//! (`R9-01a/lsp-features`, `design/06-01 §1.5`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use thiserror::Error;
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_hash::{Digest, FastHashMap};
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::FileId;
use zed_syntax::ast::{Decl, ExprId};
use zed_syntax::{SyntaxMode, parse_expr_with_mode};
use zed_zir::{FuncId, ZirModule, alpha_hash_module_with_funcs};

use crate::diag_bridge::DiagFormat;
use crate::pipeline::{CompileConfig, CompiledUnit, compile_source_with_mode};
pub use crate::watch_probe_purity::promote_probe_to_test_row;
use crate::watch_probe_purity::{
    advance_lexical_state, expr_uses_impure_builtin_ast, invoke_probe_jit, zir_func_is_impure,
};

const PROBE_PREFIX: &str = "__zed_watch_probe_";

/// Fail-closed error emitted when extracting, checking, evaluating, or promoting a watch probe.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum WatchProbeError {
    /// Comment `//>` had an empty expression body.
    #[error("line {line}: empty watch probe expression after `//>`")]
    EmptyProbe {
        /// 1-based line number of the watch comment.
        line: usize,
    },
    /// Probe expression failed surface syntax parsing.
    #[error("line {line}: watch probe parse error: {detail}")]
    ParseError {
        /// 1-based line number.
        line: usize,
        /// Concise syntax error message.
        detail: String,
    },
    /// Watch probe reads or writes external ports or invokes impure builtins (rejected fail-closed).
    #[error(
        "line {line}: impure watch probe `{expr}` rejected (reads_external={reads_external}, writes_external={writes_external})"
    )]
    ImpureProbe {
        /// 1-based line number.
        line: usize,
        /// Raw probe expression text.
        expr: String,
        /// Whether the probe reads external state.
        reads_external: bool,
        /// Whether the probe writes external state.
        writes_external: bool,
    },
    /// Probe expression failed type checking or elaboration against the enclosing unit.
    #[error("line {line}: watch probe compile error: {detail}")]
    CompileError {
        /// 1-based line number.
        line: usize,
        /// Rendered diagnostic detail.
        detail: String,
    },
    /// Native JIT execution failed or leaked heap objects.
    #[error("line {line}: watch probe runtime error: {detail}")]
    EvalError {
        /// 1-based line number.
        line: usize,
        /// Concrete runtime failure detail.
        detail: String,
    },
    /// Probe expression cannot be promoted into an inline `test { ... }` row.
    #[error("line {line}: watch probe cannot be promoted to test row: {reason}")]
    NotPromotable {
        /// 1-based line number.
        line: usize,
        /// Why promotion does not apply.
        reason: String,
    },
}

/// Extracted `//> <expr>` watch probe location inside a `.zed` source buffer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WatchProbeSite {
    /// 1-based source line number.
    pub line: usize,
    /// 1-based column where `//>` begins.
    pub col: usize,
    /// Exact byte range `[start, end)` of the line (including trailing newline if present).
    pub line_span: (usize, usize),
    /// Trimmed Zed expression text following `//>`.
    pub expr: String,
}

/// Deterministic 1-click code action promoting a pure watch probe into a `test { ... }` row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PromotedTestRow {
    /// Name of the top-level target function receiving the promoted test row.
    pub target_fn: String,
    /// Canonical single test row text (e.g. `5 -> 10,`).
    pub row_text: String,
    /// Standalone formatted `test { ... }` trailer snippet.
    pub test_block_text: String,
    /// Updated `.zed` source with the row inserted and the `//>` line removed.
    pub patched_source: String,
}

/// Evaluated result for a single pure watch probe.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WatchProbeOutcome {
    /// Source site of the watch probe.
    pub site: WatchProbeSite,
    /// Surface-formatted observed value (e.g. `"42"`).
    pub value: String,
    /// Canonical oracle wire value (e.g. `"int:42"`).
    pub canonical_value: String,
    /// Checked semantic type of the probe expression.
    pub inferred_type: String,
    /// α-invariant BLAKE3 ZIR digest of the probe function.
    pub alpha_hash: Digest,
    /// `true` when served from [`WatchProbeCache`] without re-running native code.
    pub cache_hit: bool,
    /// Optional deterministic 1-click promote-to-test code action.
    pub promoted_test_row: Option<PromotedTestRow>,
}

/// Complete batch report produced by [`evaluate_watch_probes`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WatchProbeBatchReport {
    /// Successfully evaluated pure watch probes in source order.
    pub outcomes: Vec<WatchProbeOutcome>,
    /// Rejected empty, malformed, impure, or ill-typed probes.
    pub rejected: Vec<WatchProbeError>,
}

#[derive(Clone, Debug)]
struct CachedProbeVal {
    value: String,
    canonical_value: String,
}

/// Lookup-only `O(1)` α-invariant ZIR-hash cache for pure watch probe values.
#[derive(Clone, Debug, Default)]
pub struct WatchProbeCache {
    entries: FastHashMap<Digest, CachedProbeVal>,
}

impl WatchProbeCache {
    /// Returns the number of cached pure probe verdicts.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when the cache holds zero entries.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Clears all cached probe entries.
    pub fn clear(&mut self) {
        self.entries.clear();
    }
}

/// Extracts all tool-only `//> <expr>` watch probes in a single `O(|source|)` scan,
/// ignoring `//>` text inside `/* ... */` block comments and `"""..."""` strings.
#[must_use]
pub fn extract_watch_probes(source: &str) -> Vec<WatchProbeSite> {
    let mut sites = Vec::new();
    let (mut block_depth, mut in_triple, mut offset) = (0usize, false, 0usize);
    for (idx, chunk) in source.split_inclusive('\n').enumerate() {
        let (line_start, line_end) = (offset, offset + chunk.len());
        offset = line_end;
        let line = chunk.trim_end_matches(['\r', '\n']);
        if block_depth == 0 && !in_triple {
            let trimmed = line.trim_start();
            if let Some(rest) = trimmed.strip_prefix("//>") {
                sites.push(WatchProbeSite {
                    line: idx + 1,
                    col: line.len() - trimmed.len() + 1,
                    line_span: (line_start, line_end),
                    expr: rest.trim().to_owned(),
                });
                continue;
            }
        }
        advance_lexical_state(line.as_bytes(), &mut block_depth, &mut in_triple);
    }
    sites
}

/// Evaluates all `//> expr` watch probes in `source` in a single batched `O(N log N)`
/// compilation & JIT pass, rejecting any impure/external-effect probe fail-closed.
pub fn evaluate_watch_probes(
    source: &str,
    mode: SyntaxMode,
    cache: &mut WatchProbeCache,
) -> WatchProbeBatchReport {
    let sites = extract_watch_probes(source);
    let mut report = WatchProbeBatchReport::default();
    let mut valid_sites = Vec::with_capacity(sites.len());
    for site in sites {
        if site.expr.is_empty() {
            report
                .rejected
                .push(WatchProbeError::EmptyProbe { line: site.line });
            continue;
        }
        let mut interner = Interner::new();
        let (arena, root, errs) = parse_expr_with_mode(FileId(0), &site.expr, &mut interner, mode);
        if !errs.is_empty() {
            report.rejected.push(WatchProbeError::ParseError {
                line: site.line,
                detail: errs[0].to_string(),
            });
            continue;
        }
        if expr_uses_impure_builtin_ast(&arena, root, &interner) {
            report.rejected.push(WatchProbeError::ImpureProbe {
                line: site.line,
                expr: site.expr,
                reads_external: false,
                writes_external: true,
            });
            continue;
        }
        valid_sites.push(site);
    }
    if valid_sites.is_empty() {
        return report;
    }
    if !eval_probe_batch(source, &valid_sites, mode, cache, &mut report) {
        for site in &valid_sites {
            let _ = eval_probe_batch(source, std::slice::from_ref(site), mode, cache, &mut report);
        }
    }
    report
}

fn eval_probe_batch(
    source: &str,
    sites: &[WatchProbeSite],
    mode: SyntaxMode,
    cache: &mut WatchProbeCache,
    report: &mut WatchProbeBatchReport,
) -> bool {
    eval_probe_batch_with_config(source, sites, mode, CompileConfig::default(), cache, report)
}

fn eval_probe_batch_with_config(
    source: &str,
    sites: &[WatchProbeSite],
    mode: SyntaxMode,
    config: CompileConfig,
    cache: &mut WatchProbeCache,
    report: &mut WatchProbeBatchReport,
) -> bool {
    let mut combined = String::with_capacity(source.len() + sites.len() * 64);
    combined.push_str(source);
    if !source.ends_with('\n') {
        combined.push('\n');
    }
    for (idx, site) in sites.iter().enumerate() {
        let _ = writeln!(combined, "{PROBE_PREFIX}{idx}() = {};", site.expr);
    }
    let unit = match compile_source_with_mode("<watch>", &combined, config, mode) {
        Ok(u) if !u.has_errors() => u,
        Ok(u) => {
            if sites.len() == 1 {
                report.rejected.push(WatchProbeError::CompileError {
                    line: sites[0].line,
                    detail: u.render_diagnostics(DiagFormat::Plain),
                });
            }
            return false;
        }
        Err(err) => {
            if sites.len() == 1 {
                report.rejected.push(WatchProbeError::CompileError {
                    line: sites[0].line,
                    detail: err.to_string(),
                });
            }
            return false;
        }
    };
    eval_compiled_probe_unit(source, sites, &unit, mode, cache, report);
    true
}

fn eval_compiled_probe_unit(
    source: &str,
    sites: &[WatchProbeSite],
    unit: &CompiledUnit,
    mode: SyntaxMode,
    cache: &mut WatchProbeCache,
    report: &mut WatchProbeBatchReport,
) {
    let Some(res) = unit.residual() else {
        for s in sites {
            report.rejected.push(WatchProbeError::CompileError {
                line: s.line,
                detail: "missing residual ZIR".to_owned(),
            });
        }
        return;
    };
    let func_hashes = alpha_hash_module_with_funcs(&res.residual_module, &unit.interner)
        .map(|(_, f)| f)
        .unwrap_or_default();
    let mut jit: Option<JitModule> = None;
    for (idx, site) in sites.iter().enumerate() {
        let probe_name = format!("{PROBE_PREFIX}{idx}");
        let zir_fid = unit
            .interner
            .get(&probe_name)
            .and_then(|sym| find_zir_func_id(&res.residual_module, sym));
        let alpha_hash = zir_fid
            .and_then(|fid| func_hashes.get(fid).copied())
            .unwrap_or(Digest::ZERO);
        eval_one_checked_probe(
            source,
            &probe_name,
            site,
            unit,
            &res.residual_module,
            &res.residual_rc_plan,
            zir_fid,
            alpha_hash,
            mode,
            &mut jit,
            cache,
            report,
        );
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-probe evaluator shares compiled ZIR, precomputed alpha hash, lazy JIT module, and cache across the batch"
)]
fn eval_one_checked_probe(
    source: &str,
    probe_name: &str,
    site: &WatchProbeSite,
    unit: &CompiledUnit,
    zir: &ZirModule,
    rc_plan: &zed_zir::ModuleRcPlan,
    zir_fid: Option<FuncId>,
    alpha_hash: Digest,
    mode: SyntaxMode,
    jit: &mut Option<JitModule>,
    cache: &mut WatchProbeCache,
    report: &mut WatchProbeBatchReport,
) {
    let Some((sym, def_id, body_eid, inferred_type)) = find_probe_decl(unit, probe_name) else {
        report.rejected.push(WatchProbeError::CompileError {
            line: site.line,
            detail: format!("probe `{probe_name}` missing after checking"),
        });
        return;
    };
    let eff = unit.staged.typed.def_effects(def_id);
    let reads = eff.reads_external || unit.staged.typed.expr_reads_external(body_eid);
    let writes = eff.writes_external || unit.staged.typed.expr_writes_external(body_eid);
    let zir_impure = zir_fid.is_some_and(|fid| zir_func_is_impure(zir, fid));
    if reads || writes || zir_impure {
        report.rejected.push(WatchProbeError::ImpureProbe {
            line: site.line,
            expr: site.expr.clone(),
            reads_external: reads,
            writes_external: writes || zir_impure,
        });
        return;
    }
    let (value, canonical_value, cache_hit) =
        match resolve_probe_value(jit, unit, zir, rc_plan, sym, alpha_hash, site.line, cache) {
            Ok(v) => v,
            Err(err) => {
                report.rejected.push(err);
                return;
            }
        };
    let promoted_test_row = promote_probe_to_test_row(source, site, &value, mode).ok();
    report.outcomes.push(WatchProbeOutcome {
        site: site.clone(),
        value,
        canonical_value,
        inferred_type,
        alpha_hash,
        cache_hit,
        promoted_test_row,
    });
}

#[expect(
    clippy::too_many_arguments,
    reason = "lazy JIT compile-or-reuse helper populates alpha-hash probe cache"
)]
fn resolve_probe_value(
    jit: &mut Option<JitModule>,
    unit: &CompiledUnit,
    zir: &ZirModule,
    rc_plan: &zed_zir::ModuleRcPlan,
    sym: SymId,
    alpha_hash: Digest,
    line: usize,
    cache: &mut WatchProbeCache,
) -> Result<(String, String, bool), WatchProbeError> {
    if let Some(hit) = cache.entries.get(&alpha_hash) {
        return Ok((hit.value.clone(), hit.canonical_value.clone(), true));
    }
    let module_jit = match jit {
        Some(existing) => existing,
        None => {
            let compiled = JitModule::compile(
                zir,
                rc_plan,
                JitConfig {
                    atoms: unit.atoms,
                    opt_level: OptLevel::Fast,
                    enable_proof_opts: true,
                },
            )
            .map_err(|e| WatchProbeError::EvalError {
                line,
                detail: e.to_string(),
            })?;
            jit.insert(compiled)
        }
    };
    let (val, canon) = invoke_probe_jit(module_jit, unit, sym, line)?;
    cache.entries.insert(
        alpha_hash,
        CachedProbeVal {
            value: val.clone(),
            canonical_value: canon.clone(),
        },
    );
    Ok((val, canon, false))
}

fn find_probe_decl(unit: &CompiledUnit, name: &str) -> Option<(SymId, DefId, ExprId, String)> {
    let sym = unit.interner.get(name)?;
    for &did in &unit.staged.parsed.top_decls {
        if let Some(Decl::Function { name: s, body, .. }) = unit.staged.parsed.arena.decl(did)
            && *s == sym
        {
            let def_id = unit.staged.resolved.decl_def(did)?;
            let ty = unit.staged.typed.expr_type(*body)?;
            return Some((
                sym,
                def_id,
                *body,
                unit.staged.typed.arena.format_type(ty, &unit.interner),
            ));
        }
    }
    None
}

fn find_zir_func_id(module: &ZirModule, sym: SymId) -> Option<FuncId> {
    module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == sym)
        .map(|(fid, _)| fid)
}

#[cfg(test)]
#[path = "watch_probe_tests.rs"]
mod tests;
