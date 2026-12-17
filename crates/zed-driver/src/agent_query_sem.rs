//! Semantic structural queries (`--type`, `--by-hash`, `--duplicates`) backing
//! `zedc query` in `<= O(N log N)` worst-case time (`R9-01a/agent-api`,
//! `design/06-01 §§1.1, 1.5`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_check::TypedUnit;
use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_resolve::ResolvedUnit;
use zed_syntax::ast::{AstArena, Decl};
use zed_types::{CarrierMask, TypeId, is_subtype};
use zed_zir::{ZirModule, alpha_hash_module_with_funcs};

use crate::agent_handles::{DeclEntry, extract_decl_entries, unwrap_annotated};
pub use crate::agent_query_ast_hash::alpha_hash_ast_decl_iter;
use crate::agent_query_render::{QueryHit, QueryMode, QueryOutput, sort_hits};
use crate::pipeline::{CompileConfig, CompiledUnit, compile_source};
use crate::{DriverError, MiddleEndLevel};

const QUERY_TYPE_SIG_NAME: &str = "__zed_query_type_target";

/// One α-invariant structural duplicate group (`members.len() >= 2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DuplicateGroup {
    /// Shared canonical α-invariant BLAKE3 digest.
    pub digest: Digest,
    /// Member declaration names and 1-based start lines in canonical source order.
    pub members: Vec<(String, usize)>,
}

/// Entry pairing a declaration with its α-invariant BLAKE3 digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclAlphaHash {
    /// Declaration name.
    pub name: String,
    /// Declaration kind tag.
    pub kind: &'static str,
    /// 1-based start line.
    pub line: usize,
    /// Byte span start in source.
    pub span_start: u32,
    /// Byte span end in source.
    pub span_end: u32,
    /// Signature summary.
    pub signature: String,
    /// Canonical α-invariant BLAKE3 digest (`Domain::Zir` for ZIR funcs, `Domain::Ast` fallback).
    pub digest: Digest,
}

/// Dispatches semantic queries (`--type`, `--by-hash`, `--duplicates`) before
/// running legacy ref/call/port walks, returning `None` for non-semantic modes.
pub(crate) fn try_query_semantic_source(
    file_name: &str,
    source: &str,
    mode: &QueryMode,
) -> Option<Result<QueryOutput, DriverError>> {
    match mode {
        QueryMode::TypeSig {
            sig,
            pure_only,
            no_writes,
        } => Some(
            query_type_sig_source(file_name, source, sig, *pure_only, *no_writes).map(|hits| {
                QueryOutput {
                    file: file_name.to_owned(),
                    unit_hash: crate::agent_json::hash_source_hex(source),
                    mode: "type",
                    target: sig.clone(),
                    matched_decl: None,
                    hits,
                }
            }),
        ),
        QueryMode::ByHash(hex) => Some(query_alpha_mode(file_name, source, Some(hex))),
        QueryMode::Duplicates => Some(query_alpha_mode(file_name, source, None)),
        QueryMode::Refs(_)
        | QueryMode::Calls(_)
        | QueryMode::UsesPort(_)
        | QueryMode::Handle(_) => None,
    }
}

fn unit_source_file(unit: &CompiledUnit) -> Result<&zed_span::SourceFile, DriverError> {
    unit.sources
        .get(unit.file_id)
        .ok_or_else(|| DriverError::Runtime("missing source file entry".to_owned()))
}

fn query_alpha_mode(
    file_name: &str,
    source: &str,
    by_hash: Option<&str>,
) -> Result<QueryOutput, DriverError> {
    let unit = compile_source(file_name, source, CompileConfig::default())?;
    let sf = unit_source_file(&unit)?;
    let decls = extract_decl_entries(
        &unit.staged.parsed.arena,
        &unit.staged.parsed.top_decls,
        &unit.interner,
        sf,
        source.len(),
    );
    let entries = compute_unit_alpha_hashes(&unit, &decls, source.len());
    let (mode, target, hits) = match by_hash {
        Some(hex) => (
            "by-hash",
            hex.to_owned(),
            query_by_hash_entries(&entries, hex)?,
        ),
        None => ("duplicates", "*".to_owned(), query_duplicate_hits(&entries)),
    };
    Ok(QueryOutput {
        file: file_name.to_owned(),
        unit_hash: crate::agent_json::hash_source_hex(source),
        mode,
        target,
        matched_decl: None,
        hits,
    })
}

/// Executes `--type <sig> [--pure] [--no-writes]` using set-theoretic subtyping
/// (`F <: Q`) prefiltered by `O(1)` [`CarrierMask`] bitsets (`O(N log N)`).
pub(crate) fn query_type_sig_source(
    file_name: &str,
    source: &str,
    sig: &str,
    pure_only: bool,
    no_writes: bool,
) -> Result<Vec<QueryHit>, DriverError> {
    let trimmed = sig.trim();
    if trimmed.is_empty() {
        return Err(DriverError::Runtime(
            "empty `--type` signature query".to_owned(),
        ));
    }
    let user_len = source.len();
    let nl = if source.ends_with('\n') { "" } else { "\n" };
    let probe_src = format!("{source}{nl}{QUERY_TYPE_SIG_NAME}: {trimmed};\n");
    let unit = compile_source(
        file_name,
        &probe_src,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    let prelude_start = unit
        .staged
        .parsed
        .arena
        .linked_prelude_start()
        .map_or(usize::MAX, |p| p as usize);
    for diag in unit.diagnostics.as_slice() {
        if diag.severity == zed_diag::Severity::Error
            && let Some(sp) = diag.primary_span()
            && !sp.is_synthetic()
            && (sp.start.0 as usize) >= user_len
            && (sp.start.0 as usize) < prelude_start
        {
            return Err(DriverError::Runtime(format!(
                "invalid `--type` signature `{trimmed}`: {}",
                diag.headline
            )));
        }
    }
    let query_ty = find_query_signature_type(&unit, user_len, prelude_start).ok_or_else(|| {
        DriverError::Runtime(format!("could not resolve `--type` signature `{trimmed}`"))
    })?;
    let sf = unit_source_file(&unit)?;
    let decls = extract_decl_entries(
        &unit.staged.parsed.arena,
        &unit.staged.parsed.top_decls,
        &unit.interner,
        sf,
        user_len,
    );
    let raw_lines: Vec<&str> = source.lines().collect();
    Ok(collect_type_hits(
        &unit.staged.parsed.arena,
        &decls,
        &unit.staged.resolved,
        &unit.staged.typed,
        &unit.interner,
        &raw_lines,
        query_ty,
        pure_only,
        no_writes,
    ))
}

fn find_query_signature_type(
    unit: &CompiledUnit,
    user_len: usize,
    prelude_start: usize,
) -> Option<TypeId> {
    let sym = unit.interner.get(QUERY_TYPE_SIG_NAME)?;
    let mut found_decl = None;
    for &did in &unit.staged.parsed.top_decls {
        let Some(sp) = unit.staged.parsed.arena.decl_span(did) else {
            continue;
        };
        if sp.is_synthetic() {
            continue;
        }
        let start = sp.start.as_usize();
        if start < user_len || start >= prelude_start {
            continue;
        }
        if found_decl.is_some() {
            return None;
        }
        match unit.staged.parsed.arena.decl(did) {
            Some(Decl::Signature { name, .. }) if *name == sym => found_decl = Some(did),
            _ => return None,
        }
    }
    let decl_id = found_decl?;
    let def_id = unit.staged.resolved.decl_def(decl_id)?;
    unit.staged.typed.def_type(def_id)
}

#[expect(
    clippy::too_many_arguments,
    reason = "type-directed query filter checks effects, O(1) CarrierMask, and subtyping"
)]
fn collect_type_hits(
    arena: &AstArena,
    decls: &[DeclEntry],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    raw_lines: &[&str],
    query_ty: TypeId,
    pure_only: bool,
    no_writes: bool,
) -> Vec<QueryHit> {
    let q_carriers = typed.arena.carriers(query_ty);
    let mut hits = Vec::new();
    for d in decls {
        if matches!(d.kind, "import" | "type" | "struct" | "annot" | "expr") {
            continue;
        }
        let inner = unwrap_annotated(arena, d.decl_id);
        let Some(def_id) = resolved.decl_def(inner) else {
            continue;
        };
        let Some(cand_ty) = typed.def_type(def_id) else {
            continue;
        };
        let eff = typed.def_effects(def_id);
        if (pure_only && !eff.is_pure()) || (no_writes && eff.writes_external) {
            continue;
        }
        if !carrier_prefilter_compatible(typed.arena.carriers(cand_ty), q_carriers) {
            continue;
        }
        if !is_subtype(&typed.arena, cand_ty, query_ty).unwrap_or(false) {
            continue;
        }
        let formatted_ty = typed.arena.format_type(cand_ty, interner);
        let src_line = raw_lines
            .get(d.line_start.saturating_sub(1))
            .map_or("", |s| s.trim());
        hits.push(QueryHit {
            kind: "type_match",
            name: d.name.clone(),
            enclosing_decl: Some(d.name.clone()),
            line: d.line_start,
            col: 1,
            span_start: d.span.start.0,
            span_end: d.span.end.0,
            snippet: format!("{src_line} :: {formatted_ty}"),
        });
    }
    sort_hits(&mut hits);
    hits
}

#[inline]
const fn carrier_prefilter_compatible(cand: CarrierMask, query: CarrierMask) -> bool {
    cand.is_empty() || cand.intersects(query)
}

/// Computes canonical α-invariant BLAKE3 hashes for all user declarations in `unit`
/// using one `O(V + E)` [`alpha_hash_module_with_funcs`] pass plus iterative de Bruijn AST fallback.
#[must_use]
pub fn compute_unit_alpha_hashes(
    unit: &CompiledUnit,
    decls: &[DeclEntry],
    user_len: usize,
) -> Vec<DeclAlphaHash> {
    let mut zir_by_span: FastHashMap<(u32, u32), Digest> = FastHashMap::default();
    let mut zir_by_name: FastHashMap<String, Digest> = FastHashMap::default();
    if let Some(elab) = unit.elaborated()
        && let Ok((_, func_hashes)) = alpha_hash_module_with_funcs(&elab.module, &unit.interner)
    {
        for (fid, func) in elab.module.funcs.iter_enumerated() {
            if func.span.is_synthetic() || (func.span.start.0 as usize) >= user_len {
                continue;
            }
            if let Some(&digest) = func_hashes.get(fid) {
                zir_by_span.insert((func.span.start.0, func.span.end.0), digest);
                zir_by_name.insert(unit.interner.resolve_or_empty(func.name).to_owned(), digest);
            }
        }
    }
    let arena = &unit.staged.parsed.arena;
    let mut out = Vec::with_capacity(decls.len());
    for d in decls {
        if matches!(d.kind, "import" | "annot") {
            continue;
        }
        let inner = unwrap_annotated(arena, d.decl_id);
        let inner_sp = arena.decl_span(inner).unwrap_or(d.span);
        let digest = zir_by_span
            .get(&(d.span.start.0, d.span.end.0))
            .or_else(|| zir_by_span.get(&(inner_sp.start.0, inner_sp.end.0)))
            .or_else(|| {
                matches!(d.kind, "function" | "method")
                    .then(|| zir_by_name.get(&d.name))
                    .flatten()
            })
            .copied()
            .unwrap_or_else(|| alpha_hash_ast_decl_iter(arena, inner, &unit.interner));
        out.push(DeclAlphaHash {
            name: d.name.clone(),
            kind: d.kind,
            line: d.line_start,
            span_start: d.span.start.0,
            span_end: d.span.end.0,
            signature: d.signature.clone(),
            digest,
        });
    }
    out
}

/// Executes `--by-hash <hex>` against precomputed α-invariant declaration hashes.
pub(crate) fn query_by_hash_entries(
    entries: &[DeclAlphaHash],
    raw_prefix: &str,
) -> Result<Vec<QueryHit>, DriverError> {
    let prefix = raw_prefix
        .trim()
        .trim_start_matches('#')
        .to_ascii_lowercase();
    let valid = !prefix.is_empty()
        && prefix.len() <= Digest::HEX_LEN
        && prefix
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b));
    if !valid {
        return Err(DriverError::Runtime(format!(
            "invalid `--by-hash` prefix `{raw_prefix}`: expected 1..=64 hex characters"
        )));
    }
    let mut hits: Vec<QueryHit> = entries
        .iter()
        .filter_map(|e| {
            let hex = e.digest.to_hex();
            hex.starts_with(&prefix).then(|| QueryHit {
                kind: "by_hash",
                name: e.name.clone(),
                enclosing_decl: Some(e.name.clone()),
                line: e.line,
                col: 1,
                span_start: e.span_start,
                span_end: e.span_end,
                snippet: format!("alpha_hash={hex} | {}", e.signature),
            })
        })
        .collect();
    sort_hits(&mut hits);
    Ok(hits)
}

/// Groups α-invariant duplicate declarations (`count >= 2`) in `O(N log N)` time.
#[must_use]
pub fn find_alpha_duplicate_groups(entries: &[DeclAlphaHash]) -> Vec<DuplicateGroup> {
    let mut by_digest: BTreeMap<Digest, Vec<usize>> = BTreeMap::new();
    for (idx, entry) in entries.iter().enumerate() {
        by_digest.entry(entry.digest).or_default().push(idx);
    }
    let mut groups: Vec<DuplicateGroup> = by_digest
        .into_iter()
        .filter(|(_, idxs)| idxs.len() >= 2)
        .map(|(digest, idxs)| {
            let mut members: Vec<(String, usize)> = idxs
                .iter()
                .map(|&i| (entries[i].name.clone(), entries[i].line))
                .collect();
            members.sort_by(|a, b| (a.1, a.0.as_str()).cmp(&(b.1, b.0.as_str())));
            DuplicateGroup { digest, members }
        })
        .collect();
    groups.sort_by(|a, b| {
        let la = a.members.first().map_or(usize::MAX, |m| m.1);
        let lb = b.members.first().map_or(usize::MAX, |m| m.1);
        (la, a.digest).cmp(&(lb, b.digest))
    });
    groups
}

/// Directly finds α-invariant duplicate ZIR functions in a [`ZirModule`] in
/// `O(V + E + F log F)` time (zero compilation noise; used by PMU scaling tests).
pub fn find_zir_duplicate_groups(
    module: &ZirModule,
    interner: &Interner,
) -> Result<Vec<DuplicateGroup>, DriverError> {
    let (_, hashes) = alpha_hash_module_with_funcs(module, interner)
        .map_err(|e| DriverError::Runtime(format!("alpha_hash_module_with_funcs failed: {e}")))?;
    let mut by_digest: BTreeMap<Digest, Vec<(String, usize)>> = BTreeMap::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        if let Some(&digest) = hashes.get(fid) {
            by_digest.entry(digest).or_default().push((
                interner.resolve_or_empty(func.name).to_owned(),
                func.span.start.as_usize(),
            ));
        }
    }
    Ok(by_digest
        .into_iter()
        .filter(|(_, m)| m.len() >= 2)
        .map(|(digest, mut members)| {
            members.sort_by(|a, b| (a.1, a.0.as_str()).cmp(&(b.1, b.0.as_str())));
            DuplicateGroup { digest, members }
        })
        .collect())
}

/// Executes `--duplicates` against precomputed α-invariant declaration hashes in `O(N log N)`.
pub(crate) fn query_duplicate_hits(entries: &[DeclAlphaHash]) -> Vec<QueryHit> {
    let mut by_digest: BTreeMap<Digest, Vec<usize>> = BTreeMap::new();
    for (idx, e) in entries.iter().enumerate() {
        by_digest.entry(e.digest).or_default().push(idx);
    }
    let mut hits = Vec::new();
    let mut emitted_spans: BTreeSet<(u32, u32)> = BTreeSet::new();
    for (digest, indices) in by_digest {
        if indices.len() < 2 {
            continue;
        }
        let hex = digest.to_hex();
        let short = &hex[..12];
        let count = indices.len();
        for idx in indices {
            let e = &entries[idx];
            if emitted_spans.insert((e.span_start, e.span_end)) {
                hits.push(QueryHit {
                    kind: "duplicate",
                    name: e.name.clone(),
                    enclosing_decl: Some(e.name.clone()),
                    line: e.line,
                    col: 1,
                    span_start: e.span_start,
                    span_end: e.span_end,
                    snippet: format!("dup_group={short} count={count} | {}", e.signature),
                });
            }
        }
    }
    sort_hits(&mut hits);
    hits
}

#[cfg(test)]
#[path = "agent_query_sem_tests.rs"]
mod tests;
