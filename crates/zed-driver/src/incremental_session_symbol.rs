//! Per-symbol / per-query incremental early cutoff state and wave executor for
//! [`crate::incremental_session::IncrementalWorkspaceSession`]
//! (`CutoffGranularity::PerSymbolQuery`, `R9-02c/scope-graph-resolver`).
//!
//! Maintains:
//! - Per-unit alpha-normalized [`UnitExportFingerprints`] and [`ExportSummary`] tables;
//! - Per-unit exact outgoing [`UnitSymbolQueries`] (`(target_unit, symbol_name, Namespace) -> DefFingerprint`);
//! - Reverse subscriber map `(upstream_unit_idx, symbol_name, Namespace) -> BTreeSet<usize>`
//!   delivering `O(|changed_exports| + |affected_subscribers|)` (`O(1)` in workspace
//!   size `N`) cutoff when editing unqueried exports.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_hash::{Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_resolve::{
    DefInfo, DefKind, ExportSummary, LexicalEnv, Namespace, PreludeConfig, UnitExportFingerprints,
    UnitGraph, UnitId, UnitSymbolQueries, Visibility, compute_closed_export_summaries,
    compute_unit_export_address, extract_all_imports_from_ast, extract_unit_symbol_queries,
    resolve_unit_in_env,
};
use zed_span::{FileId, Span};
use zed_syntax::{SyntaxMode, parse_module_with_mode};

use crate::dirty_cone::{ConeNodeId, DirtyConeEngine, DirtyConeError, WaveReport};
use crate::incremental_session::IncrementalUnitInput;
use crate::incremental_session_graph::{
    EvaluatedUnit, combine_unit_wave_digest, hash_source_bytes,
};

pub(crate) struct PerSymbolState {
    deps_by_unit: Vec<Vec<usize>>,
    has_dependents: Vec<bool>,
    initialized: Vec<bool>,
    unit_exports: Vec<UnitExportFingerprints>,
    unit_summaries: Vec<Vec<ExportSummary>>,
    unit_queries: Vec<UnitSymbolQueries>,
    subscribers: FastHashMap<(usize, String, Namespace), BTreeSet<usize>>,
}

struct StagedSymbolEval {
    eval: EvaluatedUnit,
    summaries: Vec<ExportSummary>,
    fingerprints: UnitExportFingerprints,
    queries: UnitSymbolQueries,
}

impl PerSymbolState {
    pub(crate) fn new(
        units: &[IncrementalUnitInput],
        name_to_idx: &FastHashMap<String, usize>,
    ) -> Self {
        let n = units.len();
        let mut deps_by_unit = vec![Vec::new(); n];
        let mut has_dependents = vec![false; n];
        for (dst, u) in units.iter().enumerate() {
            let mut uniq = BTreeSet::new();
            for dep in &u.deps {
                if let Some(&src) = name_to_idx.get(dep)
                    && src != dst
                    && uniq.insert(src)
                {
                    deps_by_unit[dst].push(src);
                    has_dependents[src] = true;
                }
            }
        }
        Self {
            deps_by_unit,
            has_dependents,
            initialized: vec![false; n],
            unit_exports: vec![UnitExportFingerprints::default(); n],
            unit_summaries: vec![Vec::new(); n],
            unit_queries: vec![UnitSymbolQueries::default(); n],
            subscribers: FastHashMap::default(),
        }
    }

    pub(crate) fn unit_queries(&self, idx: usize) -> Option<&UnitSymbolQueries> {
        self.unit_queries.get(idx)
    }

    pub(crate) fn unit_exports(&self, idx: usize) -> Option<&UnitExportFingerprints> {
        self.unit_exports.get(idx)
    }

    fn apply_staged(
        &mut self,
        name_to_idx: &FastHashMap<String, usize>,
        staged: FastHashMap<usize, StagedSymbolEval>,
    ) -> Vec<(usize, EvaluatedUnit)> {
        let mut out = Vec::with_capacity(staged.len());
        for (unit_idx, st) in staged {
            self.unsubscribe_unit(unit_idx, name_to_idx);
            self.subscribe_unit(unit_idx, &st.queries, name_to_idx);
            self.initialized[unit_idx] = true;
            self.unit_exports[unit_idx] = st.fingerprints;
            self.unit_summaries[unit_idx] = st.summaries;
            self.unit_queries[unit_idx] = st.queries;
            out.push((unit_idx, st.eval));
        }
        out
    }

    fn unsubscribe_unit(&mut self, unit_idx: usize, name_to_idx: &FastHashMap<String, usize>) {
        for entry in self.unit_queries[unit_idx].entries() {
            let Some(&up_idx) = name_to_idx.get(&entry.key.target_unit) else {
                continue;
            };
            let key = (up_idx, entry.key.symbol_name.clone(), entry.key.namespace);
            let remove_slot = if let Some(set) = self.subscribers.get_mut(&key) {
                set.remove(&unit_idx);
                set.is_empty()
            } else {
                false
            };
            if remove_slot {
                self.subscribers.remove(&key);
            }
        }
    }

    fn subscribe_unit(
        &mut self,
        unit_idx: usize,
        queries: &UnitSymbolQueries,
        name_to_idx: &FastHashMap<String, usize>,
    ) {
        for entry in queries.entries() {
            let Some(&up_idx) = name_to_idx.get(&entry.key.target_unit) else {
                continue;
            };
            let key = (up_idx, entry.key.symbol_name.clone(), entry.key.namespace);
            self.subscribers.entry(key).or_default().insert(unit_idx);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "borrows disjoint session fields for atomic two-phase per-symbol wave commit"
)]
pub(crate) fn commit_per_symbol_wave(
    syntax_mode: SyntaxMode,
    unit_names: &[String],
    name_to_idx: &FastHashMap<String, usize>,
    sources: &[String],
    per_symbol: &mut PerSymbolState,
    engine: &mut DirtyConeEngine,
    heap: &mut zed_rt::RtHeap,
    next_epoch: u64,
    deltas: Vec<(ConeNodeId, zed_rt::OwnedWord)>,
) -> Result<(WaveReport, Vec<(usize, EvaluatedUnit)>), DirtyConeError> {
    let n = unit_names.len();
    let mut staged: FastHashMap<usize, StagedSymbolEval> = FastHashMap::default();
    let mut staged_exports: FastHashMap<usize, UnitExportFingerprints> = FastHashMap::default();
    let mut staged_summaries: FastHashMap<usize, Vec<ExportSummary>> = FastHashMap::default();

    let report = engine.commit_wave_selective(
        heap,
        next_epoch,
        deltas,
        |node_id, preds, h, out_succs| {
            let unit_idx = node_id.index().saturating_sub(n);
            let st = evaluate_unit_per_symbol(
                unit_idx,
                unit_names,
                name_to_idx,
                sources,
                syntax_mode,
                per_symbol,
                &staged_exports,
                &staged_summaries,
            );
            let combined = combine_unit_wave_digest(st.eval.cutoff_digest, preds, h)?;
            match h.alloc_bytes_owned(combined.as_bytes()) {
                Ok(word) => {
                    let all_cut_off = select_symbol_subscribers(
                        unit_idx,
                        n,
                        per_symbol,
                        &st.fingerprints,
                        out_succs,
                    );
                    staged_exports.insert(unit_idx, st.fingerprints.clone());
                    staged_summaries.insert(unit_idx, st.summaries.clone());
                    staged.insert(unit_idx, st);
                    Ok((word, all_cut_off))
                }
                Err(e) => Err(DirtyConeError::Memo(zed_rt::MemoError::Heap(e))),
            }
        },
    )?;

    let applied = per_symbol.apply_staged(name_to_idx, staged);
    Ok((report, applied))
}

fn select_symbol_subscribers(
    unit_idx: usize,
    n: usize,
    per_symbol: &PerSymbolState,
    new_fp: &UnitExportFingerprints,
    out_succs: &mut Vec<ConeNodeId>,
) -> bool {
    if !per_symbol
        .has_dependents
        .get(unit_idx)
        .copied()
        .unwrap_or(false)
        || !per_symbol
            .initialized
            .get(unit_idx)
            .copied()
            .unwrap_or(false)
    {
        return false;
    }
    let old_fp = &per_symbol.unit_exports[unit_idx];
    let changed = old_fp.diff_changed(new_fp);
    let mut affected = BTreeSet::new();
    for (sym, ns) in changed {
        if let Some(subs) = per_symbol.subscribers.get(&(unit_idx, sym, ns)) {
            for &sub in subs {
                affected.insert(sub);
            }
        }
    }
    for sub in affected {
        out_succs.push(ConeNodeId(u32::try_from(n + sub).unwrap_or(u32::MAX)));
    }
    out_succs.is_empty()
}

#[expect(
    clippy::too_many_arguments,
    reason = "evaluates one unit against staged/committed upstream export tables without re-parsing upstream"
)]
fn evaluate_unit_per_symbol(
    unit_idx: usize,
    unit_names: &[String],
    name_to_idx: &FastHashMap<String, usize>,
    sources: &[String],
    mode: SyntaxMode,
    per_symbol: &PerSymbolState,
    staged_exports: &FastHashMap<usize, UnitExportFingerprints>,
    staged_summaries: &FastHashMap<usize, Vec<ExportSummary>>,
) -> StagedSymbolEval {
    let source = &sources[unit_idx];
    let source_digest = hash_source_bytes(source);
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), source, &mut interner, mode);
    let summaries = compute_closed_export_summaries(&parsed.arena, &parsed.top_decls, &interner);
    let export_digest = compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner);
    let raw_fp = UnitExportFingerprints::from_summaries(&summaries);

    let deps = &per_symbol.deps_by_unit[unit_idx];
    let (queries, fingerprints) = if deps.is_empty() {
        (UnitSymbolQueries::default(), raw_fp)
    } else {
        resolve_unit_queries(
            unit_idx,
            &parsed.arena,
            &parsed.top_decls,
            &mut interner,
            unit_names,
            name_to_idx,
            deps,
            per_symbol,
            staged_exports,
            staged_summaries,
            raw_fp,
        )
    };

    let cutoff_digest = if queries.is_empty() {
        export_digest
    } else {
        let mut h = Hasher::new(Domain::Module);
        h.write_tag(0xD4);
        h.write_digest(export_digest);
        h.write_digest(queries.digest());
        h.finish()
    };

    StagedSymbolEval {
        eval: EvaluatedUnit {
            source_digest,
            export_digest,
            interface_digest: export_digest,
            cutoff_digest,
            syntax_errors: parsed.errors.len(),
            decl_count: parsed.top_decls.len(),
        },
        summaries,
        fingerprints,
        queries,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "resolves one unit against cached upstream summaries and extracts exact outgoing queries"
)]
fn resolve_unit_queries(
    unit_idx: usize,
    arena: &zed_syntax::ast::AstArena,
    top_decls: &[zed_syntax::ast::DeclId],
    interner: &mut Interner,
    unit_names: &[String],
    name_to_idx: &FastHashMap<String, usize>,
    deps: &[usize],
    per_symbol: &PerSymbolState,
    staged_exports: &FastHashMap<usize, UnitExportFingerprints>,
    staged_summaries: &FastHashMap<usize, Vec<ExportSummary>>,
    raw_fp: UnitExportFingerprints,
) -> (UnitSymbolQueries, UnitExportFingerprints) {
    let prelude = PreludeConfig::standard(interner);
    let mut env = LexicalEnv::with_prelude(&prelude);
    let mut graph = UnitGraph::new();
    let mut uid_to_name: FastHashMap<UnitId, String> = FastHashMap::default();
    let explicit_imports = collect_explicit_import_paths(arena, top_decls, interner);

    let mut wildcard_uids = Vec::new();
    let mut wildcard_names = Vec::new();
    for &dep_idx in deps {
        let dep_name = &unit_names[dep_idx];
        let segs: Vec<SymId> = dep_name.split('.').map(|s| interner.intern(s)).collect();
        let dep_uid = graph.add_unit(segs);
        uid_to_name.insert(dep_uid, dep_name.clone());
        let dep_sums = staged_summaries
            .get(&dep_idx)
            .map(Vec::as_slice)
            .unwrap_or_else(|| per_symbol.unit_summaries[dep_idx].as_slice());
        seed_upstream_unit_exports(dep_uid, dep_sums, interner, &mut env, &mut graph);
        if !explicit_imports.contains(dep_name) {
            wildcard_uids.push(dep_uid);
            wildcard_names.push(dep_name.clone());
        }
    }

    let cur_segs: Vec<SymId> = unit_names[unit_idx]
        .split('.')
        .map(|s| interner.intern(s))
        .collect();
    let cur_uid = graph.add_unit(cur_segs);
    uid_to_name.insert(cur_uid, unit_names[unit_idx].clone());
    let resolved = resolve_unit_in_env(
        zed_resolve::WorkspaceUnitInput {
            unit: cur_uid,
            arena,
            top_decls,
        },
        interner,
        &prelude,
        &graph,
        &wildcard_uids,
        env,
    );

    let queries = extract_unit_symbol_queries(
        arena,
        top_decls,
        &resolved,
        interner,
        &uid_to_name,
        &wildcard_names,
        |uname| {
            let &idx = name_to_idx.get(uname)?;
            staged_exports
                .get(&idx)
                .or_else(|| per_symbol.unit_exports.get(idx))
        },
    );
    let salted_fp = if queries.is_empty() {
        raw_fp
    } else {
        raw_fp.with_dependency_salt(queries.digest())
    };
    (queries, salted_fp)
}

fn collect_explicit_import_paths(
    arena: &zed_syntax::ast::AstArena,
    top_decls: &[zed_syntax::ast::DeclId],
    interner: &Interner,
) -> BTreeSet<String> {
    extract_all_imports_from_ast(arena, top_decls)
        .into_iter()
        .map(|spec| {
            spec.path
                .iter()
                .map(|&s| interner.resolve_or_empty(s))
                .collect::<Vec<_>>()
                .join(".")
        })
        .collect()
}

fn seed_upstream_unit_exports(
    dep_uid: UnitId,
    summaries: &[ExportSummary],
    interner: &mut Interner,
    env: &mut LexicalEnv,
    graph: &mut UnitGraph,
) {
    let Some(info) = graph.unit_mut(dep_uid) else {
        return;
    };
    for sum in summaries {
        let sym = interner.intern(&sum.name);
        let kind = match sum.kind {
            "func" => DefKind::Func,
            "method" => DefKind::Method { receiver: sym },
            "struct" => DefKind::Struct,
            "type" | "interface" => DefKind::Type,
            _ => DefKind::Value,
        };
        let def_id = env.defs.push(DefInfo {
            name: sym,
            kind,
            visibility: Visibility::Public,
            unit: dep_uid,
            scope: zed_resolve::ScopeId(0),
            span: Span::synthetic(),
            is_top: true,
        });
        match sum.kind {
            "func" => info.exports.add_public_func(sym, def_id),
            "method" => info.exports.add_public_method(sym, def_id),
            "struct" | "type" | "interface" => info.exports.add_public_type(sym, def_id),
            _ => info.exports.add_public_value(sym, def_id),
        }
    }
}
