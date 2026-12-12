//! Production incremental multi-unit compilation session backed by
//! [`crate::dirty_cone::DirtyConeEngine`] (`R5-02b/dirty-cone`,
//! `design/05-02 §4.5`, `design/05-05 §5.1`–`§5.2`).
//!
//! Provides:
//! - Strictly `O(V + E)` iterative topological graph construction with
//!   lexicographic [`VersionRank`] precedence (forbidding cycles fail-closed);
//! - Glitch-free two-phase `O(|edits| + c log c)` dirty-cone wave invalidation
//!   with ZERO `O(N)` full-workspace scans on localized edits;
//! - Adapton / BSalaC early cutoff (`CutoffGranularity::ExportAddress` or
//!   `CutoffGranularity::InterfaceOnly`) halting downstream work in `O(1)`;
//! - Fail-closed `TraceOrderCert` / `VersionRank` consistency verification;
//! - Deterministic single-point RC teardown via [`IncrementalWorkspaceSession::close`]
//!   and non-panicking `Drop` (`live_objects() == 0`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::path::Path;

use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_rt::{ArenaPolicy, MemoError, MemoLimits, RtHeap};
use zed_syntax::SyntaxMode;
use zed_verify::TraceOrderCert;
use zed_zir::{VersionRank, ZirModule};

use crate::DriverError;
use crate::dirty_cone::{
    ConeNodeId, DirtyConeEngine, DirtyConeError, DirtyConeGraph, DirtyConeStats, WaveReport,
};
use crate::incremental_session_graph::{
    build_unit_cone_graph, combine_unit_wave_digest, evaluate_unit_source, hash_source_bytes,
    workspace_to_unit_inputs,
};
use crate::incremental_session_symbol::{PerSymbolState, commit_per_symbol_wave};
use crate::workspace_loader::{LoadedWorkspace, PackageConfig, load_workspace_from_file};

/// One unit registered in an [`IncrementalWorkspaceSession`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IncrementalUnitInput {
    /// Canonical dotted unit name (e.g. `"math.vec"`, `"app"`).
    pub name: String,
    /// Raw UTF-8 `.zed` source text for this unit.
    pub source: String,
    /// Direct upstream unit names this unit imports or depends on.
    pub deps: Vec<String>,
}

/// Early-cutoff equivalence granularity governing downstream dirty-cone propagation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum CutoffGranularity {
    /// Alpha-normalized full export surface (`compute_unit_export_address`):
    /// cuts off on comments, whitespace, reordering, alpha-renaming, and
    /// unreferenced `local` helpers while propagating semantic export body edits.
    #[default]
    ExportAddress,
    /// Exported signature/type interface fingerprint (`module_interface_fingerprint`):
    /// cuts off whenever public signatures, types, and visibility remain unchanged.
    InterfaceOnly,
    /// Per-symbol / per-query alpha-normalized export fingerprinting:
    /// records exact resolved outgoing `(target_unit, symbol_name, Namespace) -> DefFingerprint`
    /// queries per unit and cuts off downstream units whenever only unqueried exports change.
    PerSymbolQuery,
}

/// Configuration for [`IncrementalWorkspaceSession`].
#[derive(Clone, Copy, Debug)]
pub struct IncrementalSessionConfig {
    /// Surface syntax mode (`Legacy` or `DotAssign`).
    pub syntax_mode: SyntaxMode,
    /// Early-cutoff digest granularity.
    pub cutoff: CutoffGranularity,
    /// Resource limits enforced by the backing [`zed_rt::MemoArena`].
    pub memo_limits: MemoLimits,
    /// Storage teardown policy (`Standard` or `CryptoWipeOnDrop`).
    pub arena_policy: ArenaPolicy,
}

impl Default for IncrementalSessionConfig {
    fn default() -> Self {
        Self {
            syntax_mode: SyntaxMode::DotAssign,
            cutoff: CutoffGranularity::ExportAddress,
            memo_limits: MemoLimits::unbounded(),
            arena_policy: ArenaPolicy::Standard,
        }
    }
}

/// Cached per-unit syntax and content-address snapshot maintained by the session.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitCheckSnapshot {
    /// Canonical dotted unit name.
    pub name: String,
    /// Derived unit node ID inside the backing [`DirtyConeGraph`].
    pub node_id: ConeNodeId,
    /// Strict topological [`VersionRank`] assigned to this unit.
    pub rank: VersionRank,
    /// BLAKE3 digest of raw UTF-8 source text.
    pub source_digest: Digest,
    /// Alpha-normalized export address (`compute_unit_export_address`).
    pub export_digest: Digest,
    /// Exported signature/interface fingerprint digest (`module_interface_fingerprint`).
    pub interface_digest: Digest,
    /// Number of syntax errors observed on the most recent parse of this unit.
    pub syntax_errors: usize,
    /// Number of top-level declarations parsed in this unit.
    pub decl_count: usize,
    /// Cumulative evaluations of this unit across all waves.
    pub eval_count: u64,
    /// Most recent wave epoch in which this unit was evaluated.
    pub last_epoch: u64,
}

/// Summary returned by each wave committed in [`IncrementalWorkspaceSession`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IncrementalWaveSummary {
    /// Monotonic wave epoch committed.
    pub epoch: u64,
    /// Number of graph nodes entering the dirty cone in this wave.
    pub dirty_cone_size: usize,
    /// Names of units actually re-evaluated in ascending `(VersionRank, ConeNodeId)` order.
    pub evaluated_units: Vec<String>,
    /// Names of units (or source feeders) whose early-cutoff check matched (`Unchanged`).
    pub cutoff_units: Vec<String>,
    /// Names of sink/entry CALM barrier units fired in this wave.
    pub calm_barriers_fired: Vec<String>,
    /// Incremental workspace-wide syntax error count (`O(1)` maintained).
    pub total_syntax_errors: usize,
    /// Underlying [`DirtyConeEngine`] wave report.
    pub wave_report: WaveReport,
}

/// Stateful multi-unit incremental compilation session driving [`DirtyConeEngine`].
pub struct IncrementalWorkspaceSession {
    config: IncrementalSessionConfig,
    unit_names: Vec<String>,
    name_to_idx: FastHashMap<String, usize>,
    sources: Vec<String>,
    snapshots: Vec<UnitCheckSnapshot>,
    total_syntax_errors: usize,
    per_symbol: Option<PerSymbolState>,
    engine: DirtyConeEngine,
    heap: RtHeap,
    epoch: u64,
}

impl IncrementalWorkspaceSession {
    /// Builds a validated session from explicit unit specs and commits wave `1`.
    pub fn from_units(
        units: Vec<IncrementalUnitInput>,
        config: IncrementalSessionConfig,
    ) -> Result<(Self, IncrementalWaveSummary), DirtyConeError> {
        let per_symbol_inputs =
            (config.cutoff == CutoffGranularity::PerSymbolQuery).then(|| units.clone());
        let (unit_names, name_to_idx, sources, ranks, graph) = build_unit_cone_graph(units)?;
        let per_symbol = per_symbol_inputs
            .as_deref()
            .map(|u| PerSymbolState::new(u, &name_to_idx));
        let n = unit_names.len();
        let mut snapshots = Vec::with_capacity(n);
        for idx in 0..n {
            snapshots.push(UnitCheckSnapshot {
                name: unit_names[idx].clone(),
                node_id: ConeNodeId(u32::try_from(n + idx).unwrap_or(u32::MAX)),
                rank: ranks[idx],
                source_digest: Digest::ZERO,
                export_digest: Digest::ZERO,
                interface_digest: Digest::ZERO,
                syntax_errors: 0,
                decl_count: 0,
                eval_count: 0,
                last_epoch: 0,
            });
        }
        let engine = DirtyConeEngine::with_config(graph, config.memo_limits, config.arena_policy);
        let mut session = Self {
            config,
            unit_names,
            name_to_idx,
            sources,
            snapshots,
            total_syntax_errors: 0,
            per_symbol,
            engine,
            heap: RtHeap::new(),
            epoch: 0,
        };
        let initial_indices: Vec<usize> = (0..n).collect();
        let summary = session.commit_indices(&initial_indices)?;
        Ok((session, summary))
    }

    /// Loads a real multi-unit `.zed` workspace from disk and initializes a
    /// [`DirtyConeEngine`]-backed incremental session over its import DAG.
    pub fn from_workspace_file(
        entry_file: &Path,
        pkg_config: PackageConfig,
        session_config: IncrementalSessionConfig,
    ) -> Result<(Self, IncrementalWaveSummary, LoadedWorkspace), DriverError> {
        let ws = load_workspace_from_file(entry_file, &pkg_config)?;
        if ws.has_errors() {
            return Err(DriverError::CompileFailed {
                error_count: ws.diagnostics.error_count(),
                rendered: crate::diag_bridge::render_diagnostics(
                    ws.diagnostics.as_slice(),
                    &ws.sources,
                    crate::DiagFormat::Plain,
                ),
            });
        }
        let inputs = workspace_to_unit_inputs(&ws);
        let (session, summary) = match Self::from_units(inputs, session_config) {
            Ok(v) => v,
            Err(err) => return Err(DriverError::Runtime(err.to_string())),
        };
        Ok((session, summary, ws))
    }

    /// Applies one atomic batch of `(unit_name, new_source)` edits through
    /// [`DirtyConeEngine`] in `O(|edits| + c log c)` time with Adapton early cutoff.
    ///
    /// Unknown unit names or duplicate edit targets fail closed before mutating
    /// any stored source text or cached snapshot.
    pub fn apply_edits(
        &mut self,
        edits: &[(&str, &str)],
    ) -> Result<IncrementalWaveSummary, DirtyConeError> {
        let mut seen = BTreeSet::new();
        let mut resolved = Vec::with_capacity(edits.len());
        for &(name, new_src) in edits {
            let Some(&idx) = self.name_to_idx.get(name) else {
                return Err(DirtyConeError::EvalFailed {
                    id: ConeNodeId(u32::MAX),
                    detail: format!("unknown workspace unit `{name}`"),
                });
            };
            if !seen.insert(idx) {
                return Err(DirtyConeError::DuplicateDelta {
                    id: ConeNodeId(u32::try_from(idx).unwrap_or(u32::MAX)),
                });
            }
            resolved.push((idx, new_src));
        }
        let mut backups: Vec<(usize, String)> = Vec::with_capacity(resolved.len());
        let mut indices = Vec::with_capacity(resolved.len());
        for (idx, new_src) in resolved {
            let prev = std::mem::replace(&mut self.sources[idx], new_src.to_owned());
            backups.push((idx, prev));
            indices.push(idx);
        }
        match self.commit_indices(&indices) {
            Ok(summary) => Ok(summary),
            Err(err) => {
                for (idx, prev) in backups {
                    self.sources[idx] = prev;
                }
                Err(err)
            }
        }
    }

    /// Zero-allocation `O(V + E)` check verifying every edge in the workspace
    /// graph obeys strict lexicographic [`VersionRank`] precedence.
    #[must_use]
    pub fn verify_rank_consistency(&self) -> bool {
        self.engine.graph().verify_all_edge_ranks()
    }

    /// Returns cumulative [`DirtyConeStats`] from the backing engine.
    #[inline]
    #[must_use]
    pub const fn stats(&self) -> DirtyConeStats {
        self.engine.stats()
    }

    /// Returns the number of registered workspace units.
    #[inline]
    #[must_use]
    pub fn unit_count(&self) -> usize {
        self.unit_names.len()
    }

    /// Looks up the latest snapshot for `unit_name` in `O(1)`.
    #[must_use]
    pub fn snapshot(&self, unit_name: &str) -> Option<&UnitCheckSnapshot> {
        self.name_to_idx
            .get(unit_name)
            .and_then(|&idx| self.snapshots.get(idx))
    }

    /// Returns all unit snapshots in deterministic registration order.
    #[must_use]
    pub fn snapshots(&self) -> &[UnitCheckSnapshot] {
        &self.snapshots
    }

    /// Borrows recorded outgoing symbol queries for `unit_name` when running under
    /// [`CutoffGranularity::PerSymbolQuery`].
    #[must_use]
    pub fn unit_symbol_queries(&self, unit_name: &str) -> Option<&zed_resolve::UnitSymbolQueries> {
        let &idx = self.name_to_idx.get(unit_name)?;
        self.per_symbol.as_ref()?.unit_queries(idx)
    }

    /// Borrows per-export alpha-normalized fingerprints for `unit_name` when running under
    /// [`CutoffGranularity::PerSymbolQuery`].
    #[must_use]
    pub fn unit_export_fingerprints(
        &self,
        unit_name: &str,
    ) -> Option<&zed_resolve::UnitExportFingerprints> {
        let &idx = self.name_to_idx.get(unit_name)?;
        self.per_symbol.as_ref()?.unit_exports(idx)
    }

    /// Returns the count of live objects currently retained on the session heap.
    #[inline]
    #[must_use]
    pub fn live_heap_objects(&self) -> u64 {
        self.heap.live_objects()
    }

    /// Deterministic single-point teardown releasing all cached [`zed_rt::OwnedWord`]s
    /// from [`DirtyConeEngine`] (`live_heap_objects() == 0`).
    pub fn close(mut self) -> Result<usize, DirtyConeError> {
        self.engine.release_all(&mut self.heap)
    }

    fn commit_indices(
        &mut self,
        edited: &[usize],
    ) -> Result<IncrementalWaveSummary, DirtyConeError> {
        let next_epoch = self.epoch.saturating_add(1);
        let n = self.unit_names.len();
        let deltas = stage_delta_words(&mut self.heap, &self.sources, edited)?;
        let Self {
            config,
            unit_names,
            name_to_idx,
            sources,
            per_symbol,
            engine,
            heap,
            ..
        } = self;
        let (report, staged_evals) = if let Some(ps) = per_symbol.as_mut() {
            commit_per_symbol_wave(
                config.syntax_mode,
                unit_names,
                name_to_idx,
                sources,
                ps,
                engine,
                heap,
                next_epoch,
                deltas,
            )?
        } else {
            let mut evals = Vec::new();
            let rep = engine.commit_wave(heap, next_epoch, deltas, |node_id, preds, h| {
                let unit_idx = node_id.index().saturating_sub(n);
                let ev = evaluate_unit_source(
                    &unit_names[unit_idx],
                    &sources[unit_idx],
                    config.syntax_mode,
                    config.cutoff,
                );
                let combined = combine_unit_wave_digest(ev.cutoff_digest, preds, h)?;
                match h.alloc_bytes_owned(combined.as_bytes()) {
                    Ok(v) => {
                        evals.push((unit_idx, ev));
                        Ok(v)
                    }
                    Err(e) => Err(DirtyConeError::Memo(MemoError::Heap(e))),
                }
            })?;
            (rep, evals)
        };
        self.apply_staged_evals(next_epoch, staged_evals);
        Ok(self.build_wave_summary(n, report))
    }

    fn build_wave_summary(&self, n: usize, report: WaveReport) -> IncrementalWaveSummary {
        let map_name = |cid: ConeNodeId| -> String {
            let raw = cid.index();
            let u = if raw >= n { raw - n } else { raw };
            self.unit_names.get(u).cloned().unwrap_or_default()
        };
        IncrementalWaveSummary {
            epoch: report.epoch,
            dirty_cone_size: report.dirty_cone_size,
            evaluated_units: report
                .evaluated_nodes
                .iter()
                .copied()
                .map(map_name)
                .collect(),
            cutoff_units: report.cutoff_nodes.iter().copied().map(map_name).collect(),
            calm_barriers_fired: report
                .calm_barriers_fired
                .iter()
                .copied()
                .map(map_name)
                .collect(),
            total_syntax_errors: self.total_syntax_errors,
            wave_report: report,
        }
    }

    fn apply_staged_evals(
        &mut self,
        next_epoch: u64,
        staged_evals: Vec<(usize, crate::incremental_session_graph::EvaluatedUnit)>,
    ) {
        for (unit_idx, ev) in staged_evals {
            let snap = &mut self.snapshots[unit_idx];
            self.total_syntax_errors = self
                .total_syntax_errors
                .saturating_sub(snap.syntax_errors)
                .saturating_add(ev.syntax_errors);
            snap.source_digest = ev.source_digest;
            snap.export_digest = ev.export_digest;
            snap.interface_digest = ev.interface_digest;
            snap.syntax_errors = ev.syntax_errors;
            snap.decl_count = ev.decl_count;
            snap.eval_count = snap.eval_count.saturating_add(1);
            snap.last_epoch = next_epoch;
        }
        self.epoch = next_epoch;
    }
}

fn stage_delta_words(
    heap: &mut RtHeap,
    sources: &[String],
    edited: &[usize],
) -> Result<Vec<(ConeNodeId, zed_rt::OwnedWord)>, DirtyConeError> {
    let mut deltas = Vec::with_capacity(edited.len());
    for &idx in edited {
        let dig = hash_source_bytes(&sources[idx]);
        match heap.alloc_bytes_owned(dig.as_bytes()) {
            Ok(word) => deltas.push((ConeNodeId(u32::try_from(idx).unwrap_or(u32::MAX)), word)),
            Err(err) => {
                for (_, owned) in deltas {
                    let _ = heap.release(owned);
                }
                return Err(DirtyConeError::Memo(MemoError::Heap(err)));
            }
        }
    }
    Ok(deltas)
}

impl Drop for IncrementalWorkspaceSession {
    fn drop(&mut self) {
        let _ = self.engine.release_all(&mut self.heap);
    }
}

/// Fail-closed `TraceOrderCert` + `VersionRank` certification bridge building a
/// validated [`DirtyConeGraph`] directly from a compiled [`ZirModule`].
pub fn verify_certified_zir_cone(
    module: &ZirModule,
    cert: &TraceOrderCert,
    interner: &Interner,
) -> Result<DirtyConeGraph, DirtyConeError> {
    let graph = DirtyConeGraph::from_certified_zir(module, cert, interner)?;
    debug_assert!(graph.verify_all_edge_ranks());
    Ok(graph)
}

#[cfg(test)]
#[path = "incremental_session_tests.rs"]
mod tests;
