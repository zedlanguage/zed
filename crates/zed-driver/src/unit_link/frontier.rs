//! Unit-local linker work on resolved import frontiers.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_resolve::{DefId, UnitId};
use zed_stage::interleave::ParallelConeRunner;

use super::*;
use crate::HeartbeatConeRunner;

#[derive(Default)]
pub(super) struct LocalEdits {
    pub(super) declarations: Vec<(usize, usize, String)>,
    pub(super) types: Vec<(usize, usize, String)>,
    pub(super) erased: Vec<(usize, usize)>,
}

pub(super) fn prepare(
    ws: &LoadedWorkspace,
    ctx: &LinkCtx<'_>,
    reachable: Option<&BTreeSet<DefId>>,
    workers: usize,
) -> (Vec<LocalEdits>, usize) {
    let mut levels = vec![0; ws.graph.len()];
    let mut batches: Vec<Vec<UnitId>> = Vec::new();
    for &uid in &ws.compile_order {
        let depth = ws
            .graph
            .unit(uid)
            .into_iter()
            .flat_map(|u| &u.imports)
            .filter_map(|i| ws.graph.lookup_path(&i.path))
            .map(|dep| levels[dep.index()] + 1)
            .max()
            .unwrap_or(0);
        levels[uid.index()] = depth;
        batches.resize_with(batches.len().max(depth + 1), Vec::new);
        batches[depth].push(uid);
    }
    let width = batches.iter().map(Vec::len).max().unwrap_or(1);
    let runner = (width > 1 && workers > 1)
        .then(|| HeartbeatConeRunner::new(workers.min(width).min(256)).ok())
        .flatten();
    let mut out: Vec<_> = (0..ws.graph.len()).map(|_| LocalEdits::default()).collect();
    let prepare = |&uid: &UnitId| local_edits(ws, uid, ctx, reachable);
    let mut submitted = 0;
    for batch in batches {
        if let Some(runner) = &runner
            && batch.len() > 1
        {
            submitted += batch.len();
            for (uid, edits) in batch.iter().zip(runner.run_batch(&batch, &prepare)) {
                out[uid.index()] = edits;
            }
        } else {
            for uid in batch {
                out[uid.index()] = prepare(&uid);
            }
        }
    }
    (out, submitted)
}

fn local_edits(
    ws: &LoadedWorkspace,
    uid: UnitId,
    ctx: &LinkCtx<'_>,
    reachable: Option<&BTreeSet<DefId>>,
) -> LocalEdits {
    let mut edit = LocalEdits::default();
    let (Some(unit), Some(ures)) = (ws.units.get(uid.index()), ctx.resolved.units.get(uid)) else {
        return edit;
    };
    let is_entry = uid == ws.entry_unit;
    if !is_entry {
        edit.erased = compute_erased_decl_spans(unit, ures, reachable);
    }
    let arena = &unit.parsed.arena;
    collect_import_erasure_edits(
        &unit.source,
        arena,
        &unit.parsed.top_decls,
        &mut edit.declarations,
    );
    let mut cache = MethodRecvCache::default();
    for &did in &unit.parsed.top_decls {
        if arena
            .decl_span(did)
            .is_some_and(|sp| span_in_erased(&edit.erased, sp.start.as_usize(), sp.end.as_usize()))
        {
            continue;
        }
        collect_decl_edits_cached(
            unit,
            did,
            is_entry,
            (ures, ctx),
            &mut cache,
            &mut edit.declarations,
        );
    }
    collect_type_and_pat_edits(&unit.source, arena, ures, ctx, &mut edit.types);
    edit
}
