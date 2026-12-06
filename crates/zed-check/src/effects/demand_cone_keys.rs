//! Multi-access `#distinctKeys` arena (`DkSpan`) and exact causal-frontier
//! commutation checker backing [`super::demand_cone`] (`design/03-06 §6.6`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_syntax::ast::{AstArena, Expr, ExprId};

use super::demand_cone_state::{RegionState, SiteId};

/// `#distinctKeys` port access summary carried by an expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct DistinctKeyHit {
    pub(super) port_def: DefId,
    pub(super) is_write: bool,
    pub(super) const_key: Option<SymId>,
    pub(super) site: SiteId,
    pub(super) via_local: Option<u32>,
}

/// Compact `Copy` slice handle into [`RegionState::dk_hits`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct DkSpan {
    pub(super) start: u32,
    pub(super) len: u32,
}

impl DkSpan {
    pub(super) const EMPTY: Self = Self { start: 0, len: 0 };

    pub(super) const fn is_empty(self) -> bool {
        self.len == 0
    }
}

/// Operand entry recorded by [`DistinctKeyChecker`].
pub(super) type DistinctKeyEntry = (usize, ExprId, DistinctKeyHit);

/// Conflicting pair returned by [`DistinctKeyChecker`].
pub(super) type DistinctKeyConflict = (DistinctKeyEntry, DistinctKeyEntry);

/// Tracks `#distinctKeys` causal frontiers per port across unordered operands
/// to detect same-key, forked-branch, and dynamic-key write conflicts while
/// allowing reads and proved-distinct literal writes (`design/03-06 §6.6`).
#[derive(Default)]
pub(super) struct DistinctKeyChecker {
    by_port: FastHashMap<DefId, PortKeyTracker>,
}

#[derive(Default)]
struct PortKeyTracker {
    write_frontier: Vec<DistinctKeyEntry>,
    read_frontier: Vec<DistinctKeyEntry>,
    unknown_writes: Vec<DistinctKeyEntry>,
    unknown_reads: Vec<DistinctKeyEntry>,
    key_writes: FastHashMap<SymId, Vec<DistinctKeyEntry>>,
    key_reads: FastHashMap<SymId, Vec<DistinctKeyEntry>>,
}

impl DistinctKeyChecker {
    /// Checks all `#distinctKeys` hits of operand `op_idx` against prior
    /// operands, then inserts them into the per-port frontiers.
    pub(super) fn check_and_insert_slice(
        &mut self,
        op_idx: usize,
        op_eid: ExprId,
        hits: &[DistinctKeyHit],
        state: &RegionState,
    ) -> Option<DistinctKeyConflict> {
        for &hit in hits {
            if let Some(prev) = self.find_conflict(hit, state) {
                return Some((prev, (op_idx, op_eid, hit)));
            }
        }
        for &hit in hits {
            self.insert_hit((op_idx, op_eid, hit), state);
        }
        None
    }

    fn find_conflict(&self, hit: DistinctKeyHit, state: &RegionState) -> Option<DistinctKeyEntry> {
        let entry = self.by_port.get(&hit.port_def)?;
        if hit.is_write {
            if let Some(p) = first_unordered(&entry.unknown_writes, hit.site, state)
                .or_else(|| first_unordered(&entry.unknown_reads, hit.site, state))
            {
                return Some(p);
            }
            match hit.const_key {
                Some(k) => entry
                    .key_writes
                    .get(&k)
                    .and_then(|v| first_unordered(v, hit.site, state))
                    .or_else(|| {
                        entry
                            .key_reads
                            .get(&k)
                            .and_then(|v| first_unordered(v, hit.site, state))
                    }),
                None => first_unordered(&entry.write_frontier, hit.site, state)
                    .or_else(|| first_unordered(&entry.read_frontier, hit.site, state)),
            }
        } else {
            // Reads commute with reads on `#distinctKeys`; only conflict with writes.
            if let Some(p) = first_unordered(&entry.unknown_writes, hit.site, state) {
                return Some(p);
            }
            match hit.const_key {
                Some(k) => entry
                    .key_writes
                    .get(&k)
                    .and_then(|v| first_unordered(v, hit.site, state)),
                None => first_unordered(&entry.write_frontier, hit.site, state),
            }
        }
    }

    fn insert_hit(&mut self, item: DistinctKeyEntry, state: &RegionState) {
        let hit = item.2;
        let entry = self.by_port.entry(hit.port_def).or_default();
        if hit.is_write {
            push_frontier(&mut entry.write_frontier, item, state);
            match hit.const_key {
                Some(k) => push_frontier(entry.key_writes.entry(k).or_default(), item, state),
                None => push_frontier(&mut entry.unknown_writes, item, state),
            }
        } else {
            push_frontier(&mut entry.read_frontier, item, state);
            match hit.const_key {
                Some(k) => push_frontier(entry.key_reads.entry(k).or_default(), item, state),
                None => push_frontier(&mut entry.unknown_reads, item, state),
            }
        }
    }
}

fn first_unordered(
    frontier: &[DistinctKeyEntry],
    site: SiteId,
    state: &RegionState,
) -> Option<DistinctKeyEntry> {
    frontier
        .iter()
        .copied()
        .find(|e| !ordered_pair(state, e.2.site, site))
}

fn push_frontier(
    frontier: &mut Vec<DistinctKeyEntry>,
    item: DistinctKeyEntry,
    state: &RegionState,
) {
    let site = item.2.site;
    if frontier.iter().any(|e| state.is_ancestor(site, e.2.site)) {
        return;
    }
    frontier.retain(|e| !state.is_ancestor(e.2.site, site));
    frontier.push(item);
}

fn ordered_pair(state: &RegionState, a: SiteId, b: SiteId) -> bool {
    state.is_ancestor(a, b) || state.is_ancestor(b, a)
}

/// Extracts a statically constant key literal symbol from a key argument expression.
pub(super) fn extract_const_key_sym(ast: &AstArena, eid: ExprId) -> Option<SymId> {
    match ast.expr(eid) {
        Some(Expr::String(s) | Expr::Int(s) | Expr::Atom(s)) => Some(*s),
        _ => None,
    }
}
