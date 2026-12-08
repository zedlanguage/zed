//! Rollback-trail sparse write-state environment (`WriteEnv`) giving
//! `O(|branch_writes|)` branch joins without cloning the full [`WriteMap`]
//! (`design/03-05b §3.2, §3.4`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::StmtId;

use super::lattice::{
    ConflictCause, ConflictWitness, WriteMap, WriteState, join_two_states, next_write_state,
};

/// Delta entry slice capturing only variables modified along one branch arm.
pub(super) type WriteDelta = Vec<(SymId, WriteState)>;

/// Mutable sparse write-state environment with an `O(|branch_writes|)` rollback trail
/// so branching joins (`if`/`match`/`else`/`&&`/`||`) never clone the full [`WriteMap`].
pub(super) struct WriteEnv {
    map: WriteMap,
    trail: Vec<(SymId, Option<WriteState>)>,
    track_depth: u32,
    reachable: bool,
}

impl WriteEnv {
    /// Creates an initially reachable empty write environment.
    #[must_use]
    pub(super) fn new() -> Self {
        Self {
            map: WriteMap::default(),
            trail: Vec::new(),
            track_depth: 0,
            reachable: true,
        }
    }

    #[inline]
    #[must_use]
    pub(super) const fn is_reachable(&self) -> bool {
        self.reachable
    }

    #[inline]
    pub(super) const fn set_reachable(&mut self, reachable: bool) {
        self.reachable = reachable;
    }

    #[inline]
    pub(super) const fn terminate(&mut self) {
        self.reachable = false;
    }

    #[inline]
    #[must_use]
    pub(super) fn contains_key(&self, var: SymId) -> bool {
        self.reachable && self.map.contains_key(&var)
    }

    #[inline]
    fn set(&mut self, var: SymId, next: WriteState) {
        let prev = self.map.insert(var, next);
        if self.track_depth > 0 {
            self.trail.push((var, prev));
        }
    }

    /// Records one reachable write to `var` at `(span, stmt)` via saturated addition.
    pub(super) fn record_write(
        &mut self,
        var: SymId,
        span: Span,
        stmt: Option<StmtId>,
        cause_if_conflict: ConflictCause,
    ) -> Option<ConflictWitness> {
        if !self.reachable {
            return None;
        }
        let (next, witness) = next_write_state(
            self.map.get(&var).copied(),
            var,
            span,
            stmt,
            cause_if_conflict,
        )?;
        self.set(var, next);
        witness
    }

    /// Transitions `var` into a multi-trip inner-loop [`WriteState::Conflict`].
    pub(super) fn record_multi_trip_conflict(
        &mut self,
        var: SymId,
        write_sp: Span,
        inner_loop_span: Span,
    ) -> Option<ConflictWitness> {
        if !self.reachable {
            return None;
        }
        let first = match self.map.get(&var).copied() {
            Some(WriteState::Conflict { .. }) => return None,
            Some(WriteState::WrittenOnce { first, .. }) => first,
            None => write_sp,
        };
        let cause = ConflictCause::InnerLoopMultiTrip(inner_loop_span);
        self.set(
            var,
            WriteState::Conflict {
                first,
                second: write_sp,
                cause,
            },
        );
        Some(ConflictWitness {
            var,
            first,
            second: write_sp,
            first_stmt: None,
            second_stmt: None,
            branch_if_span: None,
            cause,
        })
    }

    /// Opens a branch rollback scope, returning the trail mark.
    pub(super) fn begin_branch(&mut self) -> usize {
        self.track_depth += 1;
        self.trail.len()
    }

    /// Applies an extracted delta onto the current map (recording on the trail if active).
    pub(super) fn apply_delta(&mut self, delta: &[(SymId, WriteState)]) {
        for &(k, st) in delta {
            self.set(k, st);
        }
    }

    /// Captures the unique variables written since `mark` without rolling back `map`.
    #[must_use]
    pub(super) fn snapshot_delta_since(&self, mark: usize) -> Option<WriteDelta> {
        if !self.reachable {
            return None;
        }
        let slice = self.trail.get(mark..).unwrap_or(&[]);
        if slice.is_empty() {
            return Some(Vec::new());
        }
        let mut seen: FastHashMap<SymId, WriteState> =
            FastHashMap::with_capacity_and_hasher(slice.len(), Default::default());
        for &(k, _) in slice {
            if let Some(&v) = self.map.get(&k) {
                seen.entry(k).or_insert(v);
            }
        }
        Some(seen.into_iter().collect())
    }

    /// Extracts the current arm's written delta and rolls `map` back to `mark`.
    pub(super) fn rollback_arm(&mut self, mark: usize) -> Option<WriteDelta> {
        if !self.reachable {
            while self.trail.len() > mark {
                if let Some((k, prev)) = self.trail.pop() {
                    restore_entry(&mut self.map, k, prev);
                }
            }
            return None;
        }
        let touched = self.trail.len().saturating_sub(mark);
        if touched == 0 {
            return Some(Vec::new());
        }
        if touched == 1
            && let Some((k, prev)) = self.trail.pop()
        {
            let cur_val = self.map.get(&k).copied();
            restore_entry(&mut self.map, k, prev);
            return Some(cur_val.map_or_else(Vec::new, |v| vec![(k, v)]));
        }
        let mut seen: FastHashMap<SymId, WriteState> =
            FastHashMap::with_capacity_and_hasher(touched, Default::default());
        while self.trail.len() > mark {
            if let Some((k, prev)) = self.trail.pop() {
                if let Some(&cur_v) = self.map.get(&k) {
                    seen.entry(k).or_insert(cur_v);
                }
                restore_entry(&mut self.map, k, prev);
            }
        }
        Some(seen.into_iter().collect())
    }

    /// Joins `deltas` (relative to the restored pre-branch `map`) in `O(sum |delta|)`.
    pub(super) fn finish_branch_join(
        &mut self,
        deltas: Vec<Option<WriteDelta>>,
        one_armed_if: Option<Span>,
    ) {
        self.track_depth = self.track_depth.saturating_sub(1);
        let live: Vec<WriteDelta> = deltas.into_iter().flatten().collect();
        if live.is_empty() {
            self.reachable = false;
            return;
        }
        self.reachable = true;
        if live.len() == 1 {
            self.apply_delta(&live[0]);
            return;
        }
        if live.len() == 2 && live[0].len() + live[1].len() <= 1 {
            if let Some(&(k, st)) = live[0].first().or_else(|| live[1].first()) {
                let joined = join_two_states(st, self.map.get(&k).copied(), one_armed_if);
                self.set(k, joined);
            }
            return;
        }
        let mut touched: FastHashMap<SymId, (WriteState, usize)> = FastHashMap::default();
        for arm in &live {
            for &(k, st) in arm {
                touched
                    .entry(k)
                    .and_modify(|(acc, cnt)| {
                        *acc = join_two_states(*acc, Some(st), one_armed_if);
                        *cnt += 1;
                    })
                    .or_insert((st, 1));
            }
        }
        let total = live.len();
        for (k, (mut acc, cnt)) in touched {
            if cnt < total {
                acc = join_two_states(acc, self.map.get(&k).copied(), one_armed_if);
            }
            self.set(k, acc);
        }
    }

    /// Joins two deltas relative to the current base `map` (used for `match` guard fallthrough).
    #[must_use]
    pub(super) fn join_delta_pair(
        &self,
        left: &[(SymId, WriteState)],
        right: &[(SymId, WriteState)],
    ) -> WriteDelta {
        let mut out: FastHashMap<SymId, (WriteState, bool)> =
            FastHashMap::with_capacity_and_hasher(left.len() + right.len(), Default::default());
        for &(k, st) in left {
            out.insert(k, (st, false));
        }
        for &(k, st) in right {
            out.entry(k)
                .and_modify(|(acc, both)| {
                    *acc = join_two_states(*acc, Some(st), None);
                    *both = true;
                })
                .or_insert((st, false));
        }
        out.into_iter()
            .map(|(k, (acc, both))| {
                let merged = if both {
                    acc
                } else {
                    join_two_states(acc, self.map.get(&k).copied(), None)
                };
                (k, merged)
            })
            .collect()
    }
}

#[inline]
fn restore_entry(map: &mut WriteMap, key: SymId, prev: Option<WriteState>) {
    match prev {
        Some(st) => {
            map.insert(key, st);
        }
        None => {
            map.remove(&key);
        }
    }
}
