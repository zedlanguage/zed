//! Query execution engine for [`SpellingIndex`].
//!
//! Probes AVL-ordered buckets in exact -> one-edit -> folded precedence with:
//! - duplicate-character deletion and adjacent-swap probe coalescing (`O(L)`
//!   on repeated-letter queries),
//! - query-local `SeenSyms` verification deduplication,
//! - lexicographic AVL early-stop once top-`m` cannot improve at distance `1`,
//! - `min_sym..=max_sym` range pruning and single-pass direct scan when a
//!   `visible` scope filter is smaller than candidate buckets.

use std::cmp::Ordering;

use crate::interner::StringInterner;
use crate::rolling::{PrefixHash, hash_folded, matches_folded, osa_distance_le_one};
use crate::spelling::buckets::SpellingKey;
use crate::spelling::rank::{SeenSyms, TopMatches};
use crate::spelling::{MatchKind, SpellingIndex, Suggestion};
use crate::sym_set::SymSet;

pub(crate) struct QueryCtx<'a> {
    pub(crate) interner: &'a StringInterner,
    pub(crate) query: &'a str,
    pub(crate) visible: Option<&'a SymSet>,
    pub(crate) include_exact: bool,
}

struct QueryState {
    seen_edit: SeenSyms,
    matched: SeenSyms,
    top: TopMatches,
}

impl QueryState {
    fn new(max_results: usize) -> Self {
        Self {
            seen_edit: SeenSyms::new(),
            matched: SeenSyms::new(),
            top: TopMatches::new(max_results),
        }
    }
}

impl SpellingIndex {
    pub(crate) fn collect_matches(&self, ctx: &QueryCtx<'_>, max_results: usize) -> TopMatches {
        let ph = PrefixHash::new(ctx.query);
        let len = u32::try_from(ph.char_len()).unwrap_or(u32::MAX);
        let mut state = QueryState::new(max_results);

        if ctx.include_exact {
            self.probe_exact_bucket(SpellingKey::exact(len, ph.full_hash()), ctx, &mut state);
            if state.top.is_exact_saturated() {
                return state.top;
            }
        }

        if let Some(vis) = ctx.visible {
            let est = self.estimate_visible_candidates(&ph, len, ctx.query, vis);
            if est == 0 {
                return state.top;
            }
            if vis.len() <= est {
                self.scan_visible_direct(ctx, vis, &mut state);
                return state.top;
            }
        }

        self.probe_edit_bucket(SpellingKey::del(len, ph.full_hash()), ctx, &mut state);

        let del_len = len.saturating_sub(1);
        for i in 0..ph.char_len() {
            let h_del = ph.delete_at(i);
            let pos = u32::try_from(i).unwrap_or(u32::MAX);
            if i == 0 || ph.char_val_at(i) != ph.char_val_at(i - 1) {
                self.probe_edit_bucket(SpellingKey::exact(del_len, h_del), ctx, &mut state);
            }
            self.probe_edit_bucket(SpellingKey::del_at(len, pos, h_del), ctx, &mut state);
        }

        for i in 0..ph.char_len().saturating_sub(1) {
            if ph.char_val_at(i) != ph.char_val_at(i + 1) {
                let swap_key = SpellingKey::exact(len, ph.swap_adjacent(i));
                self.probe_edit_bucket(swap_key, ctx, &mut state);
            }
        }

        if !ctx.query.is_empty() {
            let (folded_len, folded_hash) = hash_folded(ctx.query);
            self.probe_folded_bucket(
                SpellingKey::folded(folded_len, folded_hash),
                ctx,
                &mut state,
            );
        }

        state.top
    }

    fn probe_exact_bucket(&self, key: SpellingKey, ctx: &QueryCtx<'_>, state: &mut QueryState) {
        let Some((head, iter)) = self.buckets.lookup(key) else {
            return;
        };
        if ctx
            .visible
            .is_some_and(|vis| !vis.has_any_in_range(head.min_sym, head.max_sym))
        {
            return;
        }
        for sym in iter {
            let Some(cand) = ctx.interner.resolve(sym) else {
                continue;
            };
            match cand.cmp(ctx.query) {
                Ordering::Less => continue,
                Ordering::Greater => break,
                Ordering::Equal => {
                    if ctx.visible.is_some_and(|vis| !vis.contains(sym)) {
                        continue;
                    }
                    let _ = state.seen_edit.insert(sym);
                    if state.matched.insert(sym) {
                        state.top.push(
                            ctx.interner,
                            Suggestion {
                                sym,
                                distance: 0,
                                kind: MatchKind::Exact,
                            },
                        );
                    }
                    if state.top.is_exact_saturated() {
                        break;
                    }
                }
            }
        }
    }

    fn probe_edit_bucket(&self, key: SpellingKey, ctx: &QueryCtx<'_>, state: &mut QueryState) {
        let Some((head, iter)) = self.buckets.lookup(key) else {
            return;
        };
        if ctx
            .visible
            .is_some_and(|vis| !vis.has_any_in_range(head.min_sym, head.max_sym))
        {
            return;
        }
        for sym in iter {
            let Some(cand) = ctx.interner.resolve(sym) else {
                continue;
            };
            if state.top.cannot_improve_dist1(ctx.interner, cand, sym) {
                break;
            }
            if ctx.visible.is_some_and(|vis| !vis.contains(sym)) {
                continue;
            }
            if !state.seen_edit.insert(sym) {
                continue;
            }
            let Some(dist) = osa_distance_le_one(ctx.query, cand) else {
                continue;
            };
            if dist == 0 {
                continue;
            }
            if state.matched.insert(sym) {
                state.top.push(
                    ctx.interner,
                    Suggestion {
                        sym,
                        distance: 1,
                        kind: MatchKind::OneEdit,
                    },
                );
            }
        }
    }

    fn probe_folded_bucket(&self, key: SpellingKey, ctx: &QueryCtx<'_>, state: &mut QueryState) {
        let Some((head, iter)) = self.buckets.lookup(key) else {
            return;
        };
        if ctx
            .visible
            .is_some_and(|vis| !vis.has_any_in_range(head.min_sym, head.max_sym))
        {
            return;
        }
        for sym in iter {
            let Some(cand) = ctx.interner.resolve(sym) else {
                continue;
            };
            if state.top.cannot_improve_dist1(ctx.interner, cand, sym) {
                break;
            }
            if ctx.visible.is_some_and(|vis| !vis.contains(sym)) {
                continue;
            }
            if cand == ctx.query || state.matched.contains(sym) {
                continue;
            }
            if !matches_folded(ctx.query, cand) {
                continue;
            }
            if state.matched.insert(sym) {
                state.top.push(
                    ctx.interner,
                    Suggestion {
                        sym,
                        distance: 1,
                        kind: MatchKind::CaseFolded,
                    },
                );
            }
        }
    }

    fn estimate_visible_candidates(
        &self,
        ph: &PrefixHash,
        len: u32,
        query: &str,
        vis: &SymSet,
    ) -> usize {
        let limit = vis.len();
        let mut total = 0usize;
        let mut add = |key: SpellingKey| -> bool {
            if let Some(head) = self.buckets.head(key)
                && vis.has_any_in_range(head.min_sym, head.max_sym)
            {
                total = total.saturating_add(head.count as usize);
            }
            total >= limit
        };

        if add(SpellingKey::del(len, ph.full_hash())) {
            return total;
        }
        let del_len = len.saturating_sub(1);
        for i in 0..ph.char_len() {
            let h_del = ph.delete_at(i);
            let pos = u32::try_from(i).unwrap_or(u32::MAX);
            if (i == 0 || ph.char_val_at(i) != ph.char_val_at(i - 1))
                && add(SpellingKey::exact(del_len, h_del))
            {
                return total;
            }
            if add(SpellingKey::del_at(len, pos, h_del)) {
                return total;
            }
        }
        for i in 0..ph.char_len().saturating_sub(1) {
            if ph.char_val_at(i) != ph.char_val_at(i + 1)
                && add(SpellingKey::exact(len, ph.swap_adjacent(i)))
            {
                return total;
            }
        }
        if !query.is_empty() {
            let (folded_len, folded_hash) = hash_folded(query);
            let _ = add(SpellingKey::folded(folded_len, folded_hash));
        }
        total
    }

    fn scan_visible_direct(&self, ctx: &QueryCtx<'_>, vis: &SymSet, state: &mut QueryState) {
        for sym in vis.iter() {
            if !self.indexed.contains(sym) || state.matched.contains(sym) {
                continue;
            }
            let Some(cand) = ctx.interner.resolve(sym) else {
                continue;
            };
            if cand == ctx.query {
                continue;
            }
            if osa_distance_le_one(ctx.query, cand) == Some(1) {
                let _ = state.matched.insert(sym);
                state.top.push(
                    ctx.interner,
                    Suggestion {
                        sym,
                        distance: 1,
                        kind: MatchKind::OneEdit,
                    },
                );
            } else if !ctx.query.is_empty() && !cand.is_empty() && matches_folded(ctx.query, cand) {
                let _ = state.matched.insert(sym);
                state.top.push(
                    ctx.interner,
                    Suggestion {
                        sym,
                        distance: 1,
                        kind: MatchKind::CaseFolded,
                    },
                );
            }
        }
    }
}
