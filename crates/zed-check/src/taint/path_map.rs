//! `O(1)` amortized path-keyed value-flow map (`Vec<SymId> -> Vec<T>`) with
//! zero `FastHashMap` allocation below [`PATH_INDEX_THRESHOLD`] entries and
//! deterministic insertion order (`R6-R7-U7`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_syntax::ast::{DeclId, ExprId};

pub(super) use super::path_map_ops::{
    filter_flow_excluded, finish_flow_with, flatten_flow_into_direct, project_entries_by_path,
    project_flow_by_path, project_flow_field, project_param_refs_path, schedule_fields_and_roots,
    schedule_merged_kids,
};
use super::sink_nested::ExprFlowVal;
use super::{FlowItem, IndexedFlowVec, MAX_FLOW_PATH_DEPTH};

pub(super) enum FlowWork {
    Visit(ExprId),
    PushVal(Box<ExprFlowVal>),
    FinishCall {
        call_eid: ExprId,
        callee: ExprId,
    },
    FinishCallArgs {
        call_eid: ExprId,
        cnids: Vec<u32>,
        arg_count: usize,
        param_offset: usize,
    },
    FinishCtor {
        struct_decl: DeclId,
        fields: Vec<SymId>,
        omitted: Vec<SymId>,
    },
    FinishRecord {
        fields: Vec<SymId>,
    },
    FinishFieldsAndRoots {
        fields: Vec<SymId>,
        root_count: usize,
    },
    FinishField {
        field: SymId,
        allow_fallback: bool,
    },
    FinishWith {
        paths: Vec<Vec<SymId>>,
    },
    Merge(usize),
}

// Equal-output performance crossover (`RUST_STANDARDS.md §4`):
// Let `entries: Vec<(Vec<SymId>, Vec<T>)>` have distinct keys `k_0, ..., k_{n-1}`.
// Invariant: whenever `index == Some(m)`, `m` is an exact bijection
// `{ (entries[i].0, i) | 0 <= i < entries.len() }`, and `by_first == Some(bf)`
// partitions `{ 0..entries.len() }` by `entries[i].0[0]` in ascending index order,
// maintained on construction (`from_entries`), on upgrade
// (`entries.len() == PATH_INDEX_THRESHOLD`), and on every insertion (`merge_one`).
// Consequently, `get(path)`, `merge_one(path, vals)`, and `for_each_with_first(sym)`
// yield identical lookup results, mutated slot indices, and deterministic `entries`
// order for both `n < PATH_INDEX_THRESHOLD` (linear scan) and `n >= PATH_INDEX_THRESHOLD`
// (hash-indexed lookup); `iter()` and `into_entries()` read `entries` directly and
// never depend on the auxiliary indexes.
const PATH_INDEX_THRESHOLD: usize = 8;

/// Deterministic insertion-ordered map from field paths (`Vec<SymId>`) to
/// deduplicated value lists (`Vec<T>`), lazily indexing into a [`FastHashMap`]
/// (and first-symbol bucket index) once entry count reaches [`PATH_INDEX_THRESHOLD`]
/// so large records/structs/loops scale strictly in `O(N)` instead of `O(N^2)`.
#[derive(Clone, Debug)]
pub(super) struct IndexedPathMap<T> {
    entries: Vec<(Vec<SymId>, IndexedFlowVec<T>, bool)>,
    index: Option<FastHashMap<Vec<SymId>, usize>>,
    by_first: Option<FastHashMap<SymId, Vec<usize>>>,
}

impl<T: PartialEq> PartialEq for IndexedPathMap<T> {
    fn eq(&self, other: &Self) -> bool {
        self.entries == other.entries
    }
}

impl<T: std::hash::Hash> std::hash::Hash for IndexedPathMap<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.entries.hash(state);
    }
}

impl<T: Eq> Eq for IndexedPathMap<T> {}

impl<T> Default for IndexedPathMap<T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            index: None,
            by_first: None,
        }
    }
}

impl<T> IndexedPathMap<T> {
    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    pub(super) fn iter(&self) -> impl Iterator<Item = (&Vec<SymId>, &[T])> {
        self.entries.iter().map(|(p, v, _)| (p, v.as_slice()))
    }

    #[inline]
    pub(super) fn iter_with_collapsed(&self) -> impl Iterator<Item = (&[SymId], &[T], bool)> {
        self.entries
            .iter()
            .map(|(p, v, c)| (p.as_slice(), v.as_slice(), *c))
    }

    /// Visits every `(path, vals, collapsed)` whose path begins with `first`
    /// in deterministic insertion order, in `O(|matching|)` when indexed (`R6-R9-U4`).
    #[inline]
    pub(super) fn for_each_with_first_collapsed(
        &self,
        first: SymId,
        mut f: impl FnMut(&[SymId], &[T], bool),
    ) {
        if let Some(bf) = &self.by_first {
            if let Some(slots) = bf.get(&first) {
                for &slot in slots {
                    if let Some((p, vals, c)) = self.entries.get(slot) {
                        f(p.as_slice(), vals.as_slice(), *c);
                    }
                }
            }
            return;
        }
        for (p, vals, c) in &self.entries {
            if p.first() == Some(&first) {
                f(p.as_slice(), vals.as_slice(), *c);
            }
        }
    }

    #[inline]
    pub(super) fn into_entries_with_collapsed(self) -> Vec<(Vec<SymId>, Vec<T>, bool)> {
        self.entries
            .into_iter()
            .map(|(p, v, c)| (p, v.into_vec(), c))
            .collect()
    }

    pub(super) fn get(&self, path: &[SymId]) -> Option<&[T]> {
        if let Some(exact) = self.get_exact(path) {
            return Some(exact);
        }
        let max_pref = path.len().min(MAX_FLOW_PATH_DEPTH);
        for plen in (1..=max_pref).rev() {
            if let Some(slot) = self.lookup_slot_raw(&path[..plen])
                && self.entries[slot].2
            {
                return Some(self.entries[slot].1.as_slice());
            }
        }
        None
    }

    fn get_exact(&self, path: &[SymId]) -> Option<&[T]> {
        let slot = self.lookup_slot_raw(path)?;
        self.entries.get(slot).map(|(_, v, _)| v.as_slice())
    }

    fn lookup_slot_raw(&self, path: &[SymId]) -> Option<usize> {
        if let Some(idx_map) = &self.index {
            idx_map.get(path).copied()
        } else {
            self.entries
                .iter()
                .position(|(p, _, _)| p.as_slice() == path)
        }
    }
}

impl<T: FlowItem> IndexedPathMap<T> {
    pub(super) fn from_entries_with_collapsed(
        raw_entries: Vec<(Vec<SymId>, Vec<T>, bool)>,
    ) -> Self {
        let entries: Vec<(Vec<SymId>, IndexedFlowVec<T>, bool)> = raw_entries
            .into_iter()
            .map(|(p, v, c)| (p, IndexedFlowVec::from_vec(v), c))
            .collect();
        debug_assert!(
            {
                let mut seen =
                    FastHashSet::with_capacity_and_hasher(entries.len(), Default::default());
                entries.iter().all(|(p, _, _)| seen.insert(p.as_slice()))
            },
            "IndexedPathMap::from_entries requires distinct path keys"
        );
        let (index, by_first) = if entries.len() >= PATH_INDEX_THRESHOLD {
            build_path_indexes(&entries)
        } else {
            (None, None)
        };
        Self {
            entries,
            index,
            by_first,
        }
    }

    pub(super) fn merge_one_with_collapse(
        &mut self,
        path: &[SymId],
        vals: &[T],
        mut collapsed: bool,
    ) -> bool {
        if vals.is_empty() {
            return false;
        }
        let eff_path = if path.len() > MAX_FLOW_PATH_DEPTH {
            collapsed = true;
            &path[..MAX_FLOW_PATH_DEPTH]
        } else {
            path
        };
        if let Some(slot) = self.lookup_slot_raw(eff_path) {
            let entry = &mut self.entries[slot];
            let mut changed = false;
            if collapsed && !entry.2 {
                entry.2 = true;
                entry.1.collapse_all();
                changed = true;
            }
            changed |= entry.1.merge_slice(vals, entry.2);
            return changed;
        }
        let mut bucket = IndexedFlowVec::default();
        bucket.merge_slice(vals, collapsed);
        let slot = self.entries.len();
        let key = eff_path.to_vec();
        if let Some(idx_map) = &mut self.index {
            idx_map.insert(key.clone(), slot);
            if let Some(&first) = key.first()
                && let Some(bf) = &mut self.by_first
            {
                bf.entry(first).or_default().push(slot);
            }
            self.entries.push((key, bucket, collapsed));
            return true;
        }
        self.entries.push((key, bucket, collapsed));
        if self.entries.len() >= PATH_INDEX_THRESHOLD {
            let (m, bf) = build_path_indexes(&self.entries);
            self.index = m;
            self.by_first = bf;
        }
        true
    }

    pub(super) fn merge_entries(&mut self, src: &Self) -> bool {
        let mut changed = false;
        for (p, vals, c) in &src.entries {
            changed |= self.merge_one_with_collapse(p, vals.as_slice(), *c);
        }
        changed
    }
}

type PathIndexes = (
    Option<FastHashMap<Vec<SymId>, usize>>,
    Option<FastHashMap<SymId, Vec<usize>>>,
);

fn build_path_indexes<T>(entries: &[(Vec<SymId>, IndexedFlowVec<T>, bool)]) -> PathIndexes {
    let mut m = FastHashMap::with_capacity_and_hasher(entries.len(), Default::default());
    let mut bf: FastHashMap<SymId, Vec<usize>> = FastHashMap::default();
    for (i, (p, _, _)) in entries.iter().enumerate() {
        m.insert(p.clone(), i);
        if let Some(&first) = p.first() {
            bf.entry(first).or_default().push(i);
        }
    }
    (Some(m), Some(bf))
}

#[cfg(test)]
mod tests {
    use super::{IndexedPathMap, PATH_INDEX_THRESHOLD};
    use zed_intern::SymId;

    #[test]
    fn indexed_path_map_equal_output_across_crossover_7_8_9() {
        assert_eq!(PATH_INDEX_THRESHOLD, 8);
        for n in [7usize, 8, 9] {
            let mut inc: IndexedPathMap<u32> = IndexedPathMap::default();
            let mut raw = Vec::new();
            for i in 0..n {
                let path = vec![SymId(i as u32), SymId((i + 100) as u32)];
                assert!(inc.merge_one_with_collapse(&path, &[i as u32], false));
                assert!(!inc.merge_one_with_collapse(&path, &[i as u32], false));
                assert!(inc.merge_one_with_collapse(&path, &[(i + 10) as u32], false));
                raw.push((path, vec![i as u32, (i + 10) as u32], false));
            }
            let built = IndexedPathMap::from_entries_with_collapsed(raw.clone());
            assert_eq!(inc.index.is_some(), n >= PATH_INDEX_THRESHOLD);
            assert_eq!(built.index.is_some(), n >= PATH_INDEX_THRESHOLD);
            assert_eq!(inc.by_first.is_some(), n >= PATH_INDEX_THRESHOLD);
            assert_eq!(built.by_first.is_some(), n >= PATH_INDEX_THRESHOLD);
            assert_eq!(inc, built);
            for (path, expected, _) in &raw {
                assert_eq!(inc.get(path), Some(expected.as_slice()));
                assert_eq!(built.get(path), Some(expected.as_slice()));
                let mut seen_inc = Vec::new();
                let mut seen_built = Vec::new();
                inc.for_each_with_first_collapsed(path[0], |p, v, _| {
                    seen_inc.push((p.to_vec(), v.to_vec()));
                });
                built.for_each_with_first_collapsed(path[0], |p, v, _| {
                    seen_built.push((p.to_vec(), v.to_vec()));
                });
                assert_eq!(seen_inc, seen_built);
                assert_eq!(seen_inc, vec![(path.clone(), expected.clone())]);
            }
            assert_eq!(inc.get(&[SymId(999)]), None);
            assert_eq!(built.get(&[SymId(999)]), None);
            let mut empty_seen = 0usize;
            inc.for_each_with_first_collapsed(SymId(999), |_, _, _| empty_seen += 1);
            assert_eq!(empty_seen, 0);
            assert_eq!(
                inc.into_entries_with_collapsed(),
                built.into_entries_with_collapsed()
            );
        }
        // Empty vals no-op, upgrade existing slot to collapsed, and collapsed-prefix `get`.
        let mut km: IndexedPathMap<u32> = IndexedPathMap::default();
        let p4 = vec![SymId(1), SymId(2), SymId(3), SymId(4)];
        let p5 = vec![SymId(1), SymId(2), SymId(3), SymId(4), SymId(5)];
        assert!(!km.merge_one_with_collapse(&p4, &[], false));
        assert!(km.merge_one_with_collapse(&p4, &[7], false));
        assert!(km.merge_one_with_collapse(&p5, &[8], false));
        assert_eq!(km.get(&p5), Some(&[7, 8][..]));
        assert_eq!(
            km.get(&[SymId(1), SymId(2), SymId(3), SymId(4), SymId(5), SymId(6)]),
            Some(&[7, 8][..])
        );

        let mut f = super::ExprFlowVal::default();
        let child = super::ExprFlowVal {
            sinks: vec!["sqlQuery".to_owned()],
            fns: vec![7],
            param_refs: vec![super::super::param_flow::ParamFlowRef {
                owner_nid: 1,
                param_idx: 0,
                src_path: vec![SymId(1)],
                excluded_paths: vec![vec![SymId(2)]],
                src_wild: false,
            }],
            ..super::ExprFlowVal::default()
        };
        f.attach_under_path(&[], &child);
        super::super::path_map_ops::attach_param_refs_under_path(
            &mut f.field_param_refs,
            &[],
            &child.param_refs,
            &child.field_param_refs,
            false,
            false,
        );
        f.attach_under_path(&[SymId(10)], &child);
        super::filter_flow_excluded(&mut f, &[]);
        super::filter_flow_excluded(&mut f, &[Vec::new()]);
        let wild_pr = super::super::param_flow::ParamFlowRef {
            owner_nid: 1,
            param_idx: 0,
            src_path: vec![SymId(1)],
            excluded_paths: Vec::new(),
            src_wild: true,
        };
        let mut wf = super::ExprFlowVal {
            param_refs: vec![wild_pr.clone()],
            ..super::ExprFlowVal::default()
        };
        wf.field_param_refs
            .merge_one_with_collapse(&[SymId(10)], &[wild_pr], false);
        super::filter_flow_excluded(&mut wf, &[vec![SymId(10), SymId(11)]]);
        f.param_refs = child.param_refs.clone();
        super::flatten_flow_into_direct(&mut f);
        assert!(f.collapsed && !f.sinks.is_empty() && !f.fns.is_empty());
        let proj = super::project_flow_by_path(&f, &[SymId(99)]);
        assert!(proj.collapsed && !proj.sinks.is_empty() && !proj.fns.is_empty());
        let mut with_stack = vec![proj, child];
        let after_with = super::finish_flow_with(&[vec![SymId(1)]], &mut with_stack);
        assert!(after_with.collapsed && !after_with.sinks.is_empty());
        // Cover `path_map_ops` collapsed-prefix projections across String, u32, and ParamFlowRef
        // instantiations plus `r.src_wild == false && src_collapsed == true`.
        let p4 = [SymId(1), SymId(2), SymId(3), SymId(4)];
        let p5 = [SymId(1), SymId(2), SymId(3), SymId(4), SymId(5)];
        let mut cf = super::ExprFlowVal {
            param_refs: vec![super::super::param_flow::ParamFlowRef {
                owner_nid: 1,
                param_idx: 0,
                src_path: vec![SymId(1)],
                excluded_paths: vec![vec![SymId(2)]],
                src_wild: false,
            }],
            collapsed: true,
            ..super::ExprFlowVal::default()
        };
        cf.field_sinks
            .merge_one_with_collapse(&p4, &["sqlQuery".to_owned()], true);
        cf.field_fns.merge_one_with_collapse(&p4, &[42], true);
        cf.field_param_refs
            .merge_one_with_collapse(&p4, &cf.param_refs, true);
        let proj5 = super::project_flow_by_path(&cf, &p5);
        assert!(proj5.collapsed && !proj5.sinks.is_empty() && !proj5.fns.is_empty());
        assert!(proj5.param_refs.iter().any(|r| r.src_wild));
        let (mut pr_out, mut pr_fields, mut pr_col) =
            (Vec::new(), IndexedPathMap::default(), false);
        super::project_param_refs_path(
            &wf.param_refs,
            &wf.field_param_refs,
            false,
            &[SymId(9)],
            &mut pr_out,
            &mut pr_fields,
            &mut pr_col,
        );
        assert!(pr_col && pr_out.len() == 1 && pr_out[0].src_wild);
        let mut dc = false;
        let (mut d_out, mut sub_out) = (Vec::new(), IndexedPathMap::default());
        super::project_entries_by_path(&f.field_sinks, &[], &mut d_out, &mut sub_out, &mut dc);
        assert!(d_out.is_empty());
    }
}
