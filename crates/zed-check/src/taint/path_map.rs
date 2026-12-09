//! `O(1)` amortized path-keyed value-flow map (`Vec<SymId> -> Vec<T>`) with
//! zero `FastHashMap` allocation below [`PATH_INDEX_THRESHOLD`] entries and
//! deterministic insertion order (`R6-R7-U7`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_syntax::ast::{DeclId, ExprId};

use super::param_flow::{project_param_refs_field, project_param_refs_path};
use super::sink_nested::ExprFlowVal;
use super::{FlowItem, merge_unique};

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
    entries: Vec<(Vec<SymId>, Vec<T>)>,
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
    pub(super) fn iter(&self) -> std::slice::Iter<'_, (Vec<SymId>, Vec<T>)> {
        self.entries.iter()
    }

    /// Visits every `(path, vals)` whose path begins with `first` in deterministic
    /// insertion order, in `O(|matching|)` when indexed (`R6-R9-U4`).
    #[inline]
    pub(super) fn for_each_with_first(&self, first: SymId, mut f: impl FnMut(&[SymId], &[T])) {
        if let Some(bf) = &self.by_first {
            if let Some(slots) = bf.get(&first) {
                for &slot in slots {
                    if let Some((p, vals)) = self.entries.get(slot) {
                        f(p.as_slice(), vals.as_slice());
                    }
                }
            }
            return;
        }
        for (p, vals) in &self.entries {
            if p.first() == Some(&first) {
                f(p.as_slice(), vals.as_slice());
            }
        }
    }

    #[inline]
    pub(super) fn into_entries(self) -> Vec<(Vec<SymId>, Vec<T>)> {
        self.entries
    }

    pub(super) fn from_entries(entries: Vec<(Vec<SymId>, Vec<T>)>) -> Self {
        debug_assert!(
            {
                let mut seen = zed_hash::FastHashSet::with_capacity_and_hasher(
                    entries.len(),
                    Default::default(),
                );
                entries.iter().all(|(p, _)| seen.insert(p.as_slice()))
            },
            "IndexedPathMap::from_entries requires distinct path keys"
        );
        let (index, by_first) = if entries.len() >= PATH_INDEX_THRESHOLD {
            let mut m = FastHashMap::with_capacity_and_hasher(entries.len(), Default::default());
            let mut bf: FastHashMap<SymId, Vec<usize>> = FastHashMap::default();
            for (i, (p, _)) in entries.iter().enumerate() {
                m.insert(p.clone(), i);
                if let Some(&first) = p.first() {
                    bf.entry(first).or_default().push(i);
                }
            }
            (Some(m), Some(bf))
        } else {
            (None, None)
        };
        Self {
            entries,
            index,
            by_first,
        }
    }

    pub(super) fn get(&self, path: &[SymId]) -> Option<&[T]> {
        if let Some(idx_map) = &self.index {
            let &slot = idx_map.get(path)?;
            return self.entries.get(slot).map(|(_, v)| v.as_slice());
        }
        self.entries
            .iter()
            .find(|(p, _)| p.as_slice() == path)
            .map(|(_, v)| v.as_slice())
    }
}

impl<T: FlowItem> IndexedPathMap<T> {
    pub(super) fn merge_one(&mut self, path: &[SymId], vals: &[T]) -> bool {
        if vals.is_empty() {
            return false;
        }
        if let Some(idx_map) = &mut self.index {
            if let Some(&slot) = idx_map.get(path) {
                return merge_unique(&mut self.entries[slot].1, vals);
            }
            let mut v = Vec::new();
            merge_unique(&mut v, vals);
            let slot = self.entries.len();
            let key = path.to_vec();
            idx_map.insert(key.clone(), slot);
            if let Some(&first) = key.first()
                && let Some(bf) = &mut self.by_first
            {
                bf.entry(first).or_default().push(slot);
            }
            self.entries.push((key, v));
            return true;
        }
        if let Some((_, cur)) = self.entries.iter_mut().find(|(p, _)| p.as_slice() == path) {
            return merge_unique(cur, vals);
        }
        let mut v = Vec::new();
        merge_unique(&mut v, vals);
        self.entries.push((path.to_vec(), v));
        if self.entries.len() >= PATH_INDEX_THRESHOLD {
            let mut m =
                FastHashMap::with_capacity_and_hasher(self.entries.len(), Default::default());
            let mut bf: FastHashMap<SymId, Vec<usize>> = FastHashMap::default();
            for (i, (p, _)) in self.entries.iter().enumerate() {
                m.insert(p.clone(), i);
                if let Some(&first) = p.first() {
                    bf.entry(first).or_default().push(i);
                }
            }
            self.index = Some(m);
            self.by_first = Some(bf);
        }
        true
    }

    pub(super) fn merge_entries(&mut self, src: &Self) -> bool {
        let mut changed = false;
        for (p, vals) in &src.entries {
            changed |= self.merge_one(p, vals);
        }
        changed
    }
}

pub(super) fn add_excluded_path(dst: &mut Vec<Vec<SymId>>, path: &[SymId]) {
    if path.is_empty() {
        return;
    }
    if dst.iter().any(|existing| path.starts_with(existing)) {
        return;
    }
    dst.retain(|existing| !existing.starts_with(path));
    dst.push(path.to_vec());
    dst.sort();
}

pub(super) fn project_excluded_paths(
    excluded: &[Vec<SymId>],
    step: &[SymId],
) -> Option<Vec<Vec<SymId>>> {
    if excluded
        .iter()
        .any(|ex| !ex.is_empty() && step.starts_with(ex))
    {
        return None;
    }
    let mut rem = Vec::new();
    for ex in excluded {
        if ex.len() > step.len() && ex.starts_with(step) {
            add_excluded_path(&mut rem, &ex[step.len()..]);
        }
    }
    Some(rem)
}

pub(super) fn project_flow_field(
    rv: ExprFlowVal,
    field: SymId,
    allow_fallback: bool,
) -> ExprFlowVal {
    let had_fields =
        !rv.field_sinks.is_empty() || !rv.field_fns.is_empty() || !rv.field_param_refs.is_empty();
    let mut out = ExprFlowVal::default();
    project_entries_by_path(
        &rv.field_sinks,
        &[field],
        &mut out.sinks,
        &mut out.field_sinks,
    );
    project_entries_by_path(&rv.field_fns, &[field], &mut out.fns, &mut out.field_fns);
    project_param_refs_field(
        &rv.param_refs,
        &rv.field_param_refs,
        field,
        &mut out.param_refs,
        &mut out.field_param_refs,
    );
    if !had_fields && allow_fallback {
        out.sinks = rv.sinks;
        out.fns = rv.fns;
    }
    out
}

pub(super) fn filter_flow_excluded(flow: &mut ExprFlowVal, excluded: &[Vec<SymId>]) {
    let keep = |p: &[SymId]| {
        !excluded
            .iter()
            .any(|up| !up.is_empty() && p.starts_with(up))
    };
    flow.field_sinks = IndexedPathMap::from_entries(
        std::mem::take(&mut flow.field_sinks)
            .into_entries()
            .into_iter()
            .filter(|(p, _)| keep(p))
            .collect(),
    );
    flow.field_fns = IndexedPathMap::from_entries(
        std::mem::take(&mut flow.field_fns)
            .into_entries()
            .into_iter()
            .filter(|(p, _)| keep(p))
            .collect(),
    );
    for r in &mut flow.param_refs {
        for up in excluded {
            add_excluded_path(&mut r.excluded_paths, up);
        }
    }
    let next_fpr = std::mem::take(&mut flow.field_param_refs)
        .into_entries()
        .into_iter()
        .filter(|(p, _)| keep(p))
        .map(|(p, mut refs)| {
            for up in excluded {
                if up.len() > p.len() && up.starts_with(&p) {
                    for r in &mut refs {
                        add_excluded_path(&mut r.excluded_paths, &up[p.len()..]);
                    }
                }
            }
            (p, refs)
        })
        .collect();
    flow.field_param_refs = IndexedPathMap::from_entries(next_fpr);
}

pub(super) fn finish_flow_with(paths: &[Vec<SymId>], vals: &mut Vec<ExprFlowVal>) -> ExprFlowVal {
    let total = 1 + paths.len();
    let start = vals.len().saturating_sub(total);
    let mut drained = vals.drain(start..);
    let mut out = drained.next().unwrap_or_default();
    out.sinks.clear();
    out.fns.clear();
    filter_flow_excluded(&mut out, paths);
    for (upath, uval) in paths.iter().zip(drained) {
        out.attach_under_path(upath, &uval);
    }
    out
}

pub(super) fn project_flow_by_path(flow: &ExprFlowVal, path: &[SymId]) -> ExprFlowVal {
    if path.is_empty() {
        return ExprFlowVal {
            sinks: flow.sinks.clone(),
            fns: flow.fns.clone(),
            field_sinks: flow.field_sinks.clone(),
            field_fns: flow.field_fns.clone(),
            param_refs: flow.param_refs.clone(),
            field_param_refs: flow.field_param_refs.clone(),
        };
    }
    let mut out = ExprFlowVal::default();
    project_entries_by_path(
        &flow.field_sinks,
        path,
        &mut out.sinks,
        &mut out.field_sinks,
    );
    project_entries_by_path(&flow.field_fns, path, &mut out.fns, &mut out.field_fns);
    project_param_refs_path(
        &flow.param_refs,
        &flow.field_param_refs,
        path,
        &mut out.param_refs,
        &mut out.field_param_refs,
    );
    out
}

pub(super) fn project_entries_by_path<T: FlowItem>(
    src: &IndexedPathMap<T>,
    path: &[SymId],
    direct_out: &mut Vec<T>,
    sub_out: &mut IndexedPathMap<T>,
) {
    let Some(&first) = path.first() else {
        return;
    };
    src.for_each_with_first(first, |p, vals| {
        if p == path {
            merge_unique(direct_out, vals);
        } else if p.starts_with(path) {
            sub_out.merge_one(&p[path.len()..], vals);
        }
    });
}

pub(super) fn schedule_fields_and_roots(
    fields: Vec<(SymId, ExprId)>,
    roots: Vec<ExprId>,
    work: &mut Vec<FlowWork>,
    vals: &mut Vec<ExprFlowVal>,
) {
    if fields.is_empty() && roots.is_empty() {
        vals.push(ExprFlowVal::default());
        return;
    }
    let names: Vec<SymId> = fields.iter().map(|&(s, _)| s).collect();
    work.push(FlowWork::FinishFieldsAndRoots {
        fields: names,
        root_count: roots.len(),
    });
    for r in roots.into_iter().rev() {
        work.push(FlowWork::Visit(r));
    }
    for (_, e) in fields.into_iter().rev() {
        work.push(FlowWork::Visit(e));
    }
}

pub(super) fn schedule_merged_kids(
    kids: &[ExprId],
    work: &mut Vec<FlowWork>,
    vals: &mut Vec<ExprFlowVal>,
) {
    match kids {
        [] => vals.push(ExprFlowVal::default()),
        [one] => work.push(FlowWork::Visit(*one)),
        many => {
            work.push(FlowWork::Merge(many.len()));
            for &k in many.iter().rev() {
                work.push(FlowWork::Visit(k));
            }
        }
    }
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
                assert!(inc.merge_one(&path, &[i as u32]));
                assert!(!inc.merge_one(&path, &[i as u32]));
                assert!(inc.merge_one(&path, &[(i + 10) as u32]));
                raw.push((path, vec![i as u32, (i + 10) as u32]));
            }
            let built = IndexedPathMap::from_entries(raw.clone());
            assert_eq!(inc.index.is_some(), n >= PATH_INDEX_THRESHOLD);
            assert_eq!(built.index.is_some(), n >= PATH_INDEX_THRESHOLD);
            assert_eq!(inc.by_first.is_some(), n >= PATH_INDEX_THRESHOLD);
            assert_eq!(built.by_first.is_some(), n >= PATH_INDEX_THRESHOLD);
            assert_eq!(inc, built);
            for (path, expected) in &raw {
                assert_eq!(inc.get(path), Some(expected.as_slice()));
                assert_eq!(built.get(path), Some(expected.as_slice()));
                let mut seen_inc = Vec::new();
                let mut seen_built = Vec::new();
                inc.for_each_with_first(path[0], |p, v| seen_inc.push((p.to_vec(), v.to_vec())));
                built
                    .for_each_with_first(path[0], |p, v| seen_built.push((p.to_vec(), v.to_vec())));
                assert_eq!(seen_inc, seen_built);
                assert_eq!(seen_inc, vec![(path.clone(), expected.clone())]);
            }
            assert_eq!(inc.get(&[SymId(999)]), None);
            assert_eq!(built.get(&[SymId(999)]), None);
            assert_eq!(inc.into_entries(), built.into_entries());
        }
    }
}
