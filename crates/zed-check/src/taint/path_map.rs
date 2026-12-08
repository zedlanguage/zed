//! `O(1)` amortized path-keyed value-flow map (`Vec<SymId> -> Vec<T>`) with
//! zero `FastHashMap` allocation below [`PATH_INDEX_THRESHOLD`] entries and
//! deterministic insertion order (`R6-R7-U7`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_syntax::ast::{DeclId, ExprId};

use super::merge_unique;
use super::param_flow::{project_param_refs_field, project_param_refs_path};
use super::sink_nested::{ExprFlowVal, MAX_FIELD_PATH_DEPTH};

pub(super) enum FlowWork {
    Visit(ExprId),
    PushVal(ExprFlowVal),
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

const PATH_INDEX_THRESHOLD: usize = 8;

/// Deterministic insertion-ordered map from field paths (`Vec<SymId>`) to
/// deduplicated value lists (`Vec<T>`), lazily indexing into a [`FastHashMap`]
/// once entry count reaches [`PATH_INDEX_THRESHOLD`] so large structs/loops
/// scale strictly in `O(N)` instead of `O(N^2)`.
#[derive(Clone, Debug)]
pub(super) struct IndexedPathMap<T> {
    entries: Vec<(Vec<SymId>, Vec<T>)>,
    index: Option<FastHashMap<Vec<SymId>, usize>>,
}

impl<T> Default for IndexedPathMap<T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            index: None,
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

    #[inline]
    pub(super) fn into_entries(self) -> Vec<(Vec<SymId>, Vec<T>)> {
        self.entries
    }

    pub(super) fn from_entries(entries: Vec<(Vec<SymId>, Vec<T>)>) -> Self {
        let index = if entries.len() >= PATH_INDEX_THRESHOLD {
            let mut m = FastHashMap::with_capacity_and_hasher(entries.len(), Default::default());
            for (i, (p, _)) in entries.iter().enumerate() {
                m.insert(p.clone(), i);
            }
            Some(m)
        } else {
            None
        };
        Self { entries, index }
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

impl<T: PartialEq + Clone> IndexedPathMap<T> {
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
            for (i, (p, _)) in self.entries.iter().enumerate() {
                m.insert(p.clone(), i);
            }
            self.index = Some(m);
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
    if path.is_empty() || path.len() > MAX_FIELD_PATH_DEPTH {
        return;
    }
    if dst.iter().any(|existing| path.starts_with(existing)) {
        return;
    }
    dst.retain(|existing| !existing.starts_with(path));
    dst.push(path.to_vec());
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

fn project_entries_by_path<T: PartialEq + Clone>(
    src: &IndexedPathMap<T>,
    path: &[SymId],
    direct_out: &mut Vec<T>,
    sub_out: &mut IndexedPathMap<T>,
) {
    for (p, vals) in src.iter() {
        if p.as_slice() == path {
            merge_unique(direct_out, vals);
        } else if p.starts_with(path) {
            sub_out.merge_one(&p[path.len()..], vals);
        }
    }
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
