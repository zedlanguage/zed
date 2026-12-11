//! Projection, `Expr::With` exclusion filtering, k-limited path clamping,
//! wildcard flattening, and iterative worklist schedulers over [`IndexedPathMap`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_syntax::ast::ExprId;

use super::flow_relevance::{add_excluded_paths_batch, has_prefix_in, project_excluded_paths};
use super::param_flow::{ParamFlowRef, PathParamMap};
use super::path_map::{FlowWork, IndexedPathMap};
use super::sink_nested::ExprFlowVal;
use super::{FlowItem, MAX_FLOW_PATH_DEPTH, merge_strings, merge_u32s, merge_unique};

impl ExprFlowVal {
    pub(super) fn is_empty(&self) -> bool {
        self.sinks.is_empty()
            && self.fns.is_empty()
            && self.field_sinks.is_empty()
            && self.field_fns.is_empty()
            && self.param_refs.is_empty()
            && self.field_param_refs.is_empty()
    }

    pub(super) fn merge_from(&mut self, other: &Self) {
        merge_strings(&mut self.sinks, &other.sinks);
        merge_u32s(&mut self.fns, &other.fns);
        self.field_sinks.merge_entries(&other.field_sinks);
        self.field_fns.merge_entries(&other.field_fns);
        merge_unique(&mut self.param_refs, &other.param_refs);
        self.field_param_refs.merge_entries(&other.field_param_refs);
        self.collapsed |= other.collapsed;
    }

    pub(super) fn attach_under_path(&mut self, prefix: &[SymId], child: &Self) {
        self.attach_under_path_collapsed(prefix, child, false);
    }

    pub(super) fn attach_under_path_collapsed(
        &mut self,
        prefix: &[SymId],
        child: &Self,
        dst_collapsed: bool,
    ) {
        if prefix.is_empty() {
            return;
        }
        let base_collapsed = dst_collapsed || child.collapsed;
        if !child.sinks.is_empty() {
            self.field_sinks
                .merge_one_with_collapse(prefix, &child.sinks, base_collapsed);
        }
        if !child.fns.is_empty() {
            self.field_fns
                .merge_one_with_collapse(prefix, &child.fns, base_collapsed);
        }
        attach_subpaths(
            &mut self.field_sinks,
            prefix,
            &child.field_sinks,
            dst_collapsed,
        );
        attach_subpaths(&mut self.field_fns, prefix, &child.field_fns, dst_collapsed);
        attach_param_refs_under_path(
            &mut self.field_param_refs,
            prefix,
            &child.param_refs,
            &child.field_param_refs,
            base_collapsed,
            dst_collapsed,
        );
    }
}

fn attach_subpaths<T: FlowItem>(
    dst: &mut IndexedPathMap<T>,
    prefix: &[SymId],
    src: &IndexedPathMap<T>,
    dst_collapsed: bool,
) {
    for (sub, vals, sub_collapsed) in src.iter_with_collapsed() {
        let (full, collapsed) = clamp_join_path(prefix, sub, dst_collapsed || sub_collapsed);
        dst.merge_one_with_collapse(&full, vals, collapsed);
    }
}

/// Attaches `child`'s parameter references under `prefix` inside `dst`,
/// k-limiting destination paths to [`MAX_FLOW_PATH_DEPTH`] with sound wildcard
/// collapse and cleared `excluded_paths`.
pub(super) fn attach_param_refs_under_path(
    dst: &mut PathParamMap,
    prefix: &[SymId],
    child_direct: &[ParamFlowRef],
    child_fields: &PathParamMap,
    base_collapsed: bool,
    dst_collapsed: bool,
) {
    if prefix.is_empty() {
        return;
    }
    if !child_direct.is_empty() {
        dst.merge_one_with_collapse(prefix, child_direct, base_collapsed);
    }
    for (sub, refs, sub_collapsed) in child_fields.iter_with_collapsed() {
        let (full, collapsed) = clamp_join_path(prefix, sub, dst_collapsed || sub_collapsed);
        dst.merge_one_with_collapse(&full, refs, collapsed);
    }
}

/// Projects `src`'s direct parameter references by appending `.field` onto each
/// `src_path`, skipping excluded references, and extracts `field_param_refs`.
pub(super) fn project_param_refs_field(
    src_direct: &[ParamFlowRef],
    src_fields: &PathParamMap,
    src_collapsed: bool,
    field: SymId,
    direct_out: &mut Vec<ParamFlowRef>,
    fields_out: &mut PathParamMap,
    direct_collapsed: &mut bool,
) {
    project_param_refs_path(
        src_direct,
        src_fields,
        src_collapsed,
        &[field],
        direct_out,
        fields_out,
        direct_collapsed,
    );
}

/// Projects `src`'s parameter references by non-empty `path` for pattern destructuring,
/// k-limiting `src_path` to [`MAX_FLOW_PATH_DEPTH`] with sound `src_wild` collapse.
pub(super) fn project_param_refs_path(
    src_direct: &[ParamFlowRef],
    src_fields: &PathParamMap,
    src_collapsed: bool,
    path: &[SymId],
    direct_out: &mut Vec<ParamFlowRef>,
    fields_out: &mut PathParamMap,
    direct_collapsed: &mut bool,
) {
    project_entries_by_path(src_fields, path, direct_out, fields_out, direct_collapsed);
    let mut batch = Vec::with_capacity(src_direct.len());
    for r in src_direct {
        if r.src_wild || src_collapsed {
            let mut next = r.clone();
            next.src_wild = true;
            next.excluded_paths.clear();
            *direct_collapsed = true;
            batch.push(next);
        } else if let Some(rem_excluded) = project_excluded_paths(&r.excluded_paths, path) {
            let mut next = r.clone();
            if next.src_path.len() + path.len() > MAX_FLOW_PATH_DEPTH {
                let take = MAX_FLOW_PATH_DEPTH.saturating_sub(next.src_path.len());
                next.src_path.extend_from_slice(&path[..take]);
                next.src_wild = true;
                next.excluded_paths.clear();
                *direct_collapsed = true;
            } else {
                next.src_path.extend_from_slice(path);
                next.excluded_paths = rem_excluded;
            }
            batch.push(next);
        }
    }
    if !batch.is_empty() {
        merge_unique(direct_out, &batch);
    }
}

/// Concatenates `prefix ++ sub` clamped to [`MAX_FLOW_PATH_DEPTH`], returning
/// `(clamped_path, is_collapsed)`.
pub(super) fn clamp_join_path(
    prefix: &[SymId],
    sub: &[SymId],
    prev_collapsed: bool,
) -> (Vec<SymId>, bool) {
    let total = prefix.len().saturating_add(sub.len());
    let mut full = Vec::with_capacity(total.min(MAX_FLOW_PATH_DEPTH));
    let take_p = prefix.len().min(MAX_FLOW_PATH_DEPTH);
    full.extend_from_slice(&prefix[..take_p]);
    let rem = MAX_FLOW_PATH_DEPTH.saturating_sub(full.len());
    let take_s = sub.len().min(rem);
    full.extend_from_slice(&sub[..take_s]);
    (full, prev_collapsed || total > MAX_FLOW_PATH_DEPTH)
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
        &mut out.collapsed,
    );
    project_entries_by_path(
        &rv.field_fns,
        &[field],
        &mut out.fns,
        &mut out.field_fns,
        &mut out.collapsed,
    );
    project_param_refs_field(
        &rv.param_refs,
        &rv.field_param_refs,
        rv.collapsed,
        field,
        &mut out.param_refs,
        &mut out.field_param_refs,
        &mut out.collapsed,
    );
    if rv.collapsed || (!had_fields && allow_fallback) {
        merge_unique(&mut out.sinks, &rv.sinks);
        merge_unique(&mut out.fns, &rv.fns);
        out.collapsed |= rv.collapsed;
    }
    out
}

pub(super) fn filter_flow_excluded(flow: &mut ExprFlowVal, excluded: &[Vec<SymId>]) {
    if excluded.is_empty() {
        return;
    }
    for r in &mut flow.param_refs {
        if !r.src_wild {
            add_excluded_paths_batch(&mut r.excluded_paths, excluded);
        }
    }
    let has_sinks = !flow.field_sinks.is_empty();
    let has_fns = !flow.field_fns.is_empty();
    let has_fpr = !flow.field_param_refs.is_empty();
    if !has_sinks && !has_fns && !has_fpr {
        return;
    }
    let excl_set: FastHashSet<&[SymId]> = excluded
        .iter()
        .filter(|p| !p.is_empty())
        .map(Vec::as_slice)
        .collect();
    if excl_set.is_empty() {
        return;
    }
    let keep = |p: &[SymId]| !has_prefix_in(p, &excl_set);
    if has_sinks {
        flow.field_sinks = IndexedPathMap::from_entries_with_collapsed(
            std::mem::take(&mut flow.field_sinks)
                .into_entries_with_collapsed()
                .into_iter()
                .filter(|(p, _, _)| keep(p))
                .collect(),
        );
    }
    if has_fns {
        flow.field_fns = IndexedPathMap::from_entries_with_collapsed(
            std::mem::take(&mut flow.field_fns)
                .into_entries_with_collapsed()
                .into_iter()
                .filter(|(p, _, _)| keep(p))
                .collect(),
        );
    }
    if !has_fpr {
        return;
    }
    let mut sub_by_prefix: FastHashMap<&[SymId], Vec<Vec<SymId>>> = FastHashMap::default();
    for up in excluded {
        for plen in 1..up.len() {
            sub_by_prefix
                .entry(&up[..plen])
                .or_default()
                .push(up[plen..].to_vec());
        }
    }
    let next_fpr = std::mem::take(&mut flow.field_param_refs)
        .into_entries_with_collapsed()
        .into_iter()
        .filter(|(p, _, _)| keep(p))
        .map(|(p, mut refs, c)| {
            if !c && let Some(subs) = sub_by_prefix.get(p.as_slice()) {
                for r in &mut refs {
                    if !r.src_wild {
                        add_excluded_paths_batch(&mut r.excluded_paths, subs);
                    }
                }
            }
            (p, refs, c)
        })
        .collect();
    flow.field_param_refs = IndexedPathMap::from_entries_with_collapsed(next_fpr);
}

pub(super) fn finish_flow_with(paths: &[Vec<SymId>], vals: &mut Vec<ExprFlowVal>) -> ExprFlowVal {
    let total = 1 + paths.len();
    let start = vals.len().saturating_sub(total);
    let mut drained = vals.drain(start..);
    let mut out = drained.next().unwrap_or_default();
    if !out.collapsed {
        out.sinks.clear();
        out.fns.clear();
    }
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
            collapsed: flow.collapsed,
        };
    }
    let mut out = ExprFlowVal::default();
    project_entries_by_path(
        &flow.field_sinks,
        path,
        &mut out.sinks,
        &mut out.field_sinks,
        &mut out.collapsed,
    );
    project_entries_by_path(
        &flow.field_fns,
        path,
        &mut out.fns,
        &mut out.field_fns,
        &mut out.collapsed,
    );
    project_param_refs_path(
        &flow.param_refs,
        &flow.field_param_refs,
        flow.collapsed,
        path,
        &mut out.param_refs,
        &mut out.field_param_refs,
        &mut out.collapsed,
    );
    if flow.collapsed {
        merge_unique(&mut out.sinks, &flow.sinks);
        merge_unique(&mut out.fns, &flow.fns);
        out.collapsed = true;
    }
    out
}

pub(super) fn project_entries_by_path<T: FlowItem>(
    src: &IndexedPathMap<T>,
    path: &[SymId],
    direct_out: &mut Vec<T>,
    sub_out: &mut IndexedPathMap<T>,
    direct_collapsed: &mut bool,
) {
    let Some(&first) = path.first() else {
        return;
    };
    let mut batch: Vec<T> = Vec::new();
    src.for_each_with_first_collapsed(first, |p, vals, collapsed| {
        if p == path {
            batch.extend_from_slice(vals);
            *direct_collapsed |= collapsed;
        } else if p.starts_with(path) {
            sub_out.merge_one_with_collapse(&p[path.len()..], vals, collapsed);
        } else if collapsed && path.starts_with(p) {
            batch.extend_from_slice(vals);
            *direct_collapsed = true;
        }
    });
    if !batch.is_empty() {
        merge_unique(direct_out, &batch);
    }
}

/// Soundly collapses all remaining nested field entries of `flow` into its
/// direct root sets when projecting through a k-limited `src_wild` edge.
pub(super) fn flatten_flow_into_direct(flow: &mut ExprFlowVal) {
    let mut sinks = Vec::new();
    for (_, vals) in flow.field_sinks.iter() {
        sinks.extend_from_slice(vals);
    }
    merge_unique(&mut flow.sinks, &sinks);
    flow.field_sinks = IndexedPathMap::default();

    let mut fns = Vec::new();
    for (_, vals) in flow.field_fns.iter() {
        fns.extend_from_slice(vals);
    }
    merge_unique(&mut flow.fns, &fns);
    flow.field_fns = IndexedPathMap::default();

    for r in &mut flow.param_refs {
        r.src_wild = true;
        r.excluded_paths.clear();
    }
    let mut prefs = Vec::new();
    for (_, vals) in flow.field_param_refs.iter() {
        for r in vals {
            let mut next = r.clone();
            next.src_wild = true;
            next.excluded_paths.clear();
            prefs.push(next);
        }
    }
    merge_unique(&mut flow.param_refs, &prefs);
    flow.field_param_refs = IndexedPathMap::default();
    flow.collapsed = true;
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
