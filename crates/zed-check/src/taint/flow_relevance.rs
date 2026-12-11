//! `O(N log N)` excluded-path lattice operations and sound `O(|AST|)` taint
//! relevance prescan for fast-path skipping interprocedural alias resolution.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_syntax::ast::{Expr, ExprId, TypeId};

use super::analyze::TaintBuilder;
use super::transfer::direct_external_source_taint;

pub(super) fn merge_excluded(dst: &mut Vec<Vec<SymId>>, other: &[Vec<SymId>]) -> bool {
    let next = intersect_excluded_paths(dst, other);
    if next != *dst {
        *dst = next;
        true
    } else {
        false
    }
}

/// Computes the exact greatest-lower-bound intersection of two sorted minimal
/// excluded-path sets in `O((|a| + |b|) log(|a| + |b|))`.
pub(super) fn intersect_excluded_paths(a: &[Vec<SymId>], b: &[Vec<SymId>]) -> Vec<Vec<SymId>> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let set_a: FastHashSet<&[SymId]> = a.iter().map(Vec::as_slice).collect();
    let set_b: FastHashSet<&[SymId]> = b.iter().map(Vec::as_slice).collect();
    let mut raw: Vec<Vec<SymId>> = Vec::new();
    for e1 in a {
        if has_prefix_in(e1, &set_b) {
            raw.push(e1.clone());
        }
    }
    for e2 in b {
        if has_prefix_in(e2, &set_a) {
            raw.push(e2.clone());
        }
    }
    canonicalize_minimal_paths(&mut raw);
    raw
}

/// Inserts a single excluded path into a sorted minimal set in `O(log |dst|)`
/// search + in-place insertion without full re-sorting.
pub(super) fn add_excluded_path(dst: &mut Vec<Vec<SymId>>, path: &[SymId]) {
    if path.is_empty() {
        return;
    }
    for prefix_len in 1..=path.len() {
        if dst
            .binary_search_by(|ex| ex.as_slice().cmp(&path[..prefix_len]))
            .is_ok()
        {
            return;
        }
    }
    let pos = dst.partition_point(|ex| ex.as_slice() < path);
    let mut end = pos;
    while end < dst.len() && dst[end].starts_with(path) {
        end += 1;
    }
    if end > pos {
        dst[pos] = path.to_vec();
        if end > pos + 1 {
            dst.drain(pos + 1..end);
        }
    } else {
        dst.insert(pos, path.to_vec());
    }
}

/// Inserts a batch of excluded paths in `O((|dst| + |paths|) log(|dst| + |paths|))`
/// while maintaining sorted minimal prefix-free form.
pub(super) fn add_excluded_paths_batch(dst: &mut Vec<Vec<SymId>>, paths: &[Vec<SymId>]) {
    if paths.is_empty() {
        return;
    }
    if paths.len() <= 2 {
        for p in paths {
            add_excluded_path(dst, p);
        }
        return;
    }
    for p in paths {
        if !p.is_empty() {
            dst.push(p.clone());
        }
    }
    canonicalize_minimal_paths(dst);
}

/// Projects sorted minimal `excluded` paths along `step` in `O(|step| log |excluded| + |matches|)`.
pub(super) fn project_excluded_paths(
    excluded: &[Vec<SymId>],
    step: &[SymId],
) -> Option<Vec<Vec<SymId>>> {
    if excluded.is_empty() {
        return Some(Vec::new());
    }
    for prefix_len in 1..=step.len() {
        if excluded
            .binary_search_by(|ex| ex.as_slice().cmp(&step[..prefix_len]))
            .is_ok()
        {
            return None;
        }
    }
    let start = excluded.partition_point(|ex| ex.as_slice() < step);
    let mut rem = Vec::new();
    for ex in &excluded[start..] {
        if !ex.starts_with(step) {
            break;
        }
        if ex.len() > step.len() {
            rem.push(ex[step.len()..].to_vec());
        }
    }
    Some(rem)
}

/// Returns `true` iff any non-empty prefix of `path` belongs to `set`.
#[inline]
pub(super) fn has_prefix_in(path: &[SymId], set: &FastHashSet<&[SymId]>) -> bool {
    for len in 1..=path.len() {
        if set.contains(&path[..len]) {
            return true;
        }
    }
    false
}

/// Sorts `paths` lexicographically and drops duplicates and strict extensions
/// of earlier prefixes in `O(N log N)`.
fn canonicalize_minimal_paths(paths: &mut Vec<Vec<SymId>>) {
    paths.sort();
    let mut out: Vec<Vec<SymId>> = Vec::with_capacity(paths.len());
    for p in paths.drain(..) {
        if p.is_empty() {
            continue;
        }
        if out.last().is_some_and(|prev| p.starts_with(prev)) {
            continue;
        }
        out.push(p);
    }
    *paths = out;
}

/// Sound `O(|AST|)` fast-path predicate returning `true` iff the unit contains
/// ANY taint source, taint sink reference, prelude sanitizer reference,
/// `@taint`/`@secret`/`@cryptosafe`/`@sanitizer`/`@foreign` annotation or facet,
/// or lattice overflow. When `false`, skipping interprocedural
/// `resolve_all_sink_and_fn_flows` is 100% semantically identical.
pub(super) fn unit_has_taint_relevance(b: &TaintBuilder<'_>) -> bool {
    if b.lattice.overflowed() || !b.port_defs.is_empty() || !b.sanitizers.is_empty() {
        return true;
    }
    if any_node_or_type_has_taint(b) {
        return true;
    }
    let sink_or_san = collect_sink_and_sanitizer_names(b);
    for raw in 0..b.ast.expr_count() {
        let eid = ExprId(raw as u32);
        if expr_has_taint_relevance(b, eid, &sink_or_san) {
            return true;
        }
    }
    false
}

fn any_node_or_type_has_taint(b: &TaintBuilder<'_>) -> bool {
    for m in &b.nodes {
        if m.is_sanitizer
            || m.in_cryptosafe
            || m.is_foreign_source
            || m.declared_annot_taint.is_some()
            || m.declared_ret_taint.is_some()
            || m.params.iter().any(|p| p.declared_taint.is_some())
        {
            return true;
        }
    }
    for raw in 0..b.ast.type_count() {
        if let Some(facets) = b.ast.type_facets(TypeId(raw as u32))
            && facets
                .iter()
                .any(|f| matches!(b.interner.resolve(f.facet), Some("taint" | "secret")))
        {
            return true;
        }
    }
    false
}

fn collect_sink_and_sanitizer_names<'a>(b: &'a TaintBuilder<'_>) -> FastHashSet<&'a str> {
    let mut names = FastHashSet::default();
    for rule in &b.config.sinks {
        names.insert(rule.name.as_str());
    }
    for san in &b.config.prelude_sanitizers {
        names.insert(san.as_str());
    }
    names
}

fn expr_has_taint_relevance(
    b: &TaintBuilder<'_>,
    eid: ExprId,
    sink_or_san: &FastHashSet<&str>,
) -> bool {
    if !direct_external_source_taint(b.ast, b.resolved, b.effects, &b.port_defs, eid, b.interner)
        .is_clean()
    {
        return true;
    }
    match b.ast.expr(eid) {
        Some(
            Expr::WithFacet { facet, .. }
            | Expr::Without { facet, .. }
            | Expr::ReadFacet { facet, .. },
        ) => matches!(
            b.interner.resolve(*facet),
            Some("taint" | "secret" | "cryptosafe" | "inStream" | "pull" | "store")
        ),
        Some(Expr::Annotated { annots, .. }) => annots.iter().any(|a| {
            matches!(
                b.interner.resolve(a.name),
                Some("taint" | "secret" | "cryptosafe" | "sanitizer" | "foreign")
            )
        }),
        Some(
            Expr::Name(sym)
            | Expr::MethodCall { method: sym, .. }
            | Expr::MutMethodCall { method: sym, .. }
            | Expr::InfixCall { op: sym, .. },
        ) => {
            !sink_or_san.is_empty()
                && b.interner
                    .resolve(*sym)
                    .is_some_and(|n| sink_or_san.contains(n))
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn excluded_paths_batch_intersect_and_project_canonical() {
        let s = |n: u32| SymId(n);
        let mut dst = Vec::new();
        let batch: Vec<Vec<SymId>> = (1..=10)
            .map(|i| vec![s(i)])
            .chain([vec![s(2), s(99)], vec![]])
            .collect();
        add_excluded_paths_batch(&mut dst, &batch);
        assert_eq!(dst.len(), 10);
        assert_eq!(project_excluded_paths(&dst, &[s(2)]), None);
        assert_eq!(project_excluded_paths(&dst, &[s(2), s(7)]), None);
        assert_eq!(project_excluded_paths(&dst, &[s(99)]), Some(Vec::new()));

        let a = vec![vec![s(1)], vec![s(2), s(3)]];
        let b = vec![vec![s(1), s(4)], vec![s(2)]];
        assert_eq!(
            intersect_excluded_paths(&a, &b),
            vec![vec![s(1), s(4)], vec![s(2), s(3)]]
        );
        let nested = vec![vec![s(5), s(6), s(7)]];
        assert_eq!(
            project_excluded_paths(&nested, &[s(5)]),
            Some(vec![vec![s(6), s(7)]])
        );
        let mut small = Vec::new();
        add_excluded_paths_batch(&mut small, &[vec![s(1), s(2)], vec![s(1)]]);
        assert_eq!(small, vec![vec![s(1)]]);
        add_excluded_path(&mut small, &[]);
        add_excluded_path(&mut small, &[s(1), s(3)]);
        assert_eq!(small, vec![vec![s(1)]]);
    }
}
