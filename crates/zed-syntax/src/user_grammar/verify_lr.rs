//! Iterative Tarjan SCC guarded left-recursion analysis for user grammars.

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, VecDeque};

use super::charset::CharSet256;
use super::error::GrammarVerifyError;
use super::ir::{GExpr, GExprId, RepeatKind, UserGrammarSpec};
use super::verify::RuleIndex;
use super::verify_disjoint_lr::tail_first_set;

/// Left-recursion analysis summary: `(scc_index_per_rule, sorted_scc_rule_names)`.
pub(super) type LrSccResult = (Vec<Option<usize>>, Vec<Vec<String>>);

/// Precomputed rule-dependency SCC condensation, intra-SCC reverse dependencies,
/// and per-rule post-order expression lists enabling strictly `O(V + E)` dataflow.
pub(super) struct RuleGraph {
    /// SCCs in reverse topological order (callees before callers).
    pub(super) sccs: Vec<Vec<usize>>,
    /// SCC index for each rule.
    pub(super) scc_of_rule: Vec<usize>,
    /// `true` iff `sccs[ci]` contains a cycle (size > 1 or self-loop).
    pub(super) scc_cyclic: Vec<bool>,
    /// Intra-SCC reverse-dependency lists (`callee -> callers in same cyclic SCC`).
    pub(super) rev_in_scc: Vec<Vec<usize>>,
    /// Bottom-up post-order expression IDs for each rule's body.
    pub(super) rule_exprs: Vec<Vec<GExprId>>,
}

/// Builds the rule-dependency SCC condensation and per-rule post-order tables in `O(V + E)`.
pub(super) fn build_rule_graph(spec: &UserGrammarSpec, index: &RuleIndex) -> RuleGraph {
    let n = spec.rules.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut rule_exprs: Vec<Vec<GExprId>> = vec![Vec::new(); n];
    for (ri, rule) in spec.rules.iter().enumerate() {
        collect_rule_postorder(spec, index, rule.body, &mut adj[ri], &mut rule_exprs[ri]);
    }
    let sccs = tarjan_sccs_iterative(&adj);
    let mut scc_of_rule = vec![0usize; n];
    let mut scc_cyclic = Vec::with_capacity(sccs.len());
    for (ci, comp) in sccs.iter().enumerate() {
        for &r in comp {
            scc_of_rule[r] = ci;
        }
        scc_cyclic.push(comp.len() > 1 || (comp.len() == 1 && adj[comp[0]].contains(&comp[0])));
    }
    let mut rev_in_scc: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (ri, deps) in adj.iter().enumerate() {
        let ci = scc_of_rule[ri];
        if scc_cyclic[ci] {
            for &dep in deps {
                if scc_of_rule[dep] == ci {
                    rev_in_scc[dep].push(ri);
                }
            }
        }
    }
    RuleGraph {
        sccs,
        scc_of_rule,
        scc_cyclic,
        rev_in_scc,
        rule_exprs,
    }
}

fn collect_rule_postorder(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    body: GExprId,
    deps_out: &mut Vec<usize>,
    exprs_out: &mut Vec<GExprId>,
) {
    let mut seen_deps = BTreeSet::new();
    let mut stack = vec![(body, false)];
    while let Some((id, ready)) = stack.pop() {
        if ready {
            exprs_out.push(id);
            continue;
        }
        stack.push((id, true));
        match &spec.exprs[id.0 as usize] {
            GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
                for &c in spec.child_slice(*start, *len).iter().rev() {
                    stack.push((c, false));
                }
            }
            GExpr::Item { primary, sep, .. } => {
                if let Some(s) = sep {
                    stack.push((*s, false));
                }
                stack.push((*primary, false));
            }
            GExpr::RuleRef(sym) => {
                if let Some(target) = index.lookup(*sym)
                    && seen_deps.insert(target)
                {
                    deps_out.push(target);
                }
            }
            GExpr::Literal(_) | GExpr::BytesLit(_) | GExpr::CharClass(_) | GExpr::Scalar(_) => {}
        }
    }
}

/// Runs a bottom-up monotone rule transfer over SCCs in topological order
/// (1 pass per acyclic rule; reverse-dependency worklist inside cyclic SCCs).
pub(super) fn run_scc_bottom_up(graph: &RuleGraph, mut step_rule: impl FnMut(usize) -> bool) {
    let mut queue: VecDeque<usize> = VecDeque::new();
    let mut in_q = vec![false; graph.scc_of_rule.len()];
    for (ci, scc) in graph.sccs.iter().enumerate() {
        if !graph.scc_cyclic[ci] {
            for &ri in scc {
                let _ = step_rule(ri);
            }
            continue;
        }
        for &ri in scc {
            queue.push_back(ri);
            in_q[ri] = true;
        }
        while let Some(ri) = queue.pop_front() {
            in_q[ri] = false;
            if step_rule(ri) {
                for &caller in &graph.rev_in_scc[ri] {
                    if !in_q[caller] {
                        in_q[caller] = true;
                        queue.push_back(caller);
                    }
                }
            }
        }
    }
}

/// Verifies all left-recursive cycles are guarded (productive and consuming).
pub(super) fn verify_left_recursion(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    graph: &RuleGraph,
    expr_null: &[bool],
) -> Result<LrSccResult, GrammarVerifyError> {
    let n = spec.rules.len();
    let mut left_adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut zero_adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (ri, rule) in spec.rules.iter().enumerate() {
        collect_left_edges(spec, index, expr_null, rule.body, false, &mut left_adj[ri]);
        collect_left_edges(spec, index, expr_null, rule.body, true, &mut zero_adj[ri]);
    }
    let sccs = tarjan_sccs_iterative(&left_adj);
    let zero_sccs = tarjan_sccs_iterative(&zero_adj);
    for comp in &zero_sccs {
        let cyclic = comp.len() > 1 || (comp.len() == 1 && zero_adj[comp[0]].contains(&comp[0]));
        if cyclic {
            let mut names: Vec<String> = comp
                .iter()
                .map(|&r| spec.sym_str(spec.rules[r].name).to_owned())
                .collect();
            names.sort();
            return Err(GrammarVerifyError::UnguardedLeftRecursion { cycle: names });
        }
    }

    let productive = compute_productive_rules(spec, index, graph);
    let mut lr_scc_of_rule = vec![None; n];
    let mut lr_sccs = Vec::new();
    for comp in sccs {
        let cyclic = comp.len() > 1 || (comp.len() == 1 && left_adj[comp[0]].contains(&comp[0]));
        if !cyclic {
            continue;
        }
        let mut names: Vec<String> = comp
            .iter()
            .map(|&r| spec.sym_str(spec.rules[r].name).to_owned())
            .collect();
        names.sort();
        if comp.iter().any(|&r| !productive[r]) {
            return Err(GrammarVerifyError::UnguardedLeftRecursion { cycle: names });
        }
        let scc_idx = lr_sccs.len();
        for &r in &comp {
            lr_scc_of_rule[r] = Some(scc_idx);
        }
        lr_sccs.push(names);
    }
    Ok((lr_scc_of_rule, lr_sccs))
}

fn collect_left_edges(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    expr_null: &[bool],
    root: GExprId,
    zero_suffix_only: bool,
    out: &mut Vec<usize>,
) {
    let mut seen = BTreeSet::new();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::Choice { start, len } => stack.extend_from_slice(spec.child_slice(*start, *len)),
            GExpr::Seq { start, len } => {
                let kids = spec.child_slice(*start, *len);
                let min_i = if zero_suffix_only {
                    kids.iter()
                        .rposition(|k| !expr_null[k.0 as usize])
                        .unwrap_or(0)
                } else {
                    0
                };
                for (i, &c) in kids.iter().enumerate() {
                    if i >= min_i {
                        stack.push(c);
                    }
                    if !expr_null[c.0 as usize] {
                        break;
                    }
                }
            }
            GExpr::Item { primary, .. } => stack.push(*primary),
            GExpr::RuleRef(sym) => {
                if let Some(target) = index.lookup(*sym)
                    && seen.insert(target)
                {
                    out.push(target);
                }
            }
            GExpr::Literal(_) | GExpr::BytesLit(_) | GExpr::CharClass(_) | GExpr::Scalar(_) => {}
        }
    }
}

fn compute_productive_rules(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    graph: &RuleGraph,
) -> Vec<bool> {
    let mut rule_prod = vec![false; spec.rules.len()];
    let mut expr_prod = vec![false; spec.exprs.len()];
    run_scc_bottom_up(graph, |ri| {
        for &id in &graph.rule_exprs[ri] {
            let ei = id.0 as usize;
            if expr_prod[ei] {
                continue;
            }
            let p = match &spec.exprs[ei] {
                GExpr::Literal(_) | GExpr::BytesLit(_) | GExpr::CharClass(_) | GExpr::Scalar(_) => {
                    true
                }
                GExpr::RuleRef(sym) => index.lookup(*sym).is_some_and(|r| rule_prod[r]),
                GExpr::Choice { start, len } => spec
                    .child_slice(*start, *len)
                    .iter()
                    .any(|c| expr_prod[c.0 as usize]),
                GExpr::Seq { start, len } => spec
                    .child_slice(*start, *len)
                    .iter()
                    .all(|c| expr_prod[c.0 as usize]),
                GExpr::Item {
                    primary, repeat, ..
                } => {
                    matches!(repeat, RepeatKind::ZeroOrMore | RepeatKind::Optional)
                        || expr_prod[primary.0 as usize]
                }
            };
            if p {
                expr_prod[ei] = true;
            }
        }
        let next = expr_prod[spec.rules[ri].body.0 as usize];
        let changed = !rule_prod[ri] && next;
        rule_prod[ri] = next;
        changed
    });
    rule_prod
}

fn tarjan_sccs_iterative(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = adj.len();
    let mut index_of = vec![u32::MAX; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut next_idx = 0u32;
    let mut out = Vec::new();

    for start in 0..n {
        if index_of[start] != u32::MAX {
            continue;
        }
        index_of[start] = next_idx;
        lowlink[start] = next_idx;
        next_idx += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));

        while let Some((v, ei)) = call_stack.last_mut() {
            let v_node = *v;
            if *ei < adj[v_node].len() {
                let w = adj[v_node][*ei];
                *ei += 1;
                if index_of[w] == u32::MAX {
                    index_of[w] = next_idx;
                    lowlink[w] = next_idx;
                    next_idx += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v_node] = lowlink[v_node].min(index_of[w]);
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[v_node]);
                }
                if lowlink[v_node] == index_of[v_node] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v_node {
                            break;
                        }
                    }
                    out.push(comp);
                }
            }
        }
    }
    out
}

/// Returns `true` if `alt` can begin with a reference to any rule inside `scc`
/// (advancing past leading nullable items in a sequence).
pub(super) fn alt_starts_in_scc(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    expr_null: &[bool],
    lr_scc: &[Option<usize>],
    alt: GExprId,
    scc: usize,
) -> bool {
    let (mut visited, mut stack) = (BTreeSet::new(), vec![alt]);
    while let Some(id) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::RuleRef(sym) => {
                if let Some(ri) = index.lookup(*sym) {
                    if lr_scc[ri] == Some(scc) {
                        return true;
                    } else if visited.insert(ri) {
                        stack.push(spec.rules[ri].body);
                    }
                }
            }
            GExpr::Item { primary, .. } => stack.push(*primary),
            GExpr::Seq { start, len } => {
                for &c in spec.child_slice(*start, *len) {
                    stack.push(c);
                    if !expr_null[c.0 as usize] {
                        break;
                    }
                }
            }
            GExpr::Choice { start, len } => {
                stack.extend_from_slice(spec.child_slice(*start, *len));
            }
            _ => {}
        }
    }
    false
}

/// Extracts the sequence children of a direct left-recursive alternative whose
/// first child is non-nullable and starts directly inside `scc`.
pub(super) fn lr_alt_kids<'a>(
    spec: &'a UserGrammarSpec,
    index: &RuleIndex,
    expr_null: &[bool],
    lr_scc: &[Option<usize>],
    alt: GExprId,
    scc: usize,
) -> Option<&'a [GExprId]> {
    let mut t = alt;
    let mut seen = BTreeSet::new();
    while seen.insert(t.0) {
        match spec.exprs[t.0 as usize] {
            GExpr::RuleRef(s) => match index.lookup(s) {
                Some(r) => t = spec.rules[r].body,
                None => break,
            },
            GExpr::Item {
                primary,
                repeat: RepeatKind::One,
                sep: None,
                ..
            } => t = primary,
            _ => break,
        }
    }
    match spec.exprs[t.0 as usize] {
        GExpr::Seq { start, len } if len >= 2 => {
            let kids = spec.child_slice(start, len);
            (!expr_null[kids[0].0 as usize]
                && alt_starts_in_scc(spec, index, expr_null, lr_scc, kids[0], scc))
            .then_some(kids)
        }
        _ => None,
    }
}

/// Computes the union of leading extension characters (`FIRST(suffix)`) for every
/// left-recursive reference inside each LR SCC by walking left-prefix spines in `O(V + E)`.
pub(super) fn compute_lr_ext_sets(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    expr_null: &[bool],
    expr_first: &[CharSet256],
    lr_scc: &[Option<usize>],
    scc_count: usize,
) -> Vec<CharSet256> {
    let mut lr_ext = vec![CharSet256::empty(); scc_count];
    let mut stack: Vec<(GExprId, CharSet256)> = Vec::new();
    for (ri, rule) in spec.rules.iter().enumerate() {
        let Some(scc) = lr_scc[ri] else {
            continue;
        };
        stack.clear();
        stack.push((rule.body, CharSet256::empty()));
        while let Some((id, suf)) = stack.pop() {
            match spec.exprs[id.0 as usize] {
                GExpr::RuleRef(sym) => {
                    if let Some(t) = index.lookup(sym)
                        && lr_scc[t] == Some(scc)
                    {
                        let _ = lr_ext[scc].union_with(suf);
                    }
                }
                GExpr::Choice { start, len } => {
                    for &c in spec.child_slice(start, len) {
                        stack.push((c, suf));
                    }
                }
                GExpr::Item {
                    primary,
                    repeat,
                    sep,
                    ..
                } => {
                    let mut psuf = suf;
                    if let Some(s) = sep {
                        let _ = psuf.union_with(expr_first[s.0 as usize]);
                        if expr_null[s.0 as usize] {
                            let _ = psuf.union_with(expr_first[primary.0 as usize]);
                        }
                    } else if matches!(repeat, RepeatKind::ZeroOrMore | RepeatKind::OneOrMore) {
                        let _ = psuf.union_with(expr_first[primary.0 as usize]);
                    }
                    stack.push((primary, psuf));
                }
                GExpr::Seq { start, len } => {
                    let kids = spec.child_slice(start, len);
                    if let Some(stop) = kids
                        .iter()
                        .position(|k| !expr_null[k.0 as usize])
                        .or_else(|| kids.len().checked_sub(1))
                    {
                        let (mut ksuf, tn) =
                            tail_first_set(expr_null, expr_first, &kids[stop + 1..]);
                        if tn {
                            let _ = ksuf.union_with(suf);
                        }
                        for &kid in kids[..=stop].iter().rev() {
                            stack.push((kid, ksuf));
                            if expr_null[kid.0 as usize] {
                                let _ = ksuf.union_with(expr_first[kid.0 as usize]);
                            } else {
                                ksuf = expr_first[kid.0 as usize];
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    lr_ext
}
