//! Iterative Tarjan SCC guarded left-recursion analysis for user grammars.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use super::error::GrammarVerifyError;
use super::ir::{GExpr, GExprId, RepeatKind, UserGrammarSpec};
use super::verify::RuleIndex;

/// Left-recursion analysis summary: `(scc_index_per_rule, sorted_scc_rule_names)`.
pub(super) type LrSccResult = (Vec<Option<usize>>, Vec<Vec<String>>);

/// Verifies all left-recursive cycles are guarded (productive and consuming).
pub(super) fn verify_left_recursion(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    expr_null: &[bool],
) -> Result<LrSccResult, GrammarVerifyError> {
    let n = spec.rules.len();
    let mut left_adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut zero_adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (ri, rule) in spec.rules.iter().enumerate() {
        collect_left_edges(spec, index, expr_null, rule.body, &mut left_adj[ri]);
        collect_zero_suffix_left_edges(spec, index, expr_null, rule.body, &mut zero_adj[ri]);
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

    let productive = compute_productive_rules(spec, index);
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
    out: &mut Vec<usize>,
) {
    let mut seen = BTreeSet::new();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::Choice { start, len } => {
                stack.extend_from_slice(spec.child_slice(*start, *len));
            }
            GExpr::Seq { start, len } => {
                for &c in spec.child_slice(*start, *len) {
                    stack.push(c);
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

fn collect_zero_suffix_left_edges(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    expr_null: &[bool],
    root: GExprId,
    out: &mut Vec<usize>,
) {
    let mut seen = BTreeSet::new();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::Choice { start, len } => {
                stack.extend_from_slice(spec.child_slice(*start, *len));
            }
            GExpr::Seq { start, len } => {
                let kids = spec.child_slice(*start, *len);
                let mut prefix_null = true;
                for (i, &c) in kids.iter().enumerate() {
                    if !prefix_null {
                        break;
                    }
                    if kids[i + 1..].iter().all(|k| expr_null[k.0 as usize]) {
                        stack.push(c);
                    }
                    prefix_null = expr_null[c.0 as usize];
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

fn compute_productive_rules(spec: &UserGrammarSpec, index: &RuleIndex) -> Vec<bool> {
    let mut rule_prod = vec![false; spec.rules.len()];
    let mut expr_prod = vec![false; spec.exprs.len()];
    let mut changed = true;
    while changed {
        changed = false;
        for (ei, expr) in spec.exprs.iter().enumerate() {
            if expr_prod[ei] {
                continue;
            }
            let p = match expr {
                GExpr::Literal(_) | GExpr::BytesLit(_) | GExpr::CharClass(_) | GExpr::Scalar(_) => {
                    true
                }
                GExpr::RuleRef(sym) => index.lookup(*sym).is_some_and(|ri| rule_prod[ri]),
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
                changed = true;
            }
        }
        for (ri, rule) in spec.rules.iter().enumerate() {
            if !rule_prod[ri] && expr_prod[rule.body.0 as usize] {
                rule_prod[ri] = true;
                changed = true;
            }
        }
    }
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
    let t = match &spec.exprs[alt.0 as usize] {
        GExpr::RuleRef(s) => index.lookup(*s).map_or(alt, |r| spec.rules[r].body),
        GExpr::Item { primary, .. } => *primary,
        _ => alt,
    };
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

/// Returns `true` if `id` or any descendant item carries a `with alt(...)` hint.
pub(super) fn has_hint_alt(spec: &UserGrammarSpec, id: GExprId) -> bool {
    let mut stack = vec![id];
    while let Some(cur) = stack.pop() {
        match spec.exprs[cur.0 as usize] {
            GExpr::Item {
                primary,
                facets_start: s,
                facets_len: l,
                ..
            } => {
                if spec
                    .item_facets(s, l)
                    .iter()
                    .any(|f| matches!(f, super::ir::GrammarFacet::HintAlt(_)))
                {
                    return true;
                }
                stack.push(primary);
            }
            GExpr::Seq { start, len } => stack.extend_from_slice(spec.child_slice(start, len)),
            _ => {}
        }
    }
    false
}
