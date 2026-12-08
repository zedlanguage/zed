//! Iterative first-set and continuation-set LFPs for user grammars.

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, VecDeque};

use super::charset::CharSet256;
use super::ir::{GExpr, GExprId, RepeatKind, RuleKind, UserGrammarSpec};
use super::verify::RuleIndex;
use super::verify_lr::{RuleGraph, run_scc_bottom_up};

/// Computes exact `first_set` bitmaps for all expressions and rules in `O(V + E)`
/// via bottom-up SCC-topological propagation.
pub(super) fn compute_first_sets(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    graph: &RuleGraph,
    expr_null: &[bool],
) -> (Vec<CharSet256>, Vec<CharSet256>) {
    let mut rule_first = vec![CharSet256::empty(); spec.rules.len()];
    let mut expr_first = vec![CharSet256::empty(); spec.exprs.len()];
    run_scc_bottom_up(graph, |ri| {
        for &id in &graph.rule_exprs[ri] {
            let ei = id.0 as usize;
            expr_first[ei] = step_expr_first(
                spec,
                index,
                &spec.exprs[ei],
                expr_null,
                &rule_first,
                &expr_first,
                expr_first[ei],
            );
        }
        rule_first[ri].union_with(expr_first[spec.rules[ri].body.0 as usize])
    });
    (rule_first, expr_first)
}

fn step_expr_first(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    expr: &GExpr,
    expr_null: &[bool],
    rule_first: &[CharSet256],
    expr_first: &[CharSet256],
    mut cur: CharSet256,
) -> CharSet256 {
    match expr {
        GExpr::Literal(s) => {
            if let Some(ch) = s.chars().next() {
                cur.insert_char(ch);
            }
        }
        GExpr::BytesLit(b) => {
            if let Some(&first_b) = b.first() {
                cur.insert_byte(first_b);
            }
        }
        GExpr::CharClass(cc) => _ = cur.union_with(CharSet256::from_char_class(*cc)),
        GExpr::Scalar(sc) => _ = cur.union_with(CharSet256::from_text_scalar_first(*sc)),
        GExpr::RuleRef(sym) => {
            if let Some(ri) = index.lookup(*sym) {
                cur.union_with(rule_first[ri]);
            }
        }
        GExpr::Choice { start, len } => {
            for &c in spec.child_slice(*start, *len) {
                cur.union_with(expr_first[c.0 as usize]);
            }
        }
        GExpr::Seq { start, len } => {
            for &c in spec.child_slice(*start, *len) {
                cur.union_with(expr_first[c.0 as usize]);
                if !expr_null[c.0 as usize] {
                    break;
                }
            }
        }
        GExpr::Item { primary, .. } => _ = cur.union_with(expr_first[primary.0 as usize]),
    }
    cur
}

/// Computes the greedy continuation character set that could merge with a following
/// item in a phrase grammar when concatenated without whitespace (`O(V + E)`).
pub(super) fn compute_continuation_sets(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    graph: &RuleGraph,
    expr_null: &[bool],
    expr_first: &[CharSet256],
    lr_scc: &[Option<usize>],
    lr_ext: &[CharSet256],
) -> (Vec<CharSet256>, Vec<CharSet256>) {
    let mut rule_cont: Vec<CharSet256> = spec
        .rules
        .iter()
        .enumerate()
        .map(|(ri, r)| {
            (r.kind == RuleKind::Token)
                .then(|| lr_scc[ri])
                .flatten()
                .map_or(CharSet256::empty(), |s| lr_ext[s])
        })
        .collect();
    let mut expr_cont = vec![CharSet256::empty(); spec.exprs.len()];
    run_scc_bottom_up(graph, |ri| {
        for &id in &graph.rule_exprs[ri] {
            let ei = id.0 as usize;
            expr_cont[ei] = step_expr_continue(
                spec,
                index,
                ei,
                expr_null,
                expr_first,
                &rule_cont,
                &expr_cont,
                expr_cont[ei],
            );
        }
        rule_cont[ri].union_with(expr_cont[spec.rules[ri].body.0 as usize])
    });
    (rule_cont, expr_cont)
}

#[expect(
    clippy::too_many_arguments,
    reason = "continuation transfer reads spec, index, nullability, first sets, and current rule/expr maps"
)]
fn step_expr_continue(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    ei: usize,
    expr_null: &[bool],
    expr_first: &[CharSet256],
    rule_cont: &[CharSet256],
    expr_cont: &[CharSet256],
    mut cur: CharSet256,
) -> CharSet256 {
    match &spec.exprs[ei] {
        GExpr::Literal(_) | GExpr::BytesLit(_) | GExpr::CharClass(_) => {}
        GExpr::Scalar(sc) => _ = cur.union_with(CharSet256::from_text_scalar_continue(*sc)),
        GExpr::RuleRef(sym) => {
            if let Some(ri) = index.lookup(*sym) {
                cur.union_with(rule_cont[ri]);
            }
        }
        GExpr::Choice { start, len } => {
            let is_null = expr_null[ei];
            for &c in spec.child_slice(*start, *len) {
                cur.union_with(expr_cont[c.0 as usize]);
                if is_null {
                    cur.union_with(expr_first[c.0 as usize]);
                }
            }
        }
        GExpr::Seq { start, len } => {
            for &c in spec.child_slice(*start, *len).iter().rev() {
                cur.union_with(expr_cont[c.0 as usize]);
                if !expr_null[c.0 as usize] {
                    break;
                }
            }
        }
        GExpr::Item {
            primary,
            repeat,
            sep,
            ..
        } => {
            cur.union_with(expr_cont[primary.0 as usize]);
            match (repeat, sep) {
                (RepeatKind::ZeroOrMore | RepeatKind::OneOrMore | RepeatKind::Optional, None) => {
                    cur.union_with(expr_first[primary.0 as usize]);
                }
                (RepeatKind::ZeroOrMore, Some(sep_id)) => {
                    cur.union_with(expr_first[sep_id.0 as usize]);
                    cur.union_with(expr_first[primary.0 as usize]);
                }
                (_, Some(sep_id)) => {
                    cur.union_with(expr_first[sep_id.0 as usize]);
                    if expr_null[sep_id.0 as usize] {
                        cur.union_with(expr_first[primary.0 as usize]);
                    }
                }
                (RepeatKind::One, None) => {}
            }
        }
    }
    cur
}

/// Computes per-rule cross-rule `(follow_ws, follow_nows)` character sets in
/// `O(V + E)` via top-down SCC-topological propagation with a cyclic worklist.
pub(super) fn compute_follow_sets(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    graph: &RuleGraph,
    expr_null: &[bool],
    expr_first: &[CharSet256],
    ws_tok: &[bool],
) -> Vec<(CharSet256, CharSet256)> {
    let mut rule_follow = vec![(CharSet256::empty(), CharSet256::empty()); spec.rules.len()];
    let mut stack: Vec<(GExprId, CharSet256, CharSet256)> = Vec::new();
    let mut queue: VecDeque<usize> = VecDeque::new();
    let mut in_q = vec![false; spec.rules.len()];
    for (ci, scc) in graph.sccs.iter().enumerate().rev() {
        if !graph.scc_cyclic[ci] {
            for &ri in scc {
                propagate_rule_follow(
                    spec,
                    index,
                    expr_null,
                    expr_first,
                    ws_tok,
                    &graph.scc_of_rule,
                    ci,
                    ri,
                    &mut rule_follow,
                    &mut stack,
                    None,
                );
            }
            continue;
        }
        for &ri in scc {
            queue.push_back(ri);
            in_q[ri] = true;
        }
        while let Some(ri) = queue.pop_front() {
            in_q[ri] = false;
            propagate_rule_follow(
                spec,
                index,
                expr_null,
                expr_first,
                ws_tok,
                &graph.scc_of_rule,
                ci,
                ri,
                &mut rule_follow,
                &mut stack,
                Some((&mut queue, &mut in_q)),
            );
        }
    }
    rule_follow
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-rule FOLLOW propagation updates (follow_ws, follow_nows) using shared scratch"
)]
fn propagate_rule_follow(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    expr_null: &[bool],
    expr_first: &[CharSet256],
    ws_tok: &[bool],
    scc_of_rule: &[usize],
    cur_ci: usize,
    ri: usize,
    rule_follow: &mut [(CharSet256, CharSet256)],
    stack: &mut Vec<(GExprId, CharSet256, CharSet256)>,
    mut work: Option<(&mut VecDeque<usize>, &mut [bool])>,
) {
    let rule = &spec.rules[ri];
    let skip_ws = rule.kind == RuleKind::StructPhrase;
    stack.clear();
    let (r_ws, r_nows) = rule_follow[ri];
    stack.push((rule.body, r_ws, r_nows));
    while let Some((id, f_ws, f_nows)) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::RuleRef(sym) => {
                if let Some(t) = index.lookup(*sym) {
                    let mut grew = rule_follow[t].1.union_with(f_nows);
                    if !ws_tok[t] && rule_follow[t].0.union_with(f_ws) {
                        grew = true;
                    }
                    if grew
                        && scc_of_rule[t] == cur_ci
                        && let Some((q, in_q)) = work.as_mut()
                        && !in_q[t]
                    {
                        in_q[t] = true;
                        q.push_back(t);
                    }
                }
            }
            GExpr::Choice { start, len } => {
                for &alt in spec.child_slice(*start, *len) {
                    stack.push((alt, f_ws, f_nows));
                }
            }
            GExpr::Seq { start, len } => push_follow_seq(
                spec.child_slice(*start, *len),
                expr_null,
                expr_first,
                skip_ws,
                (f_ws, f_nows),
                stack,
            ),
            GExpr::Item {
                primary,
                repeat,
                sep,
                ..
            } => push_follow_item(
                (*primary, *repeat, *sep),
                (expr_null, expr_first),
                skip_ws,
                (f_ws, f_nows),
                stack,
            ),
            GExpr::Literal(_) | GExpr::BytesLit(_) | GExpr::CharClass(_) | GExpr::Scalar(_) => {}
        }
    }
}

fn push_follow_seq(
    kids: &[GExprId],
    expr_null: &[bool],
    expr_first: &[CharSet256],
    skip_ws: bool,
    (mut cur_ws, mut cur_nows): (CharSet256, CharSet256),
    stack: &mut Vec<(GExprId, CharSet256, CharSet256)>,
) {
    for &c in kids.iter().rev() {
        stack.push((c, cur_ws, cur_nows));
        let cf = expr_first[c.0 as usize];
        let (same, other) = if skip_ws {
            (&mut cur_ws, &mut cur_nows)
        } else {
            (&mut cur_nows, &mut cur_ws)
        };
        if expr_null[c.0 as usize] {
            let _ = same.union_with(cf);
        } else {
            *same = cf;
            *other = CharSet256::empty();
        }
    }
}

fn push_follow_item(
    (primary, repeat, sep): (GExprId, RepeatKind, Option<GExprId>),
    (expr_null, expr_first): (&[bool], &[CharSet256]),
    skip_ws: bool,
    (mut p_ws, mut p_nows): (CharSet256, CharSet256),
    stack: &mut Vec<(GExprId, CharSet256, CharSet256)>,
) {
    let dst = if skip_ws { &mut p_ws } else { &mut p_nows };
    if let Some(sep_id) = sep {
        let _ = dst.union_with(expr_first[sep_id.0 as usize]);
        if expr_null[sep_id.0 as usize] {
            let _ = dst.union_with(expr_first[primary.0 as usize]);
        }
        let pf = expr_first[primary.0 as usize];
        let (mut s_ws, mut s_nows) = if skip_ws {
            (pf, CharSet256::empty())
        } else {
            (CharSet256::empty(), pf)
        };
        if expr_null[primary.0 as usize] {
            let _ = s_ws.union_with(p_ws);
            let _ = s_nows.union_with(p_nows);
        }
        stack.push((sep_id, s_ws, s_nows));
    } else if matches!(repeat, RepeatKind::ZeroOrMore | RepeatKind::OneOrMore) {
        let _ = dst.union_with(expr_first[primary.0 as usize]);
    }
    stack.push((primary, p_ws, p_nows));
}

/// Collects the full alphabet of characters producible by a `RuleKind::Token` sub-expression.
pub(super) fn collect_token_all_chars(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    root: GExprId,
) -> Option<CharSet256> {
    let mut visited = BTreeSet::new();
    let (mut set, mut stack) = (CharSet256::empty(), vec![root]);
    while let Some(id) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::CharClass(cc) => _ = set.union_with(CharSet256::from_char_class(*cc)),
            GExpr::Literal(s) => s.chars().for_each(|ch| set.insert_char(ch)),
            GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
                stack.extend_from_slice(spec.child_slice(*start, *len));
            }
            GExpr::Item { primary, sep, .. } => {
                stack.extend(std::iter::once(*primary).chain(*sep));
            }
            GExpr::RuleRef(sym) => {
                let ri = index.lookup(*sym)?;
                if spec.rules[ri].kind != RuleKind::Token {
                    return None;
                }
                if visited.insert(ri) {
                    stack.push(spec.rules[ri].body);
                }
            }
            _ => return None,
        }
    }
    Some(set)
}

pub(super) enum PrefixShape {
    FixedLit(String),
    TokenThenLit(CharSet256, char, bool),
    Other,
}

pub(super) fn leading_literal(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    mut cur: GExprId,
) -> Option<String> {
    let mut seen = BTreeSet::new();
    while seen.insert(cur.0) {
        match &spec.exprs[cur.0 as usize] {
            GExpr::Literal(s) if !s.is_empty() => return Some(s.clone()),
            GExpr::Item {
                primary, repeat, ..
            } if *repeat == RepeatKind::One => cur = *primary,
            GExpr::RuleRef(sym) => cur = spec.rules[index.lookup(*sym)?].body,
            GExpr::Seq { start, len } => cur = *spec.child_slice(*start, *len).first()?,
            _ => break,
        }
    }
    None
}

pub(super) fn compute_prefix_shape(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    mut cur: GExprId,
    mut ws: bool,
) -> PrefixShape {
    let mut seen = BTreeSet::new();
    while seen.insert(cur.0) {
        match &spec.exprs[cur.0 as usize] {
            GExpr::Literal(s) if !s.is_empty() => return PrefixShape::FixedLit(s.clone()),
            GExpr::RuleRef(sym) => match index.lookup(*sym) {
                Some(ri) => {
                    ws = spec.rules[ri].kind == RuleKind::StructPhrase;
                    cur = spec.rules[ri].body;
                }
                None => break,
            },
            GExpr::Item {
                primary, repeat, ..
            } if *repeat == RepeatKind::One => cur = *primary,
            GExpr::Seq { start, len } => {
                let kids = spec.child_slice(*start, *len);
                let Some(&first) = kids.first() else { break };
                if let Some(lit) = leading_literal(spec, index, first) {
                    return PrefixShape::FixedLit(lit);
                }
                if let Some(&sec) = kids.get(1)
                    && let Some(d) =
                        leading_literal(spec, index, sec).and_then(|l| l.chars().next())
                    && let Some(tok) = collect_token_all_chars(spec, index, first)
                    && !tok.contains_char(d)
                {
                    return PrefixShape::TokenThenLit(tok, d, ws);
                }
                break;
            }
            _ => break,
        }
    }
    PrefixShape::Other
}

pub(super) fn prefix_shapes_disjoint(a: &PrefixShape, b: &PrefixShape) -> bool {
    match (a, b) {
        (PrefixShape::FixedLit(la), PrefixShape::FixedLit(lb)) => {
            !la.starts_with(lb.as_str()) && !lb.starts_with(la.as_str())
        }
        (PrefixShape::TokenThenLit(tc, d, ws), PrefixShape::FixedLit(lit))
        | (PrefixShape::FixedLit(lit), PrefixShape::TokenThenLit(tc, d, ws)) => {
            let mut rem = lit.as_str();
            while let Some(ch) = rem.chars().next()
                && tc.contains_char(ch)
            {
                rem = &rem[ch.len_utf8()..];
            }
            if *ws {
                rem = rem.trim_start_matches(|c: char| c.is_ascii_whitespace());
            }
            rem.chars().next().is_some_and(|ch| ch != *d)
        }
        _ => false,
    }
}
