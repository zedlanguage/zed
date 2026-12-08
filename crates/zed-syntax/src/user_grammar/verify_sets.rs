//! Iterative first-set and continuation-set LFPs for user grammars.

#![forbid(unsafe_code)]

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

/// Computes per-rule cross-rule `FOLLOW` character sets in `O(V + E)` via top-down
/// SCC-topological propagation (callers before callees; local fixpoint on cyclic SCCs).
pub(super) fn compute_follow_sets(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    graph: &RuleGraph,
    expr_null: &[bool],
    expr_first: &[CharSet256],
    ws_tok: &[bool],
) -> Vec<CharSet256> {
    let mut rule_follow = vec![CharSet256::empty(); spec.rules.len()];
    let mut stack: Vec<(GExprId, CharSet256)> = Vec::new();
    for (ci, scc) in graph.sccs.iter().enumerate().rev() {
        loop {
            let mut changed = false;
            for &ri in scc {
                if propagate_rule_follow(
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
                ) {
                    changed = true;
                }
            }
            if !graph.scc_cyclic[ci] || !changed {
                break;
            }
        }
    }
    rule_follow
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-rule FOLLOW propagation updates target FOLLOW sets in place using shared scratch stack"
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
    rule_follow: &mut [CharSet256],
    stack: &mut Vec<(GExprId, CharSet256)>,
) -> bool {
    let mut changed_in_scc = false;
    let rule = &spec.rules[ri];
    let caller_is_token = rule.kind == RuleKind::Token;
    stack.clear();
    stack.push((rule.body, rule_follow[ri]));
    while let Some((id, follow)) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::RuleRef(sym) => {
                if let Some(target) = index.lookup(*sym)
                    && (caller_is_token || !ws_tok[target])
                    && rule_follow[target].union_with(follow)
                    && scc_of_rule[target] == cur_ci
                {
                    changed_in_scc = true;
                }
            }
            GExpr::Choice { start, len } => {
                for &alt in spec.child_slice(*start, *len) {
                    stack.push((alt, follow));
                }
            }
            GExpr::Seq { start, len } => {
                let mut cur_follow = follow;
                for &c in spec.child_slice(*start, *len).iter().rev() {
                    stack.push((c, cur_follow));
                    if expr_null[c.0 as usize] {
                        let _ = cur_follow.union_with(expr_first[c.0 as usize]);
                    } else {
                        cur_follow = expr_first[c.0 as usize];
                    }
                }
            }
            GExpr::Item {
                primary,
                repeat,
                sep,
                ..
            } => {
                let mut p_follow = follow;
                if let Some(sep_id) = *sep {
                    let _ = p_follow.union_with(expr_first[sep_id.0 as usize]);
                    if expr_null[sep_id.0 as usize] {
                        let _ = p_follow.union_with(expr_first[primary.0 as usize]);
                    }
                    let mut s_follow = expr_first[primary.0 as usize];
                    if expr_null[primary.0 as usize] {
                        let _ = s_follow.union_with(p_follow);
                    }
                    stack.push((sep_id, s_follow));
                } else if matches!(repeat, RepeatKind::ZeroOrMore | RepeatKind::OneOrMore) {
                    let _ = p_follow.union_with(expr_first[primary.0 as usize]);
                }
                stack.push((*primary, p_follow));
            }
            GExpr::Literal(_) | GExpr::BytesLit(_) | GExpr::CharClass(_) | GExpr::Scalar(_) => {}
        }
    }
    changed_in_scc
}

/// Collects the full alphabet of characters producible by a `RuleKind::Token` sub-expression.
pub(super) fn collect_token_all_chars(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    root: GExprId,
) -> Option<CharSet256> {
    let mut visited = vec![false; spec.rules.len()];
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
                if !std::mem::replace(&mut visited[ri], true) {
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
    TokenThenLit(CharSet256, u8, bool),
    Other,
}

pub(super) fn leading_literal(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    mut cur: GExprId,
) -> Option<String> {
    for _ in 0..8 {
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
    for _ in 0..8 {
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
                        leading_literal(spec, index, sec).and_then(|l| l.bytes().next())
                    && let Some(tok) = collect_token_all_chars(spec, index, first)
                    && !tok.contains_byte(d)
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
            let mut rem = lit.as_bytes();
            while let Some((&c, rest)) = rem.split_first()
                && tc.contains_byte(c)
            {
                rem = rest;
            }
            if *ws {
                rem = rem.trim_ascii_start();
            }
            rem.first().is_some_and(|&byte| byte != *d)
        }
        _ => false,
    }
}

pub(super) fn unwrap_one(spec: &UserGrammarSpec, mut id: GExprId) -> GExprId {
    for _ in 0..8 {
        match spec.exprs[id.0 as usize] {
            GExpr::Item {
                primary,
                repeat: RepeatKind::One,
                sep: None,
                ..
            } => id = primary,
            _ => break,
        }
    }
    id
}

pub(super) fn flatten_alt_seq(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    mut cur: GExprId,
) -> Vec<GExprId> {
    for _ in 0..8 {
        cur = unwrap_one(spec, cur);
        match &spec.exprs[cur.0 as usize] {
            GExpr::RuleRef(sym) => match index.lookup(*sym) {
                Some(ri) if spec.rules[ri].kind == RuleKind::StructPhrase => {
                    cur = spec.rules[ri].body;
                }
                _ => break,
            },
            GExpr::Seq { start, len } => return spec.child_slice(*start, *len).to_vec(),
            _ => break,
        }
    }
    vec![cur]
}

#[expect(
    clippy::too_many_arguments,
    reason = "pushes repeat/optional item primary and separator work items with LR-head tracking"
)]
pub(super) fn push_item_children(
    stack: &mut Vec<(GExprId, &[GExprId], CharSet256, bool)>,
    expr_null: &[bool],
    expr_first: &[CharSet256],
    primary: GExprId,
    repeat: RepeatKind,
    sep: Option<GExprId>,
    follow: CharSet256,
    primary_lr_head: bool,
) {
    let mut p_follow = follow;
    if let Some(sep_id) = sep {
        let _ = p_follow.union_with(expr_first[sep_id.0 as usize]);
        if expr_null[sep_id.0 as usize] {
            let _ = p_follow.union_with(expr_first[primary.0 as usize]);
        }
        let mut s_follow = expr_first[primary.0 as usize];
        if expr_null[primary.0 as usize] {
            let _ = s_follow.union_with(p_follow);
        }
        stack.push((sep_id, &[], s_follow, false));
    } else if matches!(repeat, RepeatKind::ZeroOrMore | RepeatKind::OneOrMore) {
        let _ = p_follow.union_with(expr_first[primary.0 as usize]);
    }
    stack.push((primary, &[], p_follow, primary_lr_head));
}
