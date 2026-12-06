//! Iterative first-set and continuation-set LFPs for user grammars.

#![forbid(unsafe_code)]

use super::charset::CharSet256;
use super::ir::{GExpr, RepeatKind, UserGrammarSpec};
use super::verify::RuleIndex;

/// Computes exact `first_set` bitmaps for all expressions and rules by iterative LFP.
pub(super) fn compute_first_sets(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    expr_null: &[bool],
) -> (Vec<CharSet256>, Vec<CharSet256>) {
    let mut rule_first = vec![CharSet256::empty(); spec.rules.len()];
    let mut expr_first = vec![CharSet256::empty(); spec.exprs.len()];
    let mut changed = true;
    while changed {
        changed = false;
        for (ei, expr) in spec.exprs.iter().enumerate() {
            let next = step_expr_first(
                spec,
                index,
                expr,
                expr_null,
                &rule_first,
                &expr_first,
                expr_first[ei],
            );
            if next != expr_first[ei] {
                expr_first[ei] = next;
                changed = true;
            }
        }
        for (ri, rule) in spec.rules.iter().enumerate() {
            if rule_first[ri].union_with(expr_first[rule.body.0 as usize]) {
                changed = true;
            }
        }
    }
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
        GExpr::CharClass(cc) => {
            cur.union_with(CharSet256::from_char_class(*cc));
        }
        GExpr::Scalar(sc) => {
            cur.union_with(CharSet256::from_text_scalar_first(*sc));
        }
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
        GExpr::Item { primary, .. } => {
            cur.union_with(expr_first[primary.0 as usize]);
        }
    }
    cur
}

/// Computes the greedy continuation character set that could merge with a following
/// item in a phrase grammar when concatenated without whitespace.
pub(super) fn compute_continuation_sets(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    expr_null: &[bool],
    expr_first: &[CharSet256],
) -> (Vec<CharSet256>, Vec<CharSet256>) {
    let mut rule_cont = vec![CharSet256::empty(); spec.rules.len()];
    let mut expr_cont = vec![CharSet256::empty(); spec.exprs.len()];
    let mut changed = true;
    while changed {
        changed = false;
        for (ei, expr) in spec.exprs.iter().enumerate() {
            let next = step_expr_continue(
                spec,
                index,
                expr,
                expr_null,
                expr_first,
                &rule_cont,
                &expr_cont,
                expr_cont[ei],
            );
            if next != expr_cont[ei] {
                expr_cont[ei] = next;
                changed = true;
            }
        }
        for (ri, rule) in spec.rules.iter().enumerate() {
            if rule_cont[ri].union_with(expr_cont[rule.body.0 as usize]) {
                changed = true;
            }
        }
    }
    (rule_cont, expr_cont)
}

#[expect(
    clippy::too_many_arguments,
    reason = "LFP continuation transfer reads spec, index, nullability, first sets, and current rule/expr maps"
)]
fn step_expr_continue(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    expr: &GExpr,
    expr_null: &[bool],
    expr_first: &[CharSet256],
    rule_cont: &[CharSet256],
    expr_cont: &[CharSet256],
    mut cur: CharSet256,
) -> CharSet256 {
    match expr {
        GExpr::Literal(_) | GExpr::BytesLit(_) | GExpr::CharClass(_) => {}
        GExpr::Scalar(sc) => {
            cur.union_with(CharSet256::from_text_scalar_continue(*sc));
        }
        GExpr::RuleRef(sym) => {
            if let Some(ri) = index.lookup(*sym) {
                cur.union_with(rule_cont[ri]);
            }
        }
        GExpr::Choice { start, len } => {
            for &c in spec.child_slice(*start, *len) {
                cur.union_with(expr_cont[c.0 as usize]);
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
                (_, Some(sep_id)) => {
                    cur.union_with(expr_first[sep_id.0 as usize]);
                }
                (RepeatKind::One, None) => {}
            }
        }
    }
    cur
}
