//! Emission-disjointness verification for ordered choices (`design/06-01 §1.7.4`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use super::charset::CharSet256;
use super::error::GrammarVerifyError;
use super::ir::{GExpr, GExprId, GrammarFacet, GrammarMode, RepeatKind, RuleKind, UserGrammarSpec};
use super::verify::RuleIndex;

#[derive(Clone, Debug)]
enum PrefixShape {
    FixedLit(String),
    TokenThenLit { token_chars: CharSet256, delim: u8 },
    Other,
}

/// Checks emission-disjointness for ordered choices (`design/06-01 §1.7.4`).
pub(super) fn check_emission_disjointness(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    mode: GrammarMode,
    expr_null: &[bool],
    expr_first: &[CharSet256],
    lr_scc_of_rule: &[Option<usize>],
) -> Result<(), GrammarVerifyError> {
    if mode == GrammarMode::Binary {
        return Ok(());
    }
    let mut stack = Vec::new();
    for (ri, rule) in spec.rules.iter().enumerate() {
        let rname = spec.sym_str(rule.name);
        let owner_scc = lr_scc_of_rule[ri];
        stack.clear();
        stack.push(rule.body);
        while let Some(id) = stack.pop() {
            match &spec.exprs[id.0 as usize] {
                GExpr::Choice { start, len } => {
                    let alts = spec.child_slice(*start, *len);
                    verify_choice_alts_disjoint(
                        spec,
                        index,
                        rname,
                        owner_scc,
                        alts,
                        expr_null,
                        expr_first,
                        lr_scc_of_rule,
                    )?;
                    stack.extend_from_slice(alts);
                }
                GExpr::Seq { start, len } => {
                    stack.extend_from_slice(spec.child_slice(*start, *len));
                }
                GExpr::Item { primary, sep, .. } => {
                    stack.push(*primary);
                    if let Some(s) = sep {
                        stack.push(*s);
                    }
                }
                GExpr::Literal(_)
                | GExpr::BytesLit(_)
                | GExpr::CharClass(_)
                | GExpr::Scalar(_)
                | GExpr::RuleRef(_) => {}
            }
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "choice disjointness check compares pairs using spec, rule index, SCCs, nullability, and first sets"
)]
fn verify_choice_alts_disjoint(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    rname: &str,
    owner_scc: Option<usize>,
    alts: &[GExprId],
    expr_null: &[bool],
    expr_first: &[CharSet256],
    lr_scc_of_rule: &[Option<usize>],
) -> Result<(), GrammarVerifyError> {
    for i in 0..alts.len() {
        for j in (i + 1)..alts.len() {
            let (a, b) = (alts[i], alts[j]);
            if has_hint_alt_witness(spec, b) {
                continue;
            }
            let a_lr = owner_scc.is_some_and(|scc| {
                alt_starts_in_scc(spec, index, expr_null, lr_scc_of_rule, a, scc)
            });
            let b_lr = owner_scc.is_some_and(|scc| {
                alt_starts_in_scc(spec, index, expr_null, lr_scc_of_rule, b, scc)
            });
            if a_lr != b_lr {
                continue;
            }
            if a_lr && b_lr {
                let sa = lr_suffix_first_and_lit(spec, index, expr_null, expr_first, a);
                let sb = lr_suffix_first_and_lit(spec, index, expr_null, expr_first, b);
                if suffixes_disjoint(&sa, &sb) {
                    continue;
                }
                return Err(GrammarVerifyError::OverlappingChoice {
                    rule: rname.to_owned(),
                    earlier_alt: i,
                    later_alt: j,
                });
            }
            if !expr_first[a.0 as usize].intersects(expr_first[b.0 as usize]) {
                continue;
            }
            let pa = prefix_shape(spec, index, a, expr_first);
            let pb = prefix_shape(spec, index, b, expr_first);
            if prefix_shapes_disjoint(&pa, &pb) {
                continue;
            }
            return Err(GrammarVerifyError::OverlappingChoice {
                rule: rname.to_owned(),
                earlier_alt: i,
                later_alt: j,
            });
        }
    }
    Ok(())
}

fn has_hint_alt_witness(spec: &UserGrammarSpec, id: GExprId) -> bool {
    let mut stack = vec![id];
    while let Some(cur) = stack.pop() {
        match &spec.exprs[cur.0 as usize] {
            GExpr::Item {
                primary,
                facets_start,
                facets_len,
                ..
            } => {
                if spec
                    .item_facets(*facets_start, *facets_len)
                    .iter()
                    .any(|f| matches!(f, GrammarFacet::HintAlt(_)))
                {
                    return true;
                }
                stack.push(*primary);
            }
            GExpr::Seq { start, len } => {
                stack.extend_from_slice(spec.child_slice(*start, *len));
            }
            _ => {}
        }
    }
    false
}

fn alt_starts_in_scc(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    expr_null: &[bool],
    lr_scc_of_rule: &[Option<usize>],
    alt: GExprId,
    scc: usize,
) -> bool {
    let mut visited_rules = BTreeSet::new();
    let mut stack = vec![alt];
    while let Some(id) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::RuleRef(sym) => {
                if let Some(ri) = index.lookup(*sym) {
                    if lr_scc_of_rule[ri] == Some(scc) {
                        return true;
                    }
                    if visited_rules.insert(ri) {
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

fn lr_suffix_first_and_lit(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    expr_null: &[bool],
    expr_first: &[CharSet256],
    alt: GExprId,
) -> (CharSet256, Option<String>) {
    let target = match &spec.exprs[alt.0 as usize] {
        GExpr::RuleRef(sym) => index.lookup(*sym).map_or(alt, |ri| spec.rules[ri].body),
        GExpr::Item { primary, .. } => *primary,
        _ => alt,
    };
    if let GExpr::Seq { start, len } = spec.exprs[target.0 as usize] {
        let kids = spec.child_slice(start, len);
        if kids.len() >= 2 {
            let mut set = CharSet256::empty();
            for &c in &kids[1..] {
                set.union_with(expr_first[c.0 as usize]);
                if !expr_null[c.0 as usize] {
                    break;
                }
            }
            return (set, leading_literal(spec, index, kids[1]));
        }
    }
    (CharSet256::empty(), None)
}

fn suffixes_disjoint(a: &(CharSet256, Option<String>), b: &(CharSet256, Option<String>)) -> bool {
    if a.0 == CharSet256::empty() || b.0 == CharSet256::empty() {
        return false;
    }
    if !a.0.intersects(b.0) {
        return true;
    }
    if let (Some(la), Some(lb)) = (&a.1, &b.1) {
        return !la.starts_with(lb.as_str()) && !lb.starts_with(la.as_str());
    }
    false
}

fn prefix_shape(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    root: GExprId,
    expr_first: &[CharSet256],
) -> PrefixShape {
    let mut cur = root;
    for _ in 0..8 {
        match &spec.exprs[cur.0 as usize] {
            GExpr::Literal(s) if !s.is_empty() => return PrefixShape::FixedLit(s.clone()),
            GExpr::RuleRef(sym) => {
                let Some(ri) = index.lookup(*sym) else {
                    return PrefixShape::Other;
                };
                cur = spec.rules[ri].body;
            }
            GExpr::Item {
                primary, repeat, ..
            } if *repeat == RepeatKind::One => cur = *primary,
            GExpr::Seq { start, len } => {
                let kids = spec.child_slice(*start, *len);
                let Some(&first) = kids.first() else {
                    return PrefixShape::Other;
                };
                if let Some(lit) = leading_literal(spec, index, first) {
                    return PrefixShape::FixedLit(lit);
                }
                if kids.len() >= 2
                    && let Some(delim_lit) = leading_literal(spec, index, kids[1])
                    && let Some(&delim) = delim_lit.as_bytes().first()
                    && let Some(tok_chars) = token_all_chars(spec, index, first, expr_first)
                    && !tok_chars.contains_byte(delim)
                {
                    return PrefixShape::TokenThenLit {
                        token_chars: tok_chars,
                        delim,
                    };
                }
                return PrefixShape::Other;
            }
            _ => return PrefixShape::Other,
        }
    }
    PrefixShape::Other
}

fn leading_literal(spec: &UserGrammarSpec, index: &RuleIndex, root: GExprId) -> Option<String> {
    let mut cur = root;
    for _ in 0..8 {
        match &spec.exprs[cur.0 as usize] {
            GExpr::Literal(s) if !s.is_empty() => return Some(s.clone()),
            GExpr::Item {
                primary, repeat, ..
            } if *repeat == RepeatKind::One => cur = *primary,
            GExpr::RuleRef(sym) => {
                let ri = index.lookup(*sym)?;
                cur = spec.rules[ri].body;
            }
            GExpr::Seq { start, len } => cur = *spec.child_slice(*start, *len).first()?,
            _ => return None,
        }
    }
    None
}

fn token_all_chars(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    root: GExprId,
    expr_first: &[CharSet256],
) -> Option<CharSet256> {
    let mut cur = root;
    for _ in 0..8 {
        match &spec.exprs[cur.0 as usize] {
            GExpr::Item { primary, .. } => cur = *primary,
            GExpr::RuleRef(sym) => {
                let ri = index.lookup(*sym)?;
                if spec.rules[ri].kind != RuleKind::Token {
                    return None;
                }
                cur = spec.rules[ri].body;
            }
            GExpr::CharClass(cc) => return Some(CharSet256::from_char_class(*cc)),
            _ => {
                let mut set = CharSet256::empty();
                let mut stack = vec![cur];
                while let Some(id) = stack.pop() {
                    match &spec.exprs[id.0 as usize] {
                        GExpr::CharClass(cc) => {
                            let _ = set.union_with(CharSet256::from_char_class(*cc));
                        }
                        GExpr::Literal(s) => {
                            for ch in s.chars() {
                                set.insert_char(ch);
                            }
                        }
                        GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
                            stack.extend_from_slice(spec.child_slice(*start, *len));
                        }
                        GExpr::Item { primary, .. } => stack.push(*primary),
                        GExpr::RuleRef(sym) => {
                            let ri = index.lookup(*sym)?;
                            let _ = set.union_with(expr_first[spec.rules[ri].body.0 as usize]);
                        }
                        _ => return None,
                    }
                }
                return Some(set);
            }
        }
    }
    None
}

fn prefix_shapes_disjoint(a: &PrefixShape, b: &PrefixShape) -> bool {
    match (a, b) {
        (PrefixShape::FixedLit(la), PrefixShape::FixedLit(lb)) => {
            !la.starts_with(lb.as_str()) && !lb.starts_with(la.as_str())
        }
        (PrefixShape::TokenThenLit { token_chars, delim }, PrefixShape::FixedLit(lit))
        | (PrefixShape::FixedLit(lit), PrefixShape::TokenThenLit { token_chars, delim }) => {
            for &byte in lit.as_bytes() {
                if !token_chars.contains_byte(byte) {
                    return byte != *delim;
                }
            }
            false
        }
        _ => false,
    }
}
