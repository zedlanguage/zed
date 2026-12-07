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
    TokenThenLit {
        token_chars: CharSet256,
        delim: u8,
        skip_ws: bool,
    },
    Other,
}

struct DisjointCtx<'a> {
    spec: &'a UserGrammarSpec,
    index: &'a RuleIndex,
    expr_null: &'a [bool],
    expr_first: &'a [CharSet256],
    lr_scc_of_rule: &'a [Option<usize>],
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
    let ctx = DisjointCtx {
        spec,
        index,
        expr_null,
        expr_first,
        lr_scc_of_rule,
    };
    let mut stack = Vec::new();
    for (ri, rule) in spec.rules.iter().enumerate() {
        let rname = spec.sym_str(rule.name);
        let owner_scc = lr_scc_of_rule[ri];
        let skip_ws = rule.kind == RuleKind::StructPhrase;
        stack.clear();
        stack.push(rule.body);
        while let Some(id) = stack.pop() {
            match &spec.exprs[id.0 as usize] {
                GExpr::Choice { start, len } => {
                    let alts = spec.child_slice(*start, *len);
                    ctx.verify_choice_alts(rname, owner_scc, skip_ws, alts)?;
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

impl DisjointCtx<'_> {
    fn verify_choice_alts(
        &self,
        rname: &str,
        owner_scc: Option<usize>,
        skip_ws: bool,
        alts: &[GExprId],
    ) -> Result<(), GrammarVerifyError> {
        for i in 0..alts.len() {
            for j in (i + 1)..alts.len() {
                if !self.alts_disjoint(owner_scc, skip_ws, alts[i], alts[j]) {
                    return Err(GrammarVerifyError::OverlappingChoice {
                        rule: rname.to_owned(),
                        earlier_alt: i,
                        later_alt: j,
                    });
                }
            }
        }
        Ok(())
    }

    fn alts_disjoint(
        &self,
        owner_scc: Option<usize>,
        skip_ws: bool,
        a: GExprId,
        b: GExprId,
    ) -> bool {
        if self.expr_null[a.0 as usize] {
            return false;
        }
        let a_lr = owner_scc.is_some_and(|scc| self.alt_starts_in_scc(a, scc));
        let b_lr = owner_scc.is_some_and(|scc| self.alt_starts_in_scc(b, scc));
        if a_lr != b_lr {
            return true;
        }
        if a_lr && b_lr {
            let sa = self.lr_suffix_first_and_lit(a);
            let sb = self.lr_suffix_first_and_lit(b);
            return suffixes_disjoint(&sa, &sb);
        }
        if !self.expr_first[a.0 as usize].intersects(self.expr_first[b.0 as usize]) {
            return true;
        }
        let pa = self.prefix_shape(a, skip_ws);
        let pb = self.prefix_shape(b, skip_ws);
        if prefix_shapes_disjoint(&pa, &pb) {
            return true;
        }
        has_hint_alt_witness(self.spec, b) && self.seqs_structurally_disjoint(a, b, skip_ws)
    }

    fn alt_starts_in_scc(&self, alt: GExprId, scc: usize) -> bool {
        let mut visited_rules = BTreeSet::new();
        let mut stack = vec![alt];
        while let Some(id) = stack.pop() {
            match &self.spec.exprs[id.0 as usize] {
                GExpr::RuleRef(sym) => {
                    if let Some(ri) = self.index.lookup(*sym) {
                        if self.lr_scc_of_rule[ri] == Some(scc) {
                            return true;
                        }
                        if visited_rules.insert(ri) {
                            stack.push(self.spec.rules[ri].body);
                        }
                    }
                }
                GExpr::Item { primary, .. } => stack.push(*primary),
                GExpr::Seq { start, len } => {
                    for &c in self.spec.child_slice(*start, *len) {
                        stack.push(c);
                        if !self.expr_null[c.0 as usize] {
                            break;
                        }
                    }
                }
                GExpr::Choice { start, len } => {
                    stack.extend_from_slice(self.spec.child_slice(*start, *len));
                }
                _ => {}
            }
        }
        false
    }

    fn lr_suffix_first_and_lit(&self, alt: GExprId) -> (CharSet256, Option<String>) {
        let target = match &self.spec.exprs[alt.0 as usize] {
            GExpr::RuleRef(sym) => self
                .index
                .lookup(*sym)
                .map_or(alt, |ri| self.spec.rules[ri].body),
            GExpr::Item { primary, .. } => *primary,
            _ => alt,
        };
        if let GExpr::Seq { start, len } = self.spec.exprs[target.0 as usize] {
            let kids = self.spec.child_slice(start, len);
            if kids.len() >= 2 {
                let mut set = CharSet256::empty();
                for &c in &kids[1..] {
                    set.union_with(self.expr_first[c.0 as usize]);
                    if !self.expr_null[c.0 as usize] {
                        break;
                    }
                }
                return (set, self.leading_literal(kids[1]));
            }
        }
        (CharSet256::empty(), None)
    }

    fn prefix_shape(&self, root: GExprId, default_skip_ws: bool) -> PrefixShape {
        let mut cur = root;
        let mut skip_ws = default_skip_ws;
        for _ in 0..8 {
            match &self.spec.exprs[cur.0 as usize] {
                GExpr::Literal(s) if !s.is_empty() => return PrefixShape::FixedLit(s.clone()),
                GExpr::RuleRef(sym) => {
                    let Some(ri) = self.index.lookup(*sym) else {
                        break;
                    };
                    skip_ws = self.spec.rules[ri].kind == RuleKind::StructPhrase;
                    cur = self.spec.rules[ri].body;
                }
                GExpr::Item {
                    primary, repeat, ..
                } if *repeat == RepeatKind::One => cur = *primary,
                GExpr::Seq { start, len } => {
                    let kids = self.spec.child_slice(*start, *len);
                    let Some(&first) = kids.first() else {
                        break;
                    };
                    if let Some(lit) = self.leading_literal(first) {
                        return PrefixShape::FixedLit(lit);
                    }
                    if kids.len() >= 2
                        && let Some(delim_lit) = self.leading_literal(kids[1])
                        && let Some(&delim) = delim_lit.as_bytes().first()
                        && let Some(tok_chars) = self.token_all_chars(first)
                        && !tok_chars.contains_byte(delim)
                    {
                        return PrefixShape::TokenThenLit {
                            token_chars: tok_chars,
                            delim,
                            skip_ws,
                        };
                    }
                    break;
                }
                _ => break,
            }
        }
        PrefixShape::Other
    }

    fn leading_literal(&self, root: GExprId) -> Option<String> {
        let mut cur = root;
        for _ in 0..8 {
            match &self.spec.exprs[cur.0 as usize] {
                GExpr::Literal(s) if !s.is_empty() => return Some(s.clone()),
                GExpr::Item {
                    primary, repeat, ..
                } if *repeat == RepeatKind::One => cur = *primary,
                GExpr::RuleRef(sym) => {
                    let ri = self.index.lookup(*sym)?;
                    cur = self.spec.rules[ri].body;
                }
                GExpr::Seq { start, len } => cur = *self.spec.child_slice(*start, *len).first()?,
                _ => break,
            }
        }
        None
    }

    fn token_all_chars(&self, root: GExprId) -> Option<CharSet256> {
        let mut visited = vec![false; self.spec.rules.len()];
        let mut cur = root;
        for _ in 0..8 {
            match &self.spec.exprs[cur.0 as usize] {
                GExpr::Item {
                    primary, sep: None, ..
                } => cur = *primary,
                GExpr::RuleRef(sym) => {
                    let ri = self.index.lookup(*sym)?;
                    if self.spec.rules[ri].kind != RuleKind::Token {
                        break;
                    }
                    visited[ri] = true;
                    cur = self.spec.rules[ri].body;
                }
                GExpr::CharClass(cc) => return Some(CharSet256::from_char_class(*cc)),
                _ => return self.collect_token_chars(cur, &mut visited),
            }
        }
        None
    }

    fn collect_token_chars(&self, start: GExprId, visited: &mut [bool]) -> Option<CharSet256> {
        let mut set = CharSet256::empty();
        let mut stack = vec![start];
        while let Some(id) = stack.pop() {
            match &self.spec.exprs[id.0 as usize] {
                GExpr::CharClass(cc) => {
                    let _ = set.union_with(CharSet256::from_char_class(*cc));
                }
                GExpr::Literal(s) => {
                    for ch in s.chars() {
                        set.insert_char(ch);
                    }
                }
                GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
                    stack.extend_from_slice(self.spec.child_slice(*start, *len));
                }
                GExpr::Item { primary, sep, .. } => {
                    stack.push(*primary);
                    if let Some(s) = sep {
                        stack.push(*s);
                    }
                }
                GExpr::RuleRef(sym) => {
                    let ri = self.index.lookup(*sym)?;
                    if self.spec.rules[ri].kind != RuleKind::Token {
                        return None;
                    }
                    if !visited[ri] {
                        visited[ri] = true;
                        stack.push(self.spec.rules[ri].body);
                    }
                }
                _ => return None,
            }
        }
        Some(set)
    }

    fn seqs_structurally_disjoint(&self, a: GExprId, b: GExprId, skip_ws: bool) -> bool {
        let sa = self.flatten_alt_seq(a);
        let sb = self.flatten_alt_seq(b);
        for k in 0..sa.len().min(sb.len()) {
            let (ea, eb) = (unwrap_one(self.spec, sa[k]), unwrap_one(self.spec, sb[k]));
            if !self.expr_null[ea.0 as usize]
                && !self.expr_null[eb.0 as usize]
                && !self.expr_first[ea.0 as usize].intersects(self.expr_first[eb.0 as usize])
            {
                return true;
            }
            if let (GExpr::Literal(la), GExpr::Literal(lb)) = (
                &self.spec.exprs[ea.0 as usize],
                &self.spec.exprs[eb.0 as usize],
            ) {
                if la == lb {
                    continue;
                }
                if !la.starts_with(lb.as_str()) && !lb.starts_with(la.as_str()) {
                    return true;
                }
                return self.lit_prefix_tail_disjoint(la, lb, &sa[k + 1..], &sb[k + 1..], skip_ws);
            }
            if same_deterministic_atom(self.spec, ea, eb) {
                continue;
            }
            return false;
        }
        false
    }

    fn flatten_alt_seq(&self, root: GExprId) -> Vec<GExprId> {
        let mut cur = root;
        for _ in 0..8 {
            cur = unwrap_one(self.spec, cur);
            match &self.spec.exprs[cur.0 as usize] {
                GExpr::RuleRef(sym) => {
                    let Some(ri) = self.index.lookup(*sym) else {
                        break;
                    };
                    if self.spec.rules[ri].kind != RuleKind::StructPhrase {
                        break;
                    }
                    cur = self.spec.rules[ri].body;
                }
                GExpr::Seq { start, len } => return self.spec.child_slice(*start, *len).to_vec(),
                _ => break,
            }
        }
        vec![cur]
    }

    fn lit_prefix_tail_disjoint(
        &self,
        la: &str,
        lb: &str,
        tail_a: &[GExprId],
        tail_b: &[GExprId],
        skip_ws: bool,
    ) -> bool {
        let (rem_byte, tail) = if lb.starts_with(la) {
            (lb.as_bytes()[la.len()], tail_a)
        } else {
            (la.as_bytes()[lb.len()], tail_b)
        };
        if tail.is_empty() || (skip_ws && rem_byte.is_ascii_whitespace()) {
            return false;
        }
        let mut first = CharSet256::empty();
        let mut tail_nullable = true;
        for &c in tail {
            let _ = first.union_with(self.expr_first[c.0 as usize]);
            if !self.expr_null[c.0 as usize] {
                tail_nullable = false;
                break;
            }
        }
        !tail_nullable && !first.contains_byte(rem_byte)
    }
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

fn prefix_shapes_disjoint(a: &PrefixShape, b: &PrefixShape) -> bool {
    match (a, b) {
        (PrefixShape::FixedLit(la), PrefixShape::FixedLit(lb)) => {
            !la.starts_with(lb.as_str()) && !lb.starts_with(la.as_str())
        }
        (
            PrefixShape::TokenThenLit {
                token_chars,
                delim,
                skip_ws,
            },
            PrefixShape::FixedLit(lit),
        )
        | (
            PrefixShape::FixedLit(lit),
            PrefixShape::TokenThenLit {
                token_chars,
                delim,
                skip_ws,
            },
        ) => {
            let bytes = lit.as_bytes();
            let mut i = 0;
            while i < bytes.len() && token_chars.contains_byte(bytes[i]) {
                i += 1;
            }
            if *skip_ws {
                while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                    i += 1;
                }
            }
            bytes.get(i).is_some_and(|&byte| byte != *delim)
        }
        _ => false,
    }
}

fn unwrap_one(spec: &UserGrammarSpec, mut id: GExprId) -> GExprId {
    for _ in 0..8 {
        match &spec.exprs[id.0 as usize] {
            GExpr::Item {
                primary,
                repeat: RepeatKind::One,
                sep: None,
                ..
            } => id = *primary,
            _ => break,
        }
    }
    id
}

fn same_deterministic_atom(spec: &UserGrammarSpec, a: GExprId, b: GExprId) -> bool {
    matches!(
        (&spec.exprs[a.0 as usize], &spec.exprs[b.0 as usize]),
        (GExpr::RuleRef(sa), GExpr::RuleRef(sb)) if sa == sb
    )
}
