//! Emission-disjointness verification for ordered choices (`design/06-01 §1.7.4`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use super::charset::CharSet256;
use super::error::GrammarVerifyError;
use super::ir::{
    CharClass, GExpr, GExprId, GrammarFacet, GrammarMode, RepeatKind, RuleKind, UserGrammarSpec,
};
use super::verify::RuleIndex;

enum PrefixShape {
    FixedLit(String),
    TokenThenLit(CharSet256, u8, bool),
    Other,
}

struct DisjointCtx<'a> {
    spec: &'a UserGrammarSpec,
    index: &'a RuleIndex,
    expr_null: &'a [bool],
    expr_first: &'a [CharSet256],
    lr_scc: &'a [Option<usize>],
}

/// Checks emission-disjointness for ordered choices (`design/06-01 §1.7.4`).
pub(super) fn check_emission_disjointness(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    mode: GrammarMode,
    expr_null: &[bool],
    expr_first: &[CharSet256],
    lr_scc: &[Option<usize>],
) -> Result<(), GrammarVerifyError> {
    if mode == GrammarMode::Binary {
        return Ok(());
    }
    let ctx = DisjointCtx {
        spec,
        index,
        expr_null,
        expr_first,
        lr_scc,
    };
    for (ri, rule) in spec.rules.iter().enumerate() {
        let (skip_ws, mut stack) = (rule.kind == RuleKind::StructPhrase, vec![rule.body]);
        while let Some(id) = stack.pop() {
            match ctx.expr(id) {
                GExpr::Choice { start, len } => {
                    let alts = ctx.kids(*start, *len);
                    for i in 0..alts.len() {
                        for j in (i + 1)..alts.len() {
                            if !ctx.alts_disjoint(lr_scc[ri], skip_ws, alts[i], alts[j]) {
                                return Err(GrammarVerifyError::OverlappingChoice {
                                    rule: spec.sym_str(rule.name).to_owned(),
                                    earlier_alt: i,
                                    later_alt: j,
                                });
                            }
                        }
                    }
                    stack.extend_from_slice(alts);
                }
                GExpr::Seq { start, len } => stack.extend_from_slice(ctx.kids(*start, *len)),
                GExpr::Item { primary, sep, .. } => {
                    stack.extend(std::iter::once(*primary).chain(*sep));
                }
                _ => {}
            }
        }
    }
    Ok(())
}

impl DisjointCtx<'_> {
    fn expr(&self, id: GExprId) -> &GExpr {
        &self.spec.exprs[id.0 as usize]
    }
    fn kids(&self, s: u32, l: u32) -> &[GExprId] {
        self.spec.child_slice(s, l)
    }

    fn alts_disjoint(&self, scc: Option<usize>, ws: bool, a: GExprId, b: GExprId) -> bool {
        if self.expr_null[a.0 as usize] {
            return false;
        }
        let a_lr = scc.is_some_and(|s| self.alt_starts_in_scc(a, s));
        let b_lr = scc.is_some_and(|s| self.alt_starts_in_scc(b, s));
        if a_lr != b_lr {
            return true;
        }
        if a_lr && b_lr {
            let lr_suf = |id| {
                self.lr_alt_kids(id)
                    .map_or((CharSet256::empty(), None), |k| {
                        (self.tail_first(&k[1..]).0, self.leading_literal(k[1]))
                    })
            };
            let (sa, sb) = (lr_suf(a), lr_suf(b));
            return sa.0 != CharSet256::empty()
                && sb.0 != CharSet256::empty()
                && (!sa.0.intersects(sb.0)
                    || matches!((&sa.1, &sb.1), (Some(la), Some(lb))
                        if !la.starts_with(lb.as_str()) && !lb.starts_with(la.as_str())));
        }
        if !self.expr_first[a.0 as usize].intersects(self.expr_first[b.0 as usize]) {
            return true;
        }
        prefix_shapes_disjoint(&self.prefix_shape(a, ws), &self.prefix_shape(b, ws))
            || (self.has_hint_alt(b) && self.seqs_disjoint(a, b, ws))
    }

    fn alt_starts_in_scc(&self, alt: GExprId, scc: usize) -> bool {
        let (mut visited, mut stack) = (BTreeSet::new(), vec![alt]);
        while let Some(id) = stack.pop() {
            match self.expr(id) {
                GExpr::RuleRef(sym) => {
                    if let Some(ri) = self.index.lookup(*sym) {
                        if self.lr_scc[ri] == Some(scc) {
                            return true;
                        } else if visited.insert(ri) {
                            stack.push(self.spec.rules[ri].body);
                        }
                    }
                }
                GExpr::Item { primary, .. } => stack.push(*primary),
                GExpr::Seq { start, len } => {
                    for &c in self.kids(*start, *len) {
                        stack.push(c);
                        if !self.expr_null[c.0 as usize] {
                            break;
                        }
                    }
                }
                GExpr::Choice { start, len } => stack.extend_from_slice(self.kids(*start, *len)),
                _ => {}
            }
        }
        false
    }

    fn lr_alt_kids(&self, alt: GExprId) -> Option<&[GExprId]> {
        let t = match self.expr(alt) {
            GExpr::RuleRef(s) => self
                .index
                .lookup(*s)
                .map_or(alt, |r| self.spec.rules[r].body),
            GExpr::Item { primary, .. } => *primary,
            _ => alt,
        };
        match *self.expr(t) {
            GExpr::Seq { start, len } if len >= 2 => Some(self.kids(start, len)),
            _ => None,
        }
    }

    fn tail_first(&self, tail: &[GExprId]) -> (CharSet256, bool) {
        let (mut set, mut nullable) = (CharSet256::empty(), true);
        for &c in tail {
            let _ = set.union_with(self.expr_first[c.0 as usize]);
            if !self.expr_null[c.0 as usize] {
                nullable = false;
                break;
            }
        }
        (set, nullable)
    }

    fn prefix_shape(&self, mut cur: GExprId, mut ws: bool) -> PrefixShape {
        for _ in 0..8 {
            match self.expr(cur) {
                GExpr::Literal(s) if !s.is_empty() => return PrefixShape::FixedLit(s.clone()),
                GExpr::RuleRef(sym) => match self.index.lookup(*sym) {
                    Some(ri) => {
                        ws = self.spec.rules[ri].kind == RuleKind::StructPhrase;
                        cur = self.spec.rules[ri].body;
                    }
                    None => break,
                },
                GExpr::Item {
                    primary, repeat, ..
                } if *repeat == RepeatKind::One => cur = *primary,
                GExpr::Seq { start, len } => {
                    let kids = self.kids(*start, *len);
                    let Some(&first) = kids.first() else { break };
                    if let Some(lit) = self.leading_literal(first) {
                        return PrefixShape::FixedLit(lit);
                    }
                    if let Some(&sec) = kids.get(1)
                        && let Some(d) = self.leading_literal(sec).and_then(|l| l.bytes().next())
                        && let Some(tok) = self.token_all_chars(first)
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

    fn leading_literal(&self, mut cur: GExprId) -> Option<String> {
        for _ in 0..8 {
            match self.expr(cur) {
                GExpr::Literal(s) if !s.is_empty() => return Some(s.clone()),
                GExpr::Item {
                    primary, repeat, ..
                } if *repeat == RepeatKind::One => cur = *primary,
                GExpr::RuleRef(sym) => cur = self.spec.rules[self.index.lookup(*sym)?].body,
                GExpr::Seq { start, len } => cur = *self.kids(*start, *len).first()?,
                _ => break,
            }
        }
        None
    }

    fn token_all_chars(&self, root: GExprId) -> Option<CharSet256> {
        let mut visited = vec![false; self.spec.rules.len()];
        let (mut set, mut stack) = (CharSet256::empty(), vec![root]);
        while let Some(id) = stack.pop() {
            match self.expr(id) {
                GExpr::CharClass(cc) => _ = set.union_with(CharSet256::from_char_class(*cc)),
                GExpr::Literal(s) => s.chars().for_each(|ch| set.insert_char(ch)),
                GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
                    stack.extend_from_slice(self.kids(*start, *len));
                }
                GExpr::Item { primary, sep, .. } => {
                    stack.extend(std::iter::once(*primary).chain(*sep));
                }
                GExpr::RuleRef(sym) => {
                    let ri = self.index.lookup(*sym)?;
                    if self.spec.rules[ri].kind != RuleKind::Token {
                        return None;
                    }
                    if !std::mem::replace(&mut visited[ri], true) {
                        stack.push(self.spec.rules[ri].body);
                    }
                }
                _ => return None,
            }
        }
        Some(set)
    }

    fn seqs_disjoint(&self, a: GExprId, b: GExprId, ws: bool) -> bool {
        let (sa, sb) = (self.flatten_alt_seq(a), self.flatten_alt_seq(b));
        for k in 0..sa.len().min(sb.len()) {
            let (ea, eb) = (self.unwrap_one(sa[k]), self.unwrap_one(sb[k]));
            if !self.expr_null[ea.0 as usize]
                && !self.expr_null[eb.0 as usize]
                && !self.expr_first[ea.0 as usize].intersects(self.expr_first[eb.0 as usize])
            {
                return true;
            }
            if let (GExpr::Literal(la), GExpr::Literal(lb)) = (self.expr(ea), self.expr(eb)) {
                if la == lb {
                    continue;
                }
                if !la.starts_with(lb.as_str()) && !lb.starts_with(la.as_str()) {
                    return true;
                }
                let (rem, tail) = if lb.starts_with(la) {
                    (lb.as_bytes()[la.len()], &sa[k + 1..])
                } else {
                    (la.as_bytes()[lb.len()], &sb[k + 1..])
                };
                if tail.is_empty() || (ws && rem.is_ascii_whitespace()) {
                    return false;
                }
                let (first, nullable) = self.tail_first(tail);
                return !nullable && !first.contains_byte(rem);
            }
            if self.same_det_atom(ea, eb, (&sa[k + 1..], &sb[k + 1..]), ws) {
                continue;
            }
            return false;
        }
        false
    }

    fn same_det_atom(
        &self,
        a: GExprId,
        b: GExprId,
        ts: (&[GExprId], &[GExprId]),
        ws: bool,
    ) -> bool {
        let (GExpr::RuleRef(sa), GExpr::RuleRef(sb)) = (self.expr(a), self.expr(b)) else {
            return false;
        };
        let Some(ri) = (*sa == *sb).then(|| self.index.lookup(*sa)).flatten() else {
            return false;
        };
        if self.spec.rules[ri].kind == RuleKind::Token {
            return ws && self.token_no_space(ri);
        }
        match self.lr_scc[ri] {
            Some(scc) => self.is_lr_delimited(scc, ts, ws),
            None => self.is_prefix_free(self.spec.rules[ri].body, ws, None, Some(ri)),
        }
    }

    fn token_no_space(&self, ri: usize) -> bool {
        let b = self.spec.rules[ri].body;
        let sp = CharSet256::from_char_class(CharClass::Space);
        !self.expr_null[b.0 as usize] && self.token_all_chars(b).is_some_and(|c| !c.intersects(sp))
    }

    fn is_lr_delimited(&self, scc: usize, (ta, tb): (&[GExprId], &[GExprId]), ws: bool) -> bool {
        let ((fa, na), (fb, nb)) = (self.tail_first(ta), self.tail_first(tb));
        if na || nb {
            return false;
        }
        let mut ext = CharSet256::empty();
        for (ri, rule) in self.spec.rules.iter().enumerate() {
            if self.lr_scc[ri] != Some(scc) {
                continue;
            }
            let alts = match self.expr(rule.body) {
                GExpr::Choice { start, len } => self.kids(*start, *len),
                _ => std::slice::from_ref(&rule.body),
            };
            for &alt in alts {
                if !self.alt_starts_in_scc(alt, scc) {
                    if !self.is_prefix_free(alt, ws, Some(scc), None) {
                        return false;
                    }
                    continue;
                }
                let Some(k) = self.lr_alt_kids(alt) else {
                    return false;
                };
                let suf = self.tail_first(&k[1..]).0;
                if suf == CharSet256::empty()
                    || !k[1..]
                        .iter()
                        .all(|&c| self.is_prefix_free(c, ws, Some(scc), None))
                {
                    return false;
                }
                let _ = ext.union_with(suf);
            }
        }
        !ext.intersects(fa) && !ext.intersects(fb)
    }

    fn is_prefix_free(
        &self,
        root: GExprId,
        ws: bool,
        allow: Option<usize>,
        rr: Option<usize>,
    ) -> bool {
        let mut state = vec![0u8; self.spec.rules.len()];
        if let Some(r) = rr {
            state[r] = 1;
        }
        let mut stack = vec![(None, root)];
        while let Some((done, id)) = stack.pop() {
            if let Some(ri) = done {
                state[ri] = 2;
                continue;
            }
            match self.expr(id) {
                GExpr::Literal(s) if !s.is_empty() => {}
                GExpr::CharClass(_) | GExpr::Scalar(_) => {}
                GExpr::Item {
                    primary,
                    repeat,
                    sep,
                    ..
                } if *repeat == RepeatKind::One && sep.is_none() => {
                    stack.push((None, *primary));
                }
                GExpr::Seq { start, len } if *len > 0 => {
                    stack.extend(self.kids(*start, *len).iter().map(|&c| (None, c)));
                }
                GExpr::Choice { start, len } if *len > 0 => {
                    let alts = self.kids(*start, *len);
                    for (i, &ai) in alts.iter().enumerate() {
                        let fa = self.expr_first[ai.0 as usize];
                        if self.expr_null[ai.0 as usize]
                            || alts[i + 1..]
                                .iter()
                                .any(|&aj| fa.intersects(self.expr_first[aj.0 as usize]))
                        {
                            return false;
                        }
                    }
                    stack.extend(alts.iter().map(|&c| (None, c)));
                }
                GExpr::RuleRef(sym) => {
                    let Some(ri) = self.index.lookup(*sym) else {
                        return false;
                    };
                    let rule = &self.spec.rules[ri];
                    if rule.kind == RuleKind::Token {
                        if !ws || !self.token_no_space(ri) {
                            return false;
                        }
                    } else if let Some(s) = self.lr_scc[ri] {
                        if Some(s) != allow {
                            return false;
                        }
                    } else if state[ri] == 1 {
                        return false;
                    } else if state[ri] == 0 {
                        state[ri] = 1;
                        stack.extend([(Some(ri), id), (None, rule.body)]);
                    }
                }
                _ => return false,
            }
        }
        true
    }

    fn flatten_alt_seq(&self, mut cur: GExprId) -> Vec<GExprId> {
        for _ in 0..8 {
            cur = self.unwrap_one(cur);
            match self.expr(cur) {
                GExpr::RuleRef(sym) => match self.index.lookup(*sym) {
                    Some(ri) if self.spec.rules[ri].kind == RuleKind::StructPhrase => {
                        cur = self.spec.rules[ri].body;
                    }
                    _ => break,
                },
                GExpr::Seq { start, len } => return self.kids(*start, *len).to_vec(),
                _ => break,
            }
        }
        vec![cur]
    }

    fn has_hint_alt(&self, id: GExprId) -> bool {
        let mut stack = vec![id];
        while let Some(cur) = stack.pop() {
            match *self.expr(cur) {
                GExpr::Item {
                    primary,
                    facets_start: s,
                    facets_len: l,
                    ..
                } => {
                    let facets = self.spec.item_facets(s, l);
                    if facets.iter().any(|f| matches!(f, GrammarFacet::HintAlt(_))) {
                        return true;
                    }
                    stack.push(primary);
                }
                GExpr::Seq { start, len } => stack.extend_from_slice(self.kids(start, len)),
                _ => {}
            }
        }
        false
    }

    fn unwrap_one(&self, mut id: GExprId) -> GExprId {
        for _ in 0..8 {
            match *self.expr(id) {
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
}

fn prefix_shapes_disjoint(a: &PrefixShape, b: &PrefixShape) -> bool {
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
