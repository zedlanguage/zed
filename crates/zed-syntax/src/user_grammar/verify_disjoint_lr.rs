//! Linear choice-alternative emission-disjointness, multi-hop/grouped LR
//! suffix extraction, and epoch-stamped prefix-free verification helpers
//! for [`super::verify_disjoint::DisjointCtx`].

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use super::charset::CharSet256;
use super::error::GrammarVerifyError;
use super::ir::{GExpr, GExprId, RepeatKind, RuleKind, UserGrammarSpec};
use super::verify::RuleIndex;
use super::verify_disjoint::{DisjointCtx, overlap};
use super::verify_sets::{
    PrefixShape, compute_prefix_shape, leading_literal, prefix_shapes_disjoint,
};

impl DisjointCtx<'_> {
    pub(super) fn check_choice_alts(
        &mut self,
        head_ri: usize,
        rname: &str,
        scc: Option<usize>,
        ws: bool,
        alts: &[GExprId],
        follow: CharSet256,
    ) -> Result<(), GrammarVerifyError> {
        let n = alts.len();
        if n <= 1 {
            return Ok(());
        }
        for i in 0..(n - 1) {
            if self.expr_null[alts[i].0 as usize] {
                return Err(overlap(rname, i, i + 1));
            }
        }
        if self.expr_null[alts[n - 1].0 as usize] {
            for i in 0..(n - 1) {
                if self.expr_first[alts[i].0 as usize].intersects(follow) {
                    return Err(overlap(rname, i, n - 1));
                }
            }
        }
        let mut lr_idxs = Vec::new();
        let mut non_lr_idxs = Vec::new();
        for (i, &alt) in alts.iter().enumerate() {
            if scc.is_some_and(|s| self.starts_in_scc(alt, s)) {
                if let Some(&earlier) = non_lr_idxs.first() {
                    return Err(overlap(rname, earlier, i));
                }
                lr_idxs.push(i);
            } else {
                non_lr_idxs.push(i);
            }
        }
        if let Some(s) = scc
            && !lr_idxs.is_empty()
        {
            self.check_lr_choice_alts(head_ri, rname, s, ws, alts, &lr_idxs, &non_lr_idxs)?;
        }
        self.check_non_lr_choice_alts(rname, ws, alts, &non_lr_idxs)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "checks LR-vs-LR immediate suffixes and mixed-LR-vs-base disjointness"
    )]
    fn check_lr_choice_alts(
        &mut self,
        head_ri: usize,
        rname: &str,
        s: usize,
        ws: bool,
        alts: &[GExprId],
        lr_idxs: &[usize],
        non_lr_idxs: &[usize],
    ) -> Result<(), GrammarVerifyError> {
        let sufs: Vec<(CharSet256, Option<String>, bool)> = lr_idxs
            .iter()
            .map(|&i| self.collect_lr_alt_ext(alts[i], s, head_ri))
            .collect();
        for p in 0..lr_idxs.len() {
            for q in (p + 1)..lr_idxs.len() {
                let ((fa, la, va), (fb, lb, vb)) = (&sufs[p], &sufs[q]);
                let ok = *va
                    && *vb
                    && *fa != CharSet256::empty()
                    && *fb != CharSet256::empty()
                    && (!fa.intersects(*fb)
                        || matches!((la, lb), (Some(a), Some(b))
                            if !a.starts_with(b.as_str()) && !b.starts_with(a.as_str())));
                if !ok {
                    return Err(overlap(rname, lr_idxs[p], lr_idxs[q]));
                }
            }
            let idx_p = lr_idxs[p];
            if !self.is_purely_lr_in_scc(alts[idx_p], s, head_ri) {
                if let Some(&later_lr) = lr_idxs.get(p + 1) {
                    return Err(overlap(rname, idx_p, later_lr));
                }
                let bases = self.collect_non_lr_bases(alts[idx_p], s, head_ri);
                for &j in non_lr_idxs {
                    let ok = bases.as_ref().is_some_and(|bs| {
                        bs.iter()
                            .all(|&(b, in_s)| self.non_lr_exprs_disjoint(ws, b, in_s, alts[j]))
                    });
                    if !ok {
                        return Err(overlap(rname, idx_p, j));
                    }
                }
            }
        }
        Ok(())
    }

    fn check_non_lr_choice_alts(
        &mut self,
        rname: &str,
        ws: bool,
        alts: &[GExprId],
        idxs: &[usize],
    ) -> Result<(), GrammarVerifyError> {
        if idxs.len() <= 1 {
            return Ok(());
        }
        let mut lit_alts: Vec<(usize, String)> = Vec::new();
        let mut other_alts: Vec<(usize, PrefixShape)> = Vec::new();
        for &i in idxs {
            let shape = compute_prefix_shape(self.spec, self.index, alts[i], ws);
            if let PrefixShape::FixedLit(lit) = shape {
                lit_alts.push((i, lit));
            } else {
                other_alts.push((i, shape));
            }
        }
        lit_alts.sort_unstable_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(&b.0)));
        for p in 0..lit_alts.len() {
            let mut q = p + 1;
            while q < lit_alts.len() && lit_alts[q].1.starts_with(lit_alts[p].1.as_str()) {
                let (i, j) = (
                    lit_alts[p].0.min(lit_alts[q].0),
                    lit_alts[p].0.max(lit_alts[q].0),
                );
                if !(has_hint_alt(self.spec, alts[j])
                    && self.seqs_disjoint(alts[i], alts[j], ws, false))
                {
                    return Err(overlap(rname, i, j));
                }
                q += 1;
            }
        }
        if other_alts.is_empty() {
            return Ok(());
        }
        self.check_other_choice_alts(rname, ws, alts, &lit_alts, &other_alts)
    }

    fn check_other_choice_alts(
        &mut self,
        rname: &str,
        ws: bool,
        alts: &[GExprId],
        lit_alts: &[(usize, String)],
        other_alts: &[(usize, PrefixShape)],
    ) -> Result<(), GrammarVerifyError> {
        if !lit_alts.is_empty() {
            let mut lit_by_ascii: Vec<Vec<usize>> = vec![Vec::new(); 128];
            let mut non_ascii_lits: Vec<usize> = Vec::new();
            for (pos, (_, lit)) in lit_alts.iter().enumerate() {
                match lit.as_bytes().first().copied() {
                    Some(b) if b < 128 => lit_by_ascii[b as usize].push(pos),
                    Some(_) => non_ascii_lits.push(pos),
                    None => {}
                }
            }
            for (oi, oshape) in other_alts {
                let fo = self.expr_first[alts[*oi].0 as usize];
                let ascii_it = lit_by_ascii
                    .iter()
                    .enumerate()
                    .filter(|&(b, bk)| !bk.is_empty() && fo.contains_byte(b as u8))
                    .flat_map(|(_, bk)| bk);
                let na = if fo.non_ascii {
                    &non_ascii_lits[..]
                } else {
                    &[]
                };
                for &lp in ascii_it.chain(na) {
                    let (li, ref lstr) = lit_alts[lp];
                    let (i, j) = if *oi < li { (*oi, li) } else { (li, *oi) };
                    if !prefix_shapes_disjoint(oshape, &PrefixShape::FixedLit(lstr.clone()))
                        && !(has_hint_alt(self.spec, alts[j])
                            && self.seqs_disjoint(alts[i], alts[j], ws, false))
                    {
                        return Err(overlap(rname, i, j));
                    }
                }
            }
        }
        for p in 0..other_alts.len() {
            let (i, ref si) = other_alts[p];
            let fi = self.expr_first[alts[i].0 as usize];
            for (j, sj) in &other_alts[(p + 1)..] {
                if !fi.intersects(self.expr_first[alts[*j].0 as usize]) {
                    continue;
                }
                if !prefix_shapes_disjoint(si, sj)
                    && !(has_hint_alt(self.spec, alts[*j])
                        && self.seqs_disjoint(alts[i], alts[*j], ws, false))
                {
                    return Err(overlap(rname, i, *j));
                }
            }
        }
        Ok(())
    }

    fn non_lr_exprs_disjoint(&mut self, ws: bool, a: GExprId, in_s: bool, b: GExprId) -> bool {
        if self.expr_null[a.0 as usize] {
            return false;
        }
        if !self.expr_first[a.0 as usize].intersects(self.expr_first[b.0 as usize]) {
            return true;
        }
        prefix_shapes_disjoint(
            &compute_prefix_shape(self.spec, self.index, a, ws),
            &compute_prefix_shape(self.spec, self.index, b, ws),
        ) || (!in_s && has_hint_alt(self.spec, b) && self.seqs_disjoint(a, b, ws, false))
    }

    fn is_purely_lr_in_scc(&self, alt: GExprId, scc: usize, head_ri: usize) -> bool {
        let mut visiting = BTreeSet::new();
        let mut stack = vec![alt];
        while let Some(id) = stack.pop() {
            match self.expr(id) {
                GExpr::RuleRef(sym) => {
                    let Some(ri) = self.index.lookup(*sym) else {
                        return false;
                    };
                    if ri == head_ri {
                        continue;
                    }
                    if self.lr_scc[ri] != Some(scc) {
                        return false;
                    }
                    if visiting.insert(ri) {
                        stack.push(self.spec.rules[ri].body);
                    }
                }
                GExpr::Choice { start, len } if *len > 0 => {
                    stack.extend_from_slice(self.kids(*start, *len));
                }
                GExpr::Seq { start, len } if *len > 0 => {
                    let first = self.kids(*start, *len)[0];
                    if self.expr_null[first.0 as usize] {
                        return false;
                    }
                    stack.push(first);
                }
                GExpr::Item {
                    primary,
                    repeat: RepeatKind::One | RepeatKind::OneOrMore,
                    ..
                } => stack.push(*primary),
                _ => return false,
            }
        }
        true
    }

    fn collect_non_lr_bases(
        &self,
        alt: GExprId,
        scc: usize,
        head_ri: usize,
    ) -> Option<Vec<(GExprId, bool)>> {
        let mut bases = Vec::new();
        let mut visited = BTreeSet::from([head_ri]);
        let mut stack = vec![(alt, false)];
        while let Some((id, in_seq)) = stack.pop() {
            if !self.starts_in_scc(id, scc) {
                bases.push((id, in_seq));
                continue;
            }
            match self.expr(id) {
                GExpr::Choice { start, len } => {
                    for &c in self.kids(*start, *len) {
                        stack.push((c, in_seq));
                    }
                }
                GExpr::Item {
                    primary,
                    repeat: RepeatKind::One,
                    sep: None,
                    ..
                } => stack.push((*primary, in_seq)),
                GExpr::RuleRef(sym) => {
                    let ri = self.index.lookup(*sym)?;
                    if visited.insert(ri) {
                        stack.push((self.spec.rules[ri].body, in_seq));
                    }
                }
                GExpr::Seq { start, len } if *len > 0 => {
                    let first = self.kids(*start, *len)[0];
                    if self.expr_null[first.0 as usize] {
                        return None;
                    }
                    stack.push((first, true));
                }
                _ => return None,
            }
        }
        Some(bases)
    }

    fn collect_lr_alt_ext(
        &self,
        alt: GExprId,
        scc: usize,
        head_ri: usize,
    ) -> (CharSet256, Option<String>, bool) {
        let mut ext = CharSet256::empty();
        let mut unique_lit: Option<String> = None;
        let mut hits = 0usize;
        let mut seen: BTreeMap<usize, (CharSet256, bool, bool)> = BTreeMap::new();
        let mut stack = vec![(alt, CharSet256::empty(), true, None, false)];
        while let Some((id, suf, suf_null, lit, via_rule)) = stack.pop() {
            match self.expr(id) {
                GExpr::RuleRef(sym) => {
                    let Some(ri) = self.index.lookup(*sym) else {
                        continue;
                    };
                    if ri == head_ri {
                        let _ = ext.union_with(suf);
                        hits += 1;
                        unique_lit = if hits == 1 { lit } else { None };
                    } else if self.lr_scc[ri] == Some(scc) {
                        let mut grew = false;
                        let (s_all, n_all, multi) = seen.entry(ri).or_insert_with(|| {
                            grew = true;
                            (suf, suf_null, false)
                        });
                        if !grew {
                            grew = s_all.union_with(suf) | (suf_null && !*n_all) | !*multi;
                            *n_all |= suf_null;
                            *multi = true;
                        }
                        if grew {
                            let next_lit = (!*multi).then_some(lit).flatten();
                            stack.push((self.spec.rules[ri].body, *s_all, *n_all, next_lit, true));
                        }
                    }
                }
                GExpr::Choice { start, len } if via_rule => {
                    for &c in self.kids(*start, *len) {
                        if self.starts_in_scc(c, scc) {
                            stack.push((c, suf, suf_null, lit.clone(), true));
                        }
                    }
                }
                GExpr::Item {
                    primary,
                    repeat: RepeatKind::One,
                    sep: None,
                    ..
                } => stack.push((*primary, suf, suf_null, lit, via_rule)),
                GExpr::Seq { start, len } if *len > 0 => {
                    let kids = self.kids(*start, *len);
                    if self.expr_null[kids[0].0 as usize] {
                        return (CharSet256::empty(), None, false);
                    }
                    let (mut nf, nn) = self.tail_first(&kids[1..]);
                    let next_lit = kids.get(1).map_or(lit, |&k1| {
                        (!self.expr_null[k1.0 as usize])
                            .then(|| leading_literal(self.spec, self.index, k1))
                            .flatten()
                    });
                    if nn {
                        let _ = nf.union_with(suf);
                    }
                    stack.push((kids[0], nf, nn && suf_null, next_lit, via_rule));
                }
                _ => return (CharSet256::empty(), None, false),
            }
        }
        (ext, unique_lit, hits > 0)
    }
}

fn has_hint_alt(spec: &UserGrammarSpec, id: GExprId) -> bool {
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

pub(super) fn push_item_children(
    stack: &mut Vec<(GExprId, &[GExprId], CharSet256, CharSet256, bool)>,
    (expr_null, expr_first): (&[bool], &[CharSet256]),
    (primary, repeat, sep): (GExprId, RepeatKind, Option<GExprId>),
    (mut p_ws, mut p_nows): (CharSet256, CharSet256),
    (skip_ws, primary_lr_head): (bool, bool),
) {
    let dst = if skip_ws { &mut p_ws } else { &mut p_nows };
    if let Some(sep_id) = sep {
        let _ = dst.union_with(expr_first[sep_id.0 as usize]);
        if expr_null[sep_id.0 as usize] {
            let _ = dst.union_with(expr_first[primary.0 as usize]);
        }
        let (mut s_ws, mut s_nows) = if skip_ws {
            (expr_first[primary.0 as usize], CharSet256::empty())
        } else {
            (CharSet256::empty(), expr_first[primary.0 as usize])
        };
        if expr_null[primary.0 as usize] {
            let _ = s_ws.union_with(p_ws);
            let _ = s_nows.union_with(p_nows);
        }
        stack.push((sep_id, &[], s_ws, s_nows, false));
    } else if matches!(repeat, RepeatKind::ZeroOrMore | RepeatKind::OneOrMore) {
        let _ = dst.union_with(expr_first[primary.0 as usize]);
    }
    stack.push((primary, &[], p_ws, p_nows, primary_lr_head));
}

pub(super) fn unwrap_one(spec: &UserGrammarSpec, mut id: GExprId) -> GExprId {
    let mut seen = BTreeSet::new();
    while seen.insert(id.0)
        && let GExpr::Item {
            primary,
            repeat: RepeatKind::One,
            sep: None,
            ..
        } = spec.exprs[id.0 as usize]
    {
        id = primary;
    }
    id
}

pub(super) fn flatten_alt_seq(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    mut cur: GExprId,
) -> Vec<GExprId> {
    let mut seen = BTreeSet::new();
    while seen.insert(cur.0) {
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

/// Computes the leading `FIRST` character set and nullability of a sequence tail.
pub(super) fn tail_first_set(
    expr_null: &[bool],
    expr_first: &[CharSet256],
    tail: &[GExprId],
) -> (CharSet256, bool) {
    let (mut set, mut nullable) = (CharSet256::empty(), true);
    for &c in tail {
        let _ = set.union_with(expr_first[c.0 as usize]);
        if !expr_null[c.0 as usize] {
            nullable = false;
            break;
        }
    }
    (set, nullable)
}
