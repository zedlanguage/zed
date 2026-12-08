//! Emission-disjointness verification for ordered choices, repetitions, and
//! empty-capable alternatives (`design/06-01 §1.7.4`).

#![forbid(unsafe_code)]

use super::charset::CharSet256;
use super::error::GrammarVerifyError;
use super::ir::{
    CharClass, GExpr, GExprId, GrammarFacet, GrammarMode, RepeatKind, RuleKind, UserGrammarSpec,
};
use super::verify::{RuleIndex, tail_first_set};
use super::verify_lr::{alt_starts_in_scc, has_hint_alt, lr_alt_kids};
use super::verify_sets::{
    compute_prefix_shape, flatten_alt_seq, leading_literal, prefix_shapes_disjoint,
    push_item_children, unwrap_one,
};

pub(super) struct DisjointCtx<'a> {
    pub(super) spec: &'a UserGrammarSpec,
    pub(super) index: &'a RuleIndex,
    pub(super) expr_null: &'a [bool],
    pub(super) expr_first: &'a [CharSet256],
    pub(super) lr_scc: &'a [Option<usize>],
    pub(super) lr_ext: &'a [CharSet256],
    pub(super) ws_tok: &'a [bool],
}

fn overlap(rname: &str, earlier_alt: usize, later_alt: usize) -> GrammarVerifyError {
    GrammarVerifyError::OverlappingChoice {
        rule: rname.to_owned(),
        earlier_alt,
        later_alt,
    }
}

/// Checks emission-disjointness for ordered choices, optional/repeated items,
/// LR extensions, whitespace-starting phrase items, and empty-capable choices (`design/06-01 §1.7.4`).
pub(super) fn check_emission_disjointness(
    mode: GrammarMode,
    ctx: &DisjointCtx<'_>,
    rule_follow: &[CharSet256],
) -> Result<(), GrammarVerifyError> {
    if mode == GrammarMode::Binary {
        return Ok(());
    }
    for (ri, &follow) in rule_follow.iter().enumerate() {
        ctx.check_rule_disjoint(ri, follow)?;
    }
    Ok(())
}

impl DisjointCtx<'_> {
    fn check_rule_disjoint(
        &self,
        ri: usize,
        rule_follow: CharSet256,
    ) -> Result<(), GrammarVerifyError> {
        let rule = &self.spec.rules[ri];
        let rname = self.spec.sym_str(rule.name);
        let skip_ws = rule.kind == RuleKind::StructPhrase;
        let caller_is_token = rule.kind == RuleKind::Token;
        let sp = CharSet256::from_char_class(CharClass::Space);
        let mut stack: Vec<(GExprId, &[GExprId], CharSet256, bool)> =
            vec![(rule.body, &[], rule_follow, self.lr_scc[ri].is_some())];
        while let Some((id, local_tail, follow, is_lr_head)) = stack.pop() {
            match self.expr(id) {
                GExpr::Choice { start, len } => {
                    let alts = self.kids(*start, *len);
                    self.check_choice_alts(rname, self.lr_scc[ri], skip_ws, alts, follow)?;
                    for &alt in alts {
                        stack.push((alt, local_tail, follow, is_lr_head));
                    }
                }
                GExpr::Seq { start, len } => {
                    let kids = self.kids(*start, *len);
                    let mut prefix_null = true;
                    for k in 0..kids.len() {
                        if skip_ws && k >= 1 && self.expr_first[kids[k].0 as usize].intersects(sp) {
                            return Err(overlap(rname, k - 1, k));
                        }
                        let rem = &kids[k + 1..];
                        let (mut nf, tn) = self.tail_first(rem);
                        if tn {
                            let _ = nf.union_with(follow);
                        }
                        let nt = if rem.is_empty() { local_tail } else { rem };
                        stack.push((kids[k], nt, nf, is_lr_head && prefix_null));
                        prefix_null = prefix_null && self.expr_null[kids[k].0 as usize];
                    }
                }
                GExpr::Item {
                    primary,
                    repeat,
                    sep,
                    facets_start,
                    facets_len,
                    ..
                } => {
                    if *repeat != RepeatKind::One || sep.is_some() {
                        let facets = self.spec.item_facets(*facets_start, *facets_len);
                        self.check_repeat_item(
                            rname, *primary, *repeat, *sep, facets, local_tail, follow, skip_ws,
                        )?;
                    }
                    let primary_lr_head = is_lr_head && *repeat == RepeatKind::One && sep.is_none();
                    push_item_children(
                        &mut stack,
                        self.expr_null,
                        self.expr_first,
                        *primary,
                        *repeat,
                        *sep,
                        follow,
                        primary_lr_head,
                    );
                }
                GExpr::RuleRef(sym) => {
                    if let Some(target) = self.index.lookup(*sym)
                        && let Some(target_scc) = self.lr_scc[target]
                        && !(is_lr_head && self.lr_scc[ri] == Some(target_scc))
                        && (caller_is_token || !self.ws_tok[target])
                        && self.lr_ext[target_scc].intersects(follow)
                    {
                        return Err(overlap(rname, 0, 1));
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
    fn expr(&self, id: GExprId) -> &GExpr {
        &self.spec.exprs[id.0 as usize]
    }
    fn kids(&self, s: u32, l: u32) -> &[GExprId] {
        self.spec.child_slice(s, l)
    }
    fn tail_first(&self, tail: &[GExprId]) -> (CharSet256, bool) {
        tail_first_set(self.expr_null, self.expr_first, tail)
    }
    fn starts_in_scc(&self, alt: GExprId, scc: usize) -> bool {
        alt_starts_in_scc(self.spec, self.index, self.expr_null, self.lr_scc, alt, scc)
    }

    fn check_choice_alts(
        &self,
        rname: &str,
        scc: Option<usize>,
        ws: bool,
        alts: &[GExprId],
        follow: CharSet256,
    ) -> Result<(), GrammarVerifyError> {
        for i in 0..alts.len() {
            for j in (i + 1)..alts.len() {
                let empty_follow_clash = self.expr_null[alts[j].0 as usize]
                    && self.expr_first[alts[i].0 as usize].intersects(follow);
                if empty_follow_clash || !self.alts_disjoint(scc, ws, alts[i], alts[j]) {
                    return Err(overlap(rname, i, j));
                }
            }
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "repeat-item check inspects rule name, item parts, facets, local tail, FOLLOW set, and ws mode"
    )]
    fn check_repeat_item(
        &self,
        rname: &str,
        primary: GExprId,
        repeat: RepeatKind,
        sep: Option<GExprId>,
        facets: &[GrammarFacet],
        local_tail: &[GExprId],
        follow: CharSet256,
        ws: bool,
    ) -> Result<(), GrammarVerifyError> {
        let sp = CharSet256::from_char_class(CharClass::Space);
        let multi =
            matches!(repeat, RepeatKind::ZeroOrMore | RepeatKind::OneOrMore) || sep.is_some();
        if ws
            && multi
            && (self.expr_first[primary.0 as usize].intersects(sp)
                || sep.is_some_and(|s| self.expr_first[s.0 as usize].intersects(sp)))
        {
            return Err(overlap(rname, 0, 1));
        }
        if facets
            .iter()
            .any(|f| matches!(f, GrammarFacet::Length(_) | GrammarFacet::Terminated(_)))
        {
            return Ok(());
        }
        let mut trigger = match sep {
            Some(s) => self.expr_first[s.0 as usize],
            None => self.expr_first[primary.0 as usize],
        };
        if sep.is_some_and(|s| repeat == RepeatKind::ZeroOrMore || self.expr_null[s.0 as usize]) {
            let _ = trigger.union_with(self.expr_first[primary.0 as usize]);
        }
        if !trigger.intersects(follow) {
            return Ok(());
        }
        let sep_clash = sep.is_some_and(|s| self.expr_first[s.0 as usize].intersects(follow));
        if !sep_clash
            && let Some(&next) = local_tail.first()
            && !self.expr_null[next.0 as usize]
            && (prefix_shapes_disjoint(
                &compute_prefix_shape(self.spec, self.index, primary, ws),
                &compute_prefix_shape(self.spec, self.index, next, ws),
            ) || self.seqs_disjoint(primary, next, ws, true))
        {
            return Ok(());
        }
        Err(overlap(rname, 0, 1))
    }

    fn alts_disjoint(&self, scc: Option<usize>, ws: bool, a: GExprId, b: GExprId) -> bool {
        if self.expr_null[a.0 as usize] {
            return false;
        }
        let a_lr = scc.is_some_and(|s| self.starts_in_scc(a, s));
        let b_lr = scc.is_some_and(|s| self.starts_in_scc(b, s));
        if a_lr != b_lr {
            return true;
        }
        if let (true, true, Some(s)) = (a_lr, b_lr, scc) {
            let lr_suf = |id| {
                lr_alt_kids(self.spec, self.index, self.expr_null, self.lr_scc, id, s).map_or(
                    (CharSet256::empty(), None),
                    |k| {
                        (
                            self.tail_first(&k[1..]).0,
                            leading_literal(self.spec, self.index, k[1]),
                        )
                    },
                )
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
        prefix_shapes_disjoint(
            &compute_prefix_shape(self.spec, self.index, a, ws),
            &compute_prefix_shape(self.spec, self.index, b, ws),
        ) || (has_hint_alt(self.spec, b) && self.seqs_disjoint(a, b, ws, false))
    }

    fn seqs_disjoint(&self, a: GExprId, b: GExprId, ws: bool, allow_balanced: bool) -> bool {
        let (sa, sb) = (
            flatten_alt_seq(self.spec, self.index, a),
            flatten_alt_seq(self.spec, self.index, b),
        );
        for k in 0..sa.len().min(sb.len()) {
            let (ea, eb) = (unwrap_one(self.spec, sa[k]), unwrap_one(self.spec, sb[k]));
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
            let bal = allow_balanced && k > 0 && k + 1 < sa.len() && k + 1 < sb.len();
            if self.same_det_atom(ea, eb, (&sa[k + 1..], &sb[k + 1..]), ws, bal) {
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
        balanced: bool,
    ) -> bool {
        if let (GExpr::Scalar(sa), GExpr::Scalar(sb)) = (self.expr(a), self.expr(b)) {
            return ws && sa == sb;
        }
        let (GExpr::RuleRef(sa), GExpr::RuleRef(sb)) = (self.expr(a), self.expr(b)) else {
            return false;
        };
        let Some(ri) = (*sa == *sb).then(|| self.index.lookup(*sa)).flatten() else {
            return false;
        };
        if self.spec.rules[ri].kind == RuleKind::Token {
            return ws && self.ws_tok[ri];
        }
        match self.lr_scc[ri] {
            Some(scc) => self.is_lr_delimited(scc, ts, ws),
            None => self.is_prefix_free(self.spec.rules[ri].body, ws, None, Some(ri), balanced),
        }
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
                if !self.starts_in_scc(alt, scc) {
                    if !self.is_prefix_free(alt, ws, Some(scc), None, false) {
                        return false;
                    }
                    continue;
                }
                let Some(k) =
                    lr_alt_kids(self.spec, self.index, self.expr_null, self.lr_scc, alt, scc)
                else {
                    return false;
                };
                if !k[1..]
                    .iter()
                    .all(|&c| self.is_prefix_free(c, ws, Some(scc), None, false))
                {
                    return false;
                }
                let _ = ext.union_with(self.tail_first(&k[1..]).0);
            }
        }
        !ext.intersects(fa) && !ext.intersects(fb)
    }

    fn push_pf_seq(
        &self,
        kids: &[GExprId],
        balanced: bool,
        state: &[u8],
        stack: &mut Vec<(Option<usize>, GExprId)>,
    ) {
        let mut i = 0;
        while i < kids.len() {
            if balanced
                && let GExpr::Item {
                    primary,
                    repeat: RepeatKind::ZeroOrMore,
                    sep: None,
                    ..
                } = self.expr(kids[i])
                && i + 1 < kids.len()
                && self.balanced_pair_disjoint(*primary, kids[i + 1], state)
            {
                stack.extend([(None, *primary), (None, kids[i + 1])]);
                i += 2;
                continue;
            }
            stack.push((None, kids[i]));
            i += 1;
        }
    }

    fn is_prefix_free(
        &self,
        root: GExprId,
        ws: bool,
        allow: Option<usize>,
        rr: Option<usize>,
        balanced: bool,
    ) -> bool {
        let sp = CharSet256::from_char_class(CharClass::Space);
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
                GExpr::CharClass(cc) if !ws || !CharSet256::from_char_class(*cc).intersects(sp) => {
                }
                GExpr::Scalar(_) => {}
                GExpr::Item {
                    primary,
                    repeat: RepeatKind::One,
                    sep: None,
                    ..
                } => stack.push((None, *primary)),
                GExpr::Seq { start, len } if *len > 0 => {
                    self.push_pf_seq(self.kids(*start, *len), balanced, &state, &mut stack);
                }
                GExpr::Choice { start, len } if *len > 0 => {
                    let alts = self.kids(*start, *len);
                    for (i, &ai) in alts.iter().enumerate() {
                        let fa = self.expr_first[ai.0 as usize];
                        if alts[i + 1..]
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
                        if !ws || !self.ws_tok[ri] {
                            return false;
                        }
                    } else if let Some(s) = self.lr_scc[ri] {
                        if Some(s) != allow {
                            return false;
                        }
                    } else if state[ri] == 1 {
                        if !balanced || self.expr_null[rule.body.0 as usize] {
                            return false;
                        }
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

    fn balanced_pair_disjoint(&self, a: GExprId, b: GExprId, state: &[u8]) -> bool {
        let (sa, sb) = (
            flatten_alt_seq(self.spec, self.index, a),
            flatten_alt_seq(self.spec, self.index, b),
        );
        for k in 0..sa.len().min(sb.len()) {
            let (ea, eb) = (unwrap_one(self.spec, sa[k]), unwrap_one(self.spec, sb[k]));
            if !self.expr_null[ea.0 as usize]
                && !self.expr_null[eb.0 as usize]
                && !self.expr_first[ea.0 as usize].intersects(self.expr_first[eb.0 as usize])
            {
                return true;
            }
            if let (GExpr::Literal(la), GExpr::Literal(lb)) = (self.expr(ea), self.expr(eb))
                && la == lb
            {
                continue;
            }
            if k > 0
                && let (GExpr::RuleRef(ra), GExpr::RuleRef(rb)) = (self.expr(ea), self.expr(eb))
                && ra == rb
                && self.index.lookup(*ra).is_some_and(|ri| state[ri] != 0)
            {
                continue;
            }
            return false;
        }
        false
    }
}
