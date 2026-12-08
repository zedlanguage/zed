//! Emission-disjointness verification for ordered choices, repetitions, and
//! empty-capable alternatives (`design/06-01 §1.7.4`).

#![forbid(unsafe_code)]

use super::charset::CharSet256;
use super::error::GrammarVerifyError;
use super::ir::{
    CharClass, GExpr, GExprId, GrammarFacet, GrammarMode, RepeatKind, RuleKind, UserGrammarSpec,
};
use super::verify::RuleIndex;
use super::verify_disjoint_lr::{flatten_alt_seq, push_item_children, tail_first_set, unwrap_one};
use super::verify_lr::{alt_starts_in_scc, lr_alt_kids};
use super::verify_sets::{compute_prefix_shape, prefix_shapes_disjoint};

pub(super) struct DisjointCtx<'a> {
    pub(super) spec: &'a UserGrammarSpec,
    pub(super) index: &'a RuleIndex,
    pub(super) expr_null: &'a [bool],
    pub(super) expr_first: &'a [CharSet256],
    pub(super) lr_scc: &'a [Option<usize>],
    pub(super) lr_scc_members: &'a [Vec<usize>],
    pub(super) lr_ext: &'a [CharSet256],
    pub(super) ws_tok: &'a [bool],
    pub(super) pf_state: Vec<u64>,
    pub(super) pf_epoch: u64,
}

pub(super) fn overlap(rname: &str, earlier_alt: usize, later_alt: usize) -> GrammarVerifyError {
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
    ctx: &mut DisjointCtx<'_>,
    rule_follow: &[(CharSet256, CharSet256)],
) -> Result<(), GrammarVerifyError> {
    if mode == GrammarMode::Binary {
        return Ok(());
    }
    for (ri, &follow) in rule_follow.iter().enumerate() {
        ctx.check_rule_disjoint(ri, follow)?;
    }
    Ok(())
}

impl<'a> DisjointCtx<'a> {
    fn check_rule_disjoint(
        &mut self,
        ri: usize,
        (rule_ws, rule_nows): (CharSet256, CharSet256),
    ) -> Result<(), GrammarVerifyError> {
        let rname = self.spec.sym_str(self.spec.rules[ri].name).to_owned();
        let skip_ws = self.spec.rules[ri].kind == RuleKind::StructPhrase;
        let mut stack: Vec<(GExprId, &[GExprId], CharSet256, CharSet256, bool)> = vec![(
            self.spec.rules[ri].body,
            &[],
            rule_ws,
            rule_nows,
            self.lr_scc[ri].is_some(),
        )];
        while let Some((id, local_tail, f_ws, f_nows, is_lr_head)) = stack.pop() {
            let mut follow_all = f_ws;
            let _ = follow_all.union_with(f_nows);
            match self.spec.exprs[id.0 as usize] {
                GExpr::Choice { start, len } => {
                    let alts = self.spec.child_slice(start, len);
                    self.check_choice_alts(ri, &rname, self.lr_scc[ri], skip_ws, alts, follow_all)?;
                    stack.extend(
                        alts.iter()
                            .map(|&alt| (alt, local_tail, f_ws, f_nows, is_lr_head)),
                    );
                }
                GExpr::Seq { start, len } => self.push_seq_children(
                    &rname,
                    self.spec.child_slice(start, len),
                    local_tail,
                    (f_ws, f_nows),
                    skip_ws,
                    is_lr_head,
                    &mut stack,
                )?,
                GExpr::Item {
                    primary,
                    repeat,
                    sep,
                    facets_start,
                    facets_len,
                    ..
                } => {
                    if repeat != RepeatKind::One || sep.is_some() {
                        let facets = self.spec.item_facets(facets_start, facets_len);
                        self.check_repeat_item(
                            &rname, primary, repeat, sep, facets, local_tail, follow_all, skip_ws,
                        )?;
                    }
                    let lr_h = is_lr_head && repeat == RepeatKind::One && sep.is_none();
                    push_item_children(
                        &mut stack,
                        (self.expr_null, self.expr_first),
                        (primary, repeat, sep),
                        (f_ws, f_nows),
                        (skip_ws, lr_h),
                    );
                }
                GExpr::RuleRef(sym) => {
                    if let Some(t) = self.index.lookup(sym)
                        && let Some(ts) = self.lr_scc[t]
                        && !(is_lr_head && self.lr_scc[ri] == Some(ts))
                        && self.lr_ext[ts].intersects(if self.ws_tok[t] {
                            f_nows
                        } else {
                            follow_all
                        })
                    {
                        return Err(overlap(&rname, 0, 1));
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
    pub(super) fn expr(&self, id: GExprId) -> &'a GExpr {
        &self.spec.exprs[id.0 as usize]
    }
    pub(super) fn kids(&self, s: u32, l: u32) -> &'a [GExprId] {
        self.spec.child_slice(s, l)
    }
    pub(super) fn tail_first(&self, tail: &[GExprId]) -> (CharSet256, bool) {
        tail_first_set(self.expr_null, self.expr_first, tail)
    }
    pub(super) fn starts_in_scc(&self, alt: GExprId, scc: usize) -> bool {
        alt_starts_in_scc(self.spec, self.index, self.expr_null, self.lr_scc, alt, scc)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "pushes sequence children right-to-left with dual FOLLOW and whitespace checks"
    )]
    fn push_seq_children(
        &self,
        rname: &str,
        kids: &'a [GExprId],
        local_tail: &'a [GExprId],
        (f_ws, f_nows): (CharSet256, CharSet256),
        skip_ws: bool,
        is_lr_head: bool,
        stack: &mut Vec<(GExprId, &'a [GExprId], CharSet256, CharSet256, bool)>,
    ) -> Result<(), GrammarVerifyError> {
        let sp = CharSet256::from_char_class(CharClass::Space);
        let first_nn = kids
            .iter()
            .position(|c| !self.expr_null[c.0 as usize])
            .unwrap_or(kids.len());
        let (mut cur_ws, mut cur_nows) = (f_ws, f_nows);
        for k in (0..kids.len()).rev() {
            let kid = kids[k];
            if skip_ws && k >= 1 && self.expr_first[kid.0 as usize].intersects(sp) {
                return Err(overlap(rname, k - 1, k));
            }
            let rem = &kids[k + 1..];
            let nt = if rem.is_empty() { local_tail } else { rem };
            stack.push((kid, nt, cur_ws, cur_nows, is_lr_head && k <= first_nn));
            let kf = self.expr_first[kid.0 as usize];
            if skip_ws {
                if self.expr_null[kid.0 as usize] {
                    let _ = cur_ws.union_with(kf);
                } else {
                    cur_ws = kf;
                    cur_nows = CharSet256::empty();
                }
            } else if self.expr_null[kid.0 as usize] {
                let _ = cur_nows.union_with(kf);
            } else {
                cur_nows = kf;
                cur_ws = CharSet256::empty();
            }
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "repeat-item check inspects rule name, item parts, facets, local tail, FOLLOW set, and ws mode"
    )]
    fn check_repeat_item(
        &mut self,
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

    pub(super) fn seqs_disjoint(
        &mut self,
        a: GExprId,
        b: GExprId,
        ws: bool,
        allow_balanced: bool,
    ) -> bool {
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
                return !nullable && !first.may_match_utf8_lead_byte(rem);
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
        &mut self,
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

    fn is_lr_delimited(
        &mut self,
        scc: usize,
        (ta, tb): (&[GExprId], &[GExprId]),
        ws: bool,
    ) -> bool {
        let ((fa, na), (fb, nb)) = (self.tail_first(ta), self.tail_first(tb));
        if na || nb {
            return false;
        }
        let mut ext = self.lr_ext[scc];
        for i in 0..self.lr_scc_members[scc].len() {
            let ri = self.lr_scc_members[scc][i];
            let body = self.spec.rules[ri].body;
            let alts = match self.expr(body) {
                GExpr::Choice { start, len } => self.kids(*start, *len),
                _ => std::slice::from_ref(&self.spec.rules[ri].body),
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
                for &c in &k[1..] {
                    if !self.is_prefix_free(c, ws, Some(scc), None, false) {
                        return false;
                    }
                }
                let _ = ext.union_with(self.tail_first(&k[1..]).0);
            }
        }
        !ext.intersects(fa) && !ext.intersects(fb)
    }

    fn is_prefix_free(
        &mut self,
        root: GExprId,
        ws: bool,
        allow: Option<usize>,
        rr: Option<usize>,
        balanced: bool,
    ) -> bool {
        let sp = CharSet256::from_char_class(CharClass::Space);
        self.pf_epoch += 2;
        let (active, done_mark) = (self.pf_epoch - 1, self.pf_epoch);
        if let Some(r) = rr {
            self.pf_state[r] = active;
        }
        let mut stack = vec![(None, root)];
        while let Some((done, id)) = stack.pop() {
            if let Some(ri) = done {
                self.pf_state[ri] = done_mark;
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
                    self.push_pf_seq(self.kids(*start, *len), balanced, active, &mut stack);
                }
                GExpr::Choice { start, len } if *len > 0 => {
                    let alts = self.kids(*start, *len);
                    let mut seen = CharSet256::empty();
                    for &ai in alts {
                        let fa = self.expr_first[ai.0 as usize];
                        if seen.intersects(fa) {
                            return false;
                        }
                        let _ = seen.union_with(fa);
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
                    } else if self.pf_state[ri] == active {
                        if !balanced || self.expr_null[rule.body.0 as usize] {
                            return false;
                        }
                    } else if self.pf_state[ri] != done_mark {
                        self.pf_state[ri] = active;
                        stack.extend([(Some(ri), id), (None, rule.body)]);
                    }
                }
                _ => return false,
            }
        }
        true
    }

    fn push_pf_seq(
        &self,
        kids: &[GExprId],
        balanced: bool,
        active: u64,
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
                && self.balanced_pair_disjoint(*primary, kids[i + 1], active)
            {
                stack.extend([(None, *primary), (None, kids[i + 1])]);
                i += 2;
                continue;
            }
            stack.push((None, kids[i]));
            i += 1;
        }
    }

    fn balanced_pair_disjoint(&self, a: GExprId, b: GExprId, active: u64) -> bool {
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
                && self
                    .index
                    .lookup(*ra)
                    .is_some_and(|ri| self.pf_state[ri] >= active)
            {
                continue;
            }
            return false;
        }
        false
    }
}
