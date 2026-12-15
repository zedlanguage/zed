//! Explicit worklist frame steps for the iterative `ZUG1` packrat text parser.

#![forbid(unsafe_code)]

use super::memo::{LazyVal, MatchRes, MemoEntry, ValArena};
use super::parse::{Frame, ItemResume, TextParser};
use super::{RtCharClass, RtGExpr, RtGrammarRule, RtRepeatKind, RtRuleKind};

pub(super) fn push_rule_call<'a>(
    p: &mut TextParser<'a>,
    rule_idx: u32,
    start: usize,
    prev_phrase: bool,
    stack: &mut Vec<Frame<'a>>,
    entering: &mut Option<(u32, usize, bool)>,
    cur_res: &mut Option<MatchRes>,
) {
    let rule = &p.prog.rules[rule_idx as usize];
    let eff_start = if rule.kind == RtRuleKind::StructPhrase {
        p.skip_ws(start)
    } else {
        start
    };
    if let Some(entry) = p.memo.get(rule_idx, eff_start) {
        *cur_res = match entry {
            MemoEntry::Done(res) => res,
            MemoEntry::Active => None,
        };
        return;
    }
    if rule.is_lr {
        p.memo.insert_active(rule_idx, eff_start, MemoEntry::Active);
    } else {
        p.memo.insert(rule_idx, eff_start, false, MemoEntry::Active);
    }
    let next_phrase = match rule.kind {
        RtRuleKind::StructPhrase => true,
        RtRuleKind::Token | RtRuleKind::StructBinary => false,
        RtRuleKind::Union => prev_phrase,
    };
    stack.push(Frame::Rule {
        rule_idx,
        start: eff_start,
        prev_phrase,
        is_lr: rule.is_lr,
        lr_best: None,
        lr_seeded: false,
    });
    *entering = Some((rule.root_expr, eff_start, next_phrase));
}

pub(super) fn enter_expr<'a>(
    p: &mut TextParser<'a>,
    expr_idx: u32,
    pos: usize,
    phrase: bool,
    stack: &mut Vec<Frame<'a>>,
    entering: &mut Option<(u32, usize, bool)>,
    cur_res: &mut Option<MatchRes>,
) {
    match &p.prog.exprs[expr_idx as usize] {
        RtGExpr::Literal(lit) => {
            let at = if phrase { p.skip_ws(pos) } else { pos };
            if p.bytes
                .get(at..)
                .is_some_and(|r| r.starts_with(lit.as_bytes()))
            {
                let end = at + lit.len();
                *cur_res = Some(MatchRes {
                    end,
                    val: LazyVal::Span {
                        start: at as u32,
                        end: end as u32,
                    },
                    fields_id: None,
                });
            } else {
                p.note_fail(at, lit.as_str());
                *cur_res = None;
            }
        }
        RtGExpr::CharClass(cc) => *cur_res = match_char_class(p, *cc, pos),
        RtGExpr::RuleRef(ri) => push_rule_call(p, *ri, pos, phrase, stack, entering, cur_res),
        RtGExpr::Seq { start, len } => {
            enter_seq_or_choice(
                p,
                true,
                (*start, *len),
                pos,
                phrase,
                stack,
                entering,
                cur_res,
            );
        }
        RtGExpr::Choice { start, len } => {
            enter_seq_or_choice(
                p,
                false,
                (*start, *len),
                pos,
                phrase,
                stack,
                entering,
                cur_res,
            );
        }
        RtGExpr::Item {
            capture_sym,
            primary,
            repeat,
            sep,
            ..
        } => {
            let at = if phrase { p.skip_ws(pos) } else { pos };
            stack.push(Frame::Item(Box::new(ItemResume::new(
                *capture_sym,
                *primary,
                *repeat,
                *sep,
                at,
                phrase,
            ))));
            *entering = Some((*primary, at, phrase));
        }
        RtGExpr::BytesLit(_) | RtGExpr::Scalar(_) | RtGExpr::BitField { .. } => *cur_res = None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "shared Seq/Choice frame helper threads parser, span, pos, phrase, stack, and out"
)]
fn enter_seq_or_choice<'a>(
    p: &TextParser<'a>,
    is_seq: bool,
    span: (u32, u16),
    pos: usize,
    phrase: bool,
    stack: &mut Vec<Frame<'a>>,
    entering: &mut Option<(u32, usize, bool)>,
    cur_res: &mut Option<MatchRes>,
) {
    let slice = &p.prog.children[span.0 as usize..span.0 as usize + usize::from(span.1)];
    if slice.is_empty() {
        *cur_res = is_seq.then_some(MatchRes {
            end: pos,
            val: LazyVal::Span {
                start: pos as u32,
                end: pos as u32,
            },
            fields_id: None,
        });
        return;
    }
    let frame = if is_seq {
        Frame::Seq {
            children: slice,
            idx: 0,
            start: pos,
            phrase,
            fields: Vec::new(),
        }
    } else {
        Frame::Choice {
            children: slice,
            idx: 0,
            start: pos,
            phrase,
        }
    };
    stack.push(frame);
    *entering = Some((slice[0], pos, phrase));
}

fn match_char_class<'a>(p: &mut TextParser<'a>, cc: RtCharClass, pos: usize) -> Option<MatchRes> {
    let rest = p.input.get(pos..)?;
    let ch = rest.chars().next()?;
    let ok = match cc {
        RtCharClass::Alpha => ch.is_ascii_alphabetic(),
        RtCharClass::Digit => ch.is_ascii_digit(),
        RtCharClass::Alnum => ch.is_ascii_alphanumeric(),
        RtCharClass::Space => matches!(ch, ' ' | '\t' | '\r' | '\n'),
        RtCharClass::Any => true,
    };
    if ok {
        let end = pos + ch.len_utf8();
        Some(MatchRes {
            end,
            val: LazyVal::Span {
                start: pos as u32,
                end: end as u32,
            },
            fields_id: None,
        })
    } else {
        let label = match cc {
            RtCharClass::Alpha => "alpha",
            RtCharClass::Digit => "digit",
            RtCharClass::Alnum => "alnum",
            RtCharClass::Space => "space",
            RtCharClass::Any => "any",
        };
        p.note_fail(pos, label);
        None
    }
}

pub(super) fn resume_frame<'a>(
    p: &mut TextParser<'a>,
    frame: Frame<'a>,
    phrase: &mut bool,
    stack: &mut Vec<Frame<'a>>,
    entering: &mut Option<(u32, usize, bool)>,
    cur_res: &mut Option<MatchRes>,
) {
    match frame {
        Frame::Rule {
            rule_idx,
            start,
            prev_phrase,
            is_lr,
            lr_best,
            lr_seeded,
        } => resume_rule(
            p,
            (rule_idx, start, prev_phrase, is_lr, lr_best, lr_seeded),
            phrase,
            stack,
            entering,
            cur_res,
        ),
        Frame::Seq {
            children,
            idx,
            start,
            phrase: sp,
            mut fields,
        } => {
            let Some(m) = cur_res.take() else {
                *cur_res = None;
                return;
            };
            let next_pos = m.end;
            p.arena.append_fields_into(m.fields_id, &mut fields);
            let next_idx = idx + 1;
            if next_idx < children.len() {
                stack.push(Frame::Seq {
                    children,
                    idx: next_idx,
                    start,
                    phrase: sp,
                    fields,
                });
                *entering = Some((children[next_idx], next_pos, sp));
            } else {
                let fields_id = p.arena.intern_fields(fields);
                *cur_res = Some(MatchRes {
                    end: next_pos,
                    val: LazyVal::Span {
                        start: start as u32,
                        end: next_pos as u32,
                    },
                    fields_id,
                });
            }
        }
        Frame::Choice {
            children,
            idx,
            start,
            phrase: cp,
        } => {
            if cur_res.is_none() && idx + 1 < children.len() {
                stack.push(Frame::Choice {
                    children,
                    idx: idx + 1,
                    start,
                    phrase: cp,
                });
                *entering = Some((children[idx + 1], start, cp));
            }
        }
        Frame::Item(st) => resume_item(p, *st, stack, entering, cur_res),
    }
}

fn resume_rule<'a>(
    p: &mut TextParser<'a>,
    state: (u32, usize, bool, bool, Option<MatchRes>, bool),
    phrase: &mut bool,
    stack: &mut Vec<Frame<'a>>,
    entering: &mut Option<(u32, usize, bool)>,
    cur_res: &mut Option<MatchRes>,
) {
    let (rule_idx, start, prev_phrase, is_lr, lr_best, lr_seeded) = state;
    let rule = &p.prog.rules[rule_idx as usize];
    let wrapped = cur_res
        .take()
        .map(|m| build_rule_value(rule, &mut p.arena, start, m));
    if is_lr {
        if let Some(m) = wrapped
            && lr_best.as_ref().is_none_or(|b| m.end > b.end)
        {
            p.memo.bump_lr_gen(start);
            p.memo
                .insert_active(rule_idx, start, MemoEntry::Done(Some(m)));
            let next_phrase = match rule.kind {
                RtRuleKind::StructPhrase => true,
                RtRuleKind::Token | RtRuleKind::StructBinary => false,
                RtRuleKind::Union => prev_phrase,
            };
            stack.push(Frame::Rule {
                rule_idx,
                start,
                prev_phrase,
                is_lr: true,
                lr_best: Some(m),
                lr_seeded: true,
            });
            *entering = Some((rule.root_expr, start, next_phrase));
            return;
        }
        let final_res = if lr_seeded { lr_best } else { None };
        p.memo.bump_lr_gen(start);
        p.memo
            .insert(rule_idx, start, true, MemoEntry::Done(final_res));
        *phrase = prev_phrase;
        *cur_res = final_res;
        return;
    }
    p.memo
        .insert(rule_idx, start, false, MemoEntry::Done(wrapped));
    *phrase = prev_phrase;
    *cur_res = wrapped;
}

fn resume_item<'a>(
    p: &mut TextParser<'a>,
    mut st: ItemResume,
    stack: &mut Vec<Frame<'a>>,
    entering: &mut Option<(u32, usize, bool)>,
    cur_res: &mut Option<MatchRes>,
) {
    if st.expecting_sep {
        if let Some(m) = cur_res.take() {
            let next_p = if st.phrase { p.skip_ws(m.end) } else { m.end };
            if next_p <= st.pre_sep_pos {
                let end = st.pre_sep_pos;
                *cur_res = Some(st.finish_with_end(&mut p.arena, end));
                return;
            }
            st.cur = next_p;
            st.expecting_sep = false;
            let (primary, ph) = (st.primary, st.phrase);
            stack.push(Frame::Item(Box::new(st)));
            *entering = Some((primary, next_p, ph));
        } else {
            let end = st.pre_sep_pos;
            *cur_res = Some(st.finish_with_end(&mut p.arena, end));
        }
        return;
    }
    match st.repeat {
        RtRepeatKind::Once => {
            *cur_res = cur_res.take().map(|m| {
                let fields_id = st
                    .capture_sym
                    .map_or(m.fields_id, |sym| p.arena.intern_single_field(sym, m.val));
                MatchRes {
                    end: m.end,
                    val: m.val,
                    fields_id,
                }
            });
        }
        RtRepeatKind::Optional => {
            *cur_res = Some(match cur_res.take() {
                Some(m) => {
                    let fields_id = st
                        .capture_sym
                        .map_or(m.fields_id, |sym| p.arena.intern_single_field(sym, m.val));
                    MatchRes {
                        end: m.end,
                        val: m.val,
                        fields_id,
                    }
                }
                None => MatchRes {
                    end: st.start,
                    val: LazyVal::NoneAtom,
                    fields_id: st
                        .capture_sym
                        .and_then(|sym| p.arena.intern_single_field(sym, LazyVal::NoneAtom)),
                },
            });
        }
        RtRepeatKind::ZeroOrMore | RtRepeatKind::OneOrMore => {
            resume_item_many(p, st, stack, entering, cur_res);
        }
    }
}

fn resume_item_many<'a>(
    p: &mut TextParser<'a>,
    mut st: ItemResume,
    stack: &mut Vec<Frame<'a>>,
    entering: &mut Option<(u32, usize, bool)>,
    cur_res: &mut Option<MatchRes>,
) {
    if let Some(m) = cur_res.take() {
        // Strict progress invariant (`m.end > st.cur`): zero-width repetition matches
        // never spin even on malformed/nullable `ZUG1` bytecode.
        if m.end <= st.cur {
            if st.repeat == RtRepeatKind::OneOrMore && st.vals.is_empty() {
                *cur_res = None;
            } else {
                let end = if st.vals.is_empty() {
                    st.start
                } else {
                    st.pre_sep_pos
                };
                *cur_res = Some(st.finish_with_end(&mut p.arena, end));
            }
            return;
        }
        st.vals.push(m.val);
        p.arena.append_fields_into(m.fields_id, &mut st.fields);
        st.cur = m.end;
        st.pre_sep_pos = m.end;
        let ph = st.phrase;
        if let Some(sep_expr) = st.sep {
            st.expecting_sep = true;
            stack.push(Frame::Item(Box::new(st)));
            *entering = Some((sep_expr, m.end, ph));
        } else {
            let next_p = if ph { p.skip_ws(m.end) } else { m.end };
            let primary = st.primary;
            st.cur = next_p;
            stack.push(Frame::Item(Box::new(st)));
            *entering = Some((primary, next_p, ph));
        }
    } else if (st.repeat == RtRepeatKind::OneOrMore && st.vals.is_empty())
        || (st.sep.is_some() && !st.vals.is_empty() && st.cur != st.pre_sep_pos)
    {
        *cur_res = None;
    } else {
        let end = if st.vals.is_empty() {
            st.start
        } else {
            st.pre_sep_pos
        };
        *cur_res = Some(st.finish_with_end(&mut p.arena, end));
    }
}

fn build_rule_value(
    rule: &RtGrammarRule,
    arena: &mut ValArena,
    start: usize,
    m: MatchRes,
) -> MatchRes {
    match rule.kind {
        RtRuleKind::Token => MatchRes {
            end: m.end,
            val: LazyVal::Span {
                start: start as u32,
                end: m.end as u32,
            },
            fields_id: None,
        },
        RtRuleKind::Union => MatchRes {
            end: m.end,
            val: m.val,
            fields_id: None,
        },
        RtRuleKind::StructPhrase | RtRuleKind::StructBinary => {
            let rec_id = arena.build_sorted_record(m.fields_id);
            MatchRes {
                end: m.end,
                val: LazyVal::Record(rec_id),
                fields_id: None,
            }
        }
    }
}
