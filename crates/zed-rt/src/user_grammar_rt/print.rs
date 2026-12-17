//! Strictly iterative `O(N)` canonical text serializer for `ZUG1` grammars.

#![forbid(unsafe_code)]

use super::{
    RtCharClass, RtGExpr, RtGrammarOutcome, RtGrammarProgram, RtGrammarVal, RtRepeatKind,
    RtRuleKind,
};

enum PrintTask<'a> {
    Rule {
        rule_idx: u32,
        val: &'a RtGrammarVal,
    },
    Expr(u32, &'a RtGrammarVal, bool),
    Lit(&'a str, bool),
}

pub(super) fn serialize_text_impl(
    prog: &RtGrammarProgram,
    rule_idx: u32,
    val: &RtGrammarVal,
) -> RtGrammarOutcome {
    if (rule_idx as usize) >= prog.rules.len() {
        return RtGrammarOutcome::Invalid;
    }
    let max_steps = prog.exprs.len().max(1).saturating_mul(1024);
    let mut steps = 0usize;
    let mut out = String::new();
    let mut stack = vec![PrintTask::Rule { rule_idx, val }];
    while let Some(task) = stack.pop() {
        steps += 1;
        if steps > max_steps {
            return RtGrammarOutcome::Invalid;
        }
        match task {
            PrintTask::Lit(s, phrase) => push_text_token(&mut out, s, phrase),
            PrintTask::Rule { rule_idx: ri, val } => {
                if !push_rule_print(prog, ri, val, &mut out, &mut stack) {
                    return RtGrammarOutcome::Invalid;
                }
            }
            PrintTask::Expr(expr_idx, val, phrase) => {
                if !push_expr_print(prog, expr_idx, val, phrase, &mut out, &mut stack) {
                    return RtGrammarOutcome::Invalid;
                }
            }
        }
    }
    RtGrammarOutcome::Ok(RtGrammarVal::Str(out))
}

fn push_text_token(out: &mut String, tok: &str, phrase: bool) {
    if tok.is_empty() {
        return;
    }
    if phrase
        && let (Some(prev), Some(next)) = (out.as_bytes().last(), tok.as_bytes().first())
        && is_word_byte(*prev)
        && is_word_byte(*next)
    {
        out.push(' ');
    }
    out.push_str(tok);
}

const fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn push_rule_print<'a>(
    prog: &'a RtGrammarProgram,
    rule_idx: u32,
    val: &'a RtGrammarVal,
    out: &mut String,
    stack: &mut Vec<PrintTask<'a>>,
) -> bool {
    let Some(rule) = prog.rules.get(rule_idx as usize) else {
        return false;
    };
    match rule.kind {
        RtRuleKind::Token => match val {
            RtGrammarVal::Str(s) => {
                push_text_token(out, s, true);
                true
            }
            _ => false,
        },
        RtRuleKind::Union => match val {
            RtGrammarVal::Str(s) => {
                push_text_token(out, s, true);
                true
            }
            RtGrammarVal::Record(fields) => {
                let Some(target) = resolve_union_record_rule(prog, rule_idx, fields) else {
                    return false;
                };
                stack.push(PrintTask::Rule {
                    rule_idx: target,
                    val,
                });
                true
            }
            _ => false,
        },
        RtRuleKind::StructPhrase => {
            stack.push(PrintTask::Expr(rule.root_expr, val, true));
            true
        }
        RtRuleKind::StructBinary => false,
    }
}

fn push_expr_print<'a>(
    prog: &'a RtGrammarProgram,
    expr_idx: u32,
    val: &'a RtGrammarVal,
    phrase: bool,
    out: &mut String,
    stack: &mut Vec<PrintTask<'a>>,
) -> bool {
    match &prog.exprs[expr_idx as usize] {
        RtGExpr::Literal(s) => {
            push_text_token(out, s, phrase);
            true
        }
        RtGExpr::RuleRef(ri) => {
            stack.push(PrintTask::Rule { rule_idx: *ri, val });
            true
        }
        RtGExpr::Seq { start, len } => {
            let slice = &prog.children[*start as usize..*start as usize + usize::from(*len)];
            for &child in slice.iter().rev() {
                stack.push(PrintTask::Expr(child, val, phrase));
            }
            true
        }
        RtGExpr::Choice { start, len } => {
            let slice = &prog.children[*start as usize..*start as usize + usize::from(*len)];
            let Some(alt) = pick_choice_alt(prog, slice, val, phrase) else {
                return false;
            };
            stack.push(PrintTask::Expr(alt, val, phrase));
            true
        }
        RtGExpr::Item {
            capture_sym,
            primary,
            repeat,
            sep,
            ..
        } => push_item_print(
            prog,
            (*capture_sym, *primary, *repeat, *sep),
            val,
            phrase,
            stack,
        ),
        RtGExpr::CharClass(_) => match val {
            RtGrammarVal::Str(s) => {
                push_text_token(out, s, phrase);
                true
            }
            _ => false,
        },
        RtGExpr::BytesLit(_) | RtGExpr::Scalar(_) | RtGExpr::BitField { .. } => false,
    }
}

fn push_item_print<'a>(
    prog: &'a RtGrammarProgram,
    spec: (Option<u32>, u32, RtRepeatKind, Option<u32>),
    val: &'a RtGrammarVal,
    phrase: bool,
    stack: &mut Vec<PrintTask<'a>>,
) -> bool {
    let (capture_sym, primary, repeat, sep) = spec;
    let Some(sym) = capture_sym else {
        if matches!(repeat, RtRepeatKind::Once) {
            stack.push(PrintTask::Expr(primary, val, phrase));
        }
        return true;
    };
    let RtGrammarVal::Record(fields) = val else {
        return false;
    };
    let Some(fval) = lookup_field(fields, sym) else {
        return false;
    };
    match repeat {
        RtRepeatKind::Once => {
            stack.push(PrintTask::Expr(primary, fval, phrase));
            true
        }
        RtRepeatKind::Optional => {
            if !matches!(fval, RtGrammarVal::NoneAtom) {
                stack.push(PrintTask::Expr(primary, fval, phrase));
            }
            true
        }
        RtRepeatKind::ZeroOrMore | RtRepeatKind::OneOrMore => {
            let RtGrammarVal::List(items) = fval else {
                return false;
            };
            if repeat == RtRepeatKind::OneOrMore && items.is_empty() {
                return false;
            }
            for (idx, item) in items.iter().enumerate().rev() {
                stack.push(PrintTask::Expr(primary, item, phrase));
                if idx > 0
                    && let Some(sep_idx) = sep
                {
                    if let RtGExpr::Literal(s) = &prog.exprs[sep_idx as usize] {
                        stack.push(PrintTask::Lit(s.as_str(), false));
                    } else {
                        stack.push(PrintTask::Expr(sep_idx, item, false));
                    }
                }
            }
            true
        }
    }
}

pub(super) fn lookup_field(fields: &[(u32, RtGrammarVal)], sym: u32) -> Option<&RtGrammarVal> {
    fields
        .binary_search_by_key(&sym, |(k, _)| *k)
        .ok()
        .map(|i| &fields[i].1)
}

fn fields_match_syms(fields: &[(u32, RtGrammarVal)], syms: &[u32]) -> bool {
    fields.len() == syms.len() && fields.iter().zip(syms).all(|((k, _), s)| k == s)
}

fn resolve_union_record_rule(
    prog: &RtGrammarProgram,
    root_rule: u32,
    fields: &[(u32, RtGrammarVal)],
) -> Option<u32> {
    let mut visited = vec![false; prog.rules.len()];
    let mut queue = vec![root_rule];
    while let Some(ri) = queue.pop() {
        let idx = ri as usize;
        if visited.get(idx).copied().unwrap_or(true) {
            continue;
        }
        visited[idx] = true;
        let rule = &prog.rules[idx];
        match rule.kind {
            RtRuleKind::StructPhrase | RtRuleKind::StructBinary => {
                if fields_match_syms(fields, &rule.field_syms) {
                    return Some(ri);
                }
            }
            RtRuleKind::Union => collect_union_refs(prog, rule.root_expr, &mut queue),
            RtRuleKind::Token => {}
        }
    }
    None
}

fn mark_seen(seen: &mut [bool], eid: u32) -> bool {
    let slot = &mut seen[eid as usize];
    if *slot {
        false
    } else {
        *slot = true;
        true
    }
}

fn collect_union_refs(prog: &RtGrammarProgram, root: u32, out: &mut Vec<u32>) {
    let mut seen = vec![false; prog.exprs.len()];
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        if !mark_seen(&mut seen, eid) {
            continue;
        }
        match prog.exprs[eid as usize] {
            RtGExpr::RuleRef(ri) => out.push(ri),
            RtGExpr::Choice { start, len } | RtGExpr::Seq { start, len } => {
                let slice = &prog.children[start as usize..start as usize + usize::from(len)];
                stack.extend(slice.iter().rev().copied());
            }
            RtGExpr::Item { primary, .. } => stack.push(primary),
            _ => {}
        }
    }
}

fn pick_choice_alt(
    prog: &RtGrammarProgram,
    alts: &[u32],
    val: &RtGrammarVal,
    phrase: bool,
) -> Option<u32> {
    match val {
        RtGrammarVal::Record(fields) => {
            let mut alt_syms = Vec::new();
            alts.iter()
                .copied()
                .find(|&alt| alt_matches_record(prog, alt, fields, &mut alt_syms))
        }
        RtGrammarVal::Str(s) => alts
            .iter()
            .copied()
            .find(|&alt| alt_matches_str(prog, alt, s, phrase)),
        _ => None,
    }
}

fn alt_matches_record(
    prog: &RtGrammarProgram,
    root: u32,
    fields: &[(u32, RtGrammarVal)],
    alt_syms: &mut Vec<u32>,
) -> bool {
    let mut seen = vec![false; prog.exprs.len()];
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        if !mark_seen(&mut seen, eid) {
            continue;
        }
        match prog.exprs[eid as usize] {
            RtGExpr::Choice { start, len } => {
                let slice = &prog.children[start as usize..start as usize + usize::from(len)];
                stack.extend(slice.iter().rev().copied());
            }
            RtGExpr::Item {
                capture_sym: None,
                primary,
                repeat: RtRepeatKind::Once,
                ..
            } => stack.push(primary),
            RtGExpr::RuleRef(ri) => {
                if let Some(rule) = prog.rules.get(ri as usize) {
                    let matched = match rule.kind {
                        RtRuleKind::StructPhrase => fields_match_syms(fields, &rule.field_syms),
                        RtRuleKind::Union => resolve_union_record_rule(prog, ri, fields).is_some(),
                        RtRuleKind::Token | RtRuleKind::StructBinary => false,
                    };
                    if matched {
                        return true;
                    }
                }
            }
            _ => {
                alt_syms.clear();
                collect_expr_captures(prog, eid, alt_syms);
                alt_syms.sort_unstable();
                alt_syms.dedup();
                if fields_match_syms(fields, alt_syms) {
                    return true;
                }
            }
        }
    }
    false
}

fn alt_matches_str(prog: &RtGrammarProgram, root: u32, s: &str, phrase: bool) -> bool {
    let mut seen = vec![false; prog.exprs.len()];
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        if !mark_seen(&mut seen, eid) {
            continue;
        }
        match &prog.exprs[eid as usize] {
            RtGExpr::Literal(lit) => {
                if s == lit {
                    return true;
                }
            }
            RtGExpr::CharClass(cc) => {
                let mut chars = s.chars();
                if chars.next().is_some_and(|c| char_matches_class(c, *cc))
                    && chars.next().is_none()
                {
                    return true;
                }
            }
            RtGExpr::RuleRef(ri) => {
                let text_rule = prog
                    .rules
                    .get(*ri as usize)
                    .is_some_and(|r| matches!(r.kind, RtRuleKind::Token | RtRuleKind::Union));
                if text_rule
                    && matches!(
                        super::parse_text(prog, *ri, s),
                        RtGrammarOutcome::Ok(RtGrammarVal::Str(_))
                    )
                {
                    return true;
                }
            }
            RtGExpr::Choice { start, len } => {
                let slice = &prog.children[*start as usize..*start as usize + usize::from(*len)];
                stack.extend(slice.iter().rev().copied());
            }
            RtGExpr::Item {
                capture_sym: None,
                primary,
                repeat: RtRepeatKind::Once,
                ..
            } => stack.push(*primary),
            RtGExpr::Seq { start, len } => {
                let slice = &prog.children[*start as usize..*start as usize + usize::from(*len)];
                if seq_matches_literal_str(prog, slice, s, phrase) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn seq_matches_literal_str(prog: &RtGrammarProgram, slice: &[u32], s: &str, phrase: bool) -> bool {
    let mut seen = vec![false; prog.exprs.len()];
    let mut buf = String::new();
    let mut stack: Vec<u32> = slice.iter().rev().copied().collect();
    while let Some(eid) = stack.pop() {
        if !mark_seen(&mut seen, eid) {
            return false;
        }
        match &prog.exprs[eid as usize] {
            RtGExpr::Literal(lit) => push_text_token(&mut buf, lit, phrase),
            RtGExpr::Seq { start, len } => {
                let kids = &prog.children[*start as usize..*start as usize + usize::from(*len)];
                stack.extend(kids.iter().rev().copied());
            }
            RtGExpr::Item {
                capture_sym: None,
                primary,
                repeat: RtRepeatKind::Once,
                ..
            } => stack.push(*primary),
            _ => return false,
        }
    }
    buf == s
}

const fn char_matches_class(ch: char, cc: RtCharClass) -> bool {
    match cc {
        RtCharClass::Alpha => ch.is_ascii_alphabetic(),
        RtCharClass::Digit => ch.is_ascii_digit(),
        RtCharClass::Alnum => ch.is_ascii_alphanumeric(),
        RtCharClass::Space => matches!(ch, ' ' | '\t' | '\r' | '\n'),
        RtCharClass::Any => true,
    }
}

fn collect_expr_captures(prog: &RtGrammarProgram, root: u32, out: &mut Vec<u32>) {
    let mut seen = vec![false; prog.exprs.len()];
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        if !mark_seen(&mut seen, eid) {
            continue;
        }
        match prog.exprs[eid as usize] {
            RtGExpr::Seq { start, len } | RtGExpr::Choice { start, len } => {
                let slice = &prog.children[start as usize..start as usize + usize::from(len)];
                stack.extend(slice.iter().rev().copied());
            }
            RtGExpr::Item {
                capture_sym: Some(sym),
                ..
            } => out.push(sym),
            RtGExpr::Item {
                capture_sym: None,
                primary,
                ..
            } => stack.push(primary),
            _ => {}
        }
    }
}
