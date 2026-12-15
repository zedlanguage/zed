//! Strictly iterative `O(N)` packrat & guarded left-recursive PEG text parser
//! driver for `ZUG1` user-grammar bytecode.

#![forbid(unsafe_code)]

use super::memo::{LazyVal, MatchRes, RtMemoTable, ValArena};
use super::parse_step::{enter_expr, push_rule_call, resume_frame};
use super::{RtGrammarOutcome, RtGrammarProgram, RtGrammarSyntaxError, RtRepeatKind, RtRuleKind};

pub(super) struct ItemResume {
    pub(super) capture_sym: Option<u32>,
    pub(super) primary: u32,
    pub(super) repeat: RtRepeatKind,
    pub(super) sep: Option<u32>,
    pub(super) start: usize,
    pub(super) cur: usize,
    pub(super) phrase: bool,
    pub(super) vals: Vec<LazyVal>,
    pub(super) fields: Vec<(u32, LazyVal)>,
    pub(super) expecting_sep: bool,
    pub(super) pre_sep_pos: usize,
}

impl ItemResume {
    pub(super) fn new(
        capture_sym: Option<u32>,
        primary: u32,
        repeat: RtRepeatKind,
        sep: Option<u32>,
        start: usize,
        phrase: bool,
    ) -> Self {
        Self {
            capture_sym,
            primary,
            repeat,
            sep,
            start,
            cur: start,
            phrase,
            vals: Vec::new(),
            fields: Vec::new(),
            expecting_sep: false,
            pre_sep_pos: start,
        }
    }

    pub(super) fn finish_with_end(self, arena: &mut ValArena, end: usize) -> MatchRes {
        let is_list = self.capture_sym.is_some()
            && matches!(
                self.repeat,
                RtRepeatKind::ZeroOrMore | RtRepeatKind::OneOrMore
            );
        let val = if is_list {
            LazyVal::List(arena.push_list(self.vals))
        } else {
            LazyVal::Span {
                start: self.start as u32,
                end: end as u32,
            }
        };
        let fields_id = match self.capture_sym {
            Some(sym) => arena.intern_single_field(sym, val),
            None => arena.intern_fields(self.fields),
        };
        MatchRes {
            end,
            val,
            fields_id,
        }
    }
}

pub(super) enum Frame<'a> {
    Rule {
        rule_idx: u32,
        start: usize,
        prev_phrase: bool,
        is_lr: bool,
        lr_best: Option<MatchRes>,
        lr_seeded: bool,
    },
    Seq {
        children: &'a [u32],
        idx: usize,
        start: usize,
        phrase: bool,
        fields: Vec<(u32, LazyVal)>,
    },
    Choice {
        children: &'a [u32],
        idx: usize,
        start: usize,
        phrase: bool,
    },
    Item(Box<ItemResume>),
}

pub(super) struct TextParser<'a> {
    pub(super) prog: &'a RtGrammarProgram,
    pub(super) input: &'a str,
    pub(super) bytes: &'a [u8],
    pub(super) memo: RtMemoTable,
    pub(super) arena: ValArena,
    pub(super) far_byte: usize,
    pub(super) far_expected: &'a str,
}

impl<'a> TextParser<'a> {
    pub(super) fn skip_ws(&self, mut pos: usize) -> usize {
        while pos < self.bytes.len() && matches!(self.bytes[pos], b' ' | b'\t' | b'\r' | b'\n') {
            pos += 1;
        }
        pos
    }

    pub(super) fn note_fail(&mut self, pos: usize, expected: &'a str) {
        if pos >= self.far_byte {
            self.far_byte = pos;
            self.far_expected = expected;
        }
    }

    fn run_rule(&mut self, root_rule: u32, start: usize) -> Option<MatchRes> {
        let mut stack: Vec<Frame<'a>> = Vec::with_capacity(64);
        let mut phrase = false;
        let mut cur_res: Option<MatchRes> = None;
        let mut entering: Option<(u32, usize, bool)> = None;
        push_rule_call(
            self,
            root_rule,
            start,
            phrase,
            &mut stack,
            &mut entering,
            &mut cur_res,
        );
        let max_steps = self
            .bytes
            .len()
            .saturating_add(1)
            .saturating_mul(self.prog.exprs.len().max(1))
            .saturating_mul(32)
            .max(4096);
        let mut steps = 0usize;
        loop {
            steps += 1;
            if steps > max_steps {
                return None;
            }
            if let Some((expr_idx, pos, expr_phrase)) = entering.take() {
                phrase = expr_phrase;
                enter_expr(
                    self,
                    expr_idx,
                    pos,
                    phrase,
                    &mut stack,
                    &mut entering,
                    &mut cur_res,
                );
                continue;
            }
            let Some(frame) = stack.pop() else {
                return cur_res;
            };
            resume_frame(
                self,
                frame,
                &mut phrase,
                &mut stack,
                &mut entering,
                &mut cur_res,
            );
        }
    }
}

pub(super) fn parse_text_impl(
    prog: &RtGrammarProgram,
    rule_idx: u32,
    input: &str,
) -> RtGrammarOutcome {
    let Some(rule) = prog.rules.get(rule_idx as usize) else {
        return RtGrammarOutcome::Invalid;
    };
    let mut p = TextParser {
        prog,
        input,
        bytes: input.as_bytes(),
        memo: RtMemoTable::new(input.len()),
        arena: ValArena::with_capacity(input.len()),
        far_byte: 0,
        far_expected: rule.name.as_str(),
    };
    let start = if rule.kind == RtRuleKind::StructPhrase {
        p.skip_ws(0)
    } else {
        0
    };
    if let Some(m) = p.run_rule(rule_idx, start) {
        let end = if matches!(rule.kind, RtRuleKind::StructPhrase | RtRuleKind::Union) {
            p.skip_ws(m.end)
        } else {
            m.end
        };
        if end == p.bytes.len() {
            return RtGrammarOutcome::Ok(p.arena.materialize(input, m.val));
        }
        p.note_fail(end, "end of input");
    }
    let clamped = p.far_byte.min(input.len());
    let char_pos = input
        .get(..clamped)
        .map_or(clamped, |prefix| prefix.chars().count());
    RtGrammarOutcome::SyntaxError(RtGrammarSyntaxError {
        pos: char_pos as i64,
        expected: p.far_expected.to_owned(),
    })
}

pub(super) fn parse_text_recovering_impl(
    prog: &RtGrammarProgram,
    rule_idx: u32,
    input: &str,
    delim: &str,
) -> Vec<RtGrammarOutcome> {
    if delim.is_empty() {
        return vec![parse_text_impl(prog, rule_idx, input)];
    }
    let trimmed = input.strip_suffix(delim).unwrap_or(input);
    if trimmed.is_empty() {
        return Vec::new();
    }
    trimmed
        .split(delim)
        .map(|rec| parse_text_impl(prog, rule_idx, rec))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::user_grammar_rt::{RtEndian, RtGExpr, RtGrammarMode, RtGrammarRule, RtGrammarVal};

    fn single_rule_prog(exprs: Vec<RtGExpr>, root_expr: u32) -> RtGrammarProgram {
        RtGrammarProgram {
            mode: RtGrammarMode::Text,
            syntax_error_sym: 1,
            pos_sym: 2,
            expected_sym: 3,
            none_sym: 4,
            rules: vec![RtGrammarRule {
                name: "R".to_owned(),
                kind: RtRuleKind::Token,
                is_lr: false,
                root_expr,
                field_syms: Vec::new(),
            }],
            exprs,
            children: Vec::new(),
            tags: Vec::new(),
        }
    }

    fn item_expr(primary: u32, repeat: RtRepeatKind, sep: Option<u32>) -> RtGExpr {
        RtGExpr::Item {
            capture_sym: None,
            primary,
            repeat,
            sep,
            endian: RtEndian::None,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }
    }

    #[test]
    fn zero_width_repeat_sep_and_cyclic_expr_terminate_linearly() {
        let star_empty = single_rule_prog(
            vec![
                RtGExpr::Literal(String::new()),
                item_expr(0, RtRepeatKind::ZeroOrMore, None),
            ],
            1,
        );
        assert_eq!(
            parse_text_impl(&star_empty, 0, ""),
            RtGrammarOutcome::Ok(RtGrammarVal::Str(String::new()))
        );

        let plus_empty = single_rule_prog(
            vec![
                RtGExpr::Literal(String::new()),
                item_expr(0, RtRepeatKind::OneOrMore, None),
            ],
            1,
        );
        assert!(matches!(
            parse_text_impl(&plus_empty, 0, ""),
            RtGrammarOutcome::SyntaxError(_)
        ));

        let empty_sep = single_rule_prog(
            vec![
                RtGExpr::Literal("a".to_owned()),
                RtGExpr::Literal(String::new()),
                item_expr(0, RtRepeatKind::ZeroOrMore, Some(1)),
            ],
            2,
        );
        assert_eq!(
            parse_text_impl(&empty_sep, 0, "a"),
            RtGrammarOutcome::Ok(RtGrammarVal::Str("a".to_owned()))
        );

        let cyclic = single_rule_prog(vec![item_expr(0, RtRepeatKind::Once, None)], 0);
        assert!(matches!(
            parse_text_impl(&cyclic, 0, "x"),
            RtGrammarOutcome::SyntaxError(_)
        ));
    }

    fn cap_item_expr(capture_sym: Option<u32>, primary: u32, repeat: RtRepeatKind) -> RtGExpr {
        RtGExpr::Item {
            capture_sym,
            primary,
            repeat,
            sep: None,
            endian: RtEndian::None,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }
    }

    #[test]
    fn nested_precedence_left_recursion_preserves_outer_seed() {
        // Expr (is_lr=true) -> Expr "+" Term | Term
        // Term (is_lr=true) -> Term "*" Num  | Num
        // Num  (is_lr=false) -> Digit+
        let exprs = vec![
            RtGExpr::RuleRef(0),                                            // 0: Expr
            RtGExpr::RuleRef(1),                                            // 1: Term
            RtGExpr::RuleRef(2),                                            // 2: Num
            RtGExpr::Literal("+".to_owned()),                               // 3: "+"
            RtGExpr::Literal("*".to_owned()),                               // 4: "*"
            cap_item_expr(Some(10), 0, RtRepeatKind::Once),                 // 5: lhs:Expr
            cap_item_expr(None, 3, RtRepeatKind::Once),                     // 6: "+"
            cap_item_expr(Some(20), 1, RtRepeatKind::Once),                 // 7: rhs:Term
            RtGExpr::Seq { start: 0, len: 3 },                              // 8: Expr "+" Term
            RtGExpr::Choice { start: 3, len: 2 },                           // 9: Expr root
            cap_item_expr(Some(10), 1, RtRepeatKind::Once),                 // 10: lhs:Term
            cap_item_expr(None, 4, RtRepeatKind::Once),                     // 11: "*"
            cap_item_expr(Some(20), 2, RtRepeatKind::Once),                 // 12: rhs:Num
            RtGExpr::Seq { start: 5, len: 3 },                              // 13: Term "*" Num
            RtGExpr::Choice { start: 8, len: 2 },                           // 14: Term root
            RtGExpr::CharClass(crate::user_grammar_rt::RtCharClass::Digit), // 15
            cap_item_expr(None, 15, RtRepeatKind::OneOrMore),               // 16: Digit+
        ];
        let prog = RtGrammarProgram {
            mode: RtGrammarMode::Text,
            syntax_error_sym: 1,
            pos_sym: 2,
            expected_sym: 3,
            none_sym: 4,
            rules: vec![
                RtGrammarRule {
                    name: "Expr".to_owned(),
                    kind: RtRuleKind::StructPhrase,
                    is_lr: true,
                    root_expr: 9,
                    field_syms: vec![10, 20],
                },
                RtGrammarRule {
                    name: "Term".to_owned(),
                    kind: RtRuleKind::StructPhrase,
                    is_lr: true,
                    root_expr: 14,
                    field_syms: vec![10, 20],
                },
                RtGrammarRule {
                    name: "Num".to_owned(),
                    kind: RtRuleKind::Token,
                    is_lr: false,
                    root_expr: 16,
                    field_syms: Vec::new(),
                },
            ],
            exprs,
            children: vec![5, 6, 7, 8, 1, 10, 11, 12, 13, 2],
            tags: Vec::new(),
        };
        assert!(matches!(
            parse_text_impl(&prog, 0, "1 * 2 * 3 + 4 * 5 + 6"),
            RtGrammarOutcome::Ok(_)
        ));
    }
}
