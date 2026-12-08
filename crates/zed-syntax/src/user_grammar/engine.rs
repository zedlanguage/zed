//! Strictly iterative zero-recursion explicit-stack Squirrel-LR packrat PEG
//! text parser with structured `#syntaxError(pos:, expected:, open:)` diagnostics
//! and linear-time multi-record error recovery (`design/06-01 §1.7.4`).
//!
//! Safe on `10,000+` deep nested JSON documents using `O(1)` Rust call stack.

#![forbid(unsafe_code)]

use zed_intern::SymId;

use super::compile::{
    CompiledUserClause, CompiledUserGrammar, UserClauseId, UserParseStats, UserRuleId,
};
use super::engine_leaf::{
    CaptureEvent, DiagCollector, DocBuilder, format_literal_expected, match_char_class,
    match_text_scalar,
};
use super::error::GrammarExecError;
use super::ir::{GrammarMode, RuleKind};
use super::memo::{MATCH_MISMATCH, MATCH_UNSET, UserSparseMemo, VALUE_UNCAPTURED};
use super::value::ParsedDocument;

#[derive(Clone, Copy, Debug)]
pub(super) enum RepeatPhase {
    FirstItem,
    Sep,
    NextItem,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum EvalFrame {
    RuleNoMemo {
        rule: UserRuleId,
        start_pos: usize,
        event_base: usize,
        prev_capturing: bool,
        pushed_open: bool,
    },
    RuleMemo {
        rule: UserRuleId,
        start_pos: usize,
        event_base: usize,
        prev_capturing: bool,
        pushed_open: bool,
    },
    Choice {
        start: u32,
        len: u32,
        cur_idx: u32,
        start_pos: usize,
        event_base: usize,
        record_alt: bool,
    },
    Seq {
        start: u32,
        len: u32,
        cur_idx: u32,
        event_base: usize,
        skip_ws: bool,
    },
    Capture {
        field: SymId,
        start_pos: usize,
        event_base: usize,
    },
    Repeat {
        inner: UserClauseId,
        sep: Option<UserClauseId>,
        min: u32,
        skip_ws: bool,
        count: u32,
        last_ok_pos: usize,
        item_start_pos: usize,
        list_event_base: usize,
        step_event_base: usize,
        phase: RepeatPhase,
    },
    Optional {
        start_pos: usize,
        event_base: usize,
    },
}

#[derive(Clone, Copy, Debug)]
pub(super) enum VmStep {
    EnterRule { rule: UserRuleId, pos: usize },
    EnterClause { clause: UserClauseId, pos: usize },
    Return(Option<usize>),
}

impl CompiledUserGrammar {
    /// Parses `input` against `root_rule` in strict text mode (`design/06-01 §1.7.1`).
    pub fn parse_text(
        &self,
        root_rule: &str,
        input: &str,
    ) -> Result<ParsedDocument, GrammarExecError> {
        self.parse_text_with_stats(root_rule, input)
            .map(|(doc, _)| doc)
    }

    /// Parses `input` against `root_rule` in strict text mode, returning parse telemetry.
    pub fn parse_text_with_stats(
        &self,
        root_rule: &str,
        input: &str,
    ) -> Result<(ParsedDocument, UserParseStats), GrammarExecError> {
        if self.mode != GrammarMode::Text {
            return Err(GrammarExecError::ModeMismatch {
                grammar_mode: self.mode,
                requested_mode: GrammarMode::Text,
            });
        }
        let Some(root_id) = self.rule_id(root_rule) else {
            return Err(GrammarExecError::UnknownRule {
                name: root_rule.to_owned(),
            });
        };
        if input.len() >= u32::MAX as usize {
            return Err(GrammarExecError::InputTooLarge { len: input.len() });
        }

        let mut vm = TextVm::new(self, input, None);
        let res = vm.run_root(root_id);
        if let Some(end_pos) = res
            && end_pos == input.len()
            && let Some(CaptureEvent::Value(root_val)) = vm.events.last().copied()
        {
            let doc = ParsedDocument {
                interner: self.interner.clone(),
                root_rule: self.rules[root_id.0 as usize].name,
                root: root_val,
                nodes: vm.doc.nodes,
                fields: vm.doc.fields,
                items: vm.doc.items,
                text_pool: vm.doc.text_pool,
                byte_pool: vm.doc.byte_pool,
            };
            return Ok((doc, vm.stats));
        }

        let target_byte = match res {
            Some(end_pos) => vm.farthest_pos.max(end_pos),
            None => vm.farthest_pos,
        };
        let err = self.collect_syntax_error(root_id, input, target_byte, res);
        Err(GrammarExecError::Syntax(err))
    }
}

pub(super) struct TextVm<'a> {
    pub(super) grammar: &'a CompiledUserGrammar,
    pub(super) input: &'a str,
    pub(super) bytes: &'a [u8],
    pub(super) memo: Option<UserSparseMemo>,
    pub(super) doc: DocBuilder,
    pub(super) frames: Vec<EvalFrame>,
    pub(super) events: Vec<CaptureEvent>,
    pub(super) open_rules: Vec<UserRuleId>,
    pub(super) capturing: bool,
    pub(super) farthest_pos: usize,
    pub(super) diag: Option<DiagCollector>,
    pub(super) stats: UserParseStats,
}

impl<'a> TextVm<'a> {
    pub(super) fn new(
        grammar: &'a CompiledUserGrammar,
        input: &'a str,
        diag: Option<DiagCollector>,
    ) -> Self {
        let memo = grammar
            .use_memo
            .then(|| UserSparseMemo::with_input_hint(input.len()));
        Self {
            grammar,
            input,
            bytes: input.as_bytes(),
            memo,
            doc: DocBuilder::with_input_hint(input.len()),
            frames: Vec::with_capacity(64),
            events: Vec::with_capacity(64),
            open_rules: Vec::with_capacity(32),
            capturing: true,
            farthest_pos: 0,
            diag,
            stats: UserParseStats::default(),
        }
    }

    fn note_fail(&mut self, pos: usize, label: impl FnOnce() -> String) {
        if pos > self.farthest_pos {
            self.farthest_pos = pos;
        }
        if let Some(diag) = self.diag.as_mut()
            && pos == diag.target_pos
        {
            diag.record(pos, label(), &self.open_rules);
        }
    }

    /// Flat trampoline loop with `O(1)` Rust call-stack depth regardless of nesting.
    pub(super) fn run_root(&mut self, root_id: UserRuleId) -> Option<usize> {
        let mut step = VmStep::EnterRule {
            rule: root_id,
            pos: 0,
        };
        loop {
            step = match step {
                VmStep::EnterRule { rule, pos } => self.step_enter_rule(rule, pos),
                VmStep::EnterClause { clause, pos } => self.step_enter_clause(clause, pos),
                VmStep::Return(res) => {
                    let Some(frame) = self.frames.pop() else {
                        return res;
                    };
                    self.step_resume_frame(frame, res)
                }
            };
        }
    }

    fn try_memo_hit(&mut self, rule_id: UserRuleId, pos: usize) -> Option<VmStep> {
        let memo = self.memo.as_mut()?;
        let cur_ver = memo.version(pos);
        if let Some(entry) = memo.get(pos, rule_id) {
            let is_tok = self.grammar.rules[rule_id.0 as usize].kind == RuleKind::Token;
            let usable = entry.has_result()
                && (entry.in_rec_path || entry.memo_version == cur_ver)
                && (entry.match_len < 0
                    || !self.capturing
                    || entry.value != VALUE_UNCAPTURED
                    || is_tok);
            if usable {
                self.stats.cache_hits += 1;
                if entry.match_len >= 0 {
                    let end = pos + entry.match_len as usize;
                    if self.capturing {
                        let val = if entry.value == VALUE_UNCAPTURED {
                            let name = self.grammar.rules[rule_id.0 as usize].name;
                            let slice = self.input.get(pos..end).unwrap_or("");
                            let v = self.doc.alloc_token(name, slice);
                            memo.entry_mut(pos, rule_id).value = v;
                            v
                        } else {
                            entry.value
                        };
                        self.events.push(CaptureEvent::Value(val));
                    }
                    return Some(VmStep::Return(Some(end)));
                }
                return Some(VmStep::Return(None));
            }
            if entry.in_rec_path {
                let slot = memo.entry_mut(pos, rule_id);
                slot.found_left_rec = true;
                slot.match_len = MATCH_MISMATCH;
                self.stats.cycles_closed += 1;
                return Some(VmStep::Return(None));
            }
        }
        let slot = memo.entry_mut(pos, rule_id);
        slot.match_len = MATCH_UNSET;
        slot.value = VALUE_UNCAPTURED;
        slot.found_left_rec = false;
        slot.in_rec_path = true;
        None
    }

    fn step_enter_rule(&mut self, rule_id: UserRuleId, pos: usize) -> VmStep {
        if let Some(step) = self.try_memo_hit(rule_id, pos) {
            return step;
        }
        let rule = &self.grammar.rules[rule_id.0 as usize];
        let prev_capturing = self.capturing;
        let pushed_open = rule.kind != RuleKind::Token;
        if pushed_open {
            self.open_rules.push(rule_id);
        } else {
            self.capturing = false;
        }
        let event_base = self.events.len();
        let frame = if self.memo.is_some() {
            EvalFrame::RuleMemo {
                rule: rule_id,
                start_pos: pos,
                event_base,
                prev_capturing,
                pushed_open,
            }
        } else {
            EvalFrame::RuleNoMemo {
                rule: rule_id,
                start_pos: pos,
                event_base,
                prev_capturing,
                pushed_open,
            }
        };
        self.stats.rule_evals += 1;
        self.frames.push(frame);
        VmStep::EnterClause {
            clause: rule.body,
            pos,
        }
    }

    fn step_enter_clause(&mut self, clause_id: UserClauseId, pos: usize) -> VmStep {
        match self.grammar.clauses[clause_id.0 as usize] {
            CompiledUserClause::Literal { start, len } => {
                self.match_literal_clause(start, len, pos)
            }
            CompiledUserClause::CharClass(cc) => match match_char_class(self.input, pos, cc) {
                Some(end) => VmStep::Return(Some(end)),
                None => {
                    self.note_fail(pos, || cc.as_str().to_owned());
                    VmStep::Return(None)
                }
            },
            CompiledUserClause::Scalar(sc) => match match_text_scalar(self.input, pos, sc) {
                Some((end, val)) => {
                    if self.capturing {
                        let id = self.doc.alloc_node(super::value::ParsedNode::Scalar(val));
                        self.events.push(CaptureEvent::Value(id));
                    }
                    VmStep::Return(Some(end))
                }
                None => {
                    self.note_fail(pos, || sc.as_str().to_owned());
                    VmStep::Return(None)
                }
            },
            CompiledUserClause::RuleRef(rid) => VmStep::EnterRule { rule: rid, pos },
            CompiledUserClause::Choice {
                start,
                len,
                record_alt,
            } => self.enter_choice(start, len, record_alt, pos),
            CompiledUserClause::Seq {
                start,
                len,
                skip_ws,
            } => self.enter_seq(start, len, skip_ws, pos),
            CompiledUserClause::Capture { field, inner } => self.enter_capture(field, inner, pos),
            CompiledUserClause::Repeat {
                inner,
                min,
                sep,
                skip_ws,
            } => self.enter_repeat(inner, min, sep, skip_ws, pos),
            CompiledUserClause::Optional(inner) => {
                let event_base = self.events.len();
                self.frames.push(EvalFrame::Optional {
                    start_pos: pos,
                    event_base,
                });
                VmStep::EnterClause { clause: inner, pos }
            }
            CompiledUserClause::BytesLit { .. } => VmStep::Return(None),
        }
    }

    fn match_literal_clause(&mut self, start: u32, len: u32, pos: usize) -> VmStep {
        let lit = &self.grammar.lit_bytes[start as usize..(start + len) as usize];
        if self.bytes.get(pos..pos + lit.len()) == Some(lit) {
            VmStep::Return(Some(pos + lit.len()))
        } else {
            self.note_fail(pos, || format_literal_expected(self.grammar, start, len));
            VmStep::Return(None)
        }
    }

    fn enter_seq(&mut self, start: u32, len: u32, skip_ws: bool, pos: usize) -> VmStep {
        if len == 0 {
            return VmStep::Return(Some(pos));
        }
        let first = self.grammar.children[start as usize];
        let event_base = self.events.len();
        self.frames.push(EvalFrame::Seq {
            start,
            len,
            cur_idx: 0,
            event_base,
            skip_ws,
        });
        VmStep::EnterClause { clause: first, pos }
    }

    fn enter_capture(&mut self, field: SymId, inner: UserClauseId, pos: usize) -> VmStep {
        if !self.capturing {
            return VmStep::EnterClause { clause: inner, pos };
        }
        let event_base = self.events.len();
        self.frames.push(EvalFrame::Capture {
            field,
            start_pos: pos,
            event_base,
        });
        VmStep::EnterClause { clause: inner, pos }
    }

    fn enter_repeat(
        &mut self,
        inner: UserClauseId,
        min: u32,
        sep: Option<UserClauseId>,
        skip_ws: bool,
        pos: usize,
    ) -> VmStep {
        let base = self.events.len();
        self.frames.push(EvalFrame::Repeat {
            inner,
            sep,
            min,
            skip_ws,
            count: 0,
            last_ok_pos: pos,
            item_start_pos: pos,
            list_event_base: base,
            step_event_base: base,
            phase: RepeatPhase::FirstItem,
        });
        VmStep::EnterClause { clause: inner, pos }
    }

    fn enter_choice(&mut self, start: u32, len: u32, record_alt: bool, pos: usize) -> VmStep {
        if len == 0 {
            return VmStep::Return(None);
        }
        let next_ch = self.input.get(pos..).and_then(|s| s.chars().next());
        let Some(idx) = self.find_viable_alt(start, len, 0, next_ch, pos) else {
            return VmStep::Return(None);
        };
        let child = self.grammar.children[(start + idx) as usize];
        let event_base = self.events.len();
        self.frames.push(EvalFrame::Choice {
            start,
            len,
            cur_idx: idx,
            start_pos: pos,
            event_base,
            record_alt,
        });
        VmStep::EnterClause { clause: child, pos }
    }

    pub(super) fn find_viable_alt(
        &mut self,
        start: u32,
        len: u32,
        from: u32,
        next_ch: Option<char>,
        pos: usize,
    ) -> Option<u32> {
        let mut idx = from;
        while idx < len {
            let cid = self.grammar.children[(start + idx) as usize];
            if self.diag.is_none()
                && !self.grammar.clause_nullable[cid.0 as usize]
                && let Some(ch) = next_ch
                && !self.grammar.clause_first[cid.0 as usize].contains_char(ch)
            {
                if pos > self.farthest_pos {
                    self.farthest_pos = pos;
                }
                idx += 1;
                continue;
            }
            return Some(idx);
        }
        None
    }
}
