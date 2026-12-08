//! Squirrel-LR memoized rule resumption and AST value-node builders for
//! [`super::engine::TextVm`].

#![forbid(unsafe_code)]

use zed_intern::SymId;

use super::compile::UserRuleId;
use super::engine::{EvalFrame, TextVm, VmStep};
use super::engine_leaf::CaptureEvent;
use super::ir::RuleKind;
use super::memo::{MATCH_MISMATCH, VALUE_UNCAPTURED};
use super::value::{ParsedField, ParsedNode, ParsedValueId};

impl TextVm<'_> {
    pub(super) fn resume_rule_memo(
        &mut self,
        rule: UserRuleId,
        start_pos: usize,
        event_base: usize,
        prev_capturing: bool,
        pushed_open: bool,
        res: Option<usize>,
    ) -> VmStep {
        let (new_len, new_val) =
            self.extract_memo_outcome(rule, start_pos, event_base, prev_capturing, res);
        let Some(memo) = self.memo.as_mut() else {
            return VmStep::Return(None);
        };
        let prev = *memo.entry_mut(start_pos, rule);
        if prev.has_result() && new_len <= prev.match_len {
            let ver = if prev.found_left_rec {
                memo.bump_version(start_pos)
            } else {
                memo.version(start_pos)
            };
            let slot = memo.entry_mut(start_pos, rule);
            slot.in_rec_path = false;
            slot.memo_version = ver;
            return self.finish_memo_rule(
                start_pos,
                prev.match_len,
                prev.value,
                prev_capturing,
                pushed_open,
            );
        }
        let found_lr = {
            let slot = memo.entry_mut(start_pos, rule);
            slot.match_len = new_len;
            if new_len >= 0 {
                slot.value = new_val;
            }
            slot.found_left_rec
        };
        if !found_lr {
            let ver = memo.version(start_pos);
            let slot = memo.entry_mut(start_pos, rule);
            slot.in_rec_path = false;
            slot.memo_version = ver;
            return self.finish_memo_rule(start_pos, new_len, new_val, prev_capturing, pushed_open);
        }
        self.stats.lr_expansions += 1;
        let next_ver = memo.bump_version(start_pos);
        memo.entry_mut(start_pos, rule).memo_version = next_ver;
        self.stats.rule_evals += 1;
        let body = self.grammar.rules[rule.0 as usize].body;
        self.frames.push(EvalFrame::RuleMemo {
            rule,
            start_pos,
            event_base,
            prev_capturing,
            pushed_open,
        });
        VmStep::EnterClause {
            clause: body,
            pos: start_pos,
        }
    }

    fn extract_memo_outcome(
        &mut self,
        rule: UserRuleId,
        start_pos: usize,
        event_base: usize,
        prev_capturing: bool,
        res: Option<usize>,
    ) -> (i32, ParsedValueId) {
        match res {
            Some(end_pos) => {
                let len = i32::try_from(end_pos - start_pos).unwrap_or(i32::MAX);
                let out = if prev_capturing {
                    self.build_rule_value(rule, start_pos, end_pos, event_base)
                        .map_or((MATCH_MISMATCH, VALUE_UNCAPTURED), |v| (len, v))
                } else {
                    (len, VALUE_UNCAPTURED)
                };
                self.events.truncate(event_base);
                out
            }
            None => {
                self.events.truncate(event_base);
                (MATCH_MISMATCH, VALUE_UNCAPTURED)
            }
        }
    }

    fn finish_memo_rule(
        &mut self,
        start_pos: usize,
        match_len: i32,
        val: ParsedValueId,
        prev_capturing: bool,
        pushed_open: bool,
    ) -> VmStep {
        self.capturing = prev_capturing;
        if pushed_open {
            self.open_rules.pop();
        }
        if match_len >= 0 {
            if self.capturing {
                self.events.push(CaptureEvent::Value(val));
            }
            VmStep::Return(Some(start_pos + match_len as usize))
        } else {
            VmStep::Return(None)
        }
    }

    pub(super) fn take_or_wrap_value(
        &mut self,
        fallback_sym: SymId,
        start_pos: usize,
        end_pos: usize,
        event_base: usize,
    ) -> ParsedValueId {
        for ev in self.events[event_base..].iter().rev() {
            if let CaptureEvent::Value(v) = *ev {
                return v;
            }
        }
        let slice = self.input.get(start_pos..end_pos).unwrap_or("");
        self.doc.alloc_token(fallback_sym, slice)
    }

    pub(super) fn build_rule_value(
        &mut self,
        rule_id: UserRuleId,
        start_pos: usize,
        end_pos: usize,
        event_base: usize,
    ) -> Option<ParsedValueId> {
        let rule = &self.grammar.rules[rule_id.0 as usize];
        match rule.kind {
            RuleKind::Token => {
                let slice = self.input.get(start_pos..end_pos).unwrap_or("");
                Some(self.doc.alloc_token(rule.name, slice))
            }
            RuleKind::Union => {
                let mut alt_index = 0u32;
                let mut inner: Option<ParsedValueId> = None;
                for &ev in &self.events[event_base..] {
                    if let CaptureEvent::Branch(b) = ev {
                        alt_index = b;
                    } else if let CaptureEvent::Value(v) = ev {
                        inner = Some(v);
                    }
                }
                inner.map(|inner| {
                    self.doc.alloc_node(ParsedNode::Union {
                        rule: rule.name,
                        alt_index,
                        inner,
                    })
                })
            }
            RuleKind::StructPhrase | RuleKind::BinaryStruct => {
                let mut alt_index = 0u32;
                let mut fields = Vec::new();
                for &ev in &self.events[event_base..] {
                    if let CaptureEvent::Branch(b) = ev {
                        alt_index = b;
                    } else if let CaptureEvent::Field(name, value) = ev {
                        fields.push(ParsedField { name, value });
                    }
                }
                Some(self.doc.alloc_struct(rule.name, alt_index, &fields))
            }
        }
    }
}
