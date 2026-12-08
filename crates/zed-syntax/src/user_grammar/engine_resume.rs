//! Frame-resumption continuations and Squirrel-LR expansion steps for [`super::engine::TextVm`].

#![forbid(unsafe_code)]

use zed_intern::SymId;

use super::compile::{UserClauseId, UserRuleId};
use super::engine::{EvalFrame, RepeatPhase, TextVm, VmStep};
use super::engine_leaf::{CaptureEvent, skip_ascii_ws};
use super::value::{ParsedNode, ParsedValueId};

impl TextVm<'_> {
    pub(super) fn step_resume_frame(&mut self, frame: EvalFrame, res: Option<usize>) -> VmStep {
        match frame {
            EvalFrame::RuleNoMemo {
                rule,
                start_pos,
                event_base,
                prev_capturing,
                pushed_open,
            } => self.resume_rule_no_memo(
                rule,
                start_pos,
                event_base,
                prev_capturing,
                pushed_open,
                res,
            ),
            EvalFrame::RuleMemo {
                rule,
                start_pos,
                event_base,
                prev_capturing,
                pushed_open,
            } => self.resume_rule_memo(
                rule,
                start_pos,
                event_base,
                prev_capturing,
                pushed_open,
                res,
            ),
            EvalFrame::Choice {
                start,
                len,
                cur_idx,
                start_pos,
                event_base,
                record_alt,
            } => self.resume_choice(start, len, cur_idx, start_pos, event_base, record_alt, res),
            EvalFrame::Seq {
                start,
                len,
                cur_idx,
                event_base,
                skip_ws,
            } => self.resume_seq(start, len, cur_idx, event_base, skip_ws, res),
            EvalFrame::Capture {
                field,
                start_pos,
                event_base,
            } => self.resume_capture(field, start_pos, event_base, res),
            EvalFrame::Repeat {
                inner,
                sep,
                min,
                skip_ws,
                count,
                last_ok_pos,
                item_start_pos,
                list_event_base,
                step_event_base,
                phase,
            } => self.resume_repeat(
                inner,
                sep,
                min,
                skip_ws,
                count,
                last_ok_pos,
                item_start_pos,
                list_event_base,
                step_event_base,
                phase,
                res,
            ),
            EvalFrame::Optional {
                start_pos,
                event_base,
            } => self.resume_optional(start_pos, event_base, res),
        }
    }

    fn resume_rule_no_memo(
        &mut self,
        rule: UserRuleId,
        start_pos: usize,
        event_base: usize,
        prev_capturing: bool,
        pushed_open: bool,
        res: Option<usize>,
    ) -> VmStep {
        self.capturing = prev_capturing;
        if pushed_open {
            self.open_rules.pop();
        }
        if let Some(end_pos) = res {
            if self.capturing {
                let Some(vid) = self.build_rule_value(rule, start_pos, end_pos, event_base) else {
                    self.events.truncate(event_base);
                    return VmStep::Return(None);
                };
                self.events.truncate(event_base);
                self.events.push(CaptureEvent::Value(vid));
            } else {
                self.events.truncate(event_base);
            }
            VmStep::Return(Some(end_pos))
        } else {
            self.events.truncate(event_base);
            VmStep::Return(None)
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "choice resumption unpacks compact EvalFrame::Choice fields"
    )]
    fn resume_choice(
        &mut self,
        start: u32,
        len: u32,
        cur_idx: u32,
        start_pos: usize,
        event_base: usize,
        record_alt: bool,
        res: Option<usize>,
    ) -> VmStep {
        if let Some(end_pos) = res {
            if record_alt && self.capturing {
                self.events.push(CaptureEvent::Branch(cur_idx));
            }
            return VmStep::Return(Some(end_pos));
        }
        self.events.truncate(event_base);
        let next_ch = self.input.get(start_pos..).and_then(|s| s.chars().next());
        let Some(next_idx) = self.find_viable_alt(start, len, cur_idx + 1, next_ch, start_pos)
        else {
            return VmStep::Return(None);
        };
        let child = self.grammar.children[(start + next_idx) as usize];
        self.frames.push(EvalFrame::Choice {
            start,
            len,
            cur_idx: next_idx,
            start_pos,
            event_base,
            record_alt,
        });
        VmStep::EnterClause {
            clause: child,
            pos: start_pos,
        }
    }

    fn resume_seq(
        &mut self,
        start: u32,
        len: u32,
        cur_idx: u32,
        event_base: usize,
        skip_ws: bool,
        res: Option<usize>,
    ) -> VmStep {
        let Some(mut cur_pos) = res else {
            self.events.truncate(event_base);
            return VmStep::Return(None);
        };
        let next_idx = cur_idx + 1;
        if next_idx >= len {
            return VmStep::Return(Some(cur_pos));
        }
        if skip_ws {
            cur_pos = skip_ascii_ws(self.bytes, cur_pos);
        }
        let child = self.grammar.children[(start + next_idx) as usize];
        self.frames.push(EvalFrame::Seq {
            start,
            len,
            cur_idx: next_idx,
            event_base,
            skip_ws,
        });
        VmStep::EnterClause {
            clause: child,
            pos: cur_pos,
        }
    }

    fn resume_capture(
        &mut self,
        field: SymId,
        start_pos: usize,
        event_base: usize,
        res: Option<usize>,
    ) -> VmStep {
        let Some(end_pos) = res else {
            self.events.truncate(event_base);
            return VmStep::Return(None);
        };
        let val_id = self.take_or_wrap_value(field, start_pos, end_pos, event_base);
        self.events.truncate(event_base);
        self.events.push(CaptureEvent::Field(field, val_id));
        VmStep::Return(Some(end_pos))
    }

    fn resume_optional(
        &mut self,
        start_pos: usize,
        event_base: usize,
        res: Option<usize>,
    ) -> VmStep {
        if !self.capturing {
            return VmStep::Return(Some(res.unwrap_or(start_pos)));
        }
        if let Some(end_pos) = res {
            let val = self.take_or_wrap_value(SymId(0), start_pos, end_pos, event_base);
            self.events.truncate(event_base);
            let opt = self.doc.alloc_node(ParsedNode::Optional(Some(val)));
            self.events.push(CaptureEvent::Value(opt));
            VmStep::Return(Some(end_pos))
        } else {
            self.events.truncate(event_base);
            let opt = self.doc.alloc_node(ParsedNode::Optional(None));
            self.events.push(CaptureEvent::Value(opt));
            VmStep::Return(Some(start_pos))
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "iterative repeat continuation unpacks compact EvalFrame::Repeat fields"
    )]
    fn resume_repeat(
        &mut self,
        inner: UserClauseId,
        sep: Option<UserClauseId>,
        min: u32,
        skip_ws: bool,
        mut count: u32,
        mut last_ok_pos: usize,
        item_start_pos: usize,
        list_event_base: usize,
        step_event_base: usize,
        phase: RepeatPhase,
        res: Option<usize>,
    ) -> VmStep {
        if matches!(phase, RepeatPhase::Sep) {
            self.events.truncate(step_event_base);
            if let Some(after_sep) = res {
                let next_pos = if skip_ws {
                    skip_ascii_ws(self.bytes, after_sep)
                } else {
                    after_sep
                };
                return self.push_repeat_step(
                    inner,
                    sep,
                    min,
                    skip_ws,
                    count,
                    last_ok_pos,
                    next_pos,
                    list_event_base,
                    step_event_base,
                    RepeatPhase::NextItem,
                    inner,
                );
            }
            return self.finish_repeat(min, count, last_ok_pos, list_event_base);
        }
        let progressed =
            res.filter(|&end| matches!(phase, RepeatPhase::FirstItem) || end > last_ok_pos);
        let Some(end_pos) = progressed else {
            self.events.truncate(step_event_base);
            return self.finish_repeat(min, count, last_ok_pos, list_event_base);
        };
        if self.capturing {
            let val = self.take_or_wrap_value(SymId(0), item_start_pos, end_pos, step_event_base);
            self.events.truncate(step_event_base);
            self.events.push(CaptureEvent::Value(val));
        } else {
            self.events.truncate(step_event_base);
        }
        count += 1;
        last_ok_pos = end_pos;
        let next_step_base = self.events.len();
        let next_pos = if skip_ws {
            skip_ascii_ws(self.bytes, last_ok_pos)
        } else {
            last_ok_pos
        };
        let (next_phase, next_clause) = match sep {
            Some(sep_id) => (RepeatPhase::Sep, sep_id),
            None => (RepeatPhase::NextItem, inner),
        };
        self.push_repeat_step(
            inner,
            sep,
            min,
            skip_ws,
            count,
            last_ok_pos,
            next_pos,
            list_event_base,
            next_step_base,
            next_phase,
            next_clause,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "constructs next EvalFrame::Repeat step cleanly without duplicating struct literals"
    )]
    fn push_repeat_step(
        &mut self,
        inner: UserClauseId,
        sep: Option<UserClauseId>,
        min: u32,
        skip_ws: bool,
        count: u32,
        last_ok_pos: usize,
        next_pos: usize,
        list_event_base: usize,
        step_event_base: usize,
        phase: RepeatPhase,
        next_clause: UserClauseId,
    ) -> VmStep {
        self.frames.push(EvalFrame::Repeat {
            inner,
            sep,
            min,
            skip_ws,
            count,
            last_ok_pos,
            item_start_pos: next_pos,
            list_event_base,
            step_event_base,
            phase,
        });
        VmStep::EnterClause {
            clause: next_clause,
            pos: next_pos,
        }
    }

    fn finish_repeat(
        &mut self,
        min: u32,
        count: u32,
        last_ok_pos: usize,
        list_event_base: usize,
    ) -> VmStep {
        if count < min {
            self.events.truncate(list_event_base);
            return VmStep::Return(None);
        }
        if self.capturing {
            let items: Vec<ParsedValueId> = self.events[list_event_base..]
                .iter()
                .filter_map(|ev| match *ev {
                    CaptureEvent::Value(v) => Some(v),
                    CaptureEvent::Field(_, _) | CaptureEvent::Branch(_) => None,
                })
                .collect();
            self.events.truncate(list_event_base);
            let list_id = self.doc.alloc_list(&items);
            self.events.push(CaptureEvent::Value(list_id));
        } else {
            self.events.truncate(list_event_base);
        }
        VmStep::Return(Some(last_ok_pos))
    }
}
