//! Monotonic comment-trivia draining helpers for [`super::canon::CanonFmt`]
//! (`R9-01b/canon-fmt`, `design/02-03 §5`).

#![forbid(unsafe_code)]

use super::canon::CanonFmt;

impl CanonFmt<'_> {
    pub(super) fn has_comments_in(&self, start: u32, end: u32) -> bool {
        let comments = &self.trivia.comments;
        let idx = comments.partition_point(|c| c.start < start);
        comments.get(idx).is_some_and(|c| c.start < end)
    }

    pub(super) fn exec_drain_leading(
        &mut self,
        before_pos: u32,
        blank_before_first: bool,
        prev_end: Option<u32>,
        inline_ok: bool,
    ) {
        let comments = &self.trivia.comments;
        let has_any = comments
            .get(self.comment_cursor)
            .is_some_and(|c| c.start < before_pos);
        if !has_any {
            if blank_before_first {
                self.emit_doc(self.docs.blank_line());
            } else if let Some(pe) = prev_end
                && self.trivia.has_blank_line_between(pe, before_pos)
            {
                self.emit_doc(self.docs.blank_line());
            }
            return;
        }

        let first_start = comments[self.comment_cursor].start;
        if blank_before_first {
            self.emit_doc(self.docs.blank_line());
        } else if let Some(pe) = prev_end
            && self.trivia.has_blank_line_between(pe, first_start)
        {
            self.emit_doc(self.docs.blank_line());
        }

        while let Some(c) = comments.get(self.comment_cursor) {
            if c.start >= before_pos {
                break;
            }
            self.comment_cursor += 1;
            let next_before = comments
                .get(self.comment_cursor)
                .filter(|n| n.start < before_pos);
            let txt = self.docs.text(&c.text);
            self.emit_doc(txt);
            if inline_ok
                && !c.is_line
                && c.trailing_same_line
                && !c.text.contains('\n')
                && next_before.is_none()
            {
                self.emit_doc(self.docs.line());
            } else if c.blank_line_after
                || next_before.is_some_and(|n| n.blank_line_before)
                || (next_before.is_none() && self.trivia.has_blank_line_between(c.end, before_pos))
            {
                self.emit_doc(self.docs.blank_line());
            } else {
                self.emit_doc(self.docs.hard_line());
            }
        }
    }

    pub(super) fn exec_drain_trailing(
        &mut self,
        item_end: u32,
        next_bound: u32,
        force_break: bool,
    ) {
        let Some(c) = self.trivia.comments.get(self.comment_cursor) else {
            return;
        };
        let attached = c.prev_tok_end == item_end
            || (c.after_comma
                && c.prev_tok_end >= item_end
                && self.trivia.same_line(item_end, c.prev_tok_end));
        if c.start >= next_bound
            || !c.trailing_same_line
            || !attached
            || !self.trivia.same_line(item_end, c.start)
        {
            return;
        }
        self.comment_cursor += 1;
        let sep = self.docs.static_text("  ");
        let txt = self.docs.text(&c.text);
        self.emit_doc(sep);
        self.emit_doc(txt);
        if c.is_line || force_break || c.text.contains('\n') {
            self.emit_doc(self.docs.hard_line());
        }
    }

    pub(super) fn exec_drain_dangling(&mut self, before_pos: u32, prev_end: Option<u32>) {
        let comments = &self.trivia.comments;
        let Some(first) = comments.get(self.comment_cursor) else {
            return;
        };
        if first.start >= before_pos {
            return;
        }
        if let Some(pe) = prev_end
            && self.trivia.has_blank_line_between(pe, first.start)
        {
            self.emit_doc(self.docs.blank_line());
        } else {
            self.emit_doc(self.docs.hard_line());
        }
        while let Some(c) = comments.get(self.comment_cursor) {
            if c.start >= before_pos {
                break;
            }
            self.comment_cursor += 1;
            let next_before = comments
                .get(self.comment_cursor)
                .filter(|n| n.start < before_pos);
            let txt = self.docs.text(&c.text);
            self.emit_doc(txt);
            if next_before.is_some() {
                if c.blank_line_after || next_before.is_some_and(|n| n.blank_line_before) {
                    self.emit_doc(self.docs.blank_line());
                } else {
                    self.emit_doc(self.docs.hard_line());
                }
            }
        }
    }

    pub(super) fn exec_drain_if_else(&mut self, then_end: u32, else_start: u32) {
        let comments = &self.trivia.comments;
        let has_any = comments
            .get(self.comment_cursor)
            .is_some_and(|c| c.start < else_start);
        if !has_any {
            let sp = self.docs.static_text(" ");
            self.emit_doc(sp);
            return;
        }
        if let Some(c) = comments.get(self.comment_cursor)
            && c.start < else_start
            && c.trailing_same_line
            && self.trivia.same_line(then_end, c.start)
        {
            self.comment_cursor += 1;
            let sep = self.docs.static_text("  ");
            let txt = self.docs.text(&c.text);
            self.emit_doc(sep);
            self.emit_doc(txt);
            if c.is_line || c.text.contains('\n') {
                self.emit_doc(self.docs.hard_line());
            } else {
                let sp = self.docs.static_text(" ");
                self.emit_doc(sp);
            }
        } else {
            self.emit_doc(self.docs.hard_line());
        }
        while let Some(c) = comments.get(self.comment_cursor) {
            if c.start >= else_start {
                break;
            }
            self.comment_cursor += 1;
            let txt = self.docs.text(&c.text);
            self.emit_doc(txt);
            self.emit_doc(self.docs.hard_line());
        }
    }

    pub(super) fn exec_drain_between(&mut self, prev_end: u32, before_pos: u32) {
        let comments = &self.trivia.comments;
        let has_any = comments
            .get(self.comment_cursor)
            .is_some_and(|c| c.start < before_pos);
        if !has_any {
            return;
        }
        if let Some(c) = comments.get(self.comment_cursor)
            && c.start < before_pos
            && c.trailing_same_line
            && self.trivia.same_line(prev_end, c.start)
        {
            self.comment_cursor += 1;
            let sep = self.docs.static_text("  ");
            let txt = self.docs.text(&c.text);
            self.emit_doc(sep);
            self.emit_doc(txt);
            if c.is_line || c.text.contains('\n') {
                self.emit_doc(self.docs.hard_line());
            }
        }
        while let Some(c) = comments.get(self.comment_cursor) {
            if c.start >= before_pos {
                break;
            }
            self.comment_cursor += 1;
            let txt = self.docs.text(&c.text);
            self.emit_doc(self.docs.hard_line());
            self.emit_doc(txt);
            self.emit_doc(self.docs.hard_line());
        }
    }

    pub(super) fn exec_drain_remaining(&mut self) {
        let comments = &self.trivia.comments;
        let Some(first) = comments.get(self.comment_cursor) else {
            return;
        };
        if first.blank_line_before {
            self.emit_doc(self.docs.blank_line());
        } else {
            self.emit_doc(self.docs.hard_line());
        }
        while let Some(c) = comments.get(self.comment_cursor) {
            self.comment_cursor += 1;
            let next = comments.get(self.comment_cursor);
            let txt = self.docs.text(&c.text);
            self.emit_doc(txt);
            if next.is_some() {
                if c.blank_line_after || next.is_some_and(|n| n.blank_line_before) {
                    self.emit_doc(self.docs.blank_line());
                } else {
                    self.emit_doc(self.docs.hard_line());
                }
            }
        }
    }
}
