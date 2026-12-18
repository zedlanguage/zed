//! Monotonic comment-trivia draining helpers for [`super::canon::CanonFmt`]
//! (`R9-01b/canon-fmt`, `design/02-03 §5`).

#![forbid(unsafe_code)]

use super::canon::CanonFmt;
use super::comment_reflow_parse::{
    blockquote_depth, line_comment_prefix, strip_blockquote_depth, strip_comment_body,
};
use super::trivia::TriviaComment;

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
            let (last_idx, is_single_block_inline) = self.emit_comment_or_reflow_run(before_pos);
            let last = &comments[last_idx];
            let next_before = comments
                .get(self.comment_cursor)
                .filter(|n| n.start < before_pos);
            if inline_ok
                && is_single_block_inline
                && last.trailing_same_line
                && next_before.is_none()
            {
                self.emit_doc(self.docs.line());
            } else if last.blank_line_after
                || matches!(next_before, Some(n) if n.blank_line_before)
                || (next_before.is_none()
                    && self.trivia.has_blank_line_between(last.end, before_pos))
            {
                self.emit_doc(self.docs.blank_line());
            } else {
                self.emit_doc(self.docs.hard_line());
            }
        }
    }

    /// Emits either a maximal contiguous same-prefix leading line-comment run
    /// (via [`DocArena::comment_reflow`]) or a single verbatim comment. Returns
    /// `(last_comment_index, is_single_inline_block_comment)`.
    pub(super) fn emit_comment_or_reflow_run(&mut self, before_pos: u32) -> (usize, bool) {
        let comments = &self.trivia.comments;
        let start_idx = self.comment_cursor;
        let first = &comments[start_idx];
        if first.is_line
            && !first.trailing_same_line
            && let Some(prefix) = line_comment_prefix(&first.text)
        {
            let mut end_idx = start_idx + 1;
            while let Some(next) = comments.get(end_idx) {
                let prev = &comments[end_idx - 1];
                if next.start >= before_pos
                    || !next.is_line
                    || next.trailing_same_line
                    || prev.blank_line_after
                    || next.blank_line_before
                    || line_comment_prefix(&next.text) != Some(prefix)
                {
                    break;
                }
                end_idx += 1;
            }
            let est_len: usize = comments[start_idx..end_idx]
                .iter()
                .map(|c| c.text.len())
                .sum();
            let mut joined = String::with_capacity(est_len);
            for (offset, c) in comments[start_idx..end_idx].iter().enumerate() {
                if offset > 0 {
                    joined.push('\n');
                }
                joined.push_str(strip_comment_body(&c.text, prefix));
            }
            self.comment_cursor = end_idx;
            let doc = self.docs.comment_reflow(prefix, &joined);
            self.emit_doc(doc);
            return (end_idx - 1, false);
        }
        self.comment_cursor = start_idx + 1;
        let txt = self.docs.text(&first.text);
        self.emit_doc(txt);
        (start_idx, !first.is_line && !first.text.contains('\n'))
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
            let (last_idx, _) = self.emit_comment_or_reflow_run(before_pos);
            let last: &TriviaComment = &comments[last_idx];
            let next_before = comments
                .get(self.comment_cursor)
                .filter(|n| n.start < before_pos);
            if next_before.is_some() {
                if last.blank_line_after || matches!(next_before, Some(n) if n.blank_line_before) {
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
            let _ = self.emit_comment_or_reflow_run(else_start);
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
            self.emit_doc(self.docs.hard_line());
            let _ = self.emit_comment_or_reflow_run(before_pos);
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
        while self.comment_cursor < comments.len() {
            let (last_idx, _) = self.emit_comment_or_reflow_run(u32::MAX);
            let last = &comments[last_idx];
            let next = comments.get(self.comment_cursor);
            if next.is_some() {
                if last.blank_line_after || matches!(next, Some(n) if n.blank_line_before) {
                    self.emit_doc(self.docs.blank_line());
                } else {
                    self.emit_doc(self.docs.hard_line());
                }
            }
        }
    }
}

const ANCHOR_VERBATIM: u8 = 0;
const ANCHOR_SLASH2: u8 = 1;
const ANCHOR_SLASH3: u8 = 2;
const ANCHOR_SLASH2_BANG: u8 = 3;

fn anchor_kind_and_prefix(text: &str) -> (u8, &'static str) {
    match line_comment_prefix(text) {
        Some("///") => (ANCHOR_SLASH3, "///"),
        Some("//!") => (ANCHOR_SLASH2_BANG, "//!"),
        Some("//") => (ANCHOR_SLASH2, "//"),
        _ => (ANCHOR_VERBATIM, ""),
    }
}

fn anchor_signature_stream<'a>(
    anchors: &[(u32, &'a str)],
) -> Vec<(u32, u8, usize, &'a str, usize)> {
    let mut out = Vec::with_capacity(anchors.len() * 2);
    let mut i = 0usize;
    while i < anchors.len() {
        let (anchor, text) = anchors[i];
        let (kind, _) = anchor_kind_and_prefix(text);
        if kind == ANCHOR_VERBATIM {
            out.push((anchor, kind, 0, text, i));
            i += 1;
            continue;
        }
        let run_start = i;
        let out_start = out.len();
        while i < anchors.len() && anchors[i].0 == anchor {
            let (k, p) = anchor_kind_and_prefix(anchors[i].1);
            if k != kind {
                break;
            }
            let body = strip_comment_body(anchors[i].1, p);
            let qd = blockquote_depth(body);
            let inner = if qd > 0 {
                strip_blockquote_depth(body, qd).0
            } else {
                body
            };
            for word in inner.split_whitespace() {
                out.push((anchor, kind, qd, word, i));
            }
            i += 1;
        }
        if out.len() == out_start {
            out.push((anchor, kind, 0, "", run_start));
        }
    }
    out
}

/// Verifies that every comment keeps its exact AST anchor count, prefix kind,
/// blockquote depth, and lossless token stream (verbatim for `/* ... */` and
/// `////`, word-stream invariant under Markdown-aware reflow for `//`, `///`,
/// and `//!`).
pub(super) fn first_anchor_mismatch(lhs: &[(u32, &str)], rhs: &[(u32, &str)]) -> Option<usize> {
    if lhs.is_empty() && rhs.is_empty() {
        return None;
    }
    let left = anchor_signature_stream(lhs);
    let right = anchor_signature_stream(rhs);
    for (a, b) in left.iter().zip(right.iter()) {
        if a.0 != b.0 || a.1 != b.1 || a.2 != b.2 || a.3 != b.3 {
            return Some(a.4);
        }
    }
    if left.len() != right.len() {
        let idx = left.len().min(right.len());
        Some(
            left.get(idx)
                .or_else(|| right.get(idx))
                .map_or(idx, |x| x.4),
        )
    } else {
        None
    }
}
