//! Flat-arena strictly iterative `O(n)` Wadler–Lindig 110-column layout engine
//! (`design/02-03 §6`).
//!
//! Zero recursive `Box<Doc>` trees: all documents live in a flat `Vec<DocNode>`
//! with `Copy` [`DocId`] handles. Because child [`DocId`]s are allocated before
//! parent [`DocId`]s, flat widths and hard-break flags are computed in a single
//! bottom-up linear pass, guaranteeing `O(1)` rejection of oversized or
//! multiline groups and `O(n)` rendering with `O(1)` call stack.

#![forbid(unsafe_code)]

use super::doc_render::{RenderState, finalize_output};

/// Opinionated non-configurable target line width in Unicode scalar columns (`design/02-03 §6`).
pub const CANON_LINE_WIDTH: usize = 110;

/// Opinionated non-configurable block/continuation indentation width (`design/02-03 §§4, 6`).
pub const CANON_INDENT_WIDTH: usize = 2;

pub(super) const BROKEN: u32 = u32::MAX;
const PRINTABLE_ASCII: &str = concat!(
    " !\"#$%&'()*+,-./0123456789:;<=>?@",
    "ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`",
    "abcdefghijklmnopqrstuvwxyz{|}~",
);

/// Compact `Copy` handle into [`DocArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DocId(pub(crate) u32);

#[derive(Clone, Copy, Debug)]
enum DocNode {
    Empty,
    StaticText(&'static str),
    BufText {
        start: u32,
        len: u32,
    },
    Line,
    SoftLine,
    HardLine,
    BlankLine,
    IfBreak {
        broken: DocId,
        flat: DocId,
    },
    Nest {
        indent: u16,
        doc: DocId,
    },
    Group(DocId),
    Concat {
        start: u32,
        len: u32,
    },
    CommentReflow {
        prefix: &'static str,
        start: u32,
        len: u32,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Flat,
    Break,
}

/// Flat arena storing Wadler–Lindig document nodes and string slices.
#[derive(Clone, Debug)]
pub struct DocArena {
    nodes: Vec<DocNode>,
    flat_lens: Vec<u32>,
    children: Vec<DocId>,
    text_buf: String,
    empty_id: DocId,
    line_id: DocId,
    soft_line_id: DocId,
    hard_line_id: DocId,
    blank_line_id: DocId,
    trailing_comma_id: DocId,
}

impl Default for DocArena {
    fn default() -> Self {
        Self::new()
    }
}

impl DocArena {
    /// Creates a new [`DocArena`] pre-populated with canonical singleton primitives.
    #[must_use]
    pub fn new() -> Self {
        Self::with_capacity(64, 256)
    }

    /// Creates a new [`DocArena`] pre-sized for `node_cap` nodes and `text_cap` text bytes.
    #[must_use]
    pub(crate) fn with_capacity(node_cap: usize, text_cap: usize) -> Self {
        let cap = node_cap.max(16);
        let mut arena = Self {
            nodes: Vec::with_capacity(cap),
            flat_lens: Vec::with_capacity(cap),
            children: Vec::with_capacity(cap),
            text_buf: String::with_capacity(text_cap.max(64)),
            empty_id: DocId(0),
            line_id: DocId(1),
            soft_line_id: DocId(2),
            hard_line_id: DocId(3),
            blank_line_id: DocId(4),
            trailing_comma_id: DocId(0),
        };
        arena.empty_id = arena.push_node(DocNode::Empty, 0);
        arena.line_id = arena.push_node(DocNode::Line, 1);
        arena.soft_line_id = arena.push_node(DocNode::SoftLine, 0);
        arena.hard_line_id = arena.push_node(DocNode::HardLine, BROKEN);
        arena.blank_line_id = arena.push_node(DocNode::BlankLine, BROKEN);
        let comma = arena.push_node(DocNode::StaticText(","), 1);
        arena.trailing_comma_id = arena.if_break(comma, arena.empty_id);
        arena
    }

    /// Cached `if_break(",", "")` trailing-comma singleton.
    #[must_use]
    pub(crate) const fn trailing_comma(&self) -> DocId {
        self.trailing_comma_id
    }

    /// Allocates a single character leaf without touching `text_buf` for printable ASCII.
    pub(crate) fn char_doc(&mut self, c: char) -> DocId {
        if c.is_ascii() && (0x20..=0x7E).contains(&(c as u32)) {
            let idx = (c as usize) - 0x20;
            return self.push_node(DocNode::StaticText(&PRINTABLE_ASCII[idx..idx + 1]), 1);
        }
        let mut buf = [0u8; 4];
        self.text(c.encode_utf8(&mut buf))
    }

    fn push_node(&mut self, node: DocNode, flat_len: u32) -> DocId {
        let id = DocId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(node);
        self.flat_lens.push(flat_len);
        id
    }

    #[inline]
    fn flat_len(&self, id: DocId) -> u32 {
        self.flat_lens.get(id.0 as usize).copied().unwrap_or(0)
    }

    /// Empty document (0 width).
    #[must_use]
    pub const fn empty(&self) -> DocId {
        self.empty_id
    }

    /// Space `" "` when flat, newline + indent when broken.
    #[must_use]
    pub const fn line(&self) -> DocId {
        self.line_id
    }

    /// Empty `""` when flat, newline + indent when broken.
    #[must_use]
    pub const fn soft_line(&self) -> DocId {
        self.soft_line_id
    }

    /// Unconditional newline + indent (forces enclosing [`Self::group`]s to break).
    #[must_use]
    pub const fn hard_line(&self) -> DocId {
        self.hard_line_id
    }

    /// Ensures a single blank line (two newlines, never emitting `>= 2` blank lines).
    #[must_use]
    pub const fn blank_line(&self) -> DocId {
        self.blank_line_id
    }

    /// Allocates a static string leaf.
    pub fn static_text(&mut self, s: &'static str) -> DocId {
        if s.is_empty() {
            return self.empty_id;
        }
        let width = text_flat_width(s);
        self.push_node(DocNode::StaticText(s), width)
    }

    /// Allocates a dynamic string leaf stored in the arena text buffer.
    pub fn text(&mut self, s: &str) -> DocId {
        if s.is_empty() {
            return self.empty_id;
        }
        let start = u32::try_from(self.text_buf.len()).unwrap_or(u32::MAX);
        self.text_buf.push_str(s);
        let len = u32::try_from(s.len()).unwrap_or(u32::MAX);
        let width = text_flat_width(s);
        self.push_node(DocNode::BufText { start, len }, width)
    }

    /// Allocates an indentation-aware reflowable line-comment block sharing
    /// `prefix` (`"//"`, `"///"`, or `"//!"`) whose stripped comment bodies are
    /// joined by `'\n'` in `raw_bodies`.
    pub fn comment_reflow(&mut self, prefix: &'static str, raw_bodies: &str) -> DocId {
        let start = u32::try_from(self.text_buf.len()).unwrap_or(u32::MAX);
        self.text_buf.push_str(raw_bodies);
        let len = u32::try_from(raw_bodies.len()).unwrap_or(u32::MAX);
        self.push_node(DocNode::CommentReflow { prefix, start, len }, BROKEN)
    }

    /// Emits `broken` in break mode and `flat` in flat mode (e.g. trailing commas).
    pub fn if_break(&mut self, broken: DocId, flat: DocId) -> DocId {
        let width = self.flat_len(flat);
        self.push_node(DocNode::IfBreak { broken, flat }, width)
    }

    /// Increases indentation by `indent` spaces for line breaks inside `doc`.
    pub fn nest(&mut self, indent: usize, doc: DocId) -> DocId {
        if doc == self.empty_id || indent == 0 {
            return doc;
        }
        let width = self.flat_len(doc);
        let ind_u16 = u16::try_from(indent).unwrap_or(u16::MAX);
        self.push_node(
            DocNode::Nest {
                indent: ind_u16,
                doc,
            },
            width,
        )
    }

    /// Wraps `doc` in a Wadler–Lindig group that flattens iff it fits within width
    /// and contains no hard line breaks.
    pub fn group(&mut self, doc: DocId) -> DocId {
        if doc == self.empty_id {
            return self.empty_id;
        }
        let width = self.flat_len(doc);
        self.push_node(DocNode::Group(doc), width)
    }

    /// Concatenates non-empty child documents in order.
    pub fn concat(&mut self, items: &[DocId]) -> DocId {
        let start = u32::try_from(self.children.len()).unwrap_or(u32::MAX);
        let mut total: u32 = 0;
        let mut count: u32 = 0;
        for &child in items {
            if child == self.empty_id {
                continue;
            }
            self.children.push(child);
            count += 1;
            let cw = self.flat_len(child);
            total = if total == BROKEN || cw == BROKEN {
                BROKEN
            } else {
                total.saturating_add(cw).min(BROKEN - 1)
            };
        }
        if count == 0 {
            return self.empty_id;
        }
        if count == 1 {
            let single = self.children.pop().unwrap_or(self.empty_id);
            return single;
        }
        self.push_node(DocNode::Concat { start, len: count }, total)
    }

    fn resolve_text(&self, node: DocNode) -> &str {
        match node {
            DocNode::StaticText(s) => s,
            DocNode::BufText { start, len } => {
                let s = start as usize;
                let e = s.saturating_add(len as usize);
                self.text_buf.get(s..e).unwrap_or("")
            }
            _ => "",
        }
    }

    /// Renders `root` using strictly iterative Wadler–Lindig layout at `max_width` columns.
    #[must_use]
    pub fn render(&self, root: DocId, max_width: usize) -> String {
        let mut st = RenderState::new(self.text_buf.len().saturating_add(64), root, max_width);

        while let Some((ind, mode, id)) = st.stack.pop() {
            let Some(&node) = self.nodes.get(id.0 as usize) else {
                continue;
            };
            self.step_render(ind, mode, id, node, &mut st);
        }
        finalize_output(&mut st.out);
        st.out
    }

    fn step_render(&self, ind: usize, mode: Mode, id: DocId, node: DocNode, st: &mut RenderState) {
        match node {
            DocNode::Empty => {}
            DocNode::StaticText(_) | DocNode::BufText { .. } => {
                st.emit_text_with_width(self.resolve_text(node), self.flat_len(id));
            }
            DocNode::Line => {
                if mode == Mode::Flat {
                    st.emit_text_with_width(" ", 1);
                } else {
                    st.emit_newline(ind);
                }
            }
            DocNode::SoftLine => {
                if mode == Mode::Break {
                    st.emit_newline(ind);
                }
            }
            DocNode::HardLine => st.emit_newline(ind),
            DocNode::BlankLine => st.emit_blank_line(ind),
            DocNode::IfBreak { broken, flat } => {
                let chosen = if mode == Mode::Flat { flat } else { broken };
                st.stack.push((ind, mode, chosen));
            }
            DocNode::Nest { indent, doc } => {
                st.stack
                    .push((ind.saturating_add(usize::from(indent)), mode, doc));
            }
            DocNode::Group(inner) => {
                let chosen = if mode == Mode::Flat {
                    Mode::Flat
                } else {
                    let eff_col = if st.col == 0 {
                        st.pending_indent
                    } else {
                        st.col
                    };
                    let rem = st.max_width.saturating_sub(eff_col);
                    if self.fits(rem, inner, &st.stack, &mut st.fits_scratch) {
                        Mode::Flat
                    } else {
                        Mode::Break
                    }
                };
                st.stack.push((ind, chosen, inner));
            }
            DocNode::Concat { start, len } => {
                let s = start as usize;
                let e = s.saturating_add(len as usize);
                if let Some(slice) = self.children.get(s..e) {
                    for &child in slice.iter().rev() {
                        st.stack.push((ind, mode, child));
                    }
                }
            }
            DocNode::CommentReflow { prefix, start, len } => {
                let s = start as usize;
                let e = s.saturating_add(len as usize);
                let raw = self.text_buf.get(s..e).unwrap_or("");
                let bodies: Vec<&str> = raw.split('\n').collect();
                let lines =
                    super::comment_reflow::reflow_comment_block(prefix, &bodies, ind, st.max_width);
                for (idx, line) in lines.iter().enumerate() {
                    if idx > 0 {
                        st.emit_newline(ind);
                    }
                    st.emit_text(line);
                }
            }
        }
    }

    fn fits(
        &self,
        mut rem: usize,
        inner: DocId,
        rest: &[(usize, Mode, DocId)],
        scratch: &mut Vec<DocId>,
    ) -> bool {
        let iw = self.flat_len(inner);
        if iw == BROKEN || (iw as usize) > rem {
            return false;
        }
        rem -= iw as usize;

        scratch.clear();
        let mut rest_idx = rest.len();
        loop {
            let id = if let Some(item) = scratch.pop() {
                item
            } else if rest_idx > 0 {
                rest_idx -= 1;
                rest[rest_idx].2
            } else {
                return true;
            };

            let Some(&node) = self.nodes.get(id.0 as usize) else {
                continue;
            };
            match node {
                DocNode::Empty => {}
                DocNode::Line | DocNode::SoftLine | DocNode::HardLine | DocNode::BlankLine => {
                    return true;
                }
                DocNode::StaticText(_) | DocNode::BufText { .. } => {
                    let w = self.flat_len(id);
                    if w == BROKEN {
                        // Multi-line text leaf: check prefix width up to first `\n`.
                        let first_line = self
                            .resolve_text(node)
                            .split('\n')
                            .next()
                            .map_or(0, |s| s.chars().count());
                        return first_line <= rem;
                    }
                    if (w as usize) > rem {
                        return false;
                    }
                    rem -= w as usize;
                }
                DocNode::IfBreak { broken, .. } => scratch.push(broken),
                DocNode::Nest { doc, .. } | DocNode::Group(doc) => scratch.push(doc),
                DocNode::Concat { start, len } => {
                    let s = start as usize;
                    let e = s.saturating_add(len as usize);
                    if let Some(slice) = self.children.get(s..e) {
                        for &child in slice.iter().rev() {
                            scratch.push(child);
                        }
                    }
                }
                DocNode::CommentReflow { .. } => return false,
            }
        }
    }
}

fn text_flat_width(s: &str) -> u32 {
    let mut all_ascii = true;
    for &b in s.as_bytes() {
        if b == b'\n' {
            return BROKEN;
        }
        if b >= 0x80 {
            all_ascii = false;
        }
    }
    let len = if all_ascii {
        s.len()
    } else {
        s.chars().count()
    };
    u32::try_from(len).unwrap_or(BROKEN - 1)
}
