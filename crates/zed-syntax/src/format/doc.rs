//! Flat-arena strictly iterative `O(n)` Wadler–Lindig 110-column layout engine (`design/02-03 §6`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::FileId;

use crate::ast::{AstArena, DeclId};

use super::doc_render::{RenderState, finalize_output};
use super::{CanonicalFormatError, CanonicalFormatOutput, FormatOptions};

/// Target line width in Unicode scalar columns (`design/02-03 §6`).
pub const CANON_LINE_WIDTH: usize = 110;
/// Base block/continuation indentation width (`design/02-03 §§4, 6`).
pub const CANON_INDENT_WIDTH: usize = 2;
/// Target 4-space canonical block/continuation indentation width (`docs/TODO.md §1.2`).
pub const CANON_INDENT_WIDTH_4: usize = 4;

/// Configurable block and continuation indentation width (`docs/TODO.md §1.2`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum IndentWidth {
    /// Current repo-wide 2-space indentation (`CANON_INDENT_WIDTH`).
    #[default]
    Two = 2,
    /// Target 4-space canonical indentation (`CANON_INDENT_WIDTH_4`).
    Four = 4,
}

impl IndentWidth {
    /// Spaces per indentation level (`2` or `4`).
    #[must_use]
    pub const fn spaces(self) -> usize {
        self as usize
    }

    /// Scales a base-width (`CANON_INDENT_WIDTH`) nest step into `self.spaces()`,
    /// matching `zed/selfhost/syntax/fmt_indent4.zed::canon4_scale_indent`.
    #[must_use]
    pub const fn scale_indent(self, raw_indent: usize) -> usize {
        raw_indent.saturating_mul(self as usize) / CANON_INDENT_WIDTH
    }

    /// Converts a numeric space count (`2` or `4`) into an [`IndentWidth`].
    #[must_use]
    pub const fn from_spaces(spaces: usize) -> Option<Self> {
        match spaces {
            2 => Some(Self::Two),
            4 => Some(Self::Four),
            _ => None,
        }
    }

    /// Parses `--indent <2|4>` or `--indent=<2|4>` CLI flags, defaulting to [`Self::Two`].
    pub fn parse_cli_args(args: &[&str]) -> Result<Self, &'static str> {
        let (mut out, mut it) = (Self::Two, args.iter().copied());
        while let Some(arg) = it.next() {
            let val = match arg.strip_prefix("--indent=") {
                Some(v) => v,
                None if arg == "--indent" => it.next().ok_or("missing value after --indent")?,
                None => continue,
            };
            out = match val {
                "2" => Self::Two,
                "4" => Self::Four,
                _ => return Err("unsupported --indent width (expected 2 or 4)"),
            };
        }
        Ok(out)
    }
}

const INDENT_FOUR_WIDTH_TAG: usize = 1usize << (usize::BITS - 1);

impl IndentWidth {
    /// Encodes `self` into a `FormatOptions::line_width` value for stateless forwarding
    /// through [`DocArena::render`].
    #[must_use]
    pub const fn encode_render_width(self, line_width: usize) -> usize {
        let base = line_width & !INDENT_FOUR_WIDTH_TAG;
        match self {
            Self::Two => base,
            Self::Four => base | INDENT_FOUR_WIDTH_TAG,
        }
    }
}

/// Canonically formats `source` under `indent` at 110 columns (`#dotAssign`).
pub fn format_source_canonical_with_indent(
    file: FileId,
    src: &str,
    indent: IndentWidth,
) -> Result<CanonicalFormatOutput, CanonicalFormatError> {
    format_source_canonical_with_options_and_indent(file, src, FormatOptions::dot_assign(), indent)
}

/// Canonically formats `source` under explicit [`FormatOptions`] and [`IndentWidth`].
pub fn format_source_canonical_with_options_and_indent(
    file: FileId,
    src: &str,
    mut opts: FormatOptions,
    indent: IndentWidth,
) -> Result<CanonicalFormatOutput, CanonicalFormatError> {
    opts.line_width = indent.encode_render_width(opts.line_width);
    super::format_source_canonical_with_options(file, src, opts)
}

/// Formats a parsed module canonically under `indent` at 110 columns.
#[must_use]
pub fn format_module_canonical_with_indent(
    arena: &AstArena,
    interner: &Interner,
    decls: &[DeclId],
    indent: IndentWidth,
) -> String {
    let mut opts = FormatOptions::for_mode(arena.syntax_mode());
    opts.line_width = indent.encode_render_width(opts.line_width);
    let empty_trivia = super::trivia::SourceTrivia::default();
    super::canon::build_and_render_with_options(arena, interner, decls, &empty_trivia, opts).0
}

pub(super) const BROKEN: u32 = u32::MAX;
const EMPTY_ID: DocId = DocId(0);
const PRINTABLE_ASCII: &str = " !\"#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcdefghijklmnopqrstuvwxyz{|}~";

/// Compact `Copy` handle into [`DocArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DocId(pub(crate) u32);

#[derive(Clone, Copy, Debug)]
enum DocNode {
    Empty,
    StaticText(&'static str),
    BufText(u32, u32),
    Line,
    SoftLine,
    HardLine,
    BlankLine,
    IfBreak(DocId, DocId),
    Nest(u16, DocId),
    Group(DocId),
    Concat(u32, u32),
    CommentReflow(&'static str, u32, u32),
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
        let mut nodes = Vec::with_capacity(cap);
        nodes.extend_from_slice(&[
            DocNode::Empty,
            DocNode::Line,
            DocNode::SoftLine,
            DocNode::HardLine,
            DocNode::BlankLine,
            DocNode::StaticText(","),
            DocNode::IfBreak(DocId(5), EMPTY_ID),
        ]);
        let mut flat_lens = Vec::with_capacity(cap);
        flat_lens.extend_from_slice(&[0, 1, 0, BROKEN, BROKEN, 1, 0]);
        Self {
            nodes,
            flat_lens,
            children: Vec::with_capacity(cap),
            text_buf: String::with_capacity(text_cap.max(64)),
        }
    }

    /// Cached `if_break(",", "")` trailing-comma singleton.
    #[must_use]
    pub(crate) const fn trailing_comma(&self) -> DocId {
        DocId(6)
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

    fn push_text_slice(&mut self, s: &str) -> (u32, u32) {
        let start = u32::try_from(self.text_buf.len()).unwrap_or(u32::MAX);
        self.text_buf.push_str(s);
        (start, u32::try_from(s.len()).unwrap_or(u32::MAX))
    }

    fn slice_text(&self, start: u32, len: u32) -> &str {
        let s = start as usize;
        self.text_buf
            .get(s..s.saturating_add(len as usize))
            .unwrap_or("")
    }

    fn child_slice(&self, start: u32, len: u32) -> &[DocId] {
        let s = start as usize;
        self.children
            .get(s..s.saturating_add(len as usize))
            .unwrap_or(&[])
    }

    #[inline]
    fn flat_len(&self, id: DocId) -> u32 {
        self.flat_lens.get(id.0 as usize).copied().unwrap_or(0)
    }

    /// Empty document (0 width).
    #[must_use]
    pub const fn empty(&self) -> DocId {
        EMPTY_ID
    }

    /// Space `" "` when flat, newline + indent when broken.
    #[must_use]
    pub const fn line(&self) -> DocId {
        DocId(1)
    }

    /// Empty `""` when flat, newline + indent when broken.
    #[must_use]
    pub const fn soft_line(&self) -> DocId {
        DocId(2)
    }

    /// Unconditional newline + indent (forces enclosing [`Self::group`]s to break).
    #[must_use]
    pub const fn hard_line(&self) -> DocId {
        DocId(3)
    }

    /// Ensures a single blank line (two newlines, never emitting `>= 2` blank lines).
    #[must_use]
    pub const fn blank_line(&self) -> DocId {
        DocId(4)
    }

    /// Allocates a static string leaf.
    pub fn static_text(&mut self, s: &'static str) -> DocId {
        if s.is_empty() {
            return EMPTY_ID;
        }
        self.push_node(DocNode::StaticText(s), text_flat_width(s))
    }

    /// Allocates a dynamic string leaf stored in the arena text buffer.
    pub fn text(&mut self, s: &str) -> DocId {
        if s.is_empty() {
            return EMPTY_ID;
        }
        let (start, len) = self.push_text_slice(s);
        self.push_node(DocNode::BufText(start, len), text_flat_width(s))
    }

    /// Allocates an indentation-aware reflowable line-comment block sharing `prefix`.
    pub fn comment_reflow(&mut self, prefix: &'static str, raw_bodies: &str) -> DocId {
        let (start, len) = self.push_text_slice(raw_bodies);
        self.push_node(DocNode::CommentReflow(prefix, start, len), BROKEN)
    }

    /// Emits `broken` in break mode and `flat` in flat mode (e.g. trailing commas).
    pub fn if_break(&mut self, broken: DocId, flat: DocId) -> DocId {
        let width = self.flat_len(flat);
        self.push_node(DocNode::IfBreak(broken, flat), width)
    }

    /// Increases indentation by `indent` spaces for line breaks inside `doc`.
    pub fn nest(&mut self, indent: usize, doc: DocId) -> DocId {
        if doc == EMPTY_ID || indent == 0 {
            return doc;
        }
        let width = self.flat_len(doc);
        self.push_node(
            DocNode::Nest(u16::try_from(indent).unwrap_or(u16::MAX), doc),
            width,
        )
    }

    /// Wraps `doc` in a Wadler–Lindig group that flattens iff it fits within width.
    pub fn group(&mut self, doc: DocId) -> DocId {
        if doc == EMPTY_ID {
            EMPTY_ID
        } else {
            let width = self.flat_len(doc);
            self.push_node(DocNode::Group(doc), width)
        }
    }

    /// Concatenates non-empty child documents in order.
    pub fn concat(&mut self, items: &[DocId]) -> DocId {
        let start = u32::try_from(self.children.len()).unwrap_or(u32::MAX);
        let (mut total, mut count) = (0u32, 0u32);
        for &child in items {
            if child == EMPTY_ID {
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
        match count {
            0 => EMPTY_ID,
            1 => self.children.pop().unwrap_or(EMPTY_ID),
            _ => self.push_node(DocNode::Concat(start, count), total),
        }
    }

    /// Renders `root` using strictly iterative Wadler–Lindig layout at `max_width` columns.
    #[must_use]
    pub fn render(&self, root: DocId, max_width: usize) -> String {
        let (width, indent) = if (max_width & INDENT_FOUR_WIDTH_TAG) != 0 {
            (max_width & !INDENT_FOUR_WIDTH_TAG, IndentWidth::Four)
        } else {
            (max_width, IndentWidth::Two)
        };
        self.render_with_indent(root, width, indent)
    }

    /// Renders `root` at `max_width` columns, scaling [`Self::nest`] steps to `indent`.
    #[must_use]
    pub fn render_with_indent(&self, root: DocId, max_width: usize, indent: IndentWidth) -> String {
        let mut st = RenderState::new(self.text_buf.len().saturating_add(64), root, max_width);
        while let Some(item) = st.stack.pop() {
            self.step_render(item, indent, &mut st);
        }
        finalize_output(&mut st.out);
        st.out
    }

    fn step_render(
        &self,
        (ind, mode, id): (usize, Mode, DocId),
        iw: IndentWidth,
        st: &mut RenderState,
    ) {
        let Some(&node) = self.nodes.get(id.0 as usize) else {
            return;
        };
        match node {
            DocNode::Empty => {}
            DocNode::StaticText(s) => st.emit_text_with_width(s, self.flat_len(id)),
            DocNode::BufText(a, l) => {
                st.emit_text_with_width(self.slice_text(a, l), self.flat_len(id))
            }
            DocNode::Line if mode == Mode::Flat => st.emit_text_with_width(" ", 1),
            DocNode::Line | DocNode::HardLine => st.emit_newline(ind),
            DocNode::SoftLine if mode == Mode::Break => st.emit_newline(ind),
            DocNode::SoftLine => {}
            DocNode::BlankLine => st.emit_blank_line(ind),
            DocNode::IfBreak(broken, flat) => {
                st.stack
                    .push((ind, mode, if mode == Mode::Flat { flat } else { broken }));
            }
            DocNode::Nest(indent, doc) => {
                let step = iw.scale_indent(usize::from(indent));
                st.stack.push((ind.saturating_add(step), mode, doc));
            }
            DocNode::Group(inner) => {
                let eff_col = if st.col == 0 {
                    st.pending_indent
                } else {
                    st.col
                };
                let rem = st.max_width.saturating_sub(eff_col);
                let flat = mode == Mode::Flat || self.fits(rem, inner, st);
                st.stack
                    .push((ind, if flat { Mode::Flat } else { Mode::Break }, inner));
            }
            DocNode::Concat(start, len) => {
                for &child in self.child_slice(start, len).iter().rev() {
                    st.stack.push((ind, mode, child));
                }
            }
            DocNode::CommentReflow(prefix, start, len) => {
                let bodies: Vec<&str> = self.slice_text(start, len).split('\n').collect();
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

    fn fits(&self, mut rem: usize, inner: DocId, st: &mut RenderState) -> bool {
        let iw = self.flat_len(inner);
        if iw == BROKEN || (iw as usize) > rem {
            return false;
        }
        rem -= iw as usize;
        let (rest, scratch) = (&st.stack, &mut st.fits_scratch);
        scratch.clear();
        let mut rest_idx = rest.len();
        loop {
            let id = match scratch.pop() {
                Some(item) => item,
                None if rest_idx > 0 => {
                    rest_idx -= 1;
                    rest[rest_idx].2
                }
                None => return true,
            };
            let Some(&node) = self.nodes.get(id.0 as usize) else {
                continue;
            };
            match node {
                DocNode::Empty => {}
                DocNode::Line | DocNode::SoftLine | DocNode::HardLine | DocNode::BlankLine => {
                    return true;
                }
                DocNode::StaticText(_) | DocNode::BufText(..) => {
                    let w = self.flat_len(id);
                    if w == BROKEN {
                        let txt = match node {
                            DocNode::StaticText(s) => s,
                            DocNode::BufText(a, l) => self.slice_text(a, l),
                            _ => "",
                        };
                        return txt.split('\n').next().map_or(0, |x| x.chars().count()) <= rem;
                    }
                    if (w as usize) > rem {
                        return false;
                    }
                    rem -= w as usize;
                }
                DocNode::IfBreak(broken, _) => scratch.push(broken),
                DocNode::Nest(_, doc) | DocNode::Group(doc) => scratch.push(doc),
                DocNode::Concat(start, len) => {
                    scratch.extend(self.child_slice(start, len).iter().rev().copied());
                }
                DocNode::CommentReflow(..) => return false,
            }
        }
    }
}

fn text_flat_width(s: &str) -> u32 {
    if s.contains('\n') {
        return BROKEN;
    }
    let len = if s.is_ascii() {
        s.len()
    } else {
        s.chars().count()
    };
    u32::try_from(len).unwrap_or(BROKEN - 1)
}

#[cfg(test)]
#[path = "indent4_tests.rs"]
mod indent4_tests;
