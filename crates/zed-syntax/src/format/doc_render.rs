//! Iterative layout render state for [`super::doc::DocArena`].

#![forbid(unsafe_code)]

use super::doc::{BROKEN, DocId, Mode};

const SPACES_32: &str = "                                ";

pub(super) struct RenderState {
    pub(super) out: String,
    pub(super) stack: Vec<(usize, Mode, DocId)>,
    pub(super) fits_scratch: Vec<DocId>,
    pub(super) max_width: usize,
    pub(super) col: usize,
    pub(super) pending_indent: usize,
    pub(super) trailing_newlines: u8,
}

impl RenderState {
    pub(super) fn new(out_cap: usize, root: DocId, max_width: usize) -> Self {
        Self {
            out: String::with_capacity(out_cap),
            stack: vec![(0, Mode::Break, root)],
            fits_scratch: Vec::with_capacity(32),
            max_width,
            col: 0,
            pending_indent: 0,
            trailing_newlines: 0,
        }
    }

    pub(super) fn emit_text(&mut self, s: &str) {
        self.emit_text_with_width(s, BROKEN);
    }

    pub(super) fn emit_text_with_width(&mut self, s: &str, flat_len: u32) {
        if s.is_empty() {
            return;
        }
        if self.col == 0 && self.pending_indent > 0 {
            let mut rem = self.pending_indent;
            while rem >= SPACES_32.len() {
                self.out.push_str(SPACES_32);
                rem -= SPACES_32.len();
            }
            if rem > 0 {
                self.out.push_str(&SPACES_32[..rem]);
            }
            self.col = self.pending_indent;
            self.pending_indent = 0;
        }
        self.out.push_str(s);
        self.trailing_newlines = 0;
        if flat_len != BROKEN {
            self.col += flat_len as usize;
        } else if let Some(last_nl) = s.rfind('\n') {
            self.col = s[last_nl + 1..].chars().count();
            if s.ends_with('\n') {
                self.trailing_newlines = 1;
            }
        } else {
            self.col += if s.is_ascii() {
                s.len()
            } else {
                s.chars().count()
            };
        }
    }

    pub(super) fn emit_newline(&mut self, ind: usize) {
        if self.out.is_empty() {
            self.pending_indent = ind;
            return;
        }
        if self.trailing_newlines == 0 {
            self.out.push('\n');
            self.trailing_newlines = 1;
        }
        self.col = 0;
        self.pending_indent = ind;
    }

    pub(super) fn emit_blank_line(&mut self, ind: usize) {
        if self.out.is_empty() {
            self.pending_indent = ind;
            return;
        }
        while self.trailing_newlines < 2 {
            self.out.push('\n');
            self.trailing_newlines += 1;
        }
        self.col = 0;
        self.pending_indent = ind;
    }
}

pub(super) fn finalize_output(out: &mut String) {
    while out.ends_with('\n') || out.ends_with(' ') || out.ends_with('\t') {
        out.pop();
    }
    if !out.is_empty() {
        out.push('\n');
    }
}
