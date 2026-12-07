//! Opinionated non-configurable 100-column canonical Zed formatter with
//! lossless comment trivia preservation and fail-closed structural AST
//! equality verification (`R9-01b/canon-fmt`, `design/02-03 §§4–7`).
//!
//! Uses a strictly iterative 2-stack AST-to-Doc builder (`O(1)` call stack,
//! linear `O(n)` bottom-up [`DocArena`] allocation) feeding [`DocArena::render`].

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::FileId;

use crate::ast::{AstArena, DeclId, ExprId, PatId, StmtId, TypeId};
use crate::ast_eq::check_modules_structurally_equal;
use crate::lexer::lex_recovering;
use crate::parser::parse_module;

pub use super::canon_error::CanonicalFormatError;
use super::doc::{CANON_INDENT_WIDTH, CANON_LINE_WIDTH, DocArena, DocId};
use super::trivia::{SourceTrivia, comment_anchors, comment_anchors_from_trivia};

/// Verified output of [`format_source_canonical`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalFormatOutput {
    /// Canonically formatted Zed source text (LF endings, single trailing `\n` if non-empty).
    pub formatted: String,
    /// `true` iff `formatted != original_source`.
    pub changed: bool,
}

/// Formats a Zed source string with the non-configurable 100-column canonical
/// formatter, preserving all comment trivia, and proves fail-closed structural
/// AST equality by re-parsing the formatted output into a fresh `(AstArena, Interner)`.
pub fn format_source_canonical(
    file: FileId,
    source: &str,
) -> Result<CanonicalFormatOutput, CanonicalFormatError> {
    let mut orig_interner = Interner::new();
    let lexed = lex_recovering(file, source, &mut orig_interner);
    if !lexed.errors.is_empty() {
        return Err(CanonicalFormatError::ParseFailed(lexed.errors));
    }
    let trivia = SourceTrivia::extract(source, &lexed.tokens);
    let parsed = parse_module(file, source, &mut orig_interner);
    if !parsed.errors.is_empty() {
        return Err(CanonicalFormatError::ParseFailed(parsed.errors));
    }

    let formatted = build_and_render(&parsed.arena, &orig_interner, &parsed.top_decls, &trivia);

    // Fail-closed structural AST equality proof in a completely fresh arena + interner.
    let mut new_interner = Interner::new();
    let reparsed = parse_module(file, &formatted, &mut new_interner);
    if !reparsed.errors.is_empty() {
        return Err(CanonicalFormatError::ReparseFailed {
            formatted,
            errors: reparsed.errors,
        });
    }
    if let Err(mismatch) = check_modules_structurally_equal(
        &parsed.arena,
        &orig_interner,
        &parsed.top_decls,
        &reparsed.arena,
        &new_interner,
        &reparsed.top_decls,
    ) {
        return Err(CanonicalFormatError::AstMismatch {
            formatted,
            mismatch,
        });
    }

    let relexed = lex_recovering(file, &formatted, &mut new_interner);
    let orig_anchors = comment_anchors_from_trivia(&trivia, &lexed.tokens);
    let new_anchors = comment_anchors(&formatted, &relexed.tokens);
    if let Some(index) = first_anchor_mismatch(&orig_anchors, &new_anchors) {
        return Err(CanonicalFormatError::CommentRelocated { formatted, index });
    }

    let changed = formatted != source;
    Ok(CanonicalFormatOutput { formatted, changed })
}

/// Formats a parsed module directly from `(AstArena, Interner, &[DeclId])` with
/// 100-column Wadler–Lindig wrapping and zero raw-source slicing.
#[must_use]
pub fn format_module_canonical(arena: &AstArena, interner: &Interner, decls: &[DeclId]) -> String {
    let empty_trivia = SourceTrivia::default();
    build_and_render(arena, interner, decls, &empty_trivia)
}

/// Independently verifies that `original` and `formatted` both parse cleanly and
/// produce structurally identical ASTs in fresh `(AstArena, Interner)` instances.
pub fn verify_formatted_ast_equality(
    file: FileId,
    original: &str,
    formatted: &str,
) -> Result<(), CanonicalFormatError> {
    let mut orig_interner = Interner::new();
    let orig = parse_module(file, original, &mut orig_interner);
    if !orig.errors.is_empty() {
        return Err(CanonicalFormatError::ParseFailed(orig.errors));
    }
    let mut new_interner = Interner::new();
    let reparsed = parse_module(file, formatted, &mut new_interner);
    if !reparsed.errors.is_empty() {
        return Err(CanonicalFormatError::ReparseFailed {
            formatted: formatted.to_owned(),
            errors: reparsed.errors,
        });
    }
    check_modules_structurally_equal(
        &orig.arena,
        &orig_interner,
        &orig.top_decls,
        &reparsed.arena,
        &new_interner,
        &reparsed.top_decls,
    )
    .map_err(|mismatch| CanonicalFormatError::AstMismatch {
        formatted: formatted.to_owned(),
        mismatch,
    })?;
    let orig_lexed = lex_recovering(file, original, &mut orig_interner);
    let new_lexed = lex_recovering(file, formatted, &mut new_interner);
    let orig_anchors = comment_anchors(original, &orig_lexed.tokens);
    let new_anchors = comment_anchors(formatted, &new_lexed.tokens);
    if let Some(index) = first_anchor_mismatch(&orig_anchors, &new_anchors) {
        return Err(CanonicalFormatError::CommentRelocated {
            formatted: formatted.to_owned(),
            index,
        });
    }
    Ok(())
}

fn first_anchor_mismatch(lhs: &[(u32, String)], rhs: &[(u32, String)]) -> Option<usize> {
    for (idx, (a, b)) in lhs.iter().zip(rhs.iter()).enumerate() {
        if a != b {
            return Some(idx);
        }
    }
    if lhs.len() != rhs.len() {
        Some(lhs.len().min(rhs.len()))
    } else {
        None
    }
}

fn build_and_render(
    arena: &AstArena,
    interner: &Interner,
    decls: &[DeclId],
    trivia: &SourceTrivia,
) -> String {
    let mut builder = CanonFmt::new(arena, interner, trivia);
    builder.expand_module(decls);
    builder.run();
    let root = builder.finish_root();
    builder.docs.render(root, CANON_LINE_WIDTH)
}

#[derive(Clone, Copy)]
pub(super) enum BuildTask {
    Static(&'static str),
    Char(char),
    Sym(SymId),
    Line,
    SoftLine,
    HardLine,
    TrailingComma,
    BeginFrame,
    EndGroup,
    EndNest(usize),
    DrainLeading {
        before_pos: u32,
        blank_before_first: bool,
        prev_end: Option<u32>,
        inline_ok: bool,
    },
    DrainTrailing {
        item_end: u32,
        next_bound: u32,
        force_break: bool,
    },
    DrainDangling {
        before_pos: u32,
        prev_end: Option<u32>,
    },
    DrainIfElseComments {
        then_end: u32,
        else_start: u32,
    },
    DrainBetween {
        prev_end: u32,
        before_pos: u32,
    },
    DrainRemaining,
    Decl(DeclId),
    Stmt(StmtId),
    Expr {
        id: ExprId,
        min_prec: u8,
        in_head: bool,
        force_multiline_block: bool,
    },
    Type {
        id: TypeId,
        min_prec: u8,
    },
    Pat(PatId),
}

pub(super) struct CanonFmt<'a> {
    pub(super) arena: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) trivia: &'a SourceTrivia,
    pub(super) docs: DocArena,
    pub(super) tasks: Vec<BuildTask>,
    frames: Vec<Vec<DocId>>,
    pub(super) comment_cursor: usize,
}

impl<'a> CanonFmt<'a> {
    fn new(arena: &'a AstArena, interner: &'a Interner, trivia: &'a SourceTrivia) -> Self {
        Self {
            arena,
            interner,
            trivia,
            docs: DocArena::new(),
            tasks: Vec::with_capacity(128),
            frames: vec![Vec::with_capacity(32)],
            comment_cursor: 0,
        }
    }

    fn run(&mut self) {
        while let Some(task) = self.tasks.pop() {
            let base = self.tasks.len();
            self.step_task(task);
            if self.tasks.len() > base {
                self.tasks[base..].reverse();
            }
        }
    }

    fn step_task(&mut self, task: BuildTask) {
        match task {
            BuildTask::Static(s) => {
                let d = self.docs.static_text(s);
                self.emit_doc(d);
            }
            BuildTask::Char(c) => {
                let mut buf = [0u8; 4];
                let d = self.docs.text(c.encode_utf8(&mut buf));
                self.emit_doc(d);
            }
            BuildTask::Sym(s) => {
                let text = self.sym(s);
                let d = self.docs.text(text);
                self.emit_doc(d);
            }
            BuildTask::Line => self.emit_doc(self.docs.line()),
            BuildTask::SoftLine => self.emit_doc(self.docs.soft_line()),
            BuildTask::HardLine => self.emit_doc(self.docs.hard_line()),
            BuildTask::TrailingComma => {
                let comma = self.docs.static_text(",");
                let empty = self.docs.empty();
                let d = self.docs.if_break(comma, empty);
                self.emit_doc(d);
            }
            BuildTask::BeginFrame => self.frames.push(Vec::new()),
            BuildTask::EndGroup => self.close_frame(FrameKind::Group),
            BuildTask::EndNest(ind) => self.close_frame(FrameKind::Nest(ind)),
            BuildTask::DrainLeading {
                before_pos,
                blank_before_first,
                prev_end,
                inline_ok,
            } => self.exec_drain_leading(before_pos, blank_before_first, prev_end, inline_ok),
            BuildTask::DrainTrailing {
                item_end,
                next_bound,
                force_break,
            } => self.exec_drain_trailing(item_end, next_bound, force_break),
            BuildTask::DrainDangling {
                before_pos,
                prev_end,
            } => self.exec_drain_dangling(before_pos, prev_end),
            BuildTask::DrainIfElseComments {
                then_end,
                else_start,
            } => self.exec_drain_if_else(then_end, else_start),
            BuildTask::DrainBetween {
                prev_end,
                before_pos,
            } => self.exec_drain_between(prev_end, before_pos),
            BuildTask::DrainRemaining => self.exec_drain_remaining(),
            BuildTask::Decl(id) => self.expand_decl(id),
            BuildTask::Stmt(id) => self.expand_stmt(id),
            BuildTask::Expr {
                id,
                min_prec,
                in_head,
                force_multiline_block,
            } => {
                if let Some(sp) = self.arena.expr_span(id) {
                    self.drain_before_expr(sp.start.0);
                }
                self.expand_expr(id, min_prec, in_head, force_multiline_block);
            }
            BuildTask::Type { id, min_prec } => self.expand_ty(id, min_prec),
            BuildTask::Pat(id) => self.expand_pat(id),
        }
    }

    fn drain_before_expr(&mut self, expr_start: u32) {
        while let Some(c) = self.trivia.comments.get(self.comment_cursor) {
            if c.start >= expr_start {
                break;
            }
            self.comment_cursor += 1;
            let txt = self.docs.text(&c.text);
            self.emit_doc(txt);
            if !c.is_line && !c.text.contains('\n') {
                let sp = self.docs.static_text(" ");
                self.emit_doc(sp);
            } else {
                self.emit_doc(self.docs.hard_line());
            }
        }
    }

    fn finish_root(&mut self) -> DocId {
        let items = self.frames.pop().unwrap_or_default();
        self.docs.concat(&items)
    }

    pub(super) fn emit_doc(&mut self, doc: DocId) {
        if let Some(frame) = self.frames.last_mut() {
            frame.push(doc);
        }
    }

    fn close_frame(&mut self, kind: FrameKind) {
        let items = self.frames.pop().unwrap_or_default();
        let cat = self.docs.concat(&items);
        let doc = match kind {
            FrameKind::Group => self.docs.group(cat),
            FrameKind::Nest(ind) => self.docs.nest(ind, cat),
        };
        self.emit_doc(doc);
    }

    pub(super) fn sym(&self, id: SymId) -> &'a str {
        self.interner.resolve(id).unwrap_or("_")
    }

    pub(super) fn push_static(&mut self, s: &'static str) {
        self.tasks.push(BuildTask::Static(s));
    }

    pub(super) fn push_char(&mut self, c: char) {
        self.tasks.push(BuildTask::Char(c));
    }

    pub(super) fn push_sym(&mut self, s: SymId) {
        self.tasks.push(BuildTask::Sym(s));
    }

    pub(super) fn push_line(&mut self) {
        self.tasks.push(BuildTask::Line);
    }

    pub(super) fn push_soft_line(&mut self) {
        self.tasks.push(BuildTask::SoftLine);
    }

    pub(super) fn push_hard_line(&mut self) {
        self.tasks.push(BuildTask::HardLine);
    }

    pub(super) fn push_trailing_comma(&mut self) {
        self.tasks.push(BuildTask::TrailingComma);
    }

    pub(super) fn begin_frame(&mut self) {
        self.tasks.push(BuildTask::BeginFrame);
    }

    pub(super) fn end_group(&mut self) {
        self.tasks.push(BuildTask::EndGroup);
    }

    pub(super) fn end_nest(&mut self) {
        self.tasks.push(BuildTask::EndNest(CANON_INDENT_WIDTH));
    }

    pub(super) fn push_decl(&mut self, id: DeclId) {
        self.tasks.push(BuildTask::Decl(id));
    }

    pub(super) fn push_stmt(&mut self, id: StmtId) {
        self.tasks.push(BuildTask::Stmt(id));
    }

    pub(super) fn push_expr(&mut self, id: ExprId, min_prec: u8, in_head: bool) {
        self.tasks.push(BuildTask::Expr {
            id,
            min_prec,
            in_head,
            force_multiline_block: false,
        });
    }

    pub(super) fn push_block_body(&mut self, id: ExprId) {
        self.tasks.push(BuildTask::Expr {
            id,
            min_prec: super::PREC_LAMBDA,
            in_head: false,
            force_multiline_block: true,
        });
    }

    pub(super) fn push_ty(&mut self, id: TypeId, min_prec: u8) {
        self.tasks.push(BuildTask::Type { id, min_prec });
    }

    pub(super) fn push_pat(&mut self, id: PatId) {
        self.tasks.push(BuildTask::Pat(id));
    }

    pub(super) fn push_path(&mut self, segs: &[SymId]) {
        for (i, &s) in segs.iter().enumerate() {
            if i > 0 {
                self.push_char('.');
            }
            self.push_sym(s);
        }
    }

    pub(super) fn push_drain_leading(
        &mut self,
        before_pos: u32,
        blank_before_first: bool,
        prev_end: Option<u32>,
        inline_ok: bool,
    ) {
        self.tasks.push(BuildTask::DrainLeading {
            before_pos,
            blank_before_first,
            prev_end,
            inline_ok,
        });
    }

    pub(super) fn push_drain_trailing(
        &mut self,
        item_end: u32,
        next_bound: u32,
        force_break: bool,
    ) {
        self.tasks.push(BuildTask::DrainTrailing {
            item_end,
            next_bound,
            force_break,
        });
    }

    pub(super) fn push_drain_dangling(&mut self, before_pos: u32, prev_end: Option<u32>) {
        self.tasks.push(BuildTask::DrainDangling {
            before_pos,
            prev_end,
        });
    }

    pub(super) fn push_drain_between(&mut self, prev_end: u32, before_pos: u32) {
        self.tasks.push(BuildTask::DrainBetween {
            prev_end,
            before_pos,
        });
    }
}

#[derive(Clone, Copy)]
enum FrameKind {
    Group,
    Nest(usize),
}
