//! Opinionated non-configurable 110-column canonical Zed formatter with
//! lossless comment trivia preservation and fail-closed structural AST
//! equality verification (`design/02-03 §§4–7`).
//!
//! Uses a strictly iterative 2-stack AST-to-Doc builder (`O(1)` call stack,
//! linear `O(n)` bottom-up [`DocArena`] allocation) feeding [`DocArena::render`].

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::FileId;

use crate::ast::{AstArena, DeclId, ExprId, PatId, StmtId, SyntaxMode, TypeId};
use crate::ast_eq::check_modules_structurally_equal;
use crate::lexer::lex_recovering;
use crate::parser::parse_module;

use super::BlockDecls;
pub use super::canon_error::CanonicalFormatError;
use super::doc::{CANON_INDENT_WIDTH, DocArena, DocId};
use super::dot_assign::FormatOptions;
use super::trivia::{SourceTrivia, comment_anchors};

/// Verified output of [`format_source_canonical`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalFormatOutput {
    /// Canonically formatted Zed source text (LF endings, single trailing `\n` if non-empty).
    pub formatted: String,
    /// `true` iff `formatted != original_source`.
    pub changed: bool,
}

/// Formats a Zed source string with the non-configurable 110-column canonical
/// formatter, preserving all comment trivia, and proves fail-closed structural
/// AST equality by re-parsing the formatted output into a fresh `(AstArena, Interner)`.
pub fn format_source_canonical(
    file: FileId,
    source: &str,
) -> Result<CanonicalFormatOutput, CanonicalFormatError> {
    super::canon_dot_assign::format_source_canonical_with_options(
        file,
        source,
        FormatOptions::dot_assign(),
    )
}

/// Formats a parsed module directly from `(AstArena, Interner, &[DeclId])` with
/// 110-column Wadler–Lindig wrapping and zero raw-source slicing.
#[must_use]
pub fn format_module_canonical(arena: &AstArena, interner: &Interner, decls: &[DeclId]) -> String {
    let empty_trivia = SourceTrivia::default();
    build_and_render_with_options(
        arena,
        interner,
        decls,
        &empty_trivia,
        FormatOptions::for_mode(arena.syntax_mode()),
    )
    .0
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

pub(super) use super::canon_trivia::first_anchor_mismatch;

pub(super) fn build_and_render_with_options(
    arena: &AstArena,
    interner: &Interner,
    decls: &[DeclId],
    trivia: &SourceTrivia,
    options: FormatOptions,
) -> (String, Vec<u32>) {
    let mut builder = CanonFmt::new(arena, interner, trivia, options.mode);
    builder.expand_module(decls);
    builder.run();
    let root = builder.finish_root();
    let rendered = builder.docs.render(root, options.line_width);
    (rendered, builder.punned_val_starts)
}

#[derive(Clone, Copy)]
pub(super) enum BuildTask {
    Static(&'static str),
    Char(char),
    Sym(SymId),
    SymSlice {
        sym: SymId,
        start: u32,
        len: u32,
    },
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
        in_match_arm: bool,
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
    pub(super) mode: SyntaxMode,
    pub(super) docs: DocArena,
    pub(super) tasks: Vec<BuildTask>,
    frames: Vec<Vec<DocId>>,
    pub(super) comment_cursor: usize,
    pub(super) punned_val_starts: Vec<u32>,
    pub(super) block_decls: BlockDecls,
}

impl<'a> CanonFmt<'a> {
    fn new(
        arena: &'a AstArena,
        interner: &'a Interner,
        trivia: &'a SourceTrivia,
        mode: SyntaxMode,
    ) -> Self {
        Self {
            arena,
            interner,
            trivia,
            mode,
            docs: DocArena::new(),
            tasks: Vec::with_capacity(128),
            frames: vec![Vec::with_capacity(32)],
            comment_cursor: 0,
            punned_val_starts: Vec::new(),
            block_decls: BlockDecls::default(),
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
            BuildTask::SymSlice { sym, start, len } => {
                let text = self.sym(sym);
                let s = start as usize;
                let e = s.saturating_add(len as usize).min(text.len());
                let d = self.docs.text(&text[s..e]);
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
                in_match_arm,
            } => {
                if let Some(sp) = self.arena.expr_span(id) {
                    self.drain_before_expr(sp.start.0);
                }
                self.expand_expr(id, min_prec, in_head, force_multiline_block, in_match_arm);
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
            let (_, is_inline_block) = self.emit_comment_or_reflow_run(expr_start);
            if is_inline_block {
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

    pub(super) fn push_sym_slice(&mut self, sym: SymId, start: u32, len: u32) {
        self.tasks.push(BuildTask::SymSlice { sym, start, len });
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
            in_match_arm: false,
        });
    }

    pub(super) fn push_expr_match(&mut self, id: ExprId, min_prec: u8, in_match_arm: bool) {
        self.tasks.push(BuildTask::Expr {
            id,
            min_prec,
            in_head: false,
            force_multiline_block: false,
            in_match_arm,
        });
    }

    pub(super) fn push_block_body(&mut self, id: ExprId) {
        self.tasks.push(BuildTask::Expr {
            id,
            min_prec: super::PREC_LAMBDA,
            in_head: false,
            force_multiline_block: true,
            in_match_arm: false,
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
