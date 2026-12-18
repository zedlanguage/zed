//! Minimal-parentheses lossless iterative formatter operating directly on [`AstArena`].
//!
//! Uses an explicit heap work stack (`O(1)` native call stack regardless of AST
//! depth), never slices raw source text, checks `head_unsafe` at most once per
//! head root (`O(n)` total), and guarantees `parse(format(ast)) == ast` round-trip.

#![forbid(unsafe_code)]

mod canon;
mod canon_decl;
mod canon_dot_assign;
mod canon_else;
mod canon_error;
mod canon_expr;
mod canon_expr_ext;
mod canon_items;
mod canon_pat;
mod canon_trivia;
mod canon_ty_pat;
pub mod comment_reflow;
mod comment_reflow_parse;
mod comment_reflow_wrap;
mod decl;
mod decl_spec;
pub mod doc;
mod doc_render;
mod dot_assign;
mod else_fmt;
mod expr;
pub mod where_match_fmt;
pub use where_match_fmt::{WHERE_MATCH_SKIP_ATOM, split_where_match_body};
#[path = "gen.rs"]
mod gen_fmt;
mod prec;
mod remap;
mod trivia;
mod ty_pat;

pub use canon::{
    CanonicalFormatError, CanonicalFormatOutput, format_module_canonical, format_source_canonical,
    verify_formatted_ast_equality,
};
pub use canon_dot_assign::{
    format_module_canonical_with_mode, format_source_canonical_with_mode,
    format_source_canonical_with_options,
};
pub use comment_reflow::{CommentReflowEdit, reflow_comment_at_cursor, reflow_comment_block};
pub use doc::{CANON_INDENT_WIDTH, CANON_LINE_WIDTH, DocArena, DocId};
pub use dot_assign::{
    FormatOptions, format_expr_with_mode, format_module_with_mode, format_stmt_with_mode,
};
pub use prec::infix_operand_needs_parens;

use zed_intern::{Interner, SymId};

use crate::ast::{
    AstArena, CallArg, Decl, DeclId, DotBindMeta, ExprId, Param, PatId, SortDir, StmtId,
    SyntaxMode, TypeArg, TypeId,
};

pub(super) const PREC_LAMBDA: u8 = 0;
pub(super) const PREC_ELSE: u8 = 1;
pub(super) const PREC_OR: u8 = 2;
pub(super) const PREC_AND: u8 = 4;
pub(super) const PREC_EQ: u8 = 6;
pub(super) const PREC_REL: u8 = 8;
pub(super) const PREC_REDUCE: u8 = 10;
pub(super) const PREC_RANGE: u8 = 12;
pub(super) const PREC_INFIX: u8 = 14;
pub(super) const PREC_ADD: u8 = 16;
pub(super) const PREC_MUL: u8 = 18;
pub(super) const PREC_PREFIX: u8 = 20;
pub(super) const PREC_POW: u8 = 22;
pub(super) const PREC_POSTFIX: u8 = 24;
pub(super) const PREC_ATOM: u8 = 26;

pub(super) const TPREC_BOUNDS: u8 = 0;
pub(super) const TPREC_ARROW: u8 = 1;
pub(super) const TPREC_UNION: u8 = 2;
pub(super) const TPREC_AND: u8 = 3;
pub(super) const TPREC_NOT: u8 = 4;
pub(super) const TPREC_POSTFIX: u8 = 5;
pub(super) const TPREC_ATOM: u8 = 6;

/// Returns `true` when `id` is a `Decl::Import` (unwrapping any outer `Decl::Annotated`).
pub(super) fn is_import_decl(arena: &AstArena, mut id: DeclId) -> bool {
    loop {
        match arena.decl(id) {
            Some(Decl::Import { .. }) => return true,
            Some(Decl::Annotated { decl, .. }) => id = *decl,
            _ => return false,
        }
    }
}

/// Formats a complete module (slice of top-level [`DeclId`]s).
#[must_use]
pub fn format_module(arena: &AstArena, interner: &Interner, decls: &[DeclId]) -> String {
    let mut f = Fmt::new(arena, interner);
    for (idx, &decl) in decls.iter().enumerate() {
        if idx > 0 && !(is_import_decl(arena, decls[idx - 1]) && is_import_decl(arena, decl)) {
            f.push_char('\n');
        }
        f.push_decl(decl, 0);
        f.push_char('\n');
    }
    f.work.reverse();
    f.run();
    f.out
}

/// Formats a single expression with minimal required parentheses.
#[must_use]
pub fn format_expr(arena: &AstArena, interner: &Interner, id: ExprId) -> String {
    let mut f = Fmt::new(arena, interner);
    f.push_expr(id, PREC_LAMBDA, 0, false);
    f.run();
    f.out
}

/// Formats a single type expression (including `Type::Range` with literal bounds,
/// never requiring raw source text).
#[must_use]
pub fn format_type(arena: &AstArena, interner: &Interner, id: TypeId) -> String {
    let mut f = Fmt::new(arena, interner);
    f.push_ty(id, TPREC_BOUNDS);
    f.run();
    f.out
}

/// Formats a single pattern.
#[must_use]
pub fn format_pat(arena: &AstArena, interner: &Interner, id: PatId) -> String {
    let mut f = Fmt::new(arena, interner);
    f.push_pat(id);
    f.run();
    f.out
}

/// Formats a single statement.
#[must_use]
pub fn format_stmt(arena: &AstArena, interner: &Interner, id: StmtId) -> String {
    let mut f = Fmt::new(arena, interner);
    f.push_stmt(id, 0);
    f.run();
    f.out
}

#[derive(Clone, Copy)]
pub(super) enum FmtTask {
    Str(&'static str),
    Char(char),
    Sym(SymId),
    Indent(usize),
    Expr {
        id: ExprId,
        min_prec: u8,
        ind: usize,
        in_head: bool,
        in_match_arm: bool,
    },
    Type {
        id: TypeId,
        min_prec: u8,
    },
    Pat(PatId),
    Stmt {
        id: StmtId,
        ind: usize,
    },
    Decl {
        id: DeclId,
        ind: usize,
    },
}

pub(super) struct Fmt<'a> {
    pub(super) arena: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) mode: SyntaxMode,
    pub(super) out: String,
    pub(super) work: Vec<FmtTask>,
    pub(super) block_decls: BlockDecls,
}

impl<'a> Fmt<'a> {
    fn new(arena: &'a AstArena, interner: &'a Interner) -> Self {
        Self::new_with_mode(arena, interner, arena.syntax_mode())
    }

    pub(super) fn new_with_mode(
        arena: &'a AstArena,
        interner: &'a Interner,
        mode: SyntaxMode,
    ) -> Self {
        Self {
            arena,
            interner,
            mode,
            out: String::new(),
            work: Vec::new(),
            block_decls: BlockDecls::default(),
        }
    }

    pub(super) fn run(&mut self) {
        while let Some(task) = self.work.pop() {
            let base = self.work.len();
            match task {
                FmtTask::Str(s) => self.out.push_str(s),
                FmtTask::Char(c) => self.out.push(c),
                FmtTask::Sym(s) => self.out.push_str(self.sym(s)),
                FmtTask::Indent(level) => {
                    for _ in 0..level.saturating_mul(CANON_INDENT_WIDTH) {
                        self.out.push(' ');
                    }
                }
                FmtTask::Expr {
                    id,
                    min_prec,
                    ind,
                    in_head,
                    in_match_arm,
                } => self.expand_expr(id, min_prec, ind, in_head, in_match_arm),
                FmtTask::Type { id, min_prec } => self.expand_ty(id, min_prec),
                FmtTask::Pat(id) => self.expand_pat(id),
                FmtTask::Stmt { id, ind } => self.expand_stmt(id, ind),
                FmtTask::Decl { id, ind } => self.expand_decl(id, ind),
            }
            self.work[base..].reverse();
        }
    }

    pub(super) fn sym(&self, id: SymId) -> &'a str {
        self.interner.resolve(id).unwrap_or("_")
    }

    pub(super) fn push_str(&mut self, s: &'static str) {
        self.work.push(FmtTask::Str(s));
    }

    pub(super) fn push_char(&mut self, c: char) {
        self.work.push(FmtTask::Char(c));
    }

    pub(super) fn push_sym(&mut self, s: SymId) {
        self.work.push(FmtTask::Sym(s));
    }

    pub(super) fn push_indent(&mut self, level: usize) {
        self.work.push(FmtTask::Indent(level));
    }

    pub(super) fn push_expr(&mut self, id: ExprId, min_prec: u8, ind: usize, in_head: bool) {
        self.push_expr_ctx(id, min_prec, ind, in_head, false);
    }

    pub(super) fn push_expr_ctx(
        &mut self,
        id: ExprId,
        min_prec: u8,
        ind: usize,
        in_head: bool,
        in_match_arm: bool,
    ) {
        self.work.push(FmtTask::Expr {
            id,
            min_prec,
            ind,
            in_head,
            in_match_arm,
        });
    }

    pub(super) fn push_ty(&mut self, id: TypeId, min_prec: u8) {
        self.work.push(FmtTask::Type { id, min_prec });
    }

    pub(super) fn push_pat(&mut self, id: PatId) {
        self.work.push(FmtTask::Pat(id));
    }

    pub(super) fn push_stmt(&mut self, id: StmtId, ind: usize) {
        self.work.push(FmtTask::Stmt { id, ind });
    }

    pub(super) fn push_decl(&mut self, id: DeclId, ind: usize) {
        self.work.push(FmtTask::Decl { id, ind });
    }

    pub(super) fn push_path(&mut self, segs: &[SymId]) {
        for (i, &s) in segs.iter().enumerate() {
            if i > 0 {
                self.push_char('.');
            }
            self.push_sym(s);
        }
    }

    pub(super) fn push_type_args(&mut self, args: &[TypeArg]) {
        self.push_char('(');
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            if let Some(name) = arg.name {
                self.push_sym(name);
                self.push_str(": ");
            }
            self.push_ty(arg.ty, TPREC_BOUNDS);
        }
        self.push_char(')');
    }

    pub(super) fn push_expr_params(&mut self, id: ExprId, params: &[Param], ind: usize) {
        self.push_params_with(params, ind, |arena, idx| arena.expr_param_pat(id, idx));
    }

    pub(super) fn push_decl_params(&mut self, id: DeclId, params: &[Param], ind: usize) {
        self.push_params_with(params, ind, |arena, idx| arena.decl_param_pat(id, idx));
    }

    fn push_params_with(
        &mut self,
        params: &[Param],
        ind: usize,
        pat_at: impl Fn(&AstArena, u32) -> Option<PatId>,
    ) {
        self.push_char('(');
        for (i, p) in params.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            if self.arena.is_erased_param(p) {
                self.push_str("@erased ");
            }
            let idx = u32::try_from(i).unwrap_or(u32::MAX);
            if let Some(pat) = pat_at(self.arena, idx) {
                self.push_pat(pat);
            } else {
                self.push_sym(p.name);
            }
            if let Some(ty) = p.ty {
                self.push_str(": ");
                self.push_ty(ty, TPREC_BOUNDS);
            }
            if let Some(def) = p.default {
                self.push_str(" = ");
                self.push_expr(def, PREC_LAMBDA, ind, false);
            }
        }
        self.push_char(')');
    }

    pub(super) fn push_expr_call_args(&mut self, id: ExprId, args: &[CallArg], ind: usize) {
        self.push_call_args_with(args, ind, |arena, idx| arena.call_arg_sort_dir(id, idx));
    }

    pub(super) fn push_annot_call_args(
        &mut self,
        decl_id: DeclId,
        annot_idx: u32,
        args: &[CallArg],
        ind: usize,
    ) {
        self.push_call_args_with(args, ind, |arena, arg_idx| {
            arena.annot_arg_sort_dir(decl_id, annot_idx, arg_idx)
        });
    }

    pub(super) fn push_call_args_with(
        &mut self,
        args: &[CallArg],
        ind: usize,
        dir_at: impl Fn(&AstArena, u32) -> Option<SortDir>,
    ) {
        self.push_char('(');
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            let idx = u32::try_from(i).unwrap_or(u32::MAX);
            let next_plain = args
                .get(i + 1)
                .filter(|na| {
                    na.label.is_none() && dir_at(self.arena, idx.saturating_add(1)).is_none()
                })
                .and_then(|na| na.value);
            if let Some(dir) = dir_at(self.arena, idx) {
                self.push_str(dir.as_str());
                if let Some(val) = arg.value {
                    let vp = prec::comma_item_min_prec_of(self.arena, val, next_plain);
                    self.push_char(' ');
                    self.push_expr(val, vp, ind, false);
                }
            } else if let Some(label) = arg.label {
                self.push_sym(label);
                self.push_char(':');
                if let Some(val) = arg.value
                    && !(self.mode == SyntaxMode::DotAssign
                        && dot_assign::can_pun_call_arg(self.arena, self.interner, label, val))
                {
                    let vp = prec::comma_item_min_prec_of(self.arena, val, next_plain);
                    self.push_char(' ');
                    self.push_expr(val, vp, ind, false);
                }
            } else if let Some(val) = arg.value {
                let vp = prec::comma_item_min_prec_of(self.arena, val, next_plain);
                self.push_expr(val, vp, ind, false);
            } else if arg.is_rest() {
                self.push_str("...");
            }
        }
        self.push_char(')');
    }
}

/// `O(1)` membership bitmap of declarations reached through a block statement,
/// so block-nested bindings under [`SyntaxMode::DotAssign`] print without the
/// retired `local` keyword (`design/03-05b §1`).
#[derive(Clone, Debug, Default)]
pub(crate) struct BlockDecls {
    flags: Vec<bool>,
}

impl BlockDecls {
    /// Records `id` as nested inside a block.
    pub(crate) fn mark(&mut self, id: DeclId) {
        let idx = decl_slot(id);
        if self.flags.len() <= idx {
            self.flags.resize(idx.saturating_add(1), false);
        }
        if let Some(flag) = self.flags.get_mut(idx) {
            *flag = true;
        }
    }

    /// Returns `true` iff `id` was recorded by [`Self::mark`].
    #[must_use]
    pub(crate) fn contains(&self, id: DeclId) -> bool {
        self.flags.get(decl_slot(id)).copied().unwrap_or(false)
    }
}

fn decl_slot(id: DeclId) -> usize {
    usize::try_from(id.0).unwrap_or(usize::MAX)
}

/// Returns `true` iff a binding declaration prints a leading `local ` keyword:
/// never for block-nested declarations under [`SyntaxMode::DotAssign`]
/// (default-local blocks), otherwise when private with no dotted target.
#[must_use]
pub(super) fn decl_prints_local(
    mode: SyntaxMode,
    in_block: bool,
    local: bool,
    meta: Option<&DotBindMeta>,
) -> bool {
    let block_local = mode == SyntaxMode::DotAssign && in_block;
    !block_local && local && !meta.is_some_and(DotBindMeta::any_exposed)
}
