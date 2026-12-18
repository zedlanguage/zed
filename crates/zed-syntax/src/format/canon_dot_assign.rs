//! Mode-aware canonical formatting entry points and [`CanonFmt`] builders for
//! default-local / dot-exposed block syntax and brace-less `if..then..else`.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_span::FileId;

use crate::ast::{
    AstArena, BindDestructShape, BindTarget, BoundaryItem, DeclId, DotBindMeta, ExprId, IfStyle,
    IndexKey, InitTarget, PushTarget, RecDestructField, StmtId, SyntaxMode, TypeId,
};
use crate::ast_eq::check_modules_structurally_equal_with_mode;
use crate::lexer::lex_recovering;
use crate::parser::parse_module_from_lexed;

use super::canon::{
    BuildTask, CanonFmt, CanonicalFormatError, CanonicalFormatOutput,
    build_and_render_with_options, first_anchor_mismatch,
};
use super::decl_prints_local;
use super::dot_assign::FormatOptions;
use super::prec::then_else_arm_needs_parens_of;
use super::trivia::{SourceTrivia, comment_anchors_from_comments};
use super::{PREC_ELSE, PREC_LAMBDA, PREC_OR, TPREC_BOUNDS};

/// Formats a parsed module canonically under an explicit [`SyntaxMode`].
#[must_use]
pub fn format_module_canonical_with_mode(
    arena: &AstArena,
    interner: &Interner,
    decls: &[DeclId],
    mode: SyntaxMode,
) -> String {
    let empty_trivia = SourceTrivia::default();
    build_and_render_with_options(
        arena,
        interner,
        decls,
        &empty_trivia,
        FormatOptions::for_mode(mode),
    )
    .0
}

/// Canonically formats `source` under `mode`, preserving comment trivia and
/// proving fail-closed structural AST equality on re-parse.
pub fn format_source_canonical_with_mode(
    file: FileId,
    source: &str,
    mode: SyntaxMode,
) -> Result<CanonicalFormatOutput, CanonicalFormatError> {
    format_source_canonical_with_options(file, source, FormatOptions::for_mode(mode))
}

/// Canonically formats `source` under explicit [`FormatOptions`], proving
/// fail-closed structural AST equality and comment anchor preservation.
pub fn format_source_canonical_with_options(
    file: FileId,
    source: &str,
    options: FormatOptions,
) -> Result<CanonicalFormatOutput, CanonicalFormatError> {
    let mut orig_interner = Interner::new();
    let lexed = lex_recovering(file, source, &mut orig_interner);
    if !lexed.errors.is_empty() {
        return Err(CanonicalFormatError::ParseFailed(lexed.errors));
    }
    let trivia = SourceTrivia::extract(source, &lexed.tokens);
    let parsed = parse_module_from_lexed(
        source,
        &lexed.tokens,
        Vec::new(),
        &mut orig_interner,
        options.mode,
        None,
    );
    if !parsed.errors.is_empty() {
        return Err(CanonicalFormatError::ParseFailed(parsed.errors));
    }
    let (formatted, mut punned_starts) = build_and_render_with_options(
        &parsed.arena,
        &orig_interner,
        &parsed.top_decls,
        &trivia,
        options,
    );
    punned_starts.sort_unstable();

    let mut new_interner = Interner::new();
    let relexed = lex_recovering(file, &formatted, &mut new_interner);
    let reparsed = parse_module_from_lexed(
        &formatted,
        &relexed.tokens,
        relexed.errors,
        &mut new_interner,
        options.mode,
        None,
    );
    if !reparsed.errors.is_empty() {
        return Err(CanonicalFormatError::ReparseFailed {
            formatted,
            errors: reparsed.errors,
        });
    }
    if let Err(mismatch) = check_modules_structurally_equal_with_mode(
        &parsed.arena,
        &orig_interner,
        &parsed.top_decls,
        &reparsed.arena,
        &new_interner,
        &reparsed.top_decls,
        options.mode,
    ) {
        return Err(CanonicalFormatError::AstMismatch {
            formatted,
            mismatch,
        });
    }

    let new_comments = SourceTrivia::extract_comments_only(&formatted, &relexed.tokens);
    let orig_anchors =
        comment_anchors_from_comments(&trivia.comments, &lexed.tokens, &punned_starts);
    let new_anchors = comment_anchors_from_comments(&new_comments, &relexed.tokens, &[]);
    if let Some(index) = first_anchor_mismatch(&orig_anchors, &new_anchors) {
        return Err(CanonicalFormatError::CommentRelocated { formatted, index });
    }

    let changed = formatted != source;
    Ok(CanonicalFormatOutput { formatted, changed })
}

pub(super) fn lex_and_parse_dot(
    file: FileId,
    src: &str,
    interner: &mut Interner,
) -> (Vec<crate::token::Token>, crate::parser::ParseOutput) {
    let lexed = lex_recovering(file, src, interner);
    let out = parse_module_from_lexed(
        src,
        &lexed.tokens,
        lexed.errors,
        interner,
        SyntaxMode::DotAssign,
        None,
    );
    (lexed.tokens, out)
}

impl CanonFmt<'_> {
    pub(super) fn expand_if_with_style(
        &mut self,
        id: ExprId,
        cond: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
    ) {
        if self.arena.if_style(id) == IfStyle::ThenElse {
            self.push_static("if ");
            self.push_expr(cond, PREC_ELSE, true);
            self.push_static(" then ");
            self.push_then_else_arm(then_branch, else_branch.is_some());
            if let Some(eb) = else_branch {
                let then_end = self.expr_end(then_branch);
                let else_start = self.expr_start(eb);
                self.tasks.push(BuildTask::DrainIfElseComments {
                    then_end,
                    else_start,
                });
                self.push_static("else ");
                self.push_then_else_arm(eb, false);
            }
            return;
        }
        self.push_static("if ");
        self.push_expr(cond, PREC_ELSE, true);
        self.push_char(' ');
        self.push_expr(then_branch, PREC_LAMBDA, false);
        if let Some(eb) = else_branch {
            let then_end = self.expr_end(then_branch);
            let else_start = self.expr_start(eb);
            self.tasks.push(BuildTask::DrainIfElseComments {
                then_end,
                else_start,
            });
            self.push_static("else ");
            self.push_expr(eb, PREC_LAMBDA, false);
        }
    }

    fn push_then_else_arm(&mut self, arm: ExprId, has_following_else: bool) {
        if then_else_arm_needs_parens_of(self.arena, arm, has_following_else) {
            self.push_char('(');
            self.push_expr(arm, PREC_LAMBDA, false);
            self.push_char(')');
        } else {
            self.push_expr(arm, PREC_OR, false);
        }
    }

    pub(super) fn push_stmt_bind_aware(
        &mut self,
        id: StmtId,
        local: bool,
        targets: &[BindTarget],
        ty: Option<TypeId>,
        value: ExprId,
    ) {
        if let Some(meta) = self.arena.stmt_dot_meta(id) {
            self.canon_push_dot_bind_lhs(targets, meta);
        } else if self.mode == SyntaxMode::DotAssign {
            let fallback = DotBindMeta::plain(vec![!local; targets.len()]);
            self.canon_push_dot_bind_lhs(targets, &fallback);
        } else {
            if local {
                self.push_static("local ");
            }
            self.canon_push_targets_plain(targets);
        }
        if let Some(t) = ty {
            self.push_static(": ");
            self.push_ty(t, TPREC_BOUNDS);
        }
        self.push_static(" = ");
        self.push_expr(value, PREC_LAMBDA, false);
        self.push_char(';');
    }

    pub(super) fn push_decl_bind_aware(
        &mut self,
        id: DeclId,
        local: bool,
        targets: &[BindTarget],
        ty: Option<TypeId>,
        value: ExprId,
    ) {
        let meta = self.arena.decl_dot_meta(id);
        if decl_prints_local(self.mode, self.block_decls.contains(id), local, meta) {
            self.push_static("local ");
        }
        match meta {
            Some(meta) => self.canon_push_dot_bind_lhs(targets, meta),
            None => self.canon_push_targets_plain(targets),
        }
        if let Some(t) = ty {
            self.push_static(": ");
            self.push_ty(t, TPREC_BOUNDS);
        }
        self.push_static(" = ");
        self.push_expr(value, PREC_LAMBDA, false);
        self.push_char(';');
    }

    fn canon_push_targets_plain(&mut self, targets: &[BindTarget]) {
        for (i, t) in targets.iter().enumerate() {
            if i > 0 {
                self.push_static(", ");
            }
            match *t {
                BindTarget::Name(sym) => self.push_sym(sym),
                BindTarget::Wild => self.push_char('_'),
            }
        }
    }

    fn canon_push_dot_bind_lhs(&mut self, targets: &[BindTarget], meta: &DotBindMeta) {
        match &meta.destruct {
            BindDestructShape::Plain => {
                for (i, t) in targets.iter().enumerate() {
                    if i > 0 {
                        self.push_static(", ");
                    }
                    match *t {
                        BindTarget::Name(sym) => {
                            if meta.target_exposed(i) {
                                self.push_char('.');
                            }
                            self.push_sym(sym);
                        }
                        BindTarget::Wild => self.push_char('_'),
                    }
                }
            }
            BindDestructShape::Tuple { whole_exposed } => {
                self.push_static(if *whole_exposed { ".(" } else { "(" });
                for (i, t) in targets.iter().enumerate() {
                    if i > 0 {
                        self.push_static(", ");
                    }
                    match *t {
                        BindTarget::Name(sym) => {
                            if !*whole_exposed && meta.target_exposed(i) {
                                self.push_char('.');
                            }
                            self.push_sym(sym);
                        }
                        BindTarget::Wild => self.push_char('_'),
                    }
                }
                self.push_char(')');
            }
            BindDestructShape::Record {
                whole_exposed,
                fields,
            } => self.canon_push_rec_destruct(*whole_exposed, fields),
        }
    }

    fn canon_push_rec_destruct(&mut self, whole_exposed: bool, fields: &[RecDestructField]) {
        self.push_static(if whole_exposed { ".{ " } else { "{ " });
        for (i, rf) in fields.iter().enumerate() {
            if i > 0 {
                self.push_static(", ");
            }
            if rf.renamed {
                self.push_sym(rf.field);
                self.push_static(": ");
                match rf.target {
                    BindTarget::Name(sym) => {
                        if !whole_exposed && rf.exposed {
                            self.push_char('.');
                        }
                        self.push_sym(sym);
                    }
                    BindTarget::Wild => self.push_char('_'),
                }
            } else {
                if !whole_exposed && rf.exposed {
                    self.push_char('.');
                }
                self.push_sym(rf.field);
            }
        }
        self.push_static(" }");
    }

    pub(super) fn push_stmt_initial_aware(
        &mut self,
        id: StmtId,
        target: &InitTarget,
        value: ExprId,
        carry_forward: bool,
    ) {
        let meta = self.arena.stmt_dot_meta(id);
        self.push_static("initial ");
        match target {
            InitTarget::Typed { name, ty } => {
                if meta.is_some_and(|m| m.target_exposed(0)) {
                    self.push_char('.');
                }
                self.push_sym(*name);
                self.push_static(": ");
                self.push_ty(*ty, TPREC_BOUNDS);
            }
            InitTarget::Names(names) => {
                for (i, &name) in names.iter().enumerate() {
                    if i > 0 {
                        self.push_static(", ");
                    }
                    if meta.is_some_and(|m| m.target_exposed(i)) {
                        self.push_char('.');
                    }
                    self.push_sym(name);
                }
            }
            InitTarget::FrameBoundary {
                loop_name,
                facet,
                keys,
                field,
            } => {
                self.push_sym(*loop_name);
                self.push_static("::");
                self.push_sym(*facet);
                self.push_index_keys_pub(keys);
                self.push_char('.');
                self.push_sym(*field);
            }
            InitTarget::Indexed { name, keys } => {
                if meta.is_some_and(|m| m.target_exposed(0)) {
                    self.push_char('.');
                }
                self.push_sym(*name);
                self.push_index_keys_pub(keys);
            }
        }
        self.push_static(" = ");
        self.push_expr(value, PREC_LAMBDA, false);
        if carry_forward {
            self.push_static(" with carryForward");
        }
        self.push_char(';');
    }

    pub(super) fn push_stmt_push_aware(&mut self, id: StmtId, target: &PushTarget, value: ExprId) {
        if let Some((ack, exposed)) = self.arena.stmt_ack_target(id) {
            if exposed {
                self.push_char('.');
            }
            self.push_sym(ack);
            self.push_static(" = ");
        }
        self.push_push_inner(target, value);
    }

    pub(super) fn push_decl_push_aware(&mut self, id: DeclId, target: &PushTarget, value: ExprId) {
        if let Some((ack, exposed)) = self.arena.decl_ack_target(id) {
            if exposed {
                self.push_char('.');
            }
            self.push_sym(ack);
            self.push_static(" = ");
        }
        self.push_push_inner(target, value);
    }

    pub(super) fn push_stmt_indexed_aware(
        &mut self,
        id: StmtId,
        name: SymId,
        keys: &[IndexKey],
        value: ExprId,
        boundaries: &[BoundaryItem],
    ) {
        if self.arena.stmt_target_exposed(id, 0) {
            self.push_char('.');
        }
        self.push_indexed_def(false, name, keys, value, boundaries);
    }

    pub(super) fn push_decl_indexed_aware(
        &mut self,
        id: DeclId,
        local: bool,
        name: SymId,
        keys: &[IndexKey],
        value: ExprId,
        boundaries: &[BoundaryItem],
    ) {
        let exposed = self
            .arena
            .decl_dot_meta(id)
            .is_some_and(|m| m.target_exposed(0));
        if exposed {
            self.push_char('.');
            self.push_indexed_def(false, name, keys, value, boundaries);
        } else {
            let in_block = self.block_decls.contains(id);
            let local = decl_prints_local(self.mode, in_block, local, None);
            self.push_indexed_def(local, name, keys, value, boundaries);
        }
    }
}
