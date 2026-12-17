//! Default-local / dot-exposed formatting helpers for [`super::Fmt`],
//! [`FormatOptions`], and mode-aware direct AST formatter entry points.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};

use crate::ast::{
    AstArena, BindDestructShape, BindTarget, BoundaryItem, DeclId, DotBindMeta, Expr, ExprId,
    IfStyle, IndexKey, InitTarget, PushTarget, RecDestructField, StmtId, SyntaxMode, TypeId,
};

use super::decl_prints_local;
use super::doc::CANON_LINE_WIDTH;
use super::prec::then_else_arm_needs_parens_of;
use super::{Fmt, PREC_ELSE, PREC_LAMBDA, PREC_OR, TPREC_BOUNDS};

/// Configuration options for canonical formatting.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FormatOptions {
    /// Surface syntax polarity (`Legacy` or `DotAssign`).
    pub mode: SyntaxMode,
    /// Target line width in Unicode scalar columns (defaults to [`CANON_LINE_WIDTH`] = 110).
    pub line_width: usize,
}

impl Default for FormatOptions {
    fn default() -> Self {
        Self::dot_assign()
    }
}

impl FormatOptions {
    /// Legacy-polarity canonical formatting at [`CANON_LINE_WIDTH`] columns.
    #[must_use]
    pub const fn legacy() -> Self {
        Self {
            mode: SyntaxMode::Legacy,
            line_width: CANON_LINE_WIDTH,
        }
    }

    /// Default-local / dot-exposed canonical formatting at [`CANON_LINE_WIDTH`] columns.
    #[must_use]
    pub const fn dot_assign() -> Self {
        Self {
            mode: SyntaxMode::DotAssign,
            line_width: CANON_LINE_WIDTH,
        }
    }

    /// Creates options for `mode` using [`CANON_LINE_WIDTH`] columns.
    #[must_use]
    pub const fn for_mode(mode: SyntaxMode) -> Self {
        Self {
            mode,
            line_width: CANON_LINE_WIDTH,
        }
    }
}

/// Formats a complete module under an explicit [`SyntaxMode`].
#[must_use]
pub fn format_module_with_mode(
    arena: &AstArena,
    interner: &Interner,
    decls: &[DeclId],
    mode: SyntaxMode,
) -> String {
    let mut f = Fmt::new_with_mode(arena, interner, mode);
    for (idx, &decl) in decls.iter().enumerate() {
        if idx > 0
            && !(super::is_import_decl(arena, decls[idx - 1]) && super::is_import_decl(arena, decl))
        {
            f.push_char('\n');
        }
        f.push_decl(decl, 0);
        f.push_char('\n');
    }
    f.work.reverse();
    f.run();
    f.out
}

/// Formats a single expression under an explicit [`SyntaxMode`].
#[must_use]
pub fn format_expr_with_mode(
    arena: &AstArena,
    interner: &Interner,
    id: ExprId,
    mode: SyntaxMode,
) -> String {
    let mut f = Fmt::new_with_mode(arena, interner, mode);
    f.push_expr(id, PREC_LAMBDA, 0, false);
    f.run();
    f.out
}

/// Formats a single statement under an explicit [`SyntaxMode`].
#[must_use]
pub fn format_stmt_with_mode(
    arena: &AstArena,
    interner: &Interner,
    id: StmtId,
    mode: SyntaxMode,
) -> String {
    let mut f = Fmt::new_with_mode(arena, interner, mode);
    f.push_stmt(id, 0);
    f.run();
    f.out
}

/// Returns `true` when named argument `label: val` can be canonically punned to `label:`.
pub(super) fn can_pun_call_arg(
    arena: &AstArena,
    interner: &Interner,
    label: SymId,
    val: ExprId,
) -> bool {
    matches!(
        arena.expr(val),
        Some(Expr::Name(v)) if interner.resolve(label) == interner.resolve(*v)
    )
}

impl Fmt<'_> {
    pub(super) fn expand_if_with_style(
        &mut self,
        id: ExprId,
        cond: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
        ind: usize,
    ) {
        if self.arena.if_style(id) == IfStyle::ThenElse {
            self.push_str("if ");
            self.push_expr(cond, PREC_ELSE, ind, true);
            self.push_str(" then ");
            self.push_then_else_arm(then_branch, else_branch.is_some(), ind);
            if let Some(eb) = else_branch {
                self.push_str(" else ");
                self.push_then_else_arm(eb, false, ind);
            }
            return;
        }
        self.push_str("if ");
        self.push_expr(cond, PREC_ELSE, ind, true);
        self.push_char(' ');
        self.push_expr(then_branch, PREC_LAMBDA, ind, false);
        if let Some(eb) = else_branch {
            self.push_str(" else ");
            self.push_expr(eb, PREC_LAMBDA, ind, false);
        }
    }

    fn push_then_else_arm(&mut self, arm: ExprId, has_following_else: bool, ind: usize) {
        if then_else_arm_needs_parens_of(self.arena, arm, has_following_else) {
            self.push_char('(');
            self.push_expr(arm, PREC_LAMBDA, ind, false);
            self.push_char(')');
        } else {
            self.push_expr(arm, PREC_OR, ind, false);
        }
    }

    pub(super) fn push_stmt_bind_aware(
        &mut self,
        id: StmtId,
        local: bool,
        targets: &[BindTarget],
        ty: Option<TypeId>,
        value: ExprId,
        ind: usize,
    ) {
        if let Some(meta) = self.arena.stmt_dot_meta(id) {
            self.push_dot_bind_lhs(targets, meta);
        } else if self.mode == SyntaxMode::DotAssign {
            let fallback = DotBindMeta::plain(vec![!local; targets.len()]);
            self.push_dot_bind_lhs(targets, &fallback);
        } else {
            if local {
                self.push_str("local ");
            }
            self.push_targets_plain(targets);
        }
        if let Some(t) = ty {
            self.push_str(": ");
            self.push_ty(t, TPREC_BOUNDS);
        }
        self.push_str(" = ");
        self.push_expr(value, PREC_LAMBDA, ind, false);
        self.push_char(';');
    }

    pub(super) fn push_decl_bind_aware(
        &mut self,
        id: DeclId,
        local: bool,
        targets: &[BindTarget],
        ty: Option<TypeId>,
        value: ExprId,
        ind: usize,
    ) {
        let meta = self.arena.decl_dot_meta(id);
        if decl_prints_local(self.mode, self.block_decls.contains(id), local, meta) {
            self.push_str("local ");
        }
        match meta {
            Some(meta) => self.push_dot_bind_lhs(targets, meta),
            None => self.push_targets_plain(targets),
        }
        if let Some(t) = ty {
            self.push_str(": ");
            self.push_ty(t, TPREC_BOUNDS);
        }
        self.push_str(" = ");
        self.push_expr(value, PREC_LAMBDA, ind, false);
        self.push_char(';');
    }

    fn push_targets_plain(&mut self, targets: &[BindTarget]) {
        for (i, t) in targets.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            match *t {
                BindTarget::Name(sym) => self.push_sym(sym),
                BindTarget::Wild => self.push_char('_'),
            }
        }
    }

    fn push_dot_bind_lhs(&mut self, targets: &[BindTarget], meta: &DotBindMeta) {
        match &meta.destruct {
            BindDestructShape::Plain => {
                for (i, t) in targets.iter().enumerate() {
                    if i > 0 {
                        self.push_str(", ");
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
                self.push_str(if *whole_exposed { ".(" } else { "(" });
                for (i, t) in targets.iter().enumerate() {
                    if i > 0 {
                        self.push_str(", ");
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
            } => self.push_rec_destruct_lhs(*whole_exposed, fields),
        }
    }

    fn push_rec_destruct_lhs(&mut self, whole_exposed: bool, fields: &[RecDestructField]) {
        self.push_str(if whole_exposed { ".{ " } else { "{ " });
        for (i, rf) in fields.iter().enumerate() {
            if i > 0 {
                self.push_str(", ");
            }
            if rf.renamed {
                self.push_sym(rf.field);
                self.push_str(": ");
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
        self.push_str(" }");
    }

    pub(super) fn push_stmt_initial_aware(
        &mut self,
        id: StmtId,
        target: &InitTarget,
        value: ExprId,
        carry_forward: bool,
        ind: usize,
    ) {
        let meta = self.arena.stmt_dot_meta(id);
        self.push_str("initial ");
        match target {
            InitTarget::Typed { name, ty } => {
                if meta.is_some_and(|m| m.target_exposed(0)) {
                    self.push_char('.');
                }
                self.push_sym(*name);
                self.push_str(": ");
                self.push_ty(*ty, TPREC_BOUNDS);
            }
            InitTarget::Names(names) => {
                for (i, &name) in names.iter().enumerate() {
                    if i > 0 {
                        self.push_str(", ");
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
                self.push_str("::");
                self.push_sym(*facet);
                self.push_index_keys(keys, ind);
                self.push_char('.');
                self.push_sym(*field);
            }
            InitTarget::Indexed { name, keys } => {
                if meta.is_some_and(|m| m.target_exposed(0)) {
                    self.push_char('.');
                }
                self.push_sym(*name);
                self.push_index_keys(keys, ind);
            }
        }
        self.push_str(" = ");
        self.push_expr(value, PREC_LAMBDA, ind, false);
        if carry_forward {
            self.push_str(" with carryForward");
        }
        self.push_char(';');
    }

    pub(super) fn push_stmt_push_aware(
        &mut self,
        id: StmtId,
        target: &PushTarget,
        value: ExprId,
        ind: usize,
    ) {
        if let Some((ack, exposed)) = self.arena.stmt_ack_target(id) {
            if exposed {
                self.push_char('.');
            }
            self.push_sym(ack);
            self.push_str(" = ");
        }
        self.push_push_inner(target, value, ind);
    }

    pub(super) fn push_decl_push_aware(
        &mut self,
        id: DeclId,
        target: &PushTarget,
        value: ExprId,
        ind: usize,
    ) {
        if let Some((ack, exposed)) = self.arena.decl_ack_target(id) {
            if exposed {
                self.push_char('.');
            }
            self.push_sym(ack);
            self.push_str(" = ");
        }
        self.push_push_inner(target, value, ind);
    }

    pub(super) fn push_stmt_indexed_aware(
        &mut self,
        id: StmtId,
        name: SymId,
        keys: &[IndexKey],
        value: ExprId,
        boundaries: &[BoundaryItem],
        ind: usize,
    ) {
        if self.arena.stmt_target_exposed(id, 0) {
            self.push_char('.');
        }
        self.push_indexed_def(false, name, keys, value, boundaries, ind);
    }

    pub(super) fn push_decl_indexed_aware(&mut self, id: DeclId, ind: usize) {
        let Some(crate::ast::Decl::IndexedDef {
            local,
            name,
            keys,
            value,
            boundaries,
        }) = self.arena.decl(id)
        else {
            return;
        };
        let exposed = self
            .arena
            .decl_dot_meta(id)
            .is_some_and(|m| m.target_exposed(0));
        if exposed {
            self.push_char('.');
            self.push_indexed_def(false, *name, keys, *value, boundaries, ind);
        } else {
            let in_block = self.block_decls.contains(id);
            let local = decl_prints_local(self.mode, in_block, *local, None);
            self.push_indexed_def(local, *name, keys, *value, boundaries, ind);
        }
    }
}
