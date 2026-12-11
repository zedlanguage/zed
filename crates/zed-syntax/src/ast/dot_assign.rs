//! Default-local / dot-exposed block syntax metadata and brace-less
//! `if..then..else` style side-tables stored compactly on [`AstArena`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;

use super::{AstArena, BindTarget, Decl, DeclId, ExprId, InitTarget, Stmt, StmtId};

/// Surface syntax polarity mode selected when parsing or formatting Zed source.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum SyntaxMode {
    /// Legacy block polarity (`x = e;` exposed, `local x = e;` hidden).
    #[default]
    Legacy,
    /// Default-local block polarity (`x = e;` local, `.x = e;` exposed,
    /// retired block-level `local`, tuple/record destructuring, and
    /// brace-less `if cond then e1 else e2`).
    DotAssign,
}

/// Surface form of an [`super::Expr::If`] conditional expression.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum IfStyle {
    /// Braced block form: `if cond { ... } else { ... }`.
    #[default]
    Block,
    /// Brace-less expression form: `if cond then expr1 else expr2`.
    ThenElse,
}

/// Single field binder inside a record destructuring binding
/// (`{ a, .b, c: .x, d: _ } = expr;`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecDestructField {
    /// Source record field name being projected.
    pub field: SymId,
    /// Local or wildcard target receiving the projected field value.
    pub target: BindTarget,
    /// `true` iff this bound target is dot-exposed on the enclosing block record.
    pub exposed: bool,
    /// `true` when written with explicit `field: target` syntax (even if names match).
    pub renamed: bool,
    /// Byte span covering this field binder.
    pub span: Span,
}

/// Structural LHS shape for a block or unit binding statement.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum BindDestructShape {
    /// Standard comma-separated or typed binding (`x = e;`, `.a, b = e;`, `.x: T = e;`).
    #[default]
    Plain,
    /// Tuple destructuring (`(a, b) = e;`, `(.a, b) = e;`, `.(a, b) = e;`).
    Tuple {
        /// `true` when written with whole-group leading dot `.(a, b)`.
        whole_exposed: bool,
    },
    /// Record destructuring (`{ a, b } = e;`, `{ .a, b } = e;`, `.{ a, b } = e;`).
    Record {
        /// `true` when written with whole-group leading dot `.{ a, b }`.
        whole_exposed: bool,
        /// Field projection specifications in source order.
        fields: Vec<RecDestructField>,
    },
}

/// Per-statement or per-declaration dot-exposure, destructuring, and ack-push metadata.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DotBindMeta {
    /// Per-target exposure flags aligned with `targets` (or `InitTarget::Names`,
    /// or 1-element `[exposed]` for typed/indexed `initial`, `IndexedDef`, and `AckPush`).
    pub exposed_targets: Vec<bool>,
    /// LHS destructuring shape (`Plain`, `Tuple`, or `Record`).
    pub destruct: BindDestructShape,
    /// Optional acknowledgment binder `(name, exposed)` for `AckPush` (`[.]ack = port <- msg;`).
    pub ack_target: Option<(SymId, bool)>,
}

impl DotBindMeta {
    /// Creates plain-binding metadata from per-target exposure flags.
    #[must_use]
    pub fn plain(exposed_targets: Vec<bool>) -> Self {
        Self {
            exposed_targets,
            destruct: BindDestructShape::Plain,
            ack_target: None,
        }
    }

    /// Creates single-target metadata (typed binding, indexed def, typed/indexed `initial`).
    #[must_use]
    pub fn single(exposed: bool) -> Self {
        Self::plain(vec![exposed])
    }

    /// Creates tuple-destructuring metadata.
    #[must_use]
    pub fn tuple(whole_exposed: bool, exposed_targets: Vec<bool>) -> Self {
        Self {
            exposed_targets,
            destruct: BindDestructShape::Tuple { whole_exposed },
            ack_target: None,
        }
    }

    /// Creates record-destructuring metadata.
    #[must_use]
    pub fn record(
        whole_exposed: bool,
        fields: Vec<RecDestructField>,
        exposed_targets: Vec<bool>,
    ) -> Self {
        Self {
            exposed_targets,
            destruct: BindDestructShape::Record {
                whole_exposed,
                fields,
            },
            ack_target: None,
        }
    }

    /// Creates ack-push metadata (`ack = port <- msg;` or `.ack = port <- msg;`).
    #[must_use]
    pub fn ack(name: SymId, exposed: bool) -> Self {
        Self {
            exposed_targets: vec![exposed],
            destruct: BindDestructShape::Plain,
            ack_target: Some((name, exposed)),
        }
    }

    /// Returns `true` iff at least one target in this binding is dot-exposed.
    #[must_use]
    pub fn any_exposed(&self) -> bool {
        self.exposed_targets.iter().any(|&b| b)
            || self.ack_target.is_some_and(|(_, exposed)| exposed)
    }

    /// Returns `true` iff target at `idx` is dot-exposed.
    #[must_use]
    pub fn target_exposed(&self, idx: usize) -> bool {
        self.exposed_targets.get(idx).copied().unwrap_or(false)
    }
}

/// Compact side-tables owned by [`AstArena`] for dot-assign metadata and `IfStyle`.
#[derive(Clone, Debug, Default)]
pub(super) struct DotAssignTables {
    syntax_mode: SyntaxMode,
    legacy_prelude_start: Option<u32>,
    if_styles: Vec<(ExprId, IfStyle)>,
    stmt_dot_meta: Vec<(StmtId, DotBindMeta)>,
    decl_dot_meta: Vec<(DeclId, DotBindMeta)>,
}

impl DotAssignTables {
    pub(super) const fn new() -> Self {
        Self {
            syntax_mode: SyntaxMode::Legacy,
            legacy_prelude_start: None,
            if_styles: Vec::new(),
            stmt_dot_meta: Vec::new(),
            decl_dot_meta: Vec::new(),
        }
    }
}

impl AstArena {
    /// Returns the [`SyntaxMode`] under which this arena was parsed.
    #[must_use]
    pub const fn syntax_mode(&self) -> SyntaxMode {
        self.dot_assign.syntax_mode
    }

    /// Start of the legacy suffix supplied by the prelude linker, if present.
    #[must_use]
    pub const fn linked_prelude_start(&self) -> Option<u32> {
        self.dot_assign.legacy_prelude_start
    }

    pub(crate) const fn set_linked_prelude_start(&mut self, start: Option<u32>) {
        self.dot_assign.legacy_prelude_start = start;
    }

    /// Records the [`SyntaxMode`] under which this arena was parsed.
    pub const fn set_syntax_mode(&mut self, mode: SyntaxMode) {
        self.dot_assign.syntax_mode = mode;
    }

    /// Records the surface [`IfStyle`] (`Block` vs `ThenElse`) for an [`super::Expr::If`] node.
    pub fn set_if_style(&mut self, id: ExprId, style: IfStyle) {
        if style == IfStyle::Block {
            return;
        }
        match self.dot_assign.if_styles.binary_search_by_key(&id, |e| e.0) {
            Ok(idx) => self.dot_assign.if_styles[idx].1 = style,
            Err(idx) => self.dot_assign.if_styles.insert(idx, (id, style)),
        }
    }

    /// Returns the surface [`IfStyle`] of `id` (defaulting to [`IfStyle::Block`]).
    #[must_use]
    pub fn if_style(&self, id: ExprId) -> IfStyle {
        self.dot_assign
            .if_styles
            .binary_search_by_key(&id, |e| e.0)
            .ok()
            .and_then(|idx| self.dot_assign.if_styles.get(idx))
            .map_or(IfStyle::Block, |e| e.1)
    }

    /// Attaches [`DotBindMeta`] to a block statement `id`.
    pub fn set_stmt_dot_meta(&mut self, id: StmtId, meta: DotBindMeta) {
        match self
            .dot_assign
            .stmt_dot_meta
            .binary_search_by_key(&id, |e| e.0)
        {
            Ok(idx) => self.dot_assign.stmt_dot_meta[idx].1 = meta,
            Err(idx) => self.dot_assign.stmt_dot_meta.insert(idx, (id, meta)),
        }
    }

    /// Returns [`DotBindMeta`] attached to block statement `id`, if any.
    #[must_use]
    pub fn stmt_dot_meta(&self, id: StmtId) -> Option<&DotBindMeta> {
        self.dot_assign
            .stmt_dot_meta
            .binary_search_by_key(&id, |e| e.0)
            .ok()
            .and_then(|idx| self.dot_assign.stmt_dot_meta.get(idx))
            .map(|e| &e.1)
    }

    /// Attaches [`DotBindMeta`] to a declaration `id` (destructuring or ack-push).
    pub fn set_decl_dot_meta(&mut self, id: DeclId, meta: DotBindMeta) {
        match self
            .dot_assign
            .decl_dot_meta
            .binary_search_by_key(&id, |e| e.0)
        {
            Ok(idx) => self.dot_assign.decl_dot_meta[idx].1 = meta,
            Err(idx) => self.dot_assign.decl_dot_meta.insert(idx, (id, meta)),
        }
    }

    /// Returns [`DotBindMeta`] attached to declaration `id`, if any.
    #[must_use]
    pub fn decl_dot_meta(&self, id: DeclId) -> Option<&DotBindMeta> {
        self.dot_assign
            .decl_dot_meta
            .binary_search_by_key(&id, |e| e.0)
            .ok()
            .and_then(|idx| self.dot_assign.decl_dot_meta.get(idx))
            .map(|e| &e.1)
    }

    /// Returns `true` iff block statement `id` exposes at least one field via leading `.`.
    #[must_use]
    pub fn is_stmt_exposed(&self, id: StmtId) -> bool {
        self.stmt_dot_meta(id).is_some_and(DotBindMeta::any_exposed)
    }

    /// Returns `true` iff target `idx` of block statement `id` is dot-exposed.
    #[must_use]
    pub fn stmt_target_exposed(&self, id: StmtId, idx: usize) -> bool {
        self.stmt_dot_meta(id)
            .is_some_and(|m| m.target_exposed(idx))
    }

    /// Returns the acknowledgment binder `(name, exposed)` for an `AckPush` statement, if any.
    #[must_use]
    pub fn stmt_ack_target(&self, id: StmtId) -> Option<(SymId, bool)> {
        self.stmt_dot_meta(id).and_then(|m| m.ack_target)
    }

    /// Returns the acknowledgment binder `(name, exposed)` for a top-level `AckPush` decl, if any.
    #[must_use]
    pub fn decl_ack_target(&self, id: DeclId) -> Option<(SymId, bool)> {
        self.decl_dot_meta(id).and_then(|m| m.ack_target)
    }

    /// Collects every dot-exposed [`SymId`] bound by block statement `id` in source order.
    #[must_use]
    pub fn stmt_exposed_names(&self, id: StmtId) -> Vec<SymId> {
        let Some(stmt) = self.stmt(id) else {
            return Vec::new();
        };
        if let Stmt::Decl(mut cur) = *stmt {
            while let Some(Decl::Annotated { decl, .. }) = self.decl(cur) {
                cur = *decl;
            }
            return self.decl_exposed_names(cur);
        }
        let Some(meta) = self.stmt_dot_meta(id) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        match stmt {
            Stmt::Bind { targets, .. } => push_exposed_targets(targets, meta, &mut out),
            Stmt::Initial { target, .. } => match target {
                InitTarget::Typed { name, .. } | InitTarget::Indexed { name, .. } => {
                    if meta.target_exposed(0) {
                        out.push(*name);
                    }
                }
                InitTarget::Names(names) => {
                    for (i, &sym) in names.iter().enumerate() {
                        if meta.target_exposed(i) {
                            out.push(sym);
                        }
                    }
                }
                InitTarget::FrameBoundary { .. } => {}
            },
            Stmt::IndexedDef { name, .. } => {
                if meta.target_exposed(0) {
                    out.push(*name);
                }
            }
            Stmt::Push { .. } => {
                if let Some((name, true)) = meta.ack_target {
                    out.push(name);
                }
            }
            _ => {}
        }
        out
    }

    fn decl_exposed_names(&self, id: DeclId) -> Vec<SymId> {
        let Some(meta) = self.decl_dot_meta(id) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        match self.decl(id) {
            Some(Decl::Bind { targets, .. }) => push_exposed_targets(targets, meta, &mut out),
            Some(Decl::IndexedDef { name, .. }) if meta.target_exposed(0) => out.push(*name),
            Some(Decl::Push { .. }) => {
                if let Some((name, true)) = meta.ack_target {
                    out.push(name);
                }
            }
            _ => {}
        }
        out
    }
}

fn push_exposed_targets(targets: &[BindTarget], meta: &DotBindMeta, out: &mut Vec<SymId>) {
    for (i, t) in targets.iter().enumerate() {
        if let BindTarget::Name(sym) = *t
            && meta.target_exposed(i)
        {
            out.push(sym);
        }
    }
}
