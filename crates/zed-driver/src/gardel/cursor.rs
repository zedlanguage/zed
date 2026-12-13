//! Deterministic structured AST and value traversal [`AstCursor`] / [`ValueCursor`]
//! helpers that expose only public/exported module structure without leaking
//! private `local` bindings or private struct fields.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, InterfaceMember, StructField};
use zed_syntax::{SyntaxMode, format_type, parse_module_with_mode};

pub use super::value_cursor::{ValueCursor, ValuePathStep};
use crate::DriverError;
use crate::agent_json::JsonWriter;

/// One publicly inspectable node inside an [`AstCursor`] arena.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AstCursorNode {
    /// Node category (`"module"`, `"fn"`, `"method"`, `"struct"`, `"field"`, `"param"`, `"interface"`, `"law"`, `"type"`, `"value"`).
    pub kind: &'static str,
    /// Public symbol or label name.
    pub name: String,
    /// Concise canonical type or signature summary (never leaking private bodies).
    pub summary: String,
    /// Byte start offset in source (`0` for root).
    pub span_start: u32,
    /// Byte end offset in source (`0` for root).
    pub span_end: u32,
    /// Parent arena index (`None` at module root).
    pub parent: Option<usize>,
    /// Ordered arena indices of publicly visible child nodes.
    pub children: Vec<usize>,
}

/// Deterministic value-oriented navigation cursor over a module's public AST tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AstCursor {
    nodes: Vec<AstCursorNode>,
    pos: usize,
}

impl AstCursor {
    /// Parses `source` and constructs a public-only [`AstCursor`] (skipping `local`
    /// declarations and `local` struct fields so private internals cannot leak).
    pub fn from_source(source: &str, mode: SyntaxMode) -> Result<Self, DriverError> {
        Self::from_source_with_visibility(source, mode, false)
    }

    /// Parses `source` and builds an [`AstCursor`] with explicit visibility control.
    pub fn from_source_with_visibility(
        source: &str,
        mode: SyntaxMode,
        include_private: bool,
    ) -> Result<Self, DriverError> {
        let mut interner = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), source, &mut interner, mode);
        if !parsed.errors.is_empty() {
            return Err(DriverError::CompileFailed {
                error_count: parsed.errors.len(),
                rendered: format!("cursor parse failed ({} error(s))", parsed.errors.len()),
            });
        }
        let mut builder = CursorBuilder {
            ast: &parsed.arena,
            interner: &interner,
            include_private,
            nodes: vec![AstCursorNode {
                kind: "module",
                name: "root".to_owned(),
                summary: format!("{} bytes", source.len()),
                span_start: 0,
                span_end: u32::try_from(source.len()).unwrap_or(u32::MAX),
                parent: None,
                children: Vec::new(),
            }],
        };
        for &raw_id in &parsed.top_decls {
            let id = unwrap_annotated(builder.ast, raw_id);
            builder.push_decl(id, 0);
        }
        Ok(Self {
            nodes: builder.nodes,
            pos: 0,
        })
    }

    /// Returns the currently focused [`AstCursorNode`].
    #[must_use]
    pub fn current(&self) -> &AstCursorNode {
        &self.nodes[self.pos]
    }

    /// Returns total visible node count in the cursor arena.
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Returns the count of visible children under the current node.
    #[must_use]
    pub fn child_count(&self) -> usize {
        self.nodes[self.pos].children.len()
    }

    /// Returns the visible children of the current node.
    #[must_use]
    pub fn children(&self) -> Vec<&AstCursorNode> {
        self.nodes[self.pos]
            .children
            .iter()
            .filter_map(|&idx| self.nodes.get(idx))
            .collect()
    }

    /// Returns the canonical path of node names from root to the current node.
    #[must_use]
    pub fn path(&self) -> Vec<String> {
        let mut rev = Vec::new();
        let mut cur = Some(self.pos);
        while let Some(idx) = cur
            && let Some(n) = self.nodes.get(idx)
        {
            rev.push(n.name.clone());
            cur = n.parent;
        }
        rev.reverse();
        rev
    }

    /// Returns depth (`0` at module root).
    #[must_use]
    pub fn depth(&self) -> usize {
        self.path().len().saturating_sub(1)
    }

    /// Navigates down to child `idx`.
    #[must_use]
    pub fn enter_child(&self, idx: usize) -> Option<Self> {
        let child = *self.nodes[self.pos].children.get(idx)?;
        Some(Self {
            nodes: self.nodes.clone(),
            pos: child,
        })
    }

    /// Navigates down to the first visible child with `name`.
    #[must_use]
    pub fn enter_named(&self, name: &str) -> Option<Self> {
        let child = self.nodes[self.pos]
            .children
            .iter()
            .copied()
            .find(|&idx| self.nodes.get(idx).is_some_and(|n| n.name == name))?;
        Some(Self {
            nodes: self.nodes.clone(),
            pos: child,
        })
    }

    /// Navigates up to the parent node (`None` at root).
    #[must_use]
    pub fn parent(&self) -> Option<Self> {
        let parent = self.nodes[self.pos].parent?;
        Some(Self {
            nodes: self.nodes.clone(),
            pos: parent,
        })
    }

    /// Navigates to the next sibling under the same parent.
    #[must_use]
    pub fn next_sibling(&self) -> Option<Self> {
        let parent = self.nodes[self.pos].parent?;
        let sibs = &self.nodes[parent].children;
        let idx = sibs.iter().position(|&id| id == self.pos)?;
        let next = *sibs.get(idx + 1)?;
        Some(Self {
            nodes: self.nodes.clone(),
            pos: next,
        })
    }

    /// Navigates to the previous sibling under the same parent.
    #[must_use]
    pub fn prev_sibling(&self) -> Option<Self> {
        let parent = self.nodes[self.pos].parent?;
        let sibs = &self.nodes[parent].children;
        let idx = sibs.iter().position(|&id| id == self.pos)?;
        let prev = *sibs.get(idx.checked_sub(1)?)?;
        Some(Self {
            nodes: self.nodes.clone(),
            pos: prev,
        })
    }

    /// Iterative pre-order search returning canonical paths for all visible nodes of `kind`.
    #[must_use]
    pub fn find_all(&self, kind: &str) -> Vec<Vec<String>> {
        let mut out = Vec::new();
        let mut stack = vec![self.pos];
        while let Some(idx) = stack.pop() {
            if let Some(n) = self.nodes.get(idx) {
                if n.kind == kind {
                    let c = Self {
                        nodes: self.nodes.clone(),
                        pos: idx,
                    };
                    out.push(c.path());
                }
                for &ch in n.children.iter().rev() {
                    stack.push(ch);
                }
            }
        }
        out
    }

    /// Serializes the current node and visible children as deterministic JSON.
    #[must_use]
    pub fn to_json(&self) -> String {
        let cur = self.current();
        let mut w = JsonWriter::with_capacity(256);
        w.begin_obj();
        w.field_str("schema", "zedc.cursor.v1");
        w.field_str("kind", cur.kind);
        w.field_str("name", &cur.name);
        w.field_str("summary", &cur.summary);
        w.field_usize("depth", self.depth());
        w.begin_field_arr("path");
        for seg in self.path() {
            w.str_val(&seg);
        }
        w.end_arr();
        w.begin_field_arr("children");
        for ch in self.children() {
            w.begin_obj();
            w.field_str("kind", ch.kind);
            w.field_str("name", &ch.name);
            w.field_str("summary", &ch.summary);
            w.end_obj();
        }
        w.end_arr();
        w.end_obj();
        w.finish()
    }
}

fn unwrap_annotated(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

struct CursorBuilder<'a> {
    ast: &'a AstArena,
    interner: &'a Interner,
    include_private: bool,
    nodes: Vec<AstCursorNode>,
}

impl CursorBuilder<'_> {
    fn alloc(
        &mut self,
        parent: usize,
        kind: &'static str,
        name: String,
        summary: String,
        sp: (u32, u32),
    ) -> usize {
        let idx = self.nodes.len();
        self.nodes.push(AstCursorNode {
            kind,
            name,
            summary,
            span_start: sp.0,
            span_end: sp.1,
            parent: Some(parent),
            children: Vec::new(),
        });
        self.nodes[parent].children.push(idx);
        idx
    }

    fn opt_ty(&self, ty: Option<zed_syntax::ast::TypeId>, fallback: &str) -> String {
        match ty {
            Some(t) => format_type(self.ast, self.interner, t),
            None => fallback.to_owned(),
        }
    }

    fn push_callable(
        &mut self,
        parent: usize,
        kind: &'static str,
        name: String,
        params: &[zed_syntax::ast::Param],
        ret_ty: Option<zed_syntax::ast::TypeId>,
        sp: (u32, u32),
    ) {
        let ret = self.opt_ty(ret_ty, "()");
        let idx = self.alloc(parent, kind, name, format!("-> {ret}"), sp);
        for p in params {
            let pty = self.opt_ty(p.ty, "_");
            let pn = self.interner.resolve_or_empty(p.name).to_owned();
            self.alloc(idx, "param", pn, pty, (p.span.start.0, p.span.end.0));
        }
    }

    fn push_struct(
        &mut self,
        parent: usize,
        name: zed_intern::SymId,
        fields: &[StructField],
        sp: (u32, u32),
    ) {
        let sn = self.interner.resolve_or_empty(name).to_owned();
        let sidx = self.alloc(parent, "struct", sn, "struct".to_owned(), sp);
        for f in fields {
            if let StructField::Typed {
                name: fnm,
                ty,
                local,
                span: fs,
                ..
            } = f
                && (self.include_private || !*local)
            {
                let n = self.interner.resolve_or_empty(*fnm).to_owned();
                let s = format_type(self.ast, self.interner, *ty);
                self.alloc(sidx, "field", n, s, (fs.start.0, fs.end.0));
            }
        }
    }

    fn push_interface(
        &mut self,
        parent: usize,
        name: zed_intern::SymId,
        members: &[InterfaceMember],
        sp: (u32, u32),
    ) {
        let iname = self.interner.resolve_or_empty(name).to_owned();
        let iidx = self.alloc(parent, "interface", iname, "interface".to_owned(), sp);
        for mem in members {
            match mem {
                InterfaceMember::Field {
                    name: mn,
                    ty,
                    span: ms,
                    ..
                } => {
                    let n = self.interner.resolve_or_empty(*mn).to_owned();
                    let t = format_type(self.ast, self.interner, *ty);
                    self.alloc(iidx, "field", n, t, (ms.start.0, ms.end.0));
                }
                InterfaceMember::Law {
                    name: ln, span: ls, ..
                } => {
                    let n = self.interner.resolve_or_empty(*ln).to_owned();
                    self.alloc(iidx, "law", n, "law".to_owned(), (ls.start.0, ls.end.0));
                }
                InterfaceMember::Import { .. } => {}
            }
        }
    }

    fn push_decl(&mut self, id: DeclId, parent: usize) {
        let sp = self
            .ast
            .decl_span(id)
            .map_or((0, 0), |s| (s.start.0, s.end.0));
        match self.ast.decl(id) {
            Some(Decl::Function {
                name,
                params,
                ret_ty,
                local,
                ..
            }) if self.include_private || !*local => {
                let n = self.interner.resolve_or_empty(*name).to_owned();
                self.push_callable(parent, "fn", n, params, *ret_ty, sp);
            }
            Some(Decl::Method {
                receiver,
                name,
                params,
                ret_ty,
                local,
                ..
            }) if self.include_private || !*local => {
                let qn = format!(
                    "{}.{}",
                    self.interner.resolve_or_empty(*receiver),
                    self.interner.resolve_or_empty(*name)
                );
                self.push_callable(parent, "method", qn, params, *ret_ty, sp);
            }
            Some(Decl::Struct {
                name,
                fields,
                local,
                ..
            }) if self.include_private || !*local => {
                self.push_struct(parent, *name, fields, sp);
            }
            Some(Decl::Interface {
                name,
                members,
                local,
                ..
            }) if self.include_private || !*local => {
                self.push_interface(parent, *name, members, sp);
            }
            Some(Decl::TypeAlias {
                name, ty, local, ..
            }) if self.include_private || !*local => {
                let n = self.interner.resolve_or_empty(*name).to_owned();
                let t = format_type(self.ast, self.interner, *ty);
                self.alloc(parent, "type", n, t, sp);
            }
            Some(Decl::Bind {
                targets, ty, local, ..
            }) if self.include_private || !*local => {
                let summary = self.opt_ty(*ty, "_");
                for t in targets {
                    if let BindTarget::Name(sym) = t {
                        let n = self.interner.resolve_or_empty(*sym).to_owned();
                        self.alloc(parent, "value", n, summary.clone(), sp);
                    }
                }
            }
            _ => {}
        }
    }
}
