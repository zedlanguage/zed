//! Per-module `ZedDoc` declaration and module-comment extractor (`R9-04c`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::FileId;
use zed_syntax::ast::{AstArena, Decl, DeclId, ImportKind, Param, TypeId};
use zed_syntax::{format_type, parse_module_with_mode};

use super::DocSiteConfig;
use super::extract_sig::{
    SigFmtCtx, collect_failure_atoms, compute_line_starts, extract_interface_members,
    extract_module_doc_lines, extract_preceding_doc_lines, extract_struct_fields,
    extract_type_param_names, format_fn_sig, format_nominal_sig, line_index_for_byte,
};
use super::parse_doc::{ParsedDoc, merge_inline_field_docs, parse_zed_doc};
use super::trust_box::{
    DocTrustBoundary, aggregate_module_trust_boundary, extract_item_trust_boundary,
    index_module_foreigns,
};
use crate::DriverError;

/// Kind of documented Zed declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DocItemKind {
    /// Free function (`f(x: int) -> int`).
    Function,
    /// Method (`Type.m(x: int) -> int`).
    Method,
    /// Struct declaration (`struct S { ... }`).
    Struct,
    /// Interface declaration (`interface I { ... }`).
    Interface,
    /// Type alias (`type T = ...`).
    TypeAlias,
}

impl DocItemKind {
    /// Short lowercase display keyword matching `zedc doc` output contracts.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Function => "fn",
            Self::Method => "method",
            Self::Struct => "struct",
            Self::Interface => "interface",
            Self::TypeAlias => "type",
        }
    }
}

/// Extracted struct or interface field metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocField {
    /// Field name.
    pub name: String,
    /// Canonical formatted field type.
    pub ty: String,
    /// Optional canonical formatted default value.
    pub default: Option<String>,
    /// Whether marked `local`.
    pub is_local: bool,
    /// Inline `///` doc lines attached directly to this field.
    pub doc_lines: Vec<String>,
}

/// Extracted algebraic `law` member inside an `interface`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocLaw {
    /// Law name.
    pub name: String,
    /// Canonical signature `law name(params) = body`.
    pub signature: String,
    /// Inline `///` doc lines attached directly to this law.
    pub doc_lines: Vec<String>,
    /// Parsed doc for this law.
    pub doc: ParsedDoc,
}

/// Extracted `import` statement recorded for cross-link resolution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocImport {
    /// Dotted imported module path (`["geo", "point"]`).
    pub path: Vec<String>,
    /// Optional `as alias` name for whole-unit imports.
    pub alias: Option<String>,
    /// Selectively imported item names for `import a.b.{x, y}`.
    pub selective: Vec<String>,
}

/// One documented top-level declaration inside a [`DocModule`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocItem {
    /// Declaration kind.
    pub kind: DocItemKind,
    /// Short name (`dist` for `Point.dist`).
    pub name: String,
    /// Receiver type name for methods (`Some("Point")`).
    pub receiver: Option<String>,
    /// Qualified within-module name (`Point.dist` for methods, else `name`).
    pub qualified_name: String,
    /// Whether declared `local`.
    pub is_local: bool,
    /// Canonical Zed declaration header signature.
    pub signature: String,
    /// Declared parameter names (functions & methods).
    pub params: Vec<String>,
    /// Declared type parameter names (structs, interfaces, type aliases).
    pub type_params: Vec<String>,
    /// Declared fields (structs & interfaces).
    pub fields: Vec<DocField>,
    /// Declared interface laws.
    pub laws: Vec<DocLaw>,
    /// Failure atoms occurring in the return type (`#outOfBounds`, ...).
    pub failure_atoms: Vec<String>,
    /// Computed Trust-Boundary Summary Box metadata for this declaration.
    pub trust_boundary: DocTrustBoundary,
    /// 1-based source line number.
    pub line: usize,
    /// Raw doc lines with `///` stripped.
    pub raw_doc_lines: Vec<String>,
    /// Parsed structured `ZedDoc`.
    pub doc: ParsedDoc,
}

/// One extracted `.zed` module ready for linking, verification, or HTML rendering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocModule {
    /// Package name (from enclosing `zed.manifest` or root directory).
    pub pkg: String,
    /// Canonical dotted module path (`linalg.vec` or file stem).
    pub mod_path: String,
    /// Relative path string for display and deterministic ordering.
    pub rel_path: String,
    /// Original UTF-8 source text.
    pub source: String,
    /// Module-level `//!` or top-of-file `///` documentation.
    pub module_doc: ParsedDoc,
    /// Top-level `import` declarations in source order.
    pub imports: Vec<DocImport>,
    /// Documented declarations in source order.
    pub items: Vec<DocItem>,
    /// Aggregated module-level Trust-Boundary Summary Box metadata.
    pub trust_boundary: DocTrustBoundary,
}

/// Parses and extracts structured documentation from a single `.zed` source string.
pub fn extract_doc_module_source(
    pkg: &str,
    mod_path: &str,
    rel_path: &str,
    source: &str,
    config: DocSiteConfig,
) -> Result<DocModule, DriverError> {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), source, &mut interner, config.syntax_mode);
    if !parsed.errors.is_empty() {
        return Err(DriverError::CompileFailed {
            error_count: parsed.errors.len(),
            rendered: format!(
                "parse failed in `{rel_path}` ({} error(s))",
                parsed.errors.len()
            ),
        });
    }
    let lines: Vec<&str> = source.lines().collect();
    let line_starts = compute_line_starts(source);
    let module_doc = parse_zed_doc(&extract_module_doc_lines(&lines));
    let foreign_index = index_module_foreigns(&parsed.arena, &parsed.top_decls, &interner);
    let mut imports = Vec::new();
    let mut items = Vec::new();
    for &raw_id in &parsed.top_decls {
        if has_doc_hidden(&parsed.arena, raw_id, &interner) {
            continue;
        }
        let inner = unwrap_annotated(&parsed.arena, raw_id);
        if let Some(Decl::Import { path, kind, .. }) = parsed.arena.decl(inner) {
            imports.push(extract_import(path, kind, &interner));
            continue;
        }
        if let Some(item) = extract_decl_item(
            &lines,
            &line_starts,
            &parsed.arena,
            (raw_id, inner),
            &foreign_index,
            &interner,
            config,
        ) {
            items.push(item);
        }
    }
    let trust_boundary = aggregate_module_trust_boundary(&items, &foreign_index);
    Ok(DocModule {
        pkg: pkg.to_owned(),
        mod_path: mod_path.to_owned(),
        rel_path: rel_path.to_owned(),
        source: source.to_owned(),
        module_doc,
        imports,
        items,
        trust_boundary,
    })
}

fn extract_import(path: &[SymId], kind: &ImportKind, interner: &Interner) -> DocImport {
    let segs: Vec<String> = path
        .iter()
        .map(|s| interner.resolve_or_empty(*s).to_owned())
        .collect();
    match kind {
        ImportKind::Unit { alias } => DocImport {
            path: segs,
            alias: alias.map(|a| interner.resolve_or_empty(a).to_owned()),
            selective: Vec::new(),
        },
        ImportKind::Selective { names } => DocImport {
            path: segs,
            alias: None,
            selective: names
                .iter()
                .map(|n| interner.resolve_or_empty(*n).to_owned())
                .collect(),
        },
    }
}

struct DeclParts {
    kind: DocItemKind,
    name: String,
    receiver: Option<String>,
    is_local: bool,
    signature: String,
    params: Vec<String>,
    type_params: Vec<String>,
    fields: Vec<DocField>,
    laws: Vec<DocLaw>,
    failure_atoms: Vec<String>,
}

struct NominalBody {
    fields: Vec<DocField>,
    laws: Vec<DocLaw>,
    rhs_ty: Option<TypeId>,
}

fn build_callable_parts(
    kind: DocItemKind,
    local: bool,
    receiver: Option<SymId>,
    name: SymId,
    params: &[Param],
    ret_ty: Option<TypeId>,
    ctx: SigFmtCtx<'_>,
) -> DeclParts {
    let recv = receiver.map(|r| ctx.interner.resolve_or_empty(r).to_owned());
    let n = ctx.interner.resolve_or_empty(name).to_owned();
    let sig = format_fn_sig(local, recv.as_deref(), &n, params, ret_ty, ctx);
    DeclParts {
        kind,
        name: n,
        receiver: recv,
        is_local: local,
        signature: sig,
        params: params
            .iter()
            .map(|p| ctx.interner.resolve_or_empty(p.name).to_owned())
            .collect(),
        type_params: Vec::new(),
        fields: Vec::new(),
        laws: Vec::new(),
        failure_atoms: collect_failure_atoms(ret_ty, ctx.ast, ctx.interner),
    }
}

fn build_nominal_parts(
    kind: DocItemKind,
    kw: &str,
    local: bool,
    name: SymId,
    type_params: &[zed_syntax::ast::TypeParamDecl],
    body: NominalBody,
    ctx: SigFmtCtx<'_>,
) -> DeclParts {
    let n = ctx.interner.resolve_or_empty(name).to_owned();
    let head = format_nominal_sig(local, kw, &n, type_params, ctx.interner);
    let signature = match body.rhs_ty {
        Some(tid) => format!("{head} = {}", format_type(ctx.ast, ctx.interner, tid)),
        None => head,
    };
    DeclParts {
        kind,
        name: n,
        receiver: None,
        is_local: local,
        signature,
        params: Vec::new(),
        type_params: extract_type_param_names(type_params, ctx.interner),
        fields: body.fields,
        laws: body.laws,
        failure_atoms: collect_failure_atoms(body.rhs_ty, ctx.ast, ctx.interner),
    }
}

fn classify_decl_parts(
    lines: &[&str],
    line_starts: &[usize],
    ast: &AstArena,
    decl: &Decl,
    interner: &Interner,
    config: DocSiteConfig,
) -> Option<DeclParts> {
    let ctx = SigFmtCtx {
        ast,
        interner,
        mode: config.syntax_mode,
        document_private: config.document_private,
    };
    match decl {
        Decl::Function {
            local,
            name,
            params,
            ret_ty,
            ..
        } => Some(build_callable_parts(
            DocItemKind::Function,
            *local,
            None,
            *name,
            params,
            *ret_ty,
            ctx,
        )),
        Decl::Method {
            local,
            receiver,
            name,
            params,
            ret_ty,
            ..
        } => Some(build_callable_parts(
            DocItemKind::Method,
            *local,
            Some(*receiver),
            *name,
            params,
            *ret_ty,
            ctx,
        )),
        _ => classify_nominal_parts(lines, line_starts, decl, ctx),
    }
}

fn classify_nominal_parts(
    lines: &[&str],
    line_starts: &[usize],
    decl: &Decl,
    ctx: SigFmtCtx<'_>,
) -> Option<DeclParts> {
    let (kind, kw, local, name, tps, body) = match decl {
        Decl::Struct {
            local,
            name,
            type_params,
            fields,
        } => (
            DocItemKind::Struct,
            "struct",
            *local,
            *name,
            type_params.as_slice(),
            NominalBody {
                fields: extract_struct_fields(lines, line_starts, fields, ctx),
                laws: Vec::new(),
                rhs_ty: None,
            },
        ),
        Decl::Interface {
            local,
            name,
            type_params,
            members,
        } => {
            let (fields, laws) = extract_interface_members(lines, line_starts, members, ctx);
            (
                DocItemKind::Interface,
                "interface",
                *local,
                *name,
                type_params.as_slice(),
                NominalBody {
                    fields,
                    laws,
                    rhs_ty: None,
                },
            )
        }
        Decl::TypeAlias {
            local,
            name,
            type_params,
            ty,
        } => (
            DocItemKind::TypeAlias,
            "type",
            *local,
            *name,
            type_params.as_slice(),
            NominalBody {
                fields: Vec::new(),
                laws: Vec::new(),
                rhs_ty: Some(*ty),
            },
        ),
        _ => return None,
    };
    Some(build_nominal_parts(kind, kw, local, name, tps, body, ctx))
}

fn extract_decl_item(
    lines: &[&str],
    line_starts: &[usize],
    ast: &AstArena,
    ids: (DeclId, DeclId),
    foreign_index: &FastHashMap<SymId, String>,
    interner: &Interner,
    config: DocSiteConfig,
) -> Option<DocItem> {
    let (raw_id, inner_id) = ids;
    let decl = ast.decl(inner_id)?;
    let p = classify_decl_parts(lines, line_starts, ast, decl, interner, config)?;
    if p.is_local && !config.document_private {
        return None;
    }
    let qualified_name = match &p.receiver {
        Some(r) => format!("{r}.{}", p.name),
        None => p.name.clone(),
    };
    let byte_start = ast.decl_span(raw_id).map_or(0, |sp| sp.start.as_usize());
    let line = line_index_for_byte(line_starts, byte_start) + 1;
    let raw_doc_lines = extract_preceding_doc_lines(line_starts, lines, byte_start);
    let mut doc = parse_zed_doc(&raw_doc_lines);
    merge_inline_field_docs(&mut doc, &p.fields);
    let trust_boundary = extract_item_trust_boundary(
        ast,
        raw_id,
        inner_id,
        &p.failure_atoms,
        foreign_index,
        interner,
    );
    Some(DocItem {
        kind: p.kind,
        name: p.name,
        receiver: p.receiver,
        qualified_name,
        is_local: p.is_local,
        signature: p.signature,
        params: p.params,
        type_params: p.type_params,
        fields: p.fields,
        laws: p.laws,
        failure_atoms: p.failure_atoms,
        trust_boundary,
        line,
        raw_doc_lines,
        doc,
    })
}

fn has_doc_hidden(ast: &AstArena, mut id: DeclId, interner: &Interner) -> bool {
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(id) {
        if annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some("docHidden"))
        {
            return true;
        }
        id = *decl;
    }
    false
}

fn unwrap_annotated(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}
