//! Deterministic `O(n log n)` `relevant_laws` query engine returning the
//! algebraic, refinement, and security laws active on a named declaration or
//! expression (`zedc query --relevant-laws` / `zedc inspect --relevant-laws`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{
    Annot, AstArena, Decl, DeclId, InterfaceMember, StructField, Type as AstType,
};
use zed_syntax::{SyntaxMode, format_expr_with_mode, parse_module_with_mode};

use super::relevant_laws_scan::{
    add, analyze_annots, analyze_sig, finalize_ports, inspect_type, scan_expr,
};
use crate::DriverError;
use crate::agent_json::JsonWriter;

/// Law category reported by `relevant_laws`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LawCategory {
    /// Algebraic or interface law (commutativity, associativity, idempotence, purity, ...).
    Algebraic,
    /// Domain refinement, totality, bounds, or failure-as-data contract.
    Refinement,
    /// Constant-time, secret taint confinement, capability boundary, or FFI boundary law.
    Security,
}

impl LawCategory {
    /// Canonical lowercase category label.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Algebraic => "algebraic",
            Self::Refinement => "refinement",
            Self::Security => "security",
        }
    }
}

/// One active law applicable to a queried declaration or expression.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct RelevantLaw {
    /// Law category (`Algebraic`, `Refinement`, `Security`).
    pub category: LawCategory,
    /// Stable canonical identifier (e.g. `"algebraic.add_comm"`, `"security.cryptosafe_const_time"`).
    pub id: String,
    /// Human-readable law title.
    pub name: String,
    /// Concise formal statement or invariant.
    pub formula: String,
    /// Origin (`"signature"`, `"body"`, `"annotation:@cryptosafe"`, `"interface:Monoid"`, ...).
    pub source: String,
}

/// Structured output returned by [`query_relevant_laws`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelevantLawsReport {
    /// Source file label.
    pub file: String,
    /// Queried declaration name or expression selector.
    pub target: String,
    /// Resolved target kind (`"fn"`, `"method"`, `"foreign"`, `"struct"`, `"interface"`, `"expr"`).
    pub target_kind: &'static str,
    /// Deterministically sorted deduplicated active laws.
    pub laws: Vec<RelevantLaw>,
}

/// Extracts all algebraic, refinement, and security laws active on `target`
/// (a named declaration, `Type.method`, or expression snippet) inside `source`.
pub fn query_relevant_laws(
    file: &str,
    source: &str,
    target: &str,
    mode: SyntaxMode,
) -> Result<RelevantLawsReport, DriverError> {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), source, &mut interner, mode);
    if !parsed.errors.is_empty() {
        return Err(DriverError::CompileFailed {
            error_count: parsed.errors.len(),
            rendered: format!(
                "parse failed in `{file}` ({} error(s))",
                parsed.errors.len()
            ),
        });
    }
    let ast = &parsed.arena;
    let iface_laws = collect_interface_laws(ast, &parsed.top_decls, &interner, mode);
    let mut laws = BTreeSet::new();
    if let Some((kind, annots, id)) = find_decl(ast, &parsed.top_decls, &interner, target) {
        analyze_decl(ast, id, &annots, &interner, mode, &iface_laws, &mut laws);
        return Ok(RelevantLawsReport {
            file: file.to_owned(),
            target: target.to_owned(),
            target_kind: kind,
            laws: laws.into_iter().collect(),
        });
    }
    let wrapped = format!("__law_probe() = {target};");
    let mut expr_int = Interner::new();
    let ep = parse_module_with_mode(FileId(1), &wrapped, &mut expr_int, mode);
    if ep.errors.is_empty()
        && let Some(&did) = ep.top_decls.first()
        && let Some(Decl::Function { body, .. }) = ep.arena.decl(did)
    {
        let mut ports = BTreeSet::new();
        scan_expr(&ep.arena, *body, &expr_int, &mut ports, &mut laws);
        finalize_ports(&ports, &[], &expr_int, "expr", &mut laws);
        return Ok(RelevantLawsReport {
            file: file.to_owned(),
            target: target.to_owned(),
            target_kind: "expr",
            laws: laws.into_iter().collect(),
        });
    }
    Err(DriverError::Runtime(format!(
        "target `{target}` not found as declaration or valid expression in `{file}`"
    )))
}

fn collect_interface_laws(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
    mode: SyntaxMode,
) -> BTreeMap<String, Vec<(String, String)>> {
    let mut out: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    for &raw_id in top_decls {
        let (_, id) = unwrap_annots(ast, raw_id);
        if let Some(Decl::Interface { name, members, .. }) = ast.decl(id) {
            let entry = out
                .entry(interner.resolve_or_empty(*name).to_owned())
                .or_default();
            for mem in members {
                if let InterfaceMember::Law { name: ln, body, .. } = mem {
                    entry.push((
                        interner.resolve_or_empty(*ln).to_owned(),
                        format_expr_with_mode(ast, interner, *body, mode),
                    ));
                }
            }
        }
    }
    out
}

fn unwrap_annots(ast: &AstArena, mut id: DeclId) -> (Vec<Annot>, DeclId) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(id) {
        annots.extend(a.iter().cloned());
        id = *decl;
    }
    (annots, id)
}

fn find_decl(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
    target: &str,
) -> Option<(&'static str, Vec<Annot>, DeclId)> {
    for &raw_id in top_decls {
        let (annots, id) = unwrap_annots(ast, raw_id);
        match ast.decl(id) {
            Some(Decl::Function { name, .. }) if interner.resolve(*name) == Some(target) => {
                return Some(("fn", annots, id));
            }
            Some(Decl::Method { receiver, name, .. }) => {
                let qn = format!(
                    "{}.{}",
                    interner.resolve_or_empty(*receiver),
                    interner.resolve_or_empty(*name)
                );
                if qn == target || interner.resolve(*name) == Some(target) {
                    return Some(("method", annots, id));
                }
            }
            Some(Decl::Signature { name, .. }) if interner.resolve(*name) == Some(target) => {
                let is_f = annots
                    .iter()
                    .any(|a| interner.resolve(a.name) == Some("foreign"));
                return Some((if is_f { "foreign" } else { "fn" }, annots, id));
            }
            Some(Decl::Struct { name, .. }) if interner.resolve(*name) == Some(target) => {
                return Some(("struct", annots, id));
            }
            Some(Decl::Interface { name, .. }) if interner.resolve(*name) == Some(target) => {
                return Some(("interface", annots, id));
            }
            _ => {}
        }
    }
    None
}

fn analyze_decl(
    ast: &AstArena,
    id: DeclId,
    annots: &[Annot],
    interner: &Interner,
    mode: SyntaxMode,
    iface_laws: &BTreeMap<String, Vec<(String, String)>>,
    out: &mut BTreeSet<RelevantLaw>,
) {
    analyze_annots(annots, interner, out);
    let mut ports = BTreeSet::new();
    match ast.decl(id) {
        Some(
            Decl::Function {
                params,
                ret_ty,
                body,
                ..
            }
            | Decl::Method {
                params,
                ret_ty,
                body,
                ..
            },
        ) => {
            analyze_sig(ast, params, *ret_ty, interner, &mut ports, iface_laws, out);
            scan_expr(ast, *body, interner, &mut ports, out);
            finalize_ports(&ports, annots, interner, "effects", out);
        }
        Some(Decl::Signature { ty, .. }) => {
            if let Some(AstType::Arrow { params, ret, .. }) = ast.ty(*ty) {
                for (i, p) in params.iter().enumerate() {
                    let pname = p.name.map_or_else(
                        || format!("arg{i}"),
                        |s| interner.resolve_or_empty(s).to_owned(),
                    );
                    inspect_type(ast, p.ty, &pname, false, interner, iface_laws, out);
                }
                inspect_type(ast, *ret, "result", true, interner, iface_laws, out);
            }
        }
        Some(Decl::Interface { name, members, .. }) => {
            let iname = interner.resolve_or_empty(*name);
            for mem in members {
                if let InterfaceMember::Law { name: ln, body, .. } = mem {
                    let lname = interner.resolve_or_empty(*ln);
                    add(
                        out,
                        LawCategory::Algebraic,
                        &format!("interface.{iname}.{lname}"),
                        lname,
                        &format_expr_with_mode(ast, interner, *body, mode),
                        &format!("interface:{iname}"),
                    );
                }
            }
        }
        Some(Decl::Struct { fields, .. }) => {
            for f in fields {
                if let StructField::Typed { name, ty, .. } = f {
                    inspect_type(
                        ast,
                        *ty,
                        interner.resolve_or_empty(*name),
                        false,
                        interner,
                        iface_laws,
                        out,
                    );
                }
            }
        }
        _ => {}
    }
}

/// Renders a [`RelevantLawsReport`] as deterministic JSON (`zedc.relevant_laws.v1`) or plain text.
#[must_use]
pub fn render_relevant_laws(rep: &RelevantLawsReport, json: bool) -> String {
    if json {
        let mut w = JsonWriter::with_capacity(384 + rep.laws.len() * 128);
        w.begin_obj();
        w.field_str("schema", "zedc.relevant_laws.v1");
        w.field_str("file", &rep.file);
        w.field_str("target", &rep.target);
        w.field_str("target_kind", rep.target_kind);
        w.field_usize("law_count", rep.laws.len());
        w.begin_field_arr("laws");
        for law in &rep.laws {
            w.begin_obj();
            w.field_str("category", law.category.as_str());
            w.field_str("id", &law.id);
            w.field_str("name", &law.name);
            w.field_str("formula", &law.formula);
            w.field_str("source", &law.source);
            w.end_obj();
        }
        w.end_arr();
        w.end_obj();
        return w.finish();
    }
    let mut out = format!(
        "relevant_laws {} ({} {}): {} active law(s)",
        rep.file,
        rep.target_kind,
        rep.target,
        rep.laws.len()
    );
    for law in &rep.laws {
        let _ = write!(
            out,
            "\n  [{}] {} ({}) — {} [{}]",
            law.category.as_str(),
            law.name,
            law.id,
            law.formula,
            law.source
        );
    }
    out
}
