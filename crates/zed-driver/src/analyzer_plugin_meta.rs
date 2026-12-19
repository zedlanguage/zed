//! Immutable `libzed.meta/v1` compiler IR view schema for `@analyzer` plugins
//! (`docs/TODO.md §10.3`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::{ContentAddress, Digest, Hasher};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_rt::PortCaps;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_zir::{FuncId, NodeKind, ZirModule, alpha_hash_module_with_funcs};

use crate::analyzer_plugin::{AnalyzerError, AnalyzerOutput, AnalyzerSandboxConfig, RepairEdit};
use crate::pipeline::CompiledUnit;

/// Canonical version identifier for the immutable `libzed.meta` IR view schema.
pub const LIBZED_META_SCHEMA_VERSION: &str = "libzed.meta/v1";

/// Domain separator for `libzed.meta/v1` unit interface digests.
pub const META_VIEW_DOMAIN: &str = "zed.meta.ir_view.v1";

/// Read-only declaration category in [`MetaIrView`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MetaDeclKind {
    /// Function declaration.
    Function,
    /// Method declaration.
    Method,
    /// Struct declaration (including `struct ... grammar`).
    Struct,
    /// Type alias or union declaration.
    TypeAlias,
    /// Interface declaration.
    Interface,
    /// Algebraic law declaration.
    Law,
    /// Proof declaration.
    Proof,
    /// Import declaration.
    Import,
    /// Top-level binding or indexed definition.
    Binding,
    /// Other declaration form.
    Other,
}

/// Immutable AST declaration view exposed via `libzed.meta/v1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MetaDeclView {
    /// Declaration name (`"<anon>"` for unnamed items).
    pub name: String,
    /// Normalized declaration kind.
    pub kind: MetaDeclKind,
    /// Source span in the unit's file.
    pub span: Span,
    /// Attached `@...` annotation names in source order.
    pub annotations: Vec<String>,
    /// Whether this declaration is marked `local`.
    pub is_local: bool,
    /// Whether `@foreign` is attached to this declaration.
    pub is_foreign: bool,
}

/// Immutable `ScopeGraph` entry exposed via `libzed.meta/v1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MetaScopeEntry {
    /// Resolved symbol name.
    pub name: String,
    /// Stable resolver definition ID.
    pub def_id: DefId,
    /// Source span of the definition site.
    pub span: Span,
    /// Whether declared at unit top level.
    pub is_top: bool,
}

/// Immutable typed ZIR + `EdgeFact` domain summary for one function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MetaZirFuncView {
    /// Function identifier inside the ZIR module.
    pub func_id: FuncId,
    /// Function name.
    pub name: String,
    /// Number of RVSDG nodes reachable in this function's body region.
    pub node_count: usize,
    /// Number of `EdgeFact` entries on values in this module.
    pub edge_fact_count: usize,
    /// Whether this function's body contains a `Theta` loop region.
    pub has_theta_loop: bool,
    /// Number of structured `Gamma` branch regions in this function's body.
    pub gamma_count: usize,
    /// Declared capability surface (`PortCaps::default()` for pure functions).
    pub port_caps: PortCaps,
    /// Whether `@cryptosafe` is attached to the function declaration.
    pub is_cryptosafe: bool,
    /// Alpha-invariant BLAKE3 digest of this ZIR function.
    pub zir_digest: Digest,
}

/// Versioned immutable compiler IR snapshot (`libzed.meta/v1`) passed to `@analyzer` plugins.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MetaIrView {
    /// Schema version string (`"libzed.meta/v1"`).
    pub schema_version: &'static str,
    /// Primary file handle inside the compiled unit.
    pub file_id: FileId,
    /// Exact byte length of the unit's primary source buffer.
    pub source_len: usize,
    /// Content-addressed BLAKE3 digest of the unit's immutable IR view.
    pub unit_interface_hash: Digest,
    /// Read-only AST declarations in source order.
    pub decls: Vec<MetaDeclView>,
    /// Read-only resolved scope entries.
    pub scope_entries: Vec<MetaScopeEntry>,
    /// Read-only ZIR function & `EdgeFact` summaries.
    pub zir_funcs: Vec<MetaZirFuncView>,
}

/// Builds the versioned immutable `libzed.meta/v1` IR view from a [`CompiledUnit`] in `O(N)`.
#[must_use]
pub fn build_meta_ir_view(unit: &CompiledUnit) -> MetaIrView {
    let source_len = unit.sources.get(unit.file_id).map_or(0, |f| f.text().len());
    let decls = extract_meta_decls(
        unit.file_id,
        &unit.staged.parsed.arena,
        &unit.staged.parsed.top_decls,
        &unit.interner,
    );
    let mut crypto_fns: BTreeMap<&str, bool> = BTreeMap::new();
    for d in &decls {
        if d.annotations.iter().any(|a| a == "cryptosafe") {
            crypto_fns.insert(d.name.as_str(), true);
        }
    }
    let scope_entries = extract_meta_scopes(&unit.staged.resolved, &unit.interner);
    let zir_mod = match unit.residual() {
        Some(r) => Some(&r.residual_module),
        None => unit.elaborated().map(|e| &e.module),
    };
    let zir_funcs = match zir_mod {
        Some(m) => extract_meta_zir_funcs(m, &unit.interner, &crypto_fns),
        None => Vec::new(),
    };
    let unit_interface_hash = compute_meta_view_hash(&decls, &scope_entries, &zir_funcs);
    MetaIrView {
        schema_version: LIBZED_META_SCHEMA_VERSION,
        file_id: unit.file_id,
        source_len,
        unit_interface_hash,
        decls,
        scope_entries,
        zir_funcs,
    }
}

fn sym_str(interner: &Interner, sym: zed_intern::SymId) -> String {
    interner.resolve(sym).unwrap_or("<unknown>").to_owned()
}

fn extract_meta_decls(
    file_id: FileId,
    arena: &AstArena,
    decl_ids: &[DeclId],
    interner: &Interner,
) -> Vec<MetaDeclView> {
    let mut out = Vec::with_capacity(decl_ids.len());
    for &id in decl_ids {
        let mut annots = Vec::new();
        let mut cur = id;
        while let Some(Decl::Annotated { annots: a, decl }) = arena.decl(cur) {
            for item in a {
                annots.push(sym_str(interner, item.name));
            }
            cur = *decl;
        }
        let span = arena
            .decl_span(cur)
            .unwrap_or_else(|| Span::new(file_id, BytePos(0), BytePos(0)));
        let (name, kind, is_local) = match arena.decl(cur) {
            Some(d) => classify_decl(d, interner),
            None => ("<missing>".to_owned(), MetaDeclKind::Other, false),
        };
        let is_foreign = annots.iter().any(|a| a == "foreign");
        out.push(MetaDeclView {
            name,
            kind,
            span,
            annotations: annots,
            is_local,
            is_foreign,
        });
    }
    out
}

fn classify_decl(decl: &Decl, interner: &Interner) -> (String, MetaDeclKind, bool) {
    match decl {
        Decl::Function { local, name, .. } => {
            (sym_str(interner, *name), MetaDeclKind::Function, *local)
        }
        Decl::Method { local, name, .. } => {
            (sym_str(interner, *name), MetaDeclKind::Method, *local)
        }
        Decl::Struct { local, name, .. } => {
            (sym_str(interner, *name), MetaDeclKind::Struct, *local)
        }
        Decl::TypeAlias { local, name, .. } => {
            (sym_str(interner, *name), MetaDeclKind::TypeAlias, *local)
        }
        Decl::Interface { local, name, .. } => {
            (sym_str(interner, *name), MetaDeclKind::Interface, *local)
        }
        Decl::Law { local, name, .. } => (sym_str(interner, *name), MetaDeclKind::Law, *local),
        Decl::Proof { local, name, .. } => {
            let label = match name {
                Some(s) => sym_str(interner, *s),
                None => "<proof>".to_owned(),
            };
            (label, MetaDeclKind::Proof, *local)
        }
        Decl::Import { path, .. } => {
            let mut parts = Vec::with_capacity(path.len());
            for s in path {
                parts.push(interner.resolve(*s).unwrap_or("<unknown>"));
            }
            (parts.join("."), MetaDeclKind::Import, false)
        }
        Decl::Bind { local, .. } | Decl::IndexedDef { local, .. } => {
            ("<bind>".to_owned(), MetaDeclKind::Binding, *local)
        }
        _ => ("<other>".to_owned(), MetaDeclKind::Other, false),
    }
}

fn extract_meta_scopes(
    resolved: &zed_resolve::ResolvedUnit,
    interner: &Interner,
) -> Vec<MetaScopeEntry> {
    resolved
        .defs
        .iter_enumerated()
        .map(|(def_id, info)| MetaScopeEntry {
            name: sym_str(interner, info.name),
            def_id,
            span: info.span,
            is_top: info.is_top,
        })
        .collect()
}

fn extract_meta_zir_funcs(
    module: &ZirModule,
    interner: &Interner,
    crypto_fns: &BTreeMap<&str, bool>,
) -> Vec<MetaZirFuncView> {
    let func_hashes = alpha_hash_module_with_funcs(module, interner)
        .ok()
        .map(|(_, m)| m);
    let edge_fact_count = module.edge_facts.len();
    let mut out = Vec::with_capacity(module.funcs.len());
    for (func_id, fdef) in module.funcs.iter_enumerated() {
        let name = sym_str(interner, fdef.name);
        if module.regions.get(fdef.body).is_none() {
            continue;
        }
        let mut has_theta_loop = false;
        let mut gamma_count = 0usize;
        let mut node_count = 0usize;
        let mut stack = vec![fdef.body];
        while let Some(rid) = stack.pop() {
            let Some(region) = module.regions.get(rid) else {
                continue;
            };
            node_count += region.nodes.len();
            for &nid in &region.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    match &node.kind {
                        NodeKind::Theta { body, .. } => {
                            has_theta_loop = true;
                            stack.push(*body);
                        }
                        NodeKind::Gamma { branches, .. } => {
                            gamma_count += 1;
                            stack
                                .extend_from_slice(module.gamma_branches(*branches).unwrap_or(&[]));
                        }
                        _ => {}
                    }
                }
            }
        }
        let zir_digest = func_hashes
            .as_ref()
            .and_then(|m| m.get(func_id).copied())
            .unwrap_or(ContentAddress::ZERO);
        let is_cryptosafe = crypto_fns.contains_key(name.as_str());
        out.push(MetaZirFuncView {
            func_id,
            name,
            node_count,
            edge_fact_count,
            has_theta_loop,
            gamma_count,
            port_caps: PortCaps::default(),
            is_cryptosafe,
            zir_digest,
        });
    }
    out
}

fn compute_meta_view_hash(
    decls: &[MetaDeclView],
    scopes: &[MetaScopeEntry],
    funcs: &[MetaZirFuncView],
) -> Digest {
    let mut h = Hasher::with_domain(META_VIEW_DOMAIN);
    h.write_str(LIBZED_META_SCHEMA_VERSION);
    h.write_u64(decls.len() as u64);
    for d in decls {
        h.write_str(&d.name);
        h.write_u64(d.kind as u64);
        h.write_u64(d.annotations.len() as u64);
        for a in &d.annotations {
            h.write_str(a);
        }
    }
    h.write_u64(scopes.len() as u64);
    h.write_u64(funcs.len() as u64);
    for f in funcs {
        h.write_str(&f.name);
        h.write_u64(f.node_count as u64);
        h.write_digest(f.zir_digest);
    }
    h.finish()
}

pub(crate) fn validate_analyzer_output(
    analyzer: &str,
    view: &MetaIrView,
    cfg: AnalyzerSandboxConfig,
    output: &AnalyzerOutput,
) -> Result<(), AnalyzerError> {
    if output.diagnostics.len() > cfg.max_diagnostics {
        return Err(AnalyzerError::OutputLimitExceeded {
            analyzer: analyzer.to_owned(),
            kind: "diagnostics",
            actual: output.diagnostics.len(),
            limit: cfg.max_diagnostics,
        });
    }
    if output.certificates.len() > cfg.max_certificates {
        return Err(AnalyzerError::OutputLimitExceeded {
            analyzer: analyzer.to_owned(),
            kind: "certificates",
            actual: output.certificates.len(),
            limit: cfg.max_certificates,
        });
    }
    for diag in &output.diagnostics {
        for rep in &diag.repairs {
            validate_repair_edits(analyzer, view.source_len, &rep.edits)?;
        }
    }
    Ok(())
}

fn validate_repair_edits(
    analyzer: &str,
    source_len: usize,
    edits: &[RepairEdit],
) -> Result<(), AnalyzerError> {
    let mut spans: Vec<(u32, u32)> = Vec::with_capacity(edits.len());
    for edit in edits {
        let s = edit.span.start.0;
        let e = edit.span.end.0;
        if s > e || (e as usize) > source_len {
            return Err(AnalyzerError::InvalidRepairSpan {
                analyzer: analyzer.to_owned(),
                detail: format!("span {s}..{e} out of bounds for source_len={source_len}"),
            });
        }
        spans.push((s, e));
    }
    spans.sort_unstable();
    for pair in spans.windows(2) {
        if pair[0].1 > pair[1].0 {
            return Err(AnalyzerError::InvalidRepairSpan {
                analyzer: analyzer.to_owned(),
                detail: format!(
                    "overlapping edits {}..{} and {}..{}",
                    pair[0].0, pair[0].1, pair[1].0, pair[1].1
                ),
            });
        }
    }
    Ok(())
}
