//! Structured `ZedDoc` format, CommonMark + offline LaTeX-to-MathML renderer,
//! checked cross-link resolver, and whole-codebase static HTML documentation
//! site compiler (`zedc doc`) (`R9-04c`).

#![forbid(unsafe_code)]

mod assets;
mod code_fmt;
mod discover;
mod extract;
mod extract_sig;
mod latex;
mod latex_tables;
mod links;
mod markdown;
mod md_inline;
mod parse_doc;
mod render;
mod render_html;
mod trust_box;
mod verify;

use std::fs;
use std::path::{Path, PathBuf};

use zed_syntax::SyntaxMode;

pub use code_fmt::{format_zed_fence_code, highlight_zed_code};
pub use extract::{
    DocField, DocImport, DocItem, DocItemKind, DocLaw, DocModule, extract_doc_module_source,
};
pub use latex::render_latex_to_mathml;
pub use links::{LinkContext, LinkIndex, ResolvedLink, SymbolEntry};
pub use markdown::{MdBlock, TableAlign, parse_commonmark};
pub use md_inline::{MdInline, inlines_plain_text, parse_inlines};
pub use parse_doc::{CodeFenceSpec, DocDirective, DocEntry, DocSections, ParsedDoc, parse_zed_doc};
pub use render::build_doc_site_from_workspace;
pub use trust_box::{
    DocTrustBoundary, render_module_markdown, render_trust_boundary_html,
    render_trust_boundary_markdown,
};
pub use verify::{
    collect_runnable_zed_fences, format_doc_issue, validate_workspace_links_and_sections,
    verify_doc_fence_four_way_parity, verify_doc_workspace,
};

use crate::{DriverError, io_err};
use discover::discover_doc_sources;

/// Configuration for `ZedDoc` extraction, verification, and static site generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DocSiteConfig {
    /// Surface syntax mode (`Legacy` or `DotAssign`).
    pub syntax_mode: SyntaxMode,
    /// Include `local` declarations in extracted docs and generated HTML.
    pub document_private: bool,
    /// Fail `--out` site generation on unresolved `[sym]` cross-links or bogus section entries.
    pub strict_links: bool,
}

impl Default for DocSiteConfig {
    fn default() -> Self {
        Self {
            syntax_mode: SyntaxMode::DotAssign,
            document_private: false,
            strict_links: false,
        }
    }
}

/// Classification of a documentation verification diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DocIssueKind {
    /// Unresolved `[name]` or `[label][Target]` cross-link.
    UnresolvedLink,
    /// `## Params` entry naming a non-existent parameter.
    UnknownParam,
    /// `## Type Params` entry naming a non-existent type parameter.
    UnknownTypeParam,
    /// `## Fields` entry naming a non-existent field.
    UnknownField,
    /// Unclosed, unknown, unresolved, or failing `{@...}` directive.
    DirectiveError,
    /// Failing or unexpectedly passing (`✗`) Zed documentation code fence.
    FenceError,
}

/// One structured diagnostic reported by `zedc doc --test` or `--strict-links`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocIssue {
    /// Dotted module path where the issue occurred.
    pub module: String,
    /// Declaration qualified name (or `"<module>"`).
    pub item: String,
    /// Issue category.
    pub kind: DocIssueKind,
    /// Human-readable error description.
    pub message: String,
    /// Optional deterministic closest-match symbol suggestion.
    pub suggestion: Option<String>,
}

/// Complete extracted documentation workspace with pre-built `O(1)` cross-link index.
#[derive(Clone, Debug)]
pub struct DocWorkspace {
    /// Extracted modules in deterministic `(pkg, mod_path)` lexicographic order.
    pub modules: Vec<DocModule>,
    /// Pre-built cross-link symbol and module lookup index.
    pub index: LinkIndex,
}

impl DocWorkspace {
    /// Builds a [`DocWorkspace`] from an already-extracted vector of modules.
    #[must_use]
    pub fn from_modules(mut modules: Vec<DocModule>) -> Self {
        modules.sort_by(|a, b| {
            (&a.pkg, &a.mod_path, &a.rel_path).cmp(&(&b.pkg, &b.mod_path, &b.rel_path))
        });
        let index = LinkIndex::build(&modules);
        Self { modules, index }
    }

    /// Total number of documented declarations across all modules.
    #[must_use]
    pub fn total_items(&self) -> usize {
        self.modules.iter().map(|m| m.items.len()).sum()
    }
}

/// Outcome report returned by [`build_doc_site`] and [`build_doc_site_from_workspace`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocBuildReport {
    /// Output directory where the static site was generated.
    pub out_dir: PathBuf,
    /// Number of documented modules written.
    pub modules: usize,
    /// Number of documented declarations across all modules.
    pub items: usize,
    /// Every file path written to disk in deterministic order.
    pub files_written: Vec<PathBuf>,
    /// Non-fatal unresolved link or section warnings (empty when `--strict-links` succeeds).
    pub link_warnings: Vec<DocIssue>,
}

/// Outcome report returned by [`verify_doc_workspace`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocTestReport {
    /// Number of verified modules.
    pub modules: usize,
    /// Number of verified declarations.
    pub items: usize,
    /// Number of Zed documentation code fences verified cleanly.
    pub fences_ok: usize,
    /// Number of `{@...}` directives verified cleanly.
    pub directives_ok: usize,
    /// Number of `[sym]` cross-links checked.
    pub links_checked: usize,
    /// All collected verification errors (empty on clean pass).
    pub errors: Vec<DocIssue>,
}

/// Discovers and extracts a complete [`DocWorkspace`] from a single `.zed` file
/// or directory tree.
pub fn extract_doc_workspace(
    path: &Path,
    config: DocSiteConfig,
) -> Result<DocWorkspace, DriverError> {
    let sources = discover_doc_sources(path)?;
    let mut modules = Vec::with_capacity(sources.len());
    for src_info in sources {
        let text = fs::read_to_string(&src_info.disk_path).map_err(io_err)?;
        let module = extract_doc_module_source(
            &src_info.pkg,
            &src_info.mod_path,
            &src_info.rel_path,
            &text,
            config,
        )?;
        modules.push(module);
    }
    Ok(DocWorkspace::from_modules(modules))
}

/// Discovers, extracts, and renders a complete static HTML documentation site
/// from `path` (a single `.zed` file or directory tree) into `out_dir`.
pub fn build_doc_site(
    path: &Path,
    out_dir: &Path,
    config: DocSiteConfig,
) -> Result<DocBuildReport, DriverError> {
    let ws = extract_doc_workspace(path, config)?;
    build_doc_site_from_workspace(&ws, out_dir, config)
}
