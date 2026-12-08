//! Structured `ZedDoc` comment parser (`R9-04c` `ZedDoc`).
//!
//! Splits CommonMark documentation blocks into a summary paragraph, extended
//! body, recognized structured sections (`## Type Params`, `## Params`,
//! `## Fields`, `## Variants`, `## Returns`, `## Fails`, `## Invariants`,
//! `## Laws`, `## Examples`, `## Notes`), code fences, legacy `{@...}`
//! directives, and `[sym]` cross-link references.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;

use super::extract::DocField;
use super::markdown::{MdBlock, parse_commonmark};
use super::md_inline::{MdInline, inlines_plain_text, parse_inlines};

/// One structured bullet definition `- [name]: description`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocEntry {
    /// Parameter, type-parameter, field, variant, or `#atom` name.
    pub name: String,
    /// Inline description on the first paragraph of the bullet item.
    pub description: Vec<MdInline>,
    /// Any additional Markdown blocks inside the bullet item.
    pub extra_blocks: Vec<MdBlock>,
}

/// Legacy inline directive `{@link sym}` / `{@sig sym}` / `{@type T}` /
/// `{@source sym}` / `{@eval expr}`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocDirective {
    /// Directive tag without `@`.
    pub tag: String,
    /// Target symbol or expression payload.
    pub arg: String,
}

/// Extracted fenced code block from a `ZedDoc` comment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodeFenceSpec {
    /// Lowercase language tag (`"zed"` for bare fences).
    pub lang: String,
    /// Modifier flags (`no-run`, `pseudo`, etc.).
    pub flags: Vec<String>,
    /// Code body inside the fence.
    pub code: String,
}

impl CodeFenceSpec {
    /// Returns `true` when this fence defaults to or explicitly specifies Zed.
    #[must_use]
    pub fn is_zed(&self) -> bool {
        self.lang.is_empty() || self.lang == "zed"
    }

    /// Returns `true` when marked `pseudo` (exempt from compilation/reformatting).
    #[must_use]
    pub fn is_pseudo(&self) -> bool {
        self.flags.iter().any(|f| f == "pseudo")
    }

    /// Returns `true` when marked `no-run` (typechecked without JIT execution).
    #[must_use]
    pub fn is_no_run(&self) -> bool {
        self.flags.iter().any(|f| f == "no-run")
    }
}

/// Recognized structured sections in a `ZedDoc` comment.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DocSections {
    /// `## Type Params` bullet entries.
    pub type_params: Vec<DocEntry>,
    /// `## Params` bullet entries.
    pub params: Vec<DocEntry>,
    /// `## Fields` bullet entries (merged with inline field `///` docs).
    pub fields: Vec<DocEntry>,
    /// `## Variants` bullet entries.
    pub variants: Vec<DocEntry>,
    /// `## Returns` documentation blocks.
    pub returns: Vec<MdBlock>,
    /// `## Fails` bullet entries (`- [#atom]: ...`).
    pub fails: Vec<DocEntry>,
    /// `## Invariants` documentation blocks.
    pub invariants: Vec<MdBlock>,
    /// `## Laws` documentation blocks.
    pub laws: Vec<MdBlock>,
    /// `## Example` / `## Examples` documentation blocks.
    pub examples: Vec<MdBlock>,
    /// `## Notes` documentation blocks.
    pub notes: Vec<MdBlock>,
}

/// Complete parsed representation of a declaration or module `ZedDoc` comment.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ParsedDoc {
    /// First prose paragraph inlines (summary lead).
    pub summary: Vec<MdInline>,
    /// Plain-text summary for CLI listings and search indices.
    pub summary_text: String,
    /// Additional overview blocks before the first structured section.
    pub body: Vec<MdBlock>,
    /// Parsed structured sections (`## Params`, `## Returns`, etc.).
    pub sections: DocSections,
    /// All fenced code blocks in document order.
    pub code_fences: Vec<CodeFenceSpec>,
    /// All legacy `{@...}` inline directives in document order.
    pub directives: Vec<DocDirective>,
    /// Unclosed `{@` directive snippets detected outside code blocks.
    pub unclosed_directives: Vec<String>,
    /// All `[sym]` / `[label][Target]` cross-link targets in document order.
    pub cross_links: Vec<String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SectionKind {
    TypeParams,
    Params,
    Fields,
    Variants,
    Returns,
    Fails,
    Invariants,
    Laws,
    Examples,
    Notes,
}

fn classify_section(title: &str) -> Option<SectionKind> {
    match title.trim().to_ascii_lowercase().as_str() {
        "type params" | "type parameters" => Some(SectionKind::TypeParams),
        "params" | "parameters" => Some(SectionKind::Params),
        "fields" => Some(SectionKind::Fields),
        "variants" => Some(SectionKind::Variants),
        "returns" | "return" => Some(SectionKind::Returns),
        "fails" | "errors" => Some(SectionKind::Fails),
        "invariants" | "invariant" => Some(SectionKind::Invariants),
        "laws" | "law" => Some(SectionKind::Laws),
        "example" | "examples" => Some(SectionKind::Examples),
        "notes" | "note" => Some(SectionKind::Notes),
        _ => None,
    }
}

/// Parses raw doc comment lines (with leading `///`/`//!` already stripped,
/// preserving relative indentation) into a structured [`ParsedDoc`].
#[must_use]
pub fn parse_zed_doc(lines: &[String]) -> ParsedDoc {
    if lines.is_empty() {
        return ParsedDoc::default();
    }
    let joined = lines.join("\n");
    let blocks = parse_commonmark(&joined);
    let mut doc = ParsedDoc::default();
    collect_block_metadata(&blocks, &mut doc);

    let mut active: Option<SectionKind> = None;
    for block in blocks {
        if let MdBlock::Heading {
            level: 2,
            ref plain,
            ..
        } = block
            && let Some(sec) = classify_section(plain)
        {
            active = Some(sec);
            continue;
        }
        match active {
            None => {
                if doc.summary.is_empty()
                    && doc.body.is_empty()
                    && let MdBlock::Paragraph(inlines) = block
                {
                    doc.summary_text = inlines_plain_text(&inlines);
                    doc.summary = inlines;
                } else {
                    doc.body.push(block);
                }
            }
            Some(sec) => push_section_block(&mut doc.sections, sec, block),
        }
    }
    doc
}

/// Merges inline `///` docs attached to struct/interface fields into
/// `doc.sections.fields` and appends their fences/directives/links for checking.
pub fn merge_inline_field_docs(doc: &mut ParsedDoc, fields: &[DocField]) {
    let mut existing: FastHashSet<String> =
        doc.sections.fields.iter().map(|e| e.name.clone()).collect();
    for f in fields {
        if f.doc_lines.is_empty() {
            continue;
        }
        let parsed = parse_zed_doc(&f.doc_lines);
        doc.code_fences.extend(parsed.code_fences);
        doc.directives.extend(parsed.directives);
        doc.unclosed_directives.extend(parsed.unclosed_directives);
        doc.cross_links.extend(parsed.cross_links);
        if !existing.insert(f.name.clone()) {
            continue;
        }
        doc.sections.fields.push(DocEntry {
            name: f.name.clone(),
            description: parsed.summary,
            extra_blocks: parsed.body,
        });
    }
}

fn push_section_block(sec: &mut DocSections, kind: SectionKind, block: MdBlock) {
    match kind {
        SectionKind::TypeParams => extract_entries_into(&mut sec.type_params, block),
        SectionKind::Params => extract_entries_into(&mut sec.params, block),
        SectionKind::Fields => extract_entries_into(&mut sec.fields, block),
        SectionKind::Variants => extract_entries_into(&mut sec.variants, block),
        SectionKind::Fails => extract_entries_into(&mut sec.fails, block),
        SectionKind::Returns => sec.returns.push(block),
        SectionKind::Invariants => sec.invariants.push(block),
        SectionKind::Laws => sec.laws.push(block),
        SectionKind::Examples => sec.examples.push(block),
        SectionKind::Notes => sec.notes.push(block),
    }
}

fn extract_entries_into(dst: &mut Vec<DocEntry>, block: MdBlock) {
    if let MdBlock::List { items, .. } = block {
        for item_blocks in items {
            if let Some(entry) = parse_bullet_entry(item_blocks) {
                dst.push(entry);
            }
        }
    }
}

fn parse_bullet_entry(mut blocks: Vec<MdBlock>) -> Option<DocEntry> {
    if blocks.is_empty() {
        return None;
    }
    let first = blocks.remove(0);
    let MdBlock::Paragraph(inlines) = first else {
        return None;
    };
    // Pattern 1: `- [name]: description` (parsed as CrossLink followed by `: ...`)
    if let Some(MdInline::CrossLink { target, .. }) = inlines.first() {
        let name = target.clone();
        let mut rest = inlines[1..].to_vec();
        strip_leading_colon(&mut rest);
        return Some(DocEntry {
            name,
            description: rest,
            extra_blocks: blocks,
        });
    }
    // Pattern 2: ``- `name`: description``
    if let Some(MdInline::Code(code)) = inlines.first() {
        let name = code.trim().to_owned();
        let mut rest = inlines[1..].to_vec();
        strip_leading_colon(&mut rest);
        return Some(DocEntry {
            name,
            description: rest,
            extra_blocks: blocks,
        });
    }
    // Pattern 3: `- name: description`
    let plain = inlines_plain_text(&inlines);
    let (lhs, rhs) = plain.split_once(':')?;
    let name = lhs.trim().trim_matches(['[', ']', '`']).to_owned();
    if name.is_empty() {
        return None;
    }
    Some(DocEntry {
        name,
        description: parse_inlines(rhs.trim()),
        extra_blocks: blocks,
    })
}

fn strip_leading_colon(inlines: &mut Vec<MdInline>) {
    if let Some(MdInline::Text(t)) = inlines.first_mut() {
        let trimmed = t.trim_start();
        let after = trimmed
            .strip_prefix(':')
            .or_else(|| trimmed.strip_prefix('-'))
            .unwrap_or(trimmed)
            .trim_start();
        if after.is_empty() {
            inlines.remove(0);
        } else {
            *t = after.to_owned();
        }
    }
}

fn collect_block_metadata(blocks: &[MdBlock], doc: &mut ParsedDoc) {
    for b in blocks {
        match b {
            MdBlock::Heading { text, .. } | MdBlock::Paragraph(text) => {
                collect_inline_metadata(text, doc);
            }
            MdBlock::CodeBlock { lang, flags, code } => {
                doc.code_fences.push(CodeFenceSpec {
                    lang: lang.clone(),
                    flags: flags.clone(),
                    code: code.clone(),
                });
            }
            MdBlock::List { items, .. } => {
                for item in items {
                    collect_block_metadata(item, doc);
                }
            }
            MdBlock::BlockQuote(inner) => collect_block_metadata(inner, doc),
            MdBlock::Table { headers, rows, .. } => {
                for cell in headers {
                    collect_inline_metadata(cell, doc);
                }
                for row in rows {
                    for cell in row {
                        collect_inline_metadata(cell, doc);
                    }
                }
            }
            MdBlock::MathBlock(_) | MdBlock::ThematicBreak => {}
        }
    }
}

fn collect_inline_metadata(inlines: &[MdInline], doc: &mut ParsedDoc) {
    for node in inlines {
        match node {
            MdInline::Text(s) => {
                if let Some(pos) = s.find("{@") {
                    doc.unclosed_directives.push(s[pos..].trim().to_owned());
                }
            }
            MdInline::Emph(c) | MdInline::Strong(c) | MdInline::Strike(c) => {
                collect_inline_metadata(c, doc);
            }
            MdInline::Link { label, .. } => collect_inline_metadata(label, doc),
            MdInline::CrossLink { target, .. } => doc.cross_links.push(target.clone()),
            MdInline::Directive { tag, arg } => doc.directives.push(DocDirective {
                tag: tag.clone(),
                arg: arg.clone(),
            }),
            MdInline::Code(_)
            | MdInline::MathInline(_)
            | MdInline::SoftBreak
            | MdInline::HardBreak => {}
        }
    }
}
