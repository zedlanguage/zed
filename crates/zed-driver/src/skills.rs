//! Version-matched embedded agent skills (`zedc skills`) and executable doc-fence
//! extraction (`R3-02h/diag-cli-agent`).
//!
//! All skill documents are compiled directly into the toolchain via `include_str!`
//! and verified against the real compiler by doc-fence tests so documentation
//! never drifts from the active language ring or embedded prelude hash.

use std::fmt::Write as _;

use crate::DriverError;
use crate::agent_json::JsonWriter;
use crate::prelude::embedded_prelude_hash;

/// Active compiler ring served by embedded skills.
pub const ACTIVE_RING: &str = "R3";

/// Static metadata and Markdown payload for one embedded skill topic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SkillTopic {
    /// Canonical CLI slug (`core`, `types`, `collections`, `diagnostics`, `cli`, `prelude`).
    pub id: &'static str,
    /// Human-readable one-line title.
    pub title: &'static str,
    /// Concise summary shown by `zedc skills list`.
    pub summary: &'static str,
    /// Full Markdown body compiled into the binary.
    pub content: &'static str,
}

impl SkillTopic {
    /// Raw UTF-8 byte length of the embedded document.
    #[must_use]
    pub const fn bytes(&self) -> usize {
        self.content.len()
    }

    /// Deterministic token-budget estimate (`ceil(bytes / 4)`).
    #[must_use]
    pub const fn approx_tokens(&self) -> usize {
        self.content.len().div_ceil(4)
    }

    /// Lists all `##` / `###` section headings inside this topic in source order.
    #[must_use]
    pub fn sections(&self) -> Vec<&'static str> {
        self.content
            .lines()
            .filter_map(|line| {
                line.strip_prefix("## ")
                    .or_else(|| line.strip_prefix("### "))
                    .map(str::trim)
            })
            .collect()
    }
}

/// Authoritative ordered table of embedded version-matched agent skill topics.
pub const EMBEDDED_SKILLS: &[SkillTopic] = &[
    SkillTopic {
        id: "core",
        title: "Core Language",
        summary: "Functions, local helpers, control flow, Euclidean div/mod, and inline test tables",
        content: include_str!("skills/core.md"),
    },
    SkillTopic {
        id: "types",
        title: "Types, Structs, and Failure Atoms",
        summary: "Set-theoretic unions, failure atoms, structs with updates, and domain narrowing",
        content: include_str!("skills/types.md"),
    },
    SkillTopic {
        id: "collections",
        title: "Persistent Collections",
        summary: "Vec(T), Map, Set, and Ranges with explicit bounds/lookup atom handling",
        content: include_str!("skills/collections.md"),
    },
    SkillTopic {
        id: "diagnostics",
        title: "Diagnostics and RepairSafety",
        summary: "4-part diagnostic contract, 7 RepairSafety tiers, and failure-atom fixes",
        content: include_str!("skills/diagnostics.md"),
    },
    SkillTopic {
        id: "cli",
        title: "Agent CLI Workflow",
        summary: "Plain-text-first and --json workflow across dev, view, query, edit, mem, size, targets",
        content: include_str!("skills/cli.md"),
    },
    SkillTopic {
        id: "prelude",
        title: "Embedded Standard Prelude",
        summary: "Demand-linked core and math prelude types, structs, and functions",
        content: include_str!("skills/prelude.md"),
    },
];

/// Result of `zedc skills get <topic> [--section <prefix>]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SkillSlice {
    /// Matched topic identifier.
    pub topic: &'static str,
    /// Topic title.
    pub title: &'static str,
    /// Active section filter, if any.
    pub section: Option<String>,
    /// Extracted Markdown content.
    pub content: String,
    /// Available `##` / `###` section headings in the topic.
    pub sections: Vec<&'static str>,
}

/// Looks up an embedded skill topic by exact case-insensitive slug.
#[must_use]
pub fn find_skill_topic(topic: &str) -> Option<&'static SkillTopic> {
    EMBEDDED_SKILLS
        .iter()
        .find(|item| item.id.eq_ignore_ascii_case(topic))
}

/// Renders the embedded skill catalog in concise plain text or deterministic JSON.
#[must_use]
pub fn render_skills_list(json: bool) -> String {
    let prelude_hash = embedded_prelude_hash().to_hex();
    let version = env!("CARGO_PKG_VERSION");
    if !json {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "zedc skills (version={version}, ring={ACTIVE_RING}, prelude={})",
            &prelude_hash[..12]
        );
        for item in EMBEDDED_SKILLS {
            let _ = writeln!(
                out,
                "  {:<12} {:>4} B (~{:>3} tok)  {}",
                item.id,
                item.bytes(),
                item.approx_tokens(),
                item.summary
            );
        }
        return out.trim_end_matches('\n').to_owned();
    }

    let mut w = JsonWriter::with_capacity(1024);
    w.begin_obj();
    w.field_str("schema", "zedc.skills.list.v1");
    w.field_str("version", version);
    w.field_str("ring", ACTIVE_RING);
    w.field_str("prelude_hash", &prelude_hash);
    w.begin_field_arr("topics");
    for item in EMBEDDED_SKILLS {
        w.begin_obj();
        w.field_str("id", item.id);
        w.field_str("title", item.title);
        w.field_str("summary", item.summary);
        w.field_usize("bytes", item.bytes());
        w.field_usize("approx_tokens", item.approx_tokens());
        w.begin_field_arr("sections");
        for sec in item.sections() {
            w.str_val(sec);
        }
        w.end_arr();
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

/// Retrieves an embedded skill topic, optionally narrowed to headings matching `section_prefix`.
pub fn get_skill_topic(
    topic: &str,
    section_prefix: Option<&str>,
) -> Result<SkillSlice, DriverError> {
    let Some(item) = find_skill_topic(topic) else {
        let valid: Vec<&str> = EMBEDDED_SKILLS.iter().map(|s| s.id).collect();
        return Err(DriverError::Runtime(format!(
            "unknown skill topic `{topic}`; available topics: {}",
            valid.join(", ")
        )));
    };
    let sections = item.sections();
    let Some(prefix) = section_prefix else {
        return Ok(SkillSlice {
            topic: item.id,
            title: item.title,
            section: None,
            content: item.content.to_owned(),
            sections,
        });
    };
    let filtered = extract_matching_sections(item.content, prefix);
    if filtered.is_empty() {
        return Err(DriverError::Runtime(format!(
            "no section matching `{prefix}` in topic `{}`; available sections: {}",
            item.id,
            sections.join(", ")
        )));
    }
    Ok(SkillSlice {
        topic: item.id,
        title: item.title,
        section: Some(prefix.to_owned()),
        content: filtered,
        sections,
    })
}

/// Renders a retrieved [`SkillSlice`] in plain text or deterministic JSON.
#[must_use]
pub fn render_skill_slice(slice: &SkillSlice, json: bool) -> String {
    if !json {
        return slice.content.trim_end_matches('\n').to_owned();
    }
    let prelude_hash = embedded_prelude_hash().to_hex();
    let mut w = JsonWriter::with_capacity(slice.content.len() + 256);
    w.begin_obj();
    w.field_str("schema", "zedc.skills.get.v1");
    w.field_str("version", env!("CARGO_PKG_VERSION"));
    w.field_str("ring", ACTIVE_RING);
    w.field_str("prelude_hash", &prelude_hash);
    w.field_str("topic", slice.topic);
    w.field_str("title", slice.title);
    w.field_opt_str("section", slice.section.as_deref());
    w.field_usize("bytes", slice.content.len());
    w.field_usize("approx_tokens", slice.content.len().div_ceil(4));
    w.begin_field_arr("sections");
    for sec in &slice.sections {
        w.str_val(sec);
    }
    w.end_arr();
    w.field_str("content", &slice.content);
    w.end_obj();
    w.finish()
}

fn extract_matching_sections(markdown: &str, prefix: &str) -> String {
    let needle = prefix.trim().to_ascii_lowercase();
    let mut out = String::new();
    let mut capturing_level: Option<usize> = None;
    let mut in_fence = false;

    for line in markdown.lines() {
        if line.trim_start().starts_with("```") {
            in_fence = !in_fence;
        }
        if !in_fence && let Some((level, heading)) = parse_heading(line) {
            if let Some(cap_lvl) = capturing_level
                && level <= cap_lvl
            {
                capturing_level = None;
            }
            if capturing_level.is_none() && heading_matches(heading, &needle) {
                capturing_level = Some(level);
            }
        }
        if capturing_level.is_some() {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}

fn parse_heading(line: &str) -> Option<(usize, &str)> {
    let hashes = line.bytes().take_while(|&b| b == b'#').count();
    if (2..=4).contains(&hashes) && line.as_bytes().get(hashes) == Some(&b' ') {
        Some((hashes, line[hashes + 1..].trim()))
    } else {
        None
    }
}

fn heading_matches(heading: &str, needle_lower: &str) -> bool {
    if needle_lower.is_empty() {
        return true;
    }
    let lower = heading.to_ascii_lowercase();
    let slug: String = lower
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '-' })
        .collect();
    lower.starts_with(needle_lower)
        || slug.starts_with(needle_lower)
        || lower.contains(needle_lower)
}

/// Execution mode for a fenced ```` ```zed ```` documentation block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DocFenceMode {
    /// Must parse and type-check cleanly (and execute if `main` exists).
    Check,
    /// Must parse and type-check cleanly without execution (`zed,no-run`).
    NoRun,
    /// Must be rejected with at least one static diagnostic (`zed,fail`).
    ExpectFail,
    /// Exempt pseudocode (`zed,pseudo`).
    Pseudo,
}

/// Single extracted ```` ```zed ```` code fence from an embedded skill document.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocFence {
    /// Owning skill topic id.
    pub topic: &'static str,
    /// Zero-based fence index inside the topic.
    pub index: usize,
    /// 1-based starting line in the Markdown source.
    pub line: usize,
    /// Fence verification mode.
    pub mode: DocFenceMode,
    /// Extracted Zed source text.
    pub source: String,
}

/// Extracts all ```` ```zed ```` code fences from a Markdown document.
#[must_use]
pub fn extract_doc_fences(topic: &'static str, markdown: &str) -> Vec<DocFence> {
    let mut fences = Vec::new();
    let mut active: Option<(usize, DocFenceMode, String)> = None;
    for (idx, line) in markdown.lines().enumerate() {
        let trimmed = line.trim();
        if let Some((start_line, mode, mut buf)) = active.take() {
            if trimmed == "```" {
                let fence_idx = fences.len();
                fences.push(DocFence {
                    topic,
                    index: fence_idx,
                    line: start_line,
                    mode,
                    source: buf,
                });
            } else {
                buf.push_str(line);
                buf.push('\n');
                active = Some((start_line, mode, buf));
            }
        } else if let Some(tag) = trimmed.strip_prefix("```zed") {
            let mode = match tag.trim() {
                "" => DocFenceMode::Check,
                ",no-run" => DocFenceMode::NoRun,
                ",fail" => DocFenceMode::ExpectFail,
                ",pseudo" => DocFenceMode::Pseudo,
                _ => continue,
            };
            active = Some((idx + 1, mode, String::new()));
        }
    }
    fences
}
