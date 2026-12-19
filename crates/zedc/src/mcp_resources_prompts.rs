//! MCP 2024-11-05 `resources/list`, `resources/read`, `prompts/list`, `prompts/get`,
//! and `skill_prompt` tool backing `zedc mcp` with the version-pinned authoring prompt
//! (`design/ZED_AUTHORING_PROMPT.md`) and embedded `zed_driver::skills`.

#![forbid(unsafe_code)]

use anyhow::{Result, bail};
use zed_driver::{
    EMBEDDED_SKILLS, JsonWriter, find_skill_topic, get_skill_topic, hash_source_hex,
    render_skill_slice, render_skills_list,
};

pub(crate) const AUTHORING_PROMPT: &str = include_str!("../../../design/ZED_AUTHORING_PROMPT.md");
/// Embedded complete `zedc` command-line switches reference (`docs/CLI_REFERENCE.md`).
pub(crate) const CLI_REFERENCE: &str = include_str!("../../../docs/CLI_REFERENCE.md");
/// Embedded normative Zed PEG notation specification (`zed/grammar/notation.peg`).
pub(crate) const GRAMMAR_NOTATION: &str = include_str!("../../../zed/grammar/notation.peg");
/// Embedded normative Zed PEG lexical grammar (`zed/grammar/lexical.peg`).
pub(crate) const GRAMMAR_LEXICAL: &str = include_str!("../../../zed/grammar/lexical.peg");
/// Embedded normative Zed PEG syntax grammar (`zed/grammar/syntax.peg`).
pub(crate) const GRAMMAR_SYNTAX: &str = include_str!("../../../zed/grammar/syntax.peg");
use crate::lsp_json::JsonVal;

/// Canonical MCP resource URI for the embedded Zed authoring prompt.
pub(crate) const URI_AUTHORING_PROMPT: &str = "zed://prompt/authoring";
/// Canonical MCP resource URI for the complete `zedc` CLI switches reference (`docs/CLI_REFERENCE.md`).
pub(crate) const URI_CLI_REFERENCE: &str = "zed://docs/cli-reference";
/// Canonical MCP resource URI for the complete normative Zed PEG grammar.
pub(crate) const URI_GRAMMAR_FULL: &str = "zed://grammar/full";
/// Canonical MCP resource URI for the normative Zed PEG syntax grammar (`syntax.peg`).
pub(crate) const URI_GRAMMAR_SYNTAX: &str = "zed://grammar/syntax";
/// Canonical MCP resource URI for the normative Zed PEG lexical grammar (`lexical.peg`).
pub(crate) const URI_GRAMMAR_LEXICAL: &str = "zed://grammar/lexical";
/// Canonical MCP resource URI for the normative Zed PEG notation guide (`notation.peg`).
pub(crate) const URI_GRAMMAR_NOTATION: &str = "zed://grammar/notation";
/// Canonical MCP resource URI for the JSON index of embedded skill topics.
pub(crate) const URI_SKILLS_INDEX: &str = "zed://skills/index";
/// URI prefix for individual embedded skill topic Markdown documents.
const URI_SKILLS_PREFIX: &str = "zed://skills/";

/// Builds the full concatenated normative Zed PEG grammar (`notation` + `lexical` + `syntax`).
pub(crate) fn render_full_grammar() -> String {
    let mut out = String::with_capacity(
        GRAMMAR_NOTATION.len() + GRAMMAR_LEXICAL.len() + GRAMMAR_SYNTAX.len() + 128,
    );
    out.push_str("# === zed/grammar/notation.peg ===\n");
    out.push_str(GRAMMAR_NOTATION);
    out.push_str("\n# === zed/grammar/lexical.peg ===\n");
    out.push_str(GRAMMAR_LEXICAL);
    out.push_str("\n# === zed/grammar/syntax.peg ===\n");
    out.push_str(GRAMMAR_SYNTAX);
    out
}

const JSONRPC_INVALID_PARAMS: i64 = -32602;
const JSONRPC_RESOURCE_NOT_FOUND: i64 = -32002;

/// Extracts top-level `## ` section headings from a Markdown document.
fn markdown_sections(markdown: &str) -> Vec<&str> {
    markdown
        .lines()
        .filter_map(|line| line.strip_prefix("## ").map(str::trim))
        .collect()
}

/// Extracts all `## ` sections whose heading matches `query` (case-insensitive prefix or substring).
pub(crate) fn extract_markdown_section(markdown: &str, query: &str) -> Option<String> {
    let needle = query.trim().to_ascii_lowercase();
    if needle.is_empty() {
        return None;
    }
    let mut out = String::new();
    let mut active = false;
    for line in markdown.lines() {
        if let Some(title) = line.strip_prefix("## ") {
            let low = title.trim().to_ascii_lowercase();
            active = low.starts_with(&needle) || low.contains(&needle);
            if active && !out.is_empty() {
                out.push('\n');
            }
        }
        if active {
            out.push_str(line);
            out.push('\n');
        }
    }
    (!out.is_empty()).then_some(out)
}

/// Executes the `skill_prompt` MCP tool.
pub(crate) fn handle_skill_prompt_tool(
    topic: Option<&str>,
    section: Option<&str>,
    full: Option<bool>,
) -> Result<String> {
    if let Some(topic_id) = topic.map(str::trim).filter(|s| !s.is_empty()) {
        let sec = section.map(str::trim).filter(|s| !s.is_empty());
        let slice = get_skill_topic(topic_id, sec)?;
        return Ok(render_skill_slice(&slice, true));
    }
    let version = env!("CARGO_PKG_VERSION");
    let digest = hash_source_hex(AUTHORING_PROMPT);
    let sections = markdown_sections(AUTHORING_PROMPT);
    let want_full = full.unwrap_or(true);
    let sec_filter = section.map(str::trim).filter(|s| !s.is_empty());
    let content = match sec_filter {
        Some(q) => match extract_markdown_section(AUTHORING_PROMPT, q) {
            Some(found) => found,
            None => bail!(
                "no section matching `{q}` in authoring prompt; available sections: {}",
                sections.join(", ")
            ),
        },
        None if want_full => AUTHORING_PROMPT.to_owned(),
        None => format!(
            "zedc {version} authoring prompt (blake3={digest}, sections={})",
            sections.len()
        ),
    };
    let mut w = JsonWriter::with_capacity(content.len() + 256);
    w.begin_obj();
    w.field_str("schema", "zedc.skill_prompt.v1");
    w.field_str("version", version);
    w.field_str("prompt_blake3", &digest);
    w.field_str("grammar_uri", URI_GRAMMAR_FULL);
    w.field_str("cli_reference_uri", URI_CLI_REFERENCE);
    w.field_bool("full", want_full && sec_filter.is_none());
    w.field_usize("bytes", AUTHORING_PROMPT.len());
    w.field_usize("approx_tokens", AUTHORING_PROMPT.len().div_ceil(4));
    if let Some(s) = sec_filter {
        w.field_str("section", s);
    }
    w.begin_field_arr("sections");
    for sec in &sections {
        w.str_val(sec);
    }
    w.end_arr();
    w.field_str("content", &content);
    w.end_obj();
    Ok(w.finish())
}

/// Writes the MCP 2024-11-05 `resources/list` `result` object.
pub(crate) fn write_mcp_resources_list_result(w: &mut JsonWriter) {
    let digest = hash_source_hex(AUTHORING_PROMPT);
    let short_hash = &digest[..12.min(digest.len())];
    let prompt_desc = format!(
        "Version-pinned Zed authoring & durable software engineering prompt (zedc {}, blake3:{short_hash}; DAG architecture, <=500 LOC, DRY, >=95% coverage, 1x->8x O(n log n) PMU benchmarks, Markdown docstrings; full PEG grammar at {URI_GRAMMAR_FULL}; all CLI switches at {URI_CLI_REFERENCE}).",
        env!("CARGO_PKG_VERSION")
    );
    let cli_digest = hash_source_hex(CLI_REFERENCE);
    let cli_short = &cli_digest[..12.min(cli_digest.len())];
    let cli_desc = format!(
        "Complete zedc compiler CLI reference covering all global switches, subcommands, flags, and environment variables (docs/CLI_REFERENCE.md, blake3:{cli_short})."
    );
    let gram_digest = hash_source_hex(&render_full_grammar());
    let gram_short = &gram_digest[..12.min(gram_digest.len())];
    let gram_desc = format!(
        "Complete normative Zed PEG grammar (notation.peg + lexical.peg + syntax.peg, blake3:{gram_short})."
    );
    w.begin_field_obj("result");
    w.begin_field_arr("resources");
    write_resource_entry(
        w,
        URI_AUTHORING_PROMPT,
        "Zed Authoring Prompt",
        &prompt_desc,
        "text/markdown",
    );
    write_resource_entry(
        w,
        URI_CLI_REFERENCE,
        "Zed Compiler CLI Reference (All Switches)",
        &cli_desc,
        "text/markdown",
    );
    write_resource_entry(
        w,
        URI_GRAMMAR_FULL,
        "Zed Full Normative Grammar (PEG)",
        &gram_desc,
        "text/plain",
    );
    write_resource_entry(
        w,
        URI_GRAMMAR_SYNTAX,
        "Zed Syntax Grammar (zed/grammar/syntax.peg)",
        "Normative Zed PEG syntax productions (`zed/grammar/syntax.peg`).",
        "text/plain",
    );
    write_resource_entry(
        w,
        URI_GRAMMAR_LEXICAL,
        "Zed Lexical Grammar (zed/grammar/lexical.peg)",
        "Normative Zed PEG lexical tokens and literals (`zed/grammar/lexical.peg`).",
        "text/plain",
    );
    write_resource_entry(
        w,
        URI_GRAMMAR_NOTATION,
        "Zed Grammar Notation (zed/grammar/notation.peg)",
        "PEG operator notation conventions (`zed/grammar/notation.peg`).",
        "text/plain",
    );
    write_resource_entry(
        w,
        URI_SKILLS_INDEX,
        "Zed Skills Index",
        "Deterministic JSON index of all embedded Zed compiler skill topics and prelude digest.",
        "application/json",
    );
    for topic in EMBEDDED_SKILLS {
        let uri = format!("{URI_SKILLS_PREFIX}{}", topic.id);
        write_resource_entry(w, &uri, topic.title, topic.summary, "text/markdown");
    }
    w.end_arr();
    w.end_obj();
}

fn write_resource_entry(
    w: &mut JsonWriter,
    uri: &str,
    name: &str,
    description: &str,
    mime_type: &str,
) {
    w.begin_obj();
    w.field_str("uri", uri);
    w.field_str("name", name);
    w.field_str("description", description);
    w.field_str("mimeType", mime_type);
    w.end_obj();
}

/// Resolves an MCP `resources/read` URI into `(mime_type, text)`.
pub(crate) fn read_mcp_resource(
    uri: &str,
) -> std::result::Result<(&'static str, String), (i64, String)> {
    match uri {
        URI_AUTHORING_PROMPT => return Ok(("text/markdown", AUTHORING_PROMPT.to_owned())),
        URI_CLI_REFERENCE => return Ok(("text/markdown", CLI_REFERENCE.to_owned())),
        URI_GRAMMAR_FULL => return Ok(("text/plain", render_full_grammar())),
        URI_GRAMMAR_SYNTAX => return Ok(("text/plain", GRAMMAR_SYNTAX.to_owned())),
        URI_GRAMMAR_LEXICAL => return Ok(("text/plain", GRAMMAR_LEXICAL.to_owned())),
        URI_GRAMMAR_NOTATION => return Ok(("text/plain", GRAMMAR_NOTATION.to_owned())),
        URI_SKILLS_INDEX => return Ok(("application/json", render_skills_list(true))),
        _ => {}
    }
    if let Some(topic_id) = uri.strip_prefix(URI_SKILLS_PREFIX)
        && let Some(topic) = find_skill_topic(topic_id)
    {
        return Ok(("text/markdown", topic.content.to_owned()));
    }
    Err((
        JSONRPC_RESOURCE_NOT_FOUND,
        format!("resource not found: `{uri}`"),
    ))
}

/// Writes the MCP 2024-11-05 `resources/read` `result` object.
pub(crate) fn write_mcp_resource_read_result(
    w: &mut JsonWriter,
    uri: &str,
    mime_type: &str,
    text: &str,
) {
    w.begin_field_obj("result");
    w.begin_field_arr("contents");
    w.begin_obj();
    w.field_str("uri", uri);
    w.field_str("mimeType", mime_type);
    w.field_str("text", text);
    w.end_obj();
    w.end_arr();
    w.end_obj();
}

/// Writes the MCP 2024-11-05 `prompts/list` `result` object.
pub(crate) fn write_mcp_prompts_list_result(w: &mut JsonWriter) {
    w.begin_field_obj("result");
    w.begin_field_arr("prompts");
    write_prompt_entry(
        w,
        "zed-authoring",
        "Version-pinned Zed language authoring & durable software engineering prompt (or a targeted section such as `Durable`); see `zed://grammar/full` for exact PEG grammar and `zed://docs/cli-reference` for all compiler switches.",
        &[
            (
                "section",
                "Optional `##` section heading prefix or substring.",
                false,
            ),
            (
                "focus",
                "Alias for `section`; optional heading focus filter.",
                false,
            ),
        ],
    );
    write_prompt_entry(
        w,
        "zed-engineering",
        "Durable software engineering standards for moderate-to-large Zed codebases (nested-ring DAG architecture, <=500 LOC, DRY/layer promotion, >=95% coverage, 1x->8x O(n log n) PMU benchmarks, Markdown docstrings, idiomatic Zed).",
        &[],
    );
    write_prompt_entry(
        w,
        "zed-cli",
        "Complete `zedc` compiler command-line reference (all global switches, subcommands, flags, shorthands, and environment variables from `docs/CLI_REFERENCE.md`).",
        &[(
            "section",
            "Optional `##` section heading prefix or substring (e.g. `Global`, `Core`, `Testing`).",
            false,
        )],
    );
    write_prompt_entry(
        w,
        "zed-grammar",
        "Complete normative Zed PEG grammar (`notation.peg` + `lexical.peg` + `syntax.peg`) or a single grammar file.",
        &[(
            "part",
            "Optional part: `full` (default), `syntax`, `lexical`, or `notation`.",
            false,
        )],
    );
    write_prompt_entry(
        w,
        "zed-skill",
        "Retrieve a specific embedded Zed compiler skill topic as an authoring prompt.",
        &[
            (
                "topic",
                "Embedded skill topic id (see `zed://skills/index`).",
                true,
            ),
            (
                "section",
                "Optional `##` section heading prefix within the topic.",
                false,
            ),
        ],
    );
    w.end_arr();
    w.end_obj();
}

fn write_prompt_entry(
    w: &mut JsonWriter,
    name: &str,
    description: &str,
    args: &[(&str, &str, bool)],
) {
    w.begin_obj();
    w.field_str("name", name);
    w.field_str("description", description);
    w.begin_field_arr("arguments");
    for &(aname, adesc, required) in args {
        w.begin_obj();
        w.field_str("name", aname);
        w.field_str("description", adesc);
        w.field_bool("required", required);
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
}

/// Resolves an MCP `prompts/get` request into `(description, message_text)`.
pub(crate) fn get_mcp_prompt(
    name: &str,
    args: Option<&JsonVal>,
) -> std::result::Result<(String, String), (i64, String)> {
    let arg_str = |k: &str| {
        args.and_then(|a| a.get(k))
            .and_then(JsonVal::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
    };
    match name {
        "zed-authoring" => {
            let filter = arg_str("section").or_else(|| arg_str("focus"));
            let text = match filter {
                Some(q) => extract_markdown_section(AUTHORING_PROMPT, q).ok_or_else(|| {
                    (
                        JSONRPC_INVALID_PARAMS,
                        format!("no authoring prompt section matching `{q}`"),
                    )
                })?,
                None => AUTHORING_PROMPT.to_owned(),
            };
            let desc = format!(
                "Version-pinned Zed authoring prompt (zedc {})",
                env!("CARGO_PKG_VERSION")
            );
            Ok((desc, text))
        }
        "zed-engineering" => {
            let text = match extract_markdown_section(AUTHORING_PROMPT, "10. Durable") {
                Some(s) => s,
                None => AUTHORING_PROMPT.to_owned(),
            };
            let desc = format!(
                "Durable software engineering standards for moderate-to-large Zed codebases (zedc {})",
                env!("CARGO_PKG_VERSION")
            );
            Ok((desc, text))
        }
        "zed-cli" => {
            let text = match arg_str("section") {
                Some(q) => extract_markdown_section(CLI_REFERENCE, q).ok_or_else(|| {
                    (
                        JSONRPC_INVALID_PARAMS,
                        format!("no CLI reference section matching `{q}`"),
                    )
                })?,
                None => CLI_REFERENCE.to_owned(),
            };
            Ok((
                format!(
                    "Complete zedc CLI reference (zedc {})",
                    env!("CARGO_PKG_VERSION")
                ),
                text,
            ))
        }
        "zed-grammar" => resolve_grammar_prompt(arg_str("part").unwrap_or("full")),
        "zed-skill" => {
            let Some(topic) = arg_str("topic") else {
                return Err((
                    JSONRPC_INVALID_PARAMS,
                    "missing required `topic` argument for `zed-skill`".to_owned(),
                ));
            };
            let slice = get_skill_topic(topic, arg_str("section"))
                .map_err(|e| (JSONRPC_INVALID_PARAMS, e.to_string()))?;
            Ok((slice.title.to_owned(), slice.content))
        }
        _ => Err((JSONRPC_INVALID_PARAMS, format!("unknown prompt `{name}`"))),
    }
}

fn resolve_grammar_prompt(part: &str) -> std::result::Result<(String, String), (i64, String)> {
    match part {
        "full" => Ok((
            "Full normative Zed PEG grammar (notation + lexical + syntax)".to_owned(),
            render_full_grammar(),
        )),
        "syntax" => Ok((
            "Normative Zed PEG syntax grammar (zed/grammar/syntax.peg)".to_owned(),
            GRAMMAR_SYNTAX.to_owned(),
        )),
        "lexical" => Ok((
            "Normative Zed PEG lexical grammar (zed/grammar/lexical.peg)".to_owned(),
            GRAMMAR_LEXICAL.to_owned(),
        )),
        "notation" => Ok((
            "Normative Zed PEG notation guide (zed/grammar/notation.peg)".to_owned(),
            GRAMMAR_NOTATION.to_owned(),
        )),
        other => Err((
            JSONRPC_INVALID_PARAMS,
            format!(
                "unknown `part` `{other}` for `zed-grammar`; expected `full`, `syntax`, `lexical`, or `notation`"
            ),
        )),
    }
}

/// Writes the MCP 2024-11-05 `prompts/get` `result` object.
pub(crate) fn write_mcp_prompt_get_result(w: &mut JsonWriter, description: &str, text: &str) {
    w.begin_field_obj("result");
    w.field_str("description", description);
    w.begin_field_arr("messages");
    w.begin_obj();
    w.field_str("role", "user");
    w.begin_field_obj("content");
    w.field_str("type", "text");
    w.field_str("text", text);
    w.end_obj();
    w.end_obj();
    w.end_arr();
    w.end_obj();
}

#[cfg(test)]
#[path = "mcp_grammar_tests.rs"]
mod grammar_tests;
