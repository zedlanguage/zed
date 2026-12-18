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
use crate::lsp_json::JsonVal;

/// Canonical MCP resource URI for the embedded Zed authoring prompt.
pub(crate) const URI_AUTHORING_PROMPT: &str = "zed://prompt/authoring";
/// Canonical MCP resource URI for the JSON index of embedded skill topics.
pub(crate) const URI_SKILLS_INDEX: &str = "zed://skills/index";
/// URI prefix for individual embedded skill topic Markdown documents.
const URI_SKILLS_PREFIX: &str = "zed://skills/";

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
        "Version-pinned Zed language authoring prompt (zedc {}, blake3:{short_hash}).",
        env!("CARGO_PKG_VERSION")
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
    if uri == URI_AUTHORING_PROMPT {
        return Ok(("text/markdown", AUTHORING_PROMPT.to_owned()));
    }
    if uri == URI_SKILLS_INDEX {
        return Ok(("application/json", render_skills_list(true)));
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
        "Version-pinned Zed language authoring prompt (or a targeted section).",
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
