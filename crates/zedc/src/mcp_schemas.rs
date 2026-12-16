//! MCP 2024-11-05 JSON-RPC schema builders for `zedc mcp` (`initialize`, `tools/list`,
//! and `tools/call` `CallToolResult` envelopes).

#![forbid(unsafe_code)]

use zed_driver::JsonWriter;

/// Writes the MCP 2024-11-05 `initialize` `result` object.
pub(crate) fn write_mcp_initialize_result(w: &mut JsonWriter) {
    w.begin_field_obj("result");
    w.field_str("protocolVersion", "2024-11-05");
    w.begin_field_obj("capabilities");
    w.begin_field_obj("tools");
    w.end_obj();
    w.end_obj();
    w.begin_field_obj("serverInfo");
    w.field_str("name", "zedc-mcp");
    w.field_str("version", env!("CARGO_PKG_VERSION"));
    w.end_obj();
    w.end_obj();
}

/// Writes a single MCP `Tool` descriptor inside an open `"tools"` JSON array.
fn write_tool_schema(
    w: &mut JsonWriter,
    name: &str,
    description: &str,
    props: &[(&str, &str, &str)],
    required: &[&str],
) {
    w.begin_obj();
    w.field_str("name", name);
    w.field_str("description", description);
    w.begin_field_obj("inputSchema");
    w.field_str("type", "object");
    w.begin_field_obj("properties");
    for &(pname, ptype, pdesc) in props {
        w.begin_field_obj(pname);
        w.field_str("type", ptype);
        w.field_str("description", pdesc);
        w.end_obj();
    }
    w.end_obj();
    w.begin_field_arr("required");
    for &req in required {
        w.str_val(req);
    }
    w.end_arr();
    w.end_obj();
    w.end_obj();
}

/// Writes the MCP 2024-11-05 `tools/list` `result` object with full `Tool` schemas.
pub(crate) fn write_mcp_tools_list_result(w: &mut JsonWriter) {
    w.begin_field_obj("result");
    w.begin_field_arr("tools");
    write_tool_schema(
        w,
        "dev",
        "Inspect diagnostics, outline, exports, and interface fingerprint for a .zed file.",
        &[("file", "string", "Path to the target .zed source file.")],
        &["file"],
    );
    write_tool_schema(
        w,
        "explain",
        "Explain a diagnostic rule code (or list all diagnostic rules when omitted).",
        &[
            ("code", "string", "Diagnostic code (e.g. E_TYPE_MISMATCH)."),
            (
                "rule_id",
                "string",
                "Alias for `code`; diagnostic rule identifier.",
            ),
        ],
        &[],
    );
    write_tool_schema(
        w,
        "skills",
        "List version-pinned Zed authoring skills and prelude digest.",
        &[],
        &[],
    );
    write_tool_schema(
        w,
        "ports",
        "Run O(|V|+|E|) call-graph capability and port reachability audit on a .zed file.",
        &[("file", "string", "Path to the entry .zed source file.")],
        &["file"],
    );
    write_tool_schema(
        w,
        "cover",
        "Run branch/function coverage probes and failure-atom exit audit on a .zed file.",
        &[("file", "string", "Path to the entry .zed source file.")],
        &["file"],
    );
    write_tool_schema(
        w,
        "patch_apply",
        "Apply hash-guarded byte-span edits to a .zed file fail-closed against type errors.",
        &[
            ("file", "string", "Path to the target .zed source file."),
            (
                "expect_hash",
                "string",
                "Expected BLAKE3 hex digest of the existing file.",
            ),
            (
                "edits",
                "array",
                "List of {start, end, replacement} byte-span edits.",
            ),
        ],
        &["file", "expect_hash", "edits"],
    );
    w.end_arr();
    w.end_obj();
}

/// Writes an MCP 2024-11-05 `tools/call` `CallToolResult` `result` object.
pub(crate) fn write_mcp_tool_call_result(w: &mut JsonWriter, text: &str, is_error: bool) {
    w.begin_field_obj("result");
    w.begin_field_arr("content");
    w.begin_obj();
    w.field_str("type", "text");
    w.field_str("text", text);
    w.end_obj();
    w.end_arr();
    w.field_bool("isError", is_error);
    w.end_obj();
}
