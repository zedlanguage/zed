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
    w.begin_field_obj("resources");
    w.field_bool("subscribe", false);
    w.field_bool("listChanged", false);
    w.end_obj();
    w.begin_field_obj("prompts");
    w.field_bool("listChanged", false);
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

const FILE_OPT_CONTENT: &[(&str, &str, &str)] = &[
    (
        "file",
        "string",
        "Path or file:// URI to the target .zed file.",
    ),
    (
        "content",
        "string",
        "Optional in-memory source text override for unsaved edits.",
    ),
];

const FILE_POS_OPT_CONTENT: &[(&str, &str, &str)] = &[
    (
        "file",
        "string",
        "Path or file:// URI to the target .zed file.",
    ),
    ("line", "integer", "0-based LSP line number."),
    ("character", "integer", "0-based UTF-16 column offset."),
    (
        "content",
        "string",
        "Optional in-memory source text override for unsaved edits.",
    ),
];

fn write_core_tools(w: &mut JsonWriter) {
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
    write_tool_schema(
        w,
        "skill_prompt",
        "Return version-pinned Zed authoring & durable engineering prompt (linking `zed://grammar/full`, DAG architecture, <=500 LOC, DRY, coverage, 1x->8x O(n log n) PMU scaling, and Markdown docstrings) or a specific embedded skill topic/section.",
        &[
            ("topic", "string", "Optional embedded skill topic id."),
            ("section", "string", "Optional `##` section heading filter."),
            (
                "full",
                "boolean",
                "When true (default), return full prompt text.",
            ),
        ],
        &[],
    );
}

fn write_lsp_nav_tools(w: &mut JsonWriter) {
    write_tool_schema(
        w,
        "lsp_diagnostics",
        "Return live parse, resolve, type, effect, and lint diagnostics for a .zed file.",
        FILE_OPT_CONTENT,
        &["file"],
    );
    write_tool_schema(
        w,
        "lsp_hover",
        "Return resolved symbol type, signature, doc comment, and domain info at a position.",
        FILE_POS_OPT_CONTENT,
        &["file", "line", "character"],
    );
    write_tool_schema(
        w,
        "lsp_definition",
        "Return go-to-definition location(s) confined to the MCP workspace root.",
        FILE_POS_OPT_CONTENT,
        &["file", "line", "character"],
    );
    write_tool_schema(
        w,
        "lsp_references",
        "Find all workspace/file references for the symbol at a position.",
        &[
            (
                "file",
                "string",
                "Path or file:// URI to the target .zed file.",
            ),
            ("line", "integer", "0-based LSP line number."),
            ("character", "integer", "0-based UTF-16 column offset."),
            (
                "include_declaration",
                "boolean",
                "Include declaration site (default: true).",
            ),
            (
                "content",
                "string",
                "Optional in-memory source text override.",
            ),
        ],
        &["file", "line", "character"],
    );
    write_tool_schema(
        w,
        "lsp_document_symbols",
        "Return hierarchical symbol outline (fn, struct, type, interface, method, const).",
        FILE_OPT_CONTENT,
        &["file"],
    );
    write_tool_schema(
        w,
        "lsp_workspace_symbols",
        "Search symbols across indexed .zed files under the confined workspace root.",
        &[(
            "query",
            "string",
            "Case-insensitive symbol substring query.",
        )],
        &["query"],
    );
}

fn write_lsp_edit_tools(w: &mut JsonWriter) {
    write_tool_schema(
        w,
        "lsp_completions",
        "Return semantic completions with kinds and signatures at a position.",
        FILE_POS_OPT_CONTENT,
        &["file", "line", "character"],
    );
    write_tool_schema(
        w,
        "lsp_inlay_hints",
        "Return inferred type and parameter inlay hints for a .zed file or line range.",
        &[
            (
                "file",
                "string",
                "Path or file:// URI to the target .zed file.",
            ),
            (
                "start_line",
                "integer",
                "Optional inclusive 0-based start line.",
            ),
            (
                "end_line",
                "integer",
                "Optional inclusive 0-based end line.",
            ),
            (
                "content",
                "string",
                "Optional in-memory source text override.",
            ),
        ],
        &["file"],
    );
    write_tool_schema(
        w,
        "lsp_code_actions",
        "Return quick-fixes and mechanical repair actions overlapping a position/range.",
        &[
            (
                "file",
                "string",
                "Path or file:// URI to the target .zed file.",
            ),
            ("line", "integer", "0-based start line."),
            ("character", "integer", "0-based start character."),
            ("end_line", "integer", "Optional 0-based end line."),
            (
                "end_character",
                "integer",
                "Optional 0-based end character.",
            ),
            (
                "content",
                "string",
                "Optional in-memory source text override.",
            ),
        ],
        &["file", "line", "character"],
    );
}

fn write_lsp_refactor_tools(w: &mut JsonWriter) {
    write_tool_schema(
        w,
        "lsp_rename_preview",
        "Compute a read-only dry-run rename edit preview without mutating disk.",
        &[
            (
                "file",
                "string",
                "Path or file:// URI to the target .zed file.",
            ),
            ("line", "integer", "0-based LSP line number."),
            ("character", "integer", "0-based UTF-16 column offset."),
            ("new_name", "string", "Replacement Zed identifier."),
            (
                "content",
                "string",
                "Optional in-memory source text override.",
            ),
        ],
        &["file", "line", "character", "new_name"],
    );
    write_tool_schema(
        w,
        "lsp_format",
        "Return canonical CanonFmt(DotAssign) formatted source with packed imports.",
        FILE_OPT_CONTENT,
        &["file"],
    );
    write_tool_schema(
        w,
        "lsp_semantic_tokens",
        "Return LSP semantic token classification for a .zed file.",
        FILE_OPT_CONTENT,
        &["file"],
    );
}

/// Writes the MCP 2024-11-05 `tools/list` `result` object with full `Tool` schemas.
pub(crate) fn write_mcp_tools_list_result(w: &mut JsonWriter) {
    w.begin_field_obj("result");
    w.begin_field_arr("tools");
    write_core_tools(w);
    write_lsp_nav_tools(w);
    write_lsp_edit_tools(w);
    write_lsp_refactor_tools(w);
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
