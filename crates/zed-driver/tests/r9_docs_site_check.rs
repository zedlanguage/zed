#![forbid(unsafe_code)]
//! Integration verification for the offline interactive Zed documentation site
//! (`docs/site/`): BFS curriculum structure, authentic Zed syntax parsing of all
//! embedded examples/experiments, offline/LOC hygiene, and headless Node.js
//! verification of all interactive HTML/SVG visualizers.

#[path = "docs_support/script_wrap.rs"]
mod script_wrap;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

#[derive(Debug, Clone)]
enum JsonVal {
    Null,
    Bool(bool),
    Num(i64),
    Float,
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    fn as_obj(&self, ctx: &str) -> Result<&BTreeMap<String, JsonVal>, String> {
        match self {
            Self::Obj(map) => Ok(map),
            _ => Err(format!("{ctx}: expected JSON object")),
        }
    }
    fn as_arr(&self, ctx: &str) -> Result<&[JsonVal], String> {
        match self {
            Self::Arr(items) => Ok(items),
            _ => Err(format!("{ctx}: expected JSON array")),
        }
    }
    fn as_str(&self, ctx: &str) -> Result<&str, String> {
        match self {
            Self::Str(s) => Ok(s),
            _ => Err(format!("{ctx}: expected JSON string")),
        }
    }
    fn as_num(&self, ctx: &str) -> Result<i64, String> {
        match self {
            Self::Num(n) => Ok(*n),
            _ => Err(format!("{ctx}: expected JSON integer")),
        }
    }
    fn as_bool(&self, ctx: &str) -> Result<bool, String> {
        match self {
            Self::Bool(b) => Ok(*b),
            _ => Err(format!("{ctx}: expected JSON boolean")),
        }
    }
    fn field(&self, key: &str, ctx: &str) -> Result<&JsonVal, String> {
        self.as_obj(ctx)?
            .get(key)
            .ok_or_else(|| format!("{ctx}: missing required field `{key}`"))
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    const fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while matches!(self.bytes.get(self.pos), Some(b' ' | b'\n' | b'\r' | b'\t')) {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn expect_byte(&mut self, want: u8) -> Result<(), String> {
        match self.peek() {
            Some(got) if got == want => {
                self.pos += 1;
                Ok(())
            }
            Some(got) => Err(format!(
                "JSON byte mismatch at {}: expected {:?}, got {:?}",
                self.pos, want as char, got as char
            )),
            None => Err(format!("Unexpected EOF expecting {:?}", want as char)),
        }
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(),
            Some(b'[') => self.parse_array(),
            Some(b'"') => self.parse_string().map(JsonVal::Str),
            Some(b't') => self.parse_literal(b"true", JsonVal::Bool(true)),
            Some(b'f') => self.parse_literal(b"false", JsonVal::Bool(false)),
            Some(b'n') => self.parse_literal(b"null", JsonVal::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_int(),
            Some(other) => Err(format!(
                "Unexpected byte {:?} at {}",
                other as char, self.pos
            )),
            None => Err("Unexpected EOF in JSON value".to_string()),
        }
    }

    fn parse_literal(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        let end = self.pos + lit.len();
        if self.bytes.get(self.pos..end) == Some(lit) {
            self.pos = end;
            Ok(val)
        } else {
            Err(format!("Invalid JSON literal at {}", self.pos))
        }
    }

    fn parse_int(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        while matches!(
            self.peek(),
            Some(b'0'..=b'9' | b'-' | b'+' | b'.' | b'e' | b'E')
        ) {
            self.pos += 1;
        }
        let slice = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|e| format!("UTF-8 number error: {e}"))?;
        if slice.contains(['.', 'e', 'E']) {
            slice
                .parse::<f64>()
                .map(|_| JsonVal::Float)
                .map_err(|e| format!("Invalid float `{slice}`: {e}"))
        } else {
            slice
                .parse::<i64>()
                .map(JsonVal::Num)
                .map_err(|e| format!("Invalid integer `{slice}`: {e}"))
        }
    }

    fn parse_escape(&mut self) -> Result<char, String> {
        let esc = self
            .peek()
            .ok_or_else(|| "Unexpected EOF in escape".to_string())?;
        self.pos += 1;
        match esc {
            b'"' => Ok('"'),
            b'\\' => Ok('\\'),
            b'/' => Ok('/'),
            b'n' => Ok('\n'),
            b'r' => Ok('\r'),
            b't' => Ok('\t'),
            b'b' => Ok('\u{0008}'),
            b'f' => Ok('\u{000C}'),
            b'u' => {
                let hex = self
                    .bytes
                    .get(self.pos..self.pos + 4)
                    .ok_or_else(|| "Truncated \\u escape".to_string())?;
                let hex_str =
                    std::str::from_utf8(hex).map_err(|e| format!("Invalid \\u UTF-8: {e}"))?;
                let code = u32::from_str_radix(hex_str, 16)
                    .map_err(|e| format!("Invalid \\u hex `{hex_str}`: {e}"))?;
                self.pos += 4;
                char::from_u32(code).ok_or_else(|| format!("Invalid Unicode scalar {code:#x}"))
            }
            other => Err(format!("Unsupported JSON escape \\{:?}", other as char)),
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while let Some(b) = self.peek() {
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                out.push(self.parse_escape()?);
            } else {
                let start = self.pos - 1;
                let rest = std::str::from_utf8(&self.bytes[start..])
                    .map_err(|e| format!("Invalid UTF-8 in JSON string: {e}"))?;
                let ch = rest
                    .chars()
                    .next()
                    .ok_or_else(|| "Empty UTF-8 char".to_string())?;
                out.push(ch);
                self.pos = start + ch.len_utf8();
            }
        }
        Err("Unterminated JSON string".to_string())
    }

    fn parse_array(&mut self) -> Result<JsonVal, String> {
        self.expect_byte(b'[')?;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                _ => return Err(format!("Expected `,` or `]` at {}", self.pos)),
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonVal, String> {
        self.expect_byte(b'{')?;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            self.expect_byte(b':')?;
            let val = self.parse_value()?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(map));
                }
                _ => return Err(format!("Expected `,` or `}}` at {}", self.pos)),
            }
        }
    }
}

fn parse_json(src: &str) -> Result<JsonVal, String> {
    let mut parser = JsonParser::new(src);
    let val = parser.parse_value()?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(format!("Trailing JSON bytes at {}", parser.pos));
    }
    Ok(val)
}

fn docs_site_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/site")
}

#[test]
fn docs_site_files_exist_and_satisfy_hygiene_and_loc_budgets() -> Result<(), String> {
    let site = docs_site_dir();
    let required = [
        "index.html",
        "styles.css",
        "app.js",
        "landing.js",
        "highlight.js",
        "toc.json",
        "visualizers/map_table.js",
        "visualizers/dag_viz.js",
        "visualizers/data_viz.js",
        "visualizers/test_visualizers.mjs",
    ];
    let svg_ns = ["xmlns=\"ht", "tp://www.w3.org/2000/svg\""].concat();
    let http_scheme = ["ht", "tp://"].concat();
    let https_scheme = ["ht", "tps://"].concat();
    let private_home = ["/", "home", "/"].concat();
    let allowed_nav_links = [
        "https://github.com/ZedPL/zedc",
        "https://github.com/ZedPL/libzed",
        "https://github.com/ZedPL/zed-benchmarks",
        "https://github.com/ZedPL/make-no-mistakes",
        "https://zedlang.org/",
        "https://marketplace.visualstudio.com/items?itemName=zedlang.zed",
    ];

    for rel in required {
        let full = site.join(rel);
        let text = fs::read_to_string(&full)
            .map_err(|e| format!("Failed reading {}: {e}", full.display()))?;
        if text.trim().is_empty() {
            return Err(format!("Empty docs asset: {rel}"));
        }
        if rel.starts_with("visualizers/") && rel.ends_with(".js") {
            let loc = text.lines().count();
            if loc > 500 {
                return Err(format!("{rel} exceeds 500 LOC budget ({loc} lines)"));
            }
        }
        let mut cleaned = text.replace(&svg_ns, "");
        if rel == "index.html" {
            for allowed in allowed_nav_links {
                cleaned = cleaned.replace(allowed, "");
            }
        }
        if cleaned.contains(&http_scheme) || cleaned.contains(&https_scheme) {
            return Err(format!("External network/CDN URL found in {rel}"));
        }
        if text.to_ascii_lowercase().contains(&private_home) {
            return Err(format!("Host filesystem path found in {rel}"));
        }
    }

    let index_html = fs::read_to_string(site.join("index.html"))
        .map_err(|e| format!("Failed reading index.html: {e}"))?;
    for marker in [
        "styles.css",
        "app.js",
        "toc-tree",
        "topic-view",
        "runner-badge",
    ] {
        if !index_html.contains(marker) {
            return Err(format!("index.html missing expected marker `{marker}`"));
        }
    }
    Ok(())
}

#[test]
fn docs_site_toc_bfs_curriculum_and_zed_examples_parse_cleanly() -> Result<(), String> {
    let toc_path = docs_site_dir().join("toc.json");
    let raw = fs::read_to_string(&toc_path)
        .map_err(|e| format!("Failed reading {}: {e}", toc_path.display()))?;
    let root = parse_json(&raw)?;

    if root
        .field("schemaVersion", "toc")?
        .as_num("schemaVersion")?
        != 1
    {
        return Err("Expected schemaVersion == 1".to_string());
    }
    if !root.field("bfsOrder", "toc")?.as_bool("bfsOrder")? {
        return Err("Expected bfsOrder == true".to_string());
    }
    let hook = root
        .field("runnerContract", "toc")?
        .field("globalHook", "runnerContract")?
        .as_str("globalHook")?;
    if hook != "window.ZedDocsRunner" {
        return Err(format!("Unexpected globalHook `{hook}`"));
    }

    let tiers = root.field("tiers", "toc")?.as_arr("tiers")?;
    if tiers.len() < 6 {
        return Err(format!(
            "Expected at least 6 BFS tiers, got {}",
            tiers.len()
        ));
    }
    if tiers[0].field("id", "tiers[0]")?.as_str("id")? != "showcase" {
        return Err("Tier 0 must be the Showcase section".to_string());
    }
    if tiers[tiers.len() - 1]
        .field("id", "last tier")?
        .as_str("id")?
        != "internals"
    {
        return Err("Final tier must be the Internals section".to_string());
    }

    let valid_viz: BTreeSet<&str> = [
        "map_table",
        "dag",
        "wavefront",
        "frame_ring",
        "dbsp",
        "persistent_tree",
        "type_lattice",
        "tensor_layout",
        "units",
    ]
    .into_iter()
    .collect();

    let mut seen_ids = BTreeSet::new();
    let mut seen_anchors = BTreeSet::new();
    let mut prev_level = -1_i64;
    let mut file_idx = 0_u32;
    let mut parsed_snippets = 0_usize;
    let mut parse_failures = Vec::new();

    for (t_idx, tier) in tiers.iter().enumerate() {
        let t_ctx = format!("tiers[{t_idx}]");
        let tier_level = tier.field("bfsLevel", &t_ctx)?.as_num("bfsLevel")?;
        if tier_level < prev_level {
            return Err(format!(
                "BFS ordering violated at {t_ctx}: {tier_level} < {prev_level}"
            ));
        }
        prev_level = tier_level;

        for topic in tier.field("topics", &t_ctx)?.as_arr("topics")? {
            let id = topic.field("id", &t_ctx)?.as_str("id")?;
            let anchor = topic.field("anchor", id)?.as_str("anchor")?;
            if topic.field("bfsLevel", id)?.as_num("bfsLevel")? != tier_level {
                return Err(format!("Topic `{id}` bfsLevel != tier {tier_level}"));
            }
            if !seen_ids.insert(id.to_string()) || !seen_anchors.insert(anchor.to_string()) {
                return Err(format!("Duplicate topic id or anchor on `{id}`"));
            }
            if let Some(viz) = topic.as_obj(id)?.get("visualizer") {
                let kind = viz.field("kind", id)?.as_str("visualizer.kind")?;
                if !valid_viz.contains(kind) {
                    return Err(format!("Topic `{id}` uses unknown visualizer `{kind}`"));
                }
            }
            let example = topic.field("example", id)?;
            let parse_check = example.field("parseCheck", id)?.as_bool("parseCheck")?;
            let ex_code = example.field("code", id)?.as_str("example.code")?;
            let exp_code = topic
                .field("experiment", id)?
                .field("tryCode", id)?
                .as_str("experiment.tryCode")?;
            if parse_check {
                for (label, snippet) in [("example", ex_code), ("experiment", exp_code)] {
                    let wrapped = script_wrap::wrap_script_for_native(snippet);
                    let mut interner = Interner::new();
                    let out = parse_module_with_mode(
                        FileId(file_idx),
                        &wrapped,
                        &mut interner,
                        SyntaxMode::DotAssign,
                    );
                    file_idx = file_idx.saturating_add(1);
                    if !out.errors.is_empty() || out.top_decls.is_empty() {
                        parse_failures.push(format!("- `{id}` ({label}): {:?}", out.errors));
                    } else {
                        parsed_snippets += 1;
                    }
                }
            }
        }
    }

    if !parse_failures.is_empty() {
        return Err(format!(
            "{} snippets failed parsing:\n{}",
            parse_failures.len(),
            parse_failures.join("\n")
        ));
    }
    if seen_ids.len() < 20 || parsed_snippets < 40 {
        return Err(format!(
            "Insufficient curriculum coverage: {} topics, {} parsed snippets",
            seen_ids.len(),
            parsed_snippets
        ));
    }
    Ok(())
}

#[test]
fn docs_site_node_visualizer_suite_passes() -> Result<(), String> {
    let script = docs_site_dir().join("visualizers/test_visualizers.mjs");
    let output = Command::new("node")
        .arg(&script)
        .output()
        .map_err(|e| format!("Failed invoking node on {}: {e}", script.display()))?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    if !output.status.success() {
        return Err(format!(
            "Node visualizer test suite failed ({}):\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}",
            output.status
        ));
    }
    if !stdout.contains("ALL_DOCS_VISUALIZER_TESTS_PASS") {
        return Err(format!("Missing Node pass marker in stdout:\n{stdout}"));
    }
    Ok(())
}
