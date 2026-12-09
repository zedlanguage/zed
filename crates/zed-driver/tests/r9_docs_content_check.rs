#![forbid(unsafe_code)]
//! Integration verification for the breadth-first-search (BFS) interactive Zed
//! documentation pages (`docs/site/pages/`):
//! - 100% 1-to-1 alignment with `docs/site/toc.json` in exact BFS order,
//! - strict JSON schema, cross-link integrity (`prerequisites` & `seeAlso`),
//!   and offline/public hygiene verification across every page,
//! - full `zed_syntax::parse_module`, `zed_driver::format_source` idempotence,
//!   `zed_check::CheckConfig::UNIFORM_BLOCKS` compilation, `@erased` checking,
//!   expected-error verification, and Pre-PE / Post-PE JIT execution
//!   (`live_objects() == 0`) across every example & experiment,
//! - full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT
//!   == stripped AOT ELF < 1 MB`, `0` compiler symbols across defined and
//!   undefined symbol tables, `live_objects() == 0`) on representative pages,
//! - headless Node.js rendering of every visualizer preset payload across
//!   `map_table.js`, `dag_viz.js`, and `data_viz.js`.

#[path = "docs_support/jit.rs"]
mod jit;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::CheckConfig;
use zed_check::erased::check_unit_erased;
use zed_codegen::COMPILER_SYMBOL_DENYLIST;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, format::format_source_canonical_with_mode, parse_module_with_mode};

#[derive(Debug, Clone)]
enum JsonVal {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    fn as_obj(&self, ctx: &str) -> Result<&BTreeMap<String, JsonVal>, String> {
        match self {
            Self::Obj(m) => Ok(m),
            _ => Err(format!("{ctx}: expected JSON object")),
        }
    }
    fn as_arr(&self, ctx: &str) -> Result<&[JsonVal], String> {
        match self {
            Self::Arr(a) => Ok(a),
            _ => Err(format!("{ctx}: expected JSON array")),
        }
    }
    fn as_str(&self, ctx: &str) -> Result<&str, String> {
        match self {
            Self::Str(s) => Ok(s),
            _ => Err(format!("{ctx}: expected JSON string")),
        }
    }
    fn as_i64(&self, ctx: &str) -> Result<i64, String> {
        match self {
            Self::Num(s) => s
                .parse::<i64>()
                .map_err(|e| format!("{ctx}: int `{s}`: {e}")),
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
            .ok_or_else(|| format!("{ctx}: missing `{key}`"))
    }
    fn str_field(&self, key: &str, ctx: &str) -> Result<&str, String> {
        self.field(key, ctx)?.as_str(&format!("{ctx}.{key}"))
    }
    fn opt_str(&self, key: &str, ctx: &str) -> Result<Option<&str>, String> {
        match self.as_obj(ctx)?.get(key) {
            None | Some(Self::Null) => Ok(None),
            Some(v) => v.as_str(&format!("{ctx}.{key}")).map(Some),
        }
    }
    fn opt_bool(&self, key: &str, ctx: &str) -> Result<bool, String> {
        match self.as_obj(ctx)?.get(key) {
            None | Some(Self::Null) => Ok(false),
            Some(v) => v.as_bool(&format!("{ctx}.{key}")),
        }
    }
    fn str_vec(&self, ctx: &str) -> Result<Vec<String>, String> {
        self.as_arr(ctx)?
            .iter()
            .map(|v| v.as_str(ctx).map(str::to_owned))
            .collect()
    }
}

enum ParseFrame {
    Array(Vec<JsonVal>),
    Object {
        map: BTreeMap<String, JsonVal>,
        key: String,
    },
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
            Some(b) if b == want => {
                self.pos += 1;
                Ok(())
            }
            Some(b) => Err(format!(
                "JSON at {}: want {:?}, got {:?}",
                self.pos, want as char, b as char
            )),
            None => Err(format!("EOF expecting {:?}", want as char)),
        }
    }
    fn parse_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        let end = self.pos.saturating_add(lit.len());
        if self.bytes.get(self.pos..end) == Some(lit) {
            self.pos = end;
            Ok(val)
        } else {
            Err(format!("Invalid literal at {}", self.pos))
        }
    }
    fn eat_digits(&mut self) -> bool {
        let s = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        self.pos > s
    }
    fn parse_number(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        if !self.eat_digits() {
            return Err(format!("Invalid number at {start}"));
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !self.eat_digits() {
                return Err(format!("Invalid fraction at {start}"));
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !self.eat_digits() {
                return Err(format!("Invalid exponent at {start}"));
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|e| e.to_string())?;
        Ok(JsonVal::Num(s.to_owned()))
    }
    fn parse_escape(&mut self) -> Result<char, String> {
        let esc = self.peek().ok_or_else(|| "EOF in escape".to_owned())?;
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
                let end = self.pos.saturating_add(4);
                let hex = self
                    .bytes
                    .get(self.pos..end)
                    .ok_or_else(|| "Truncated \\u".to_owned())?;
                let hs = std::str::from_utf8(hex).map_err(|e| e.to_string())?;
                let cp = u32::from_str_radix(hs, 16).map_err(|e| e.to_string())?;
                self.pos = end;
                char::from_u32(cp).ok_or_else(|| format!("Invalid scalar {cp:#x}"))
            }
            c => Err(format!("Unsupported escape \\{:?}", c as char)),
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
                let rest = std::str::from_utf8(&self.bytes[start..]).map_err(|e| e.to_string())?;
                let ch = rest
                    .chars()
                    .next()
                    .ok_or_else(|| "Empty UTF-8 char".to_owned())?;
                out.push(ch);
                self.pos = start + ch.len_utf8();
            }
        }
        Err("Unterminated JSON string".to_owned())
    }
    fn next_open_or_leaf(
        &mut self,
        stack: &mut Vec<ParseFrame>,
    ) -> Result<Option<JsonVal>, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'[') => {
                self.pos += 1;
                self.skip_ws();
                if self.peek() == Some(b']') {
                    self.pos += 1;
                    Ok(Some(JsonVal::Arr(Vec::new())))
                } else {
                    stack.push(ParseFrame::Array(Vec::new()));
                    Ok(None)
                }
            }
            Some(b'{') => {
                self.pos += 1;
                self.skip_ws();
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                    Ok(Some(JsonVal::Obj(BTreeMap::new())))
                } else {
                    let key = self.parse_string()?;
                    self.skip_ws();
                    self.expect_byte(b':')?;
                    stack.push(ParseFrame::Object {
                        map: BTreeMap::new(),
                        key,
                    });
                    Ok(None)
                }
            }
            Some(b'"') => self.parse_string().map(|s| Some(JsonVal::Str(s))),
            Some(b't') => self.parse_lit(b"true", JsonVal::Bool(true)).map(Some),
            Some(b'f') => self.parse_lit(b"false", JsonVal::Bool(false)).map(Some),
            Some(b'n') => self.parse_lit(b"null", JsonVal::Null).map(Some),
            Some(b'-' | b'0'..=b'9') => self.parse_number().map(Some),
            Some(other) => Err(format!("Unexpected {:?} at {}", other as char, self.pos)),
            None => Err("Unexpected EOF in JSON".to_owned()),
        }
    }
    fn parse_root(&mut self) -> Result<JsonVal, String> {
        let mut stack = Vec::new();
        loop {
            let Some(mut ready) = self.next_open_or_leaf(&mut stack)? else {
                continue;
            };
            loop {
                match stack.pop() {
                    None => {
                        self.skip_ws();
                        if self.pos != self.bytes.len() {
                            return Err(format!("Trailing bytes at {}", self.pos));
                        }
                        return Ok(ready);
                    }
                    Some(ParseFrame::Array(mut items)) => {
                        items.push(ready);
                        self.skip_ws();
                        match self.peek() {
                            Some(b',') => {
                                self.pos += 1;
                                stack.push(ParseFrame::Array(items));
                                break;
                            }
                            Some(b']') => {
                                self.pos += 1;
                                ready = JsonVal::Arr(items);
                            }
                            _ => return Err(format!("Expected `,` or `]` at {}", self.pos)),
                        }
                    }
                    Some(ParseFrame::Object { mut map, key }) => {
                        map.insert(key, ready);
                        self.skip_ws();
                        match self.peek() {
                            Some(b',') => {
                                self.pos += 1;
                                self.skip_ws();
                                let next_key = self.parse_string()?;
                                self.skip_ws();
                                self.expect_byte(b':')?;
                                stack.push(ParseFrame::Object { map, key: next_key });
                                break;
                            }
                            Some(b'}') => {
                                self.pos += 1;
                                ready = JsonVal::Obj(map);
                            }
                            _ => return Err(format!("Expected `,` or `}}` at {}", self.pos)),
                        }
                    }
                }
            }
        }
    }
}

fn parse_json(src: &str) -> Result<JsonVal, String> {
    JsonParser::new(src).parse_root()
}

fn docs_site_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/site")
}

fn docs_pages_dir() -> PathBuf {
    docs_site_dir().join("pages")
}

#[derive(Clone)]
struct TocTopicMeta {
    id: String,
    tier_id: String,
    bfs_level: i64,
    anchor: String,
    title: String,
    summary: String,
    highlights: Vec<String>,
    viz_kind: Option<String>,
    viz_title: Option<String>,
    example_code: String,
    example_expected: String,
    example_types: Vec<String>,
}

fn load_toc_topics() -> Result<Vec<TocTopicMeta>, String> {
    let raw = fs::read_to_string(docs_site_dir().join("toc.json")).map_err(|e| e.to_string())?;
    let root = parse_json(&raw)?;
    let mut out = Vec::new();
    for (ti, tier) in root
        .field("tiers", "toc")?
        .as_arr("tiers")?
        .iter()
        .enumerate()
    {
        let t_ctx = format!("toc.tiers[{ti}]");
        let tier_id = tier.str_field("id", &t_ctx)?.to_owned();
        let tier_level = tier.field("bfsLevel", &t_ctx)?.as_i64("bfsLevel")?;
        for topic in tier.field("topics", &t_ctx)?.as_arr("topics")? {
            let id = topic.str_field("id", &t_ctx)?.to_owned();
            let bfs_level = topic.field("bfsLevel", &id)?.as_i64("bfsLevel")?;
            if bfs_level != tier_level {
                return Err(format!("TOC `{id}` bfsLevel mismatch"));
            }
            let (viz_kind, viz_title) = match topic.as_obj(&id)?.get("visualizer") {
                Some(v) => (
                    Some(v.str_field("kind", &id)?.to_owned()),
                    Some(v.str_field("title", &id)?.to_owned()),
                ),
                None => (None, None),
            };
            let highlights = match topic.as_obj(&id)?.get("highlights") {
                Some(v) => v.str_vec(&format!("{id}.highlights"))?,
                None => Vec::new(),
            };
            let ex = topic.field("example", &id)?;
            out.push(TocTopicMeta {
                id: id.clone(),
                tier_id: tier_id.clone(),
                bfs_level,
                anchor: topic.str_field("anchor", &id)?.to_owned(),
                title: topic.str_field("title", &id)?.to_owned(),
                summary: topic.str_field("summary", &id)?.to_owned(),
                highlights,
                viz_kind,
                viz_title,
                example_code: ex.str_field("code", &id)?.to_owned(),
                example_expected: ex.str_field("expectedOutput", &id)?.to_owned(),
                example_types: ex.field("expectedTypes", &id)?.str_vec("expectedTypes")?,
            });
        }
    }
    Ok(out)
}

fn load_page_json(topic_id: &str) -> Result<(String, JsonVal), String> {
    let raw = fs::read_to_string(docs_pages_dir().join(format!("{topic_id}.json")))
        .map_err(|e| format!("{topic_id}.json: {e}"))?;
    let parsed = parse_json(&raw).map_err(|e| format!("{topic_id}.json: {e}"))?;
    Ok((raw, parsed))
}

fn contains_word_ci(haystack_lower: &str, needle_lower: &str) -> bool {
    let (b, n) = (haystack_lower.as_bytes(), needle_lower.as_bytes());
    if n.is_empty() || b.len() < n.len() {
        return false;
    }
    for i in 0..=(b.len() - n.len()) {
        if &b[i..i + n.len()] == n
            && (i == 0 || !b[i - 1].is_ascii_alphanumeric())
            && (i + n.len() == b.len() || !b[i + n.len()].is_ascii_alphanumeric())
        {
            return true;
        }
    }
    false
}

fn check_public_hygiene(label: &str, text: &str) -> Result<(), String> {
    let lower = text.to_ascii_lowercase();
    for (a, b) in [
        ("ht", "tp://"),
        ("ht", "tps://"),
        ("/ho", "me/"),
        ("/use", "rs/"),
        ("zed-", "impl"),
        ("zed-dev", "-dag"),
    ] {
        let sub = format!("{a}{b}");
        if lower.contains(&sub) {
            return Err(format!("{label}: forbidden substring `{sub}`"));
        }
    }
    for (a, b) in [
        ("gold", "en"),
        ("se", "am"),
        ("se", "ams"),
        ("ga", "te"),
        ("ga", "tes"),
        ("lever", "age"),
        ("lever", "ages"),
        ("guard", "rail"),
        ("guard", "rails"),
        ("single ", "source of truth"),
        ("russian ", "doll"),
        ("clau", "de"),
        ("anthro", "pic"),
        ("open", "ai"),
        ("gem", "ini"),
        ("g", "pt"),
        ("co", "dex"),
        ("fa", "ble"),
        ("as", "tra"),
        ("car", "bon"),
    ] {
        let word = format!("{a}{b}");
        if contains_word_ci(&lower, &word) {
            return Err(format!("{label}: forbidden term `{word}`"));
        }
    }
    Ok(())
}

static AOT_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, String> {
        let seq = AOT_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed-r9-docs-content-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&path).map_err(|e| e.to_string())?;
        Ok(Self { path })
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn validate_page_structure(
    toc: &TocTopicMeta,
    page: &JsonVal,
    levels: &BTreeMap<&str, i64>,
    seen_ids: &mut BTreeSet<String>,
) -> Result<(), String> {
    if page
        .field("schemaVersion", &toc.id)?
        .as_i64("schemaVersion")?
        != 1
        || page.str_field("id", &toc.id)? != toc.id
        || page.str_field("tierId", &toc.id)? != toc.tier_id
        || page.field("bfsLevel", &toc.id)?.as_i64("bfsLevel")? != toc.bfs_level
        || page.str_field("anchor", &toc.id)? != toc.anchor
        || page.str_field("title", &toc.id)? != toc.title
        || page.str_field("summary", &toc.id)? != toc.summary
        || page.field("highlights", &toc.id)?.str_vec("highlights")? != toc.highlights
    {
        return Err(format!("{}: page header diverges from toc.json", toc.id));
    }
    for pid in page
        .field("prerequisites", &toc.id)?
        .str_vec("prerequisites")?
    {
        let Some(&pl) = levels.get(pid.as_str()) else {
            return Err(format!("{}: broken prerequisite `{pid}`", toc.id));
        };
        if pid == toc.id || pl > toc.bfs_level {
            return Err(format!("{}: invalid prerequisite `{pid}`", toc.id));
        }
    }
    for rid in page.field("seeAlso", &toc.id)?.str_vec("seeAlso")? {
        if rid == toc.id || !levels.contains_key(rid.as_str()) {
            return Err(format!("{}: invalid seeAlso `{rid}`", toc.id));
        }
    }
    let sections = page.field("sections", &toc.id)?.as_arr("sections")?;
    if sections.is_empty() {
        return Err(format!("{}: empty sections", toc.id));
    }
    for sec in sections {
        if sec.str_field("heading", &toc.id)?.trim().is_empty()
            || sec.str_field("body", &toc.id)?.trim().is_empty()
            || sec
                .field("keyPoints", &toc.id)?
                .as_arr("keyPoints")?
                .is_empty()
        {
            return Err(format!("{}: incomplete section", toc.id));
        }
    }
    let examples = page.field("examples", &toc.id)?.as_arr("examples")?;
    let experiments = page.field("experiments", &toc.id)?.as_arr("experiments")?;
    if examples.is_empty() || experiments.is_empty() {
        return Err(format!("{}: empty examples or experiments", toc.id));
    }
    let ex0 = &examples[0];
    if ex0.str_field("code", &toc.id)? != toc.example_code
        || ex0.str_field("expectedOutput", &toc.id)? != toc.example_expected
        || ex0
            .field("expectedTypes", &toc.id)?
            .str_vec("expectedTypes")?
            != toc.example_types
    {
        return Err(format!(
            "{}: toc example diverges from verified page",
            toc.id
        ));
    }
    for ex in examples {
        let id = ex.str_field("id", &toc.id)?;
        if !seen_ids.insert(id.to_owned()) {
            return Err(format!("Duplicate snippet id `{id}`"));
        }
        if ex.str_field("mode", id)? != "executable"
            || ex
                .field("expectedTypes", id)?
                .as_arr("expectedTypes")?
                .is_empty()
            || ex.str_field("expectedOutput", id)?.trim().is_empty()
        {
            return Err(format!("{id}: invalid example metadata"));
        }
    }
    for exp in experiments {
        let id = exp.str_field("id", &toc.id)?;
        if !seen_ids.insert(id.to_owned()) {
            return Err(format!("Duplicate snippet id `{id}`"));
        }
        if exp.str_field("prompt", id)?.trim().is_empty()
            || exp.str_field("hint", id)?.trim().is_empty()
        {
            return Err(format!("{id}: missing prompt or hint"));
        }
        match exp.str_field("mode", id)? {
            "executable" if !exp.str_field("expectedOutput", id)?.trim().is_empty() => {}
            "expected_error" if !exp.str_field("expectedErrorCode", id)?.trim().is_empty() => {}
            other => return Err(format!("{id}: invalid experiment mode `{other}`")),
        }
    }
    match (&toc.viz_kind, page.as_obj(&toc.id)?.get("visualizer")) {
        (Some(kind), Some(viz)) => {
            if viz.str_field("kind", &toc.id)? != kind
                || Some(viz.str_field("title", &toc.id)?) != toc.viz_title.as_deref()
                || viz.field("presets", &toc.id)?.as_arr("presets")?.is_empty()
            {
                return Err(format!("{}: invalid visualizer metadata", toc.id));
            }
        }
        (None, None) => {}
        _ => return Err(format!("{}: visualizer presence mismatch", toc.id)),
    }
    Ok(())
}

fn check_single_snippet(
    topic_id: &str,
    sid: &str,
    mode: &str,
    code: &str,
    (want_out, want_stdout): (Option<&str>, Option<&str>),
    want_err: Option<&str>,
    file_idx: u32,
) -> Result<bool, String> {
    let tag = format!("[{topic_id}/{sid}]");
    let dot = SyntaxMode::DotAssign;
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(file_idx), code, &mut interner, dot);
    if !parsed.errors.is_empty() || parsed.top_decls.is_empty() {
        return Err(format!("{tag} parse failed: {:?}", parsed.errors));
    }
    let unit = compile_source_with_mode(&format!("{sid}.zed"), code, CompileConfig::default(), dot)
        .map_err(|e| format!("{tag} compile_source error: {e}"))?;
    if mode == "expected_error" {
        let want_code = want_err.ok_or_else(|| format!("{tag} missing expectedErrorCode"))?;
        let codes: Vec<&str> = unit
            .diagnostics
            .as_slice()
            .iter()
            .map(|d| d.code.as_str())
            .collect();
        return if unit.has_errors() && codes.contains(&want_code) {
            Ok(false)
        } else {
            Err(format!("{tag} expected `{want_code}`, got {codes:?}"))
        };
    }
    if unit.has_errors() {
        return Err(format!(
            "{tag} check failed:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        ));
    }
    if code.contains("@erased") {
        let er = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
        if !er.is_ok() {
            return Err(format!("{tag} check_unit_erased failed: {:?}", er.refusals));
        }
    }
    let f1 = format_source_canonical_with_mode(FileId(file_idx), code, dot)
        .map_err(|e| format!("{tag} format_source failed: {e}"))?;
    let f2 = format_source_canonical_with_mode(FileId(file_idx), &f1.formatted, dot)
        .map_err(|e| format!("{tag} second format_source failed: {e}"))?;
    if f1.formatted != f2.formatted {
        return Err(format!("{tag} format_source not idempotent"));
    }
    let expected = want_out.ok_or_else(|| format!("{tag} missing expectedOutput"))?;
    let run = |res| {
        jit::run_example(&unit, res, want_stdout)
            .map_err(|e| format!("{tag} JIT (residual={res}): {e}"))
    };
    let (pre, post) = (run(false)?, run(true)?);
    if pre.live_objects != 0 || post.live_objects != 0 {
        return Err(format!(
            "{tag} leaked objects: pre={}, post={}",
            pre.live_objects, post.live_objects
        ));
    }
    if pre.canonical != post.canonical || post.canonical != expected {
        return Err(format!(
            "{tag} want=`{expected}`, pre=`{}`, post=`{}`",
            pre.canonical, post.canonical
        ));
    }
    Ok(true)
}

fn audit_standalone_elf(topic_id: &str, sid: &str, tag: &str, code: &str) -> Result<(), String> {
    let unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        code,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .map_err(|e| format!("[{topic_id}/{sid}] ELF compile failed: {e}"))?;
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path.join(tag)))
        .map_err(|e| format!("[{topic_id}/{sid}] build_aot failed: {e}"))?;
    let elf_bytes = fs::read(&built.binary.path)
        .map_err(|e| format!("[{topic_id}/{sid}] read ELF failed: {e}"))?;
    zed_codegen::check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )
    .map_err(|e| format!("[{topic_id}/{sid}] check_standalone_elf failed: {e}"))?;
    let info = inspect_elf64(&elf_bytes).map_err(|e| format!("[{topic_id}/{sid}] elf: {e}"))?;
    let syms = info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str));
    if let Some(sym) = syms
        .into_iter()
        .find(|s| COMPILER_SYMBOL_DENYLIST.iter().any(|d| s.contains(d)))
    {
        return Err(format!("[{topic_id}/{sid}] leaked compiler symbol `{sym}`"));
    }
    Ok(())
}

#[test]
fn docs_content_manifest_schema_crosslinks_and_hygiene() -> Result<(), String> {
    let toc_topics = load_toc_topics()?;
    if toc_topics.len() < 26 {
        return Err(format!(
            "Expected >= 26 TOC topics, got {}",
            toc_topics.len()
        ));
    }
    let levels: BTreeMap<&str, i64> = toc_topics
        .iter()
        .map(|t| (t.id.as_str(), t.bfs_level))
        .collect();
    let index_raw =
        fs::read_to_string(docs_pages_dir().join("index.json")).map_err(|e| e.to_string())?;
    check_public_hygiene("pages/index.json", &index_raw)?;
    let index_root = parse_json(&index_raw)?;
    if index_root
        .field("schemaVersion", "index")?
        .as_i64("schemaVersion")?
        != 1
        || !index_root.field("bfsOrder", "index")?.as_bool("bfsOrder")?
    {
        return Err("index.json header invalid".to_owned());
    }
    let manifest_pages = index_root.field("pages", "index")?.as_arr("index.pages")?;
    if manifest_pages.len() != toc_topics.len() {
        return Err(format!(
            "index {} != toc {}",
            manifest_pages.len(),
            toc_topics.len()
        ));
    }

    let mut expected_files = BTreeSet::from(["index.json".to_owned()]);
    let mut seen_ids = BTreeSet::new();
    for (idx, (toc, manifest)) in toc_topics.iter().zip(manifest_pages.iter()).enumerate() {
        let m_ctx = format!("index.pages[{idx}]");
        if manifest.str_field("id", &m_ctx)? != toc.id
            || manifest.str_field("tierId", &m_ctx)? != toc.tier_id
            || manifest.field("bfsLevel", &m_ctx)?.as_i64("bfsLevel")? != toc.bfs_level
            || manifest.str_field("anchor", &m_ctx)? != toc.anchor
            || manifest.str_field("title", &m_ctx)? != toc.title
            || manifest.str_field("path", &m_ctx)? != format!("pages/{}.json", toc.id)
            || manifest.opt_str("visualizerKind", &m_ctx)? != toc.viz_kind.as_deref()
        {
            return Err(format!("index.json mismatch for `{}`", toc.id));
        }
        expected_files.insert(format!("{}.json", toc.id));
        let (raw, page) = load_page_json(&toc.id)?;
        check_public_hygiene(&format!("pages/{}.json", toc.id), &raw)?;
        validate_page_structure(toc, &page, &levels, &mut seen_ids)?;
    }

    let actual_files: BTreeSet<String> = fs::read_dir(docs_pages_dir())
        .map_err(|e| e.to_string())?
        .map(|e| {
            e.map(|x| x.file_name().to_string_lossy().into_owned())
                .map_err(|x| x.to_string())
        })
        .collect::<Result<_, _>>()?;
    if actual_files != expected_files {
        return Err(format!(
            "pages mismatch: {expected_files:?} != {actual_files:?}"
        ));
    }
    if let Some(base) = toc_topics.iter().find(|t| t.id == "numbers-strings") {
        let (_, page) = load_page_json(&base.id)?;
        for (code, exp) in [
            (
                format!("{}x", base.example_code),
                base.example_expected.clone(),
            ),
            (
                base.example_code.clone(),
                format!("{}x", base.example_expected),
            ),
        ] {
            let mut t = base.clone();
            (t.example_code, t.example_expected) = (code, exp);
            if validate_page_structure(&t, &page, &levels, &mut BTreeSet::new()).is_ok() {
                return Err("tampered toc example must fail".to_owned());
            }
        }
    }
    Ok(())
}

#[test]
fn docs_content_all_zed_examples_and_experiments_parse_check_and_execute() -> Result<(), String> {
    if CheckConfig::default() != CheckConfig::UNIFORM_BLOCKS {
        return Err("Expected default CheckConfig::UNIFORM_BLOCKS".to_owned());
    }
    let toc_topics = load_toc_topics()?;
    let (mut file_idx, mut executed, mut error_demos) = (0_u32, 0_usize, 0_usize);
    let mut failures = Vec::new();

    for toc in &toc_topics {
        let (_, page) = load_page_json(&toc.id)?;
        for ex in page.field("examples", &toc.id)?.as_arr("examples")? {
            let sid = ex.str_field("id", &toc.id)?;
            match check_single_snippet(
                &toc.id,
                sid,
                ex.str_field("mode", sid)?,
                ex.str_field("code", sid)?,
                (
                    ex.opt_str("expectedOutput", sid)?,
                    ex.opt_str("expectedStdout", sid)?,
                ),
                None,
                file_idx,
            ) {
                Ok(true) => executed += 1,
                Ok(false) => error_demos += 1,
                Err(e) => failures.push(e),
            }
            file_idx = file_idx.saturating_add(1);
        }
        for exp in page.field("experiments", &toc.id)?.as_arr("experiments")? {
            let sid = exp.str_field("id", &toc.id)?;
            match check_single_snippet(
                &toc.id,
                sid,
                exp.str_field("mode", sid)?,
                exp.str_field("tryCode", sid)?,
                (
                    exp.opt_str("expectedOutput", sid)?,
                    exp.opt_str("expectedStdout", sid)?,
                ),
                exp.opt_str("expectedErrorCode", sid)?,
                file_idx,
            ) {
                Ok(true) => executed += 1,
                Ok(false) => error_demos += 1,
                Err(e) => failures.push(e),
            }
            file_idx = file_idx.saturating_add(1);
        }
    }
    if !failures.is_empty() {
        return Err(format!(
            "{} snippet failures:\n{}",
            failures.len(),
            failures.join("\n")
        ));
    }
    if executed < 50 || error_demos < 6 {
        return Err(format!(
            "Insufficient coverage: executed={executed}, error_demos={error_demos}"
        ));
    }
    println!("DOCS_CONTENT_SNIPPETS_OK:executed={executed}:error_demos={error_demos}");
    Ok(())
}

#[test]
fn docs_content_representative_four_way_differential_parity() -> Result<(), String> {
    let toc_topics = load_toc_topics()?;
    let mut verified = 0_usize;
    for toc in &toc_topics {
        let (_, page) = load_page_json(&toc.id)?;
        for ex in page.field("examples", &toc.id)?.as_arr("examples")? {
            let sid = ex.str_field("id", &toc.id)?;
            if !ex.opt_bool("parityCheck", sid)? {
                continue;
            }
            let code = ex.str_field("code", sid)?;
            let expected = ex.str_field("expectedOutput", sid)?;
            let tag = format!("docs_{}", sid.replace('-', "_"));
            let report = verify_differential_with_mode(
                &tag,
                code,
                &OracleConfig::default(),
                SyntaxMode::DotAssign,
            )
            .map_err(|e| format!("[{}/{}] 4-way parity failed: {e}", toc.id, sid))?;
            if report.max_check_executions > 1
                || report.aot_size_bytes >= MAX_STANDALONE_AOT_BYTES
                || report.kernel_canonical != expected
                || report.jit_pre_pe_canonical != expected
                || report.jit_post_pe_canonical != expected
                || report.aot_canonical != expected
            {
                return Err(format!("[{}/{}] parity mismatch: {report:?}", toc.id, sid));
            }
            audit_standalone_elf(&toc.id, sid, &tag, code)?;
            println!(
                "DOCS_PARITY_OK:{}/{}:{} B:{}",
                toc.id, sid, report.aot_size_bytes, report.aot_canonical
            );
            verified += 1;
        }
    }
    if verified < 6 {
        return Err(format!(
            "Expected >= 6 representative parity examples, got {verified}"
        ));
    }
    Ok(())
}

#[test]
fn docs_content_visualizer_payloads_render_cleanly_in_node() -> Result<(), String> {
    let site = docs_site_dir();
    let script = r#"
import fs from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';

const siteDir = process.argv[1];
const mapMod = await import(pathToFileURL(path.join(siteDir, 'visualizers/map_table.js')).href);
const dagMod = await import(pathToFileURL(path.join(siteDir, 'visualizers/dag_viz.js')).href);
const dataMod = await import(pathToFileURL(path.join(siteDir, 'visualizers/data_viz.js')).href);
const renderers = {
  dag: dagMod.renderDdgSvg,
  wavefront: dagMod.renderWavefrontSvg,
  frame_ring: dagMod.renderFrameRingSvg,
  dbsp: dagMod.renderDbspWaveSvg,
  persistent_tree: dataMod.renderPersistentTreeSvg,
  type_lattice: dataMod.renderTypeLatticeSvg,
  tensor_layout: dataMod.renderTensorLayoutSvg,
  units: dataMod.renderUnitsSvg,
};

const idx = JSON.parse(fs.readFileSync(path.join(siteDir, 'pages/index.json'), 'utf8'));
let vizPages = 0;
let presetsRendered = 0;
for (const entry of idx.pages) {
  const page = JSON.parse(fs.readFileSync(path.join(siteDir, entry.path), 'utf8'));
  if (!page.visualizer) continue;
  vizPages += 1;
  const kind = page.visualizer.kind;
  for (const preset of page.visualizer.presets) {
    const p = preset.payload;
    if (kind === 'map_table') {
      const parsed = mapMod.parseKeypathInput(JSON.stringify(p));
      const nested = mapMod.renderNestedMapTable(parsed);
      const pivot = mapMod.renderPivotMapTable(parsed);
      if (!nested.includes('<table') || !nested.includes('colspan=') || !pivot.includes('<table')) {
        throw new Error(`${page.id}/${preset.label}: invalid map_table HTML`);
      }
    } else {
      const fn = renderers[kind];
      if (!fn) throw new Error(`${page.id}: unknown kind ${kind}`);
      const svg = fn(p);
      if (!svg.startsWith('<svg') || !svg.endsWith('</svg>')) {
        throw new Error(`${page.id}/${preset.label}: invalid ${kind} SVG`);
      }
    }
    presetsRendered += 1;
  }
}
console.log(`DOCS_CONTENT_VIZ_OK:${vizPages}:${presetsRendered}`);
"#;

    let out = Command::new("node")
        .args(["--input-type=module", "-e", script])
        .arg(&site)
        .output()
        .map_err(|e| format!("Failed invoking node: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !out.status.success() || !stdout.contains("DOCS_CONTENT_VIZ_OK:12:") {
        return Err(format!(
            "Node visualizer check failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        ));
    }
    Ok(())
}
