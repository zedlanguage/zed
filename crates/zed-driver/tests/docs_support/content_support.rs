//! JSON parser, TOC/page manifest loaders, and public hygiene audit helpers
//! for `r9_docs_content_check`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Debug, Clone)]
pub(crate) enum JsonVal {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    pub(crate) fn as_obj(&self, ctx: &str) -> Result<&BTreeMap<String, JsonVal>, String> {
        match self {
            Self::Obj(m) => Ok(m),
            _ => Err(format!("{ctx}: expected JSON object")),
        }
    }
    pub(crate) fn as_arr(&self, ctx: &str) -> Result<&[JsonVal], String> {
        match self {
            Self::Arr(a) => Ok(a),
            _ => Err(format!("{ctx}: expected JSON array")),
        }
    }
    pub(crate) fn as_str(&self, ctx: &str) -> Result<&str, String> {
        match self {
            Self::Str(s) => Ok(s),
            _ => Err(format!("{ctx}: expected JSON string")),
        }
    }
    pub(crate) fn as_i64(&self, ctx: &str) -> Result<i64, String> {
        match self {
            Self::Num(s) => s
                .parse::<i64>()
                .map_err(|e| format!("{ctx}: int `{s}`: {e}")),
            _ => Err(format!("{ctx}: expected JSON integer")),
        }
    }
    pub(crate) fn as_bool(&self, ctx: &str) -> Result<bool, String> {
        match self {
            Self::Bool(b) => Ok(*b),
            _ => Err(format!("{ctx}: expected JSON boolean")),
        }
    }
    pub(crate) fn field(&self, key: &str, ctx: &str) -> Result<&JsonVal, String> {
        self.as_obj(ctx)?
            .get(key)
            .ok_or_else(|| format!("{ctx}: missing `{key}`"))
    }
    pub(crate) fn str_field(&self, key: &str, ctx: &str) -> Result<&str, String> {
        self.field(key, ctx)?.as_str(&format!("{ctx}.{key}"))
    }
    pub(crate) fn opt_str(&self, key: &str, ctx: &str) -> Result<Option<&str>, String> {
        match self.as_obj(ctx)?.get(key) {
            None | Some(Self::Null) => Ok(None),
            Some(v) => v.as_str(&format!("{ctx}.{key}")).map(Some),
        }
    }
    pub(crate) fn opt_bool(&self, key: &str, ctx: &str) -> Result<bool, String> {
        match self.as_obj(ctx)?.get(key) {
            None | Some(Self::Null) => Ok(false),
            Some(v) => v.as_bool(&format!("{ctx}.{key}")),
        }
    }
    pub(crate) fn str_vec(&self, ctx: &str) -> Result<Vec<String>, String> {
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

pub(crate) fn parse_json(src: &str) -> Result<JsonVal, String> {
    JsonParser::new(src).parse_root()
}

pub(crate) fn docs_site_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/site")
}

pub(crate) fn docs_pages_dir() -> PathBuf {
    docs_site_dir().join("pages")
}

#[derive(Clone)]
pub(crate) struct TocTopicMeta {
    pub(crate) id: String,
    pub(crate) tier_id: String,
    pub(crate) bfs_level: i64,
    pub(crate) anchor: String,
    pub(crate) title: String,
    pub(crate) summary: String,
    pub(crate) highlights: Vec<String>,
    pub(crate) viz_kind: Option<String>,
    pub(crate) viz_title: Option<String>,
    pub(crate) example_code: String,
    pub(crate) example_expected: String,
    pub(crate) example_types: Vec<String>,
}

pub(crate) fn load_toc_topics() -> Result<Vec<TocTopicMeta>, String> {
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

pub(crate) fn load_page_json(topic_id: &str) -> Result<(String, JsonVal), String> {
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

pub(crate) fn check_public_hygiene(label: &str, text: &str) -> Result<(), String> {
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

pub(crate) struct TempDirGuard {
    pub(crate) path: PathBuf,
}

impl TempDirGuard {
    pub(crate) fn new(tag: &str) -> Result<Self, String> {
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
