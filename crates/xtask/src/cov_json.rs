//! Zero-dependency JSON parser for `llvm-cov export --summary-only` and
//! `cargo --message-format=json` executable extraction.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail};

/// Exact unrounded integer coverage counts for one metric (`regions`, `functions`, or `lines`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct MetricCounts {
    pub(crate) count: u64,
    pub(crate) covered: u64,
}

/// Exact unrounded per-file coverage summary parsed from `llvm-cov export --summary-only`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct FileCoverage {
    pub(crate) filename: String,
    pub(crate) regions: MetricCounts,
    pub(crate) functions: MetricCounts,
    pub(crate) lines: MetricCounts,
}

#[derive(Debug, PartialEq)]
enum JsonVal {
    Null,
    Bool(bool),
    Int(u64),
    OtherNum,
    Str(String),
    Array(Vec<JsonVal>),
    Object(BTreeMap<String, JsonVal>),
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self
            .bytes
            .get(self.pos)
            .is_some_and(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
        {
            self.pos += 1;
        }
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonVal> {
        if depth > 64 {
            bail!("JSON nesting depth exceeded 64");
        }
        self.skip_ws();
        let Some(&b) = self.bytes.get(self.pos) else {
            bail!("unexpected end of JSON input");
        };
        match b {
            b'"' => self.parse_string().map(JsonVal::Str),
            b'{' => self.parse_object(depth + 1),
            b'[' => self.parse_array(depth + 1),
            b't' => self.consume_lit(b"true", JsonVal::Bool(true)),
            b'f' => self.consume_lit(b"false", JsonVal::Bool(false)),
            b'n' => self.consume_lit(b"null", JsonVal::Null),
            b'-' | b'0'..=b'9' => self.parse_number(),
            other => bail!(
                "unexpected JSON byte `0x{other:02x}` at offset {}",
                self.pos
            ),
        }
    }

    fn consume_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            bail!("invalid JSON literal at offset {}", self.pos);
        }
    }

    fn parse_string(&mut self) -> Result<String> {
        self.pos += 1; // opening '"'
        let mut out = String::new();
        while let Some(&b) = self.bytes.get(self.pos) {
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                let Some(&esc) = self.bytes.get(self.pos) else {
                    bail!("unterminated JSON escape");
                };
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let hex = self
                            .bytes
                            .get(self.pos..self.pos + 4)
                            .and_then(|s| std::str::from_utf8(s).ok())
                            .context("truncated \\u escape in JSON")?;
                        let code = u32::from_str_radix(hex, 16)
                            .context("invalid hex in \\u JSON escape")?;
                        self.pos += 4;
                        out.push(char::from_u32(code).unwrap_or(char::REPLACEMENT_CHARACTER));
                    }
                    _ => bail!("unsupported JSON escape `\\{}`", esc as char),
                }
            } else if b < 0x80 {
                out.push(b as char);
            } else {
                let start = self.pos - 1;
                let end = self.bytes.len().min(start + 4);
                let chunk = self.bytes[start..end].utf8_chunks().next();
                let ch = chunk
                    .and_then(|c| c.valid().chars().next())
                    .context("invalid UTF-8 inside JSON string")?;
                self.pos = start + ch.len_utf8();
                out.push(ch);
            }
        }
        bail!("unterminated JSON string");
    }

    fn parse_number(&mut self) -> Result<JsonVal> {
        let start = self.pos;
        let mut is_int = true;
        if self.bytes.get(self.pos) == Some(&b'-') {
            is_int = false;
            self.pos += 1;
        }
        while let Some(&b) = self.bytes.get(self.pos) {
            match b {
                b'0'..=b'9' => self.pos += 1,
                b'.' | b'e' | b'E' | b'+' | b'-' => {
                    is_int = false;
                    self.pos += 1;
                }
                _ => break,
            }
        }
        let slice = std::str::from_utf8(&self.bytes[start..self.pos])
            .context("invalid UTF-8 in JSON number")?;
        if is_int {
            let n = slice
                .parse::<u64>()
                .with_context(|| format!("invalid JSON u64 `{slice}`"))?;
            Ok(JsonVal::Int(n))
        } else {
            let parsed = slice
                .parse::<f64>()
                .ok()
                .filter(|v| v.is_finite())
                .with_context(|| format!("invalid JSON number `{slice}`"))?;
            let _ = parsed;
            Ok(JsonVal::OtherNum)
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonVal> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b']') {
            self.pos += 1;
            return Ok(JsonVal::Array(items));
        }
        loop {
            items.push(self.parse_value(depth)?);
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Array(items));
                }
                _ => bail!("expected `,` or `]` in JSON array at offset {}", self.pos),
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonVal> {
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            return Ok(JsonVal::Object(map));
        }
        loop {
            self.skip_ws();
            if self.bytes.get(self.pos) != Some(&b'"') {
                bail!("expected string key in JSON object at offset {}", self.pos);
            }
            let key = self.parse_string()?;
            self.skip_ws();
            if self.bytes.get(self.pos) != Some(&b':') {
                bail!("expected `:` after JSON key `{key}`");
            }
            self.pos += 1;
            let val = self.parse_value(depth)?;
            map.insert(key, val);
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Object(map));
                }
                _ => bail!("expected `,` or `}}` in JSON object at offset {}", self.pos),
            }
        }
    }
}

fn expect_obj<'a>(val: &'a JsonVal, ctx: &str) -> Result<&'a BTreeMap<String, JsonVal>> {
    match val {
        JsonVal::Object(m) => Ok(m),
        _ => bail!("expected JSON object for `{ctx}`"),
    }
}

fn expect_u64(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<u64> {
    match obj.get(key) {
        Some(JsonVal::Int(n)) => Ok(*n),
        _ => bail!("missing integer field `{key}` in llvm-cov summary"),
    }
}

fn extract_metric(summary: &BTreeMap<String, JsonVal>, metric: &str) -> Result<MetricCounts> {
    let section = summary
        .get(metric)
        .with_context(|| format!("missing `{metric}` section in llvm-cov summary"))?;
    let obj = expect_obj(section, metric)?;
    let count = expect_u64(obj, "count")?;
    let covered = expect_u64(obj, "covered")?;
    if covered > count {
        bail!("invalid `{metric}` counts: covered ({covered}) exceeds count ({count})");
    }
    Ok(MetricCounts { count, covered })
}

/// Parses `llvm-cov export --summary-only` JSON into exact unrounded per-file
/// `regions`, `functions`, and `lines` counts.
pub(crate) fn parse_llvm_cov_export(json: &str) -> Result<Vec<FileCoverage>> {
    let mut parser = JsonParser::new(json);
    let root = parser.parse_value(0)?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        bail!("unexpected trailing JSON content at offset {}", parser.pos);
    }
    let root_obj = expect_obj(&root, "root")?;
    let Some(JsonVal::Array(data_entries)) = root_obj.get("data") else {
        bail!("llvm-cov export missing `data` array");
    };
    let mut out = Vec::new();
    for entry in data_entries {
        let entry_obj = expect_obj(entry, "data[]")?;
        let Some(JsonVal::Array(files)) = entry_obj.get("files") else {
            bail!("llvm-cov export data entry missing `files` array");
        };
        for file_val in files {
            let file_obj = expect_obj(file_val, "files[]")?;
            let Some(JsonVal::Str(filename)) = file_obj.get("filename") else {
                bail!("llvm-cov export file entry missing string `filename`");
            };
            let summary_val = file_obj
                .get("summary")
                .context("llvm-cov export file entry missing `summary`")?;
            let summary = expect_obj(summary_val, "summary")?;
            out.push(FileCoverage {
                filename: filename.clone(),
                regions: extract_metric(summary, "regions")?,
                functions: extract_metric(summary, "functions")?,
                lines: extract_metric(summary, "lines")?,
            });
        }
    }
    Ok(out)
}

/// Extracts the non-empty `"executable"` path from a `cargo --message-format=json` line.
pub(crate) fn extract_json_executable(line: &str) -> Option<String> {
    let mut parser = JsonParser::new(line);
    let Ok(JsonVal::Object(obj)) = parser.parse_value(0) else {
        return None;
    };
    match obj.get("executable") {
        Some(JsonVal::Str(s)) if !s.is_empty() => Some(s.clone()),
        _ => None,
    }
}
