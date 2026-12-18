//! Zero-dependency RFC-8259 JSON parser, LSP framing, and UTF-16 line/column utilities.

#![forbid(unsafe_code)]

use std::io::Write;
use zed_hash::FastHashMap;
/// Parsed RFC-8259 JSON value for LSP JSON-RPC 2.0 requests and notifications.
pub(crate) enum JsonVal {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(FastHashMap<String, JsonVal>),
}

impl JsonVal {
    pub(crate) fn as_obj(&self) -> Option<&FastHashMap<String, JsonVal>> {
        let Self::Obj(m) = self else { return None };
        Some(m)
    }
    pub(crate) fn as_arr(&self) -> Option<&[JsonVal]> {
        let Self::Arr(v) = self else { return None };
        Some(v)
    }
    pub(crate) fn as_bool(&self) -> Option<bool> {
        let Self::Bool(b) = self else { return None };
        Some(*b)
    }
    pub(crate) fn as_str(&self) -> Option<&str> {
        let Self::Str(s) = self else { return None };
        Some(s.as_str())
    }
    pub(crate) fn as_usize(&self) -> Option<usize> {
        let Self::Num(s) = self else { return None };
        s.parse::<usize>().ok()
    }

    pub(crate) fn get(&self, key: &str) -> Option<&JsonVal> {
        self.as_obj()?.get(key)
    }

    fn drain_nested(&mut self, stack: &mut Vec<Self>) {
        let keep = |v: &Self| {
            matches!(v, Self::Arr(a) if !a.is_empty()) || matches!(v, Self::Obj(m) if !m.is_empty())
        };
        match self {
            Self::Arr(v) => stack.extend(std::mem::take(v).into_iter().filter(keep)),
            Self::Obj(m) => stack.extend(std::mem::take(m).into_values().filter(keep)),
            _ => {}
        }
    }
}

impl Drop for JsonVal {
    fn drop(&mut self) {
        if matches!(self, Self::Arr(a) if !a.is_empty())
            || matches!(self, Self::Obj(m) if !m.is_empty())
        {
            let mut stack = Vec::new();
            self.drain_nested(&mut stack);
            while let Some(mut n) = stack.pop() {
                n.drain_nested(&mut stack);
            }
        }
    }
}

/// JSON-RPC 2.0 request identifier (`string`, `number`, or `null`).
pub(crate) enum RpcId {
    Null,
    Num(String),
    Str(String),
}

impl RpcId {
    pub(crate) fn from_val(v: &JsonVal) -> Option<Self> {
        match v {
            JsonVal::Null => Some(Self::Null),
            JsonVal::Num(n) => Some(Self::Num(n.clone())),
            JsonVal::Str(s) => Some(Self::Str(s.clone())),
            _ => None,
        }
    }
}

enum ParseFrame {
    Arr(Vec<JsonVal>),
    Obj(FastHashMap<String, JsonVal>, String),
}

struct JsonReader<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonReader<'a> {
    fn skip_ws(&mut self) {
        while matches!(self.bytes.get(self.pos), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.pos += 1;
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        let mut acc = 0u16;
        for _ in 0..4 {
            let b = *self.bytes.get(self.pos).ok_or("truncated unicode escape")?;
            self.pos += 1;
            let digit = match b {
                b'0'..=b'9' => u16::from(b - b'0'),
                b'a'..=b'f' => u16::from(b - b'a' + 10),
                b'A'..=b'F' => u16::from(b - b'A' + 10),
                _ => return Err("invalid hex digit in unicode escape".to_owned()),
            };
            acc = (acc << 4) | digit;
        }
        Ok(acc)
    }

    fn parse_unicode_escape(&mut self, out: &mut String) -> Result<(), String> {
        let unit = self.parse_hex4()?;
        let code = if (0xD800..=0xDBFF).contains(&unit) {
            if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                return Err("unpaired high surrogate".to_owned());
            }
            self.pos += 2;
            let low = self.parse_hex4()?;
            if !(0xDC00..=0xDFFF).contains(&low) {
                return Err("invalid low surrogate".to_owned());
            }
            0x10000 + ((u32::from(unit) - 0xD800) << 10) + (u32::from(low) - 0xDC00)
        } else {
            u32::from(unit)
        };
        out.push(char::from_u32(code).ok_or("unpaired low surrogate")?);
        Ok(())
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err("expected string quote".to_owned());
        }
        self.pos += 1;
        let start = self.pos;
        let mut out: Option<String> = None;
        while let Some(&b) = self.bytes.get(self.pos) {
            if b == b'"' {
                let res = out.unwrap_or_else(|| self.src[start..self.pos].to_owned());
                self.pos += 1;
                return Ok(res);
            }
            if b == b'\\' {
                let buf = out.get_or_insert_with(|| self.src[start..self.pos].to_owned());
                self.pos += 1;
                let esc = *self.bytes.get(self.pos).ok_or("dangling escape")?;
                self.pos += 1;
                match esc {
                    b'"' | b'\\' | b'/' => buf.push(char::from(esc)),
                    b'b' => buf.push('\u{0008}'),
                    b'f' => buf.push('\u{000C}'),
                    b'n' => buf.push('\n'),
                    b'r' => buf.push('\r'),
                    b't' => buf.push('\t'),
                    b'u' => self.parse_unicode_escape(buf)?,
                    _ => return Err("unknown string escape".to_owned()),
                }
                continue;
            }
            if b < 0x20 {
                return Err("unescaped control byte in string".to_owned());
            }
            let seg = self.pos;
            while self
                .bytes
                .get(self.pos)
                .is_some_and(|&c| c >= 0x20 && c != b'"' && c != b'\\')
            {
                self.pos += 1;
            }
            if let Some(buf) = out.as_mut() {
                buf.push_str(&self.src[seg..self.pos]);
            }
        }
        Err("unterminated string".to_owned())
    }

    fn eat_digits(&mut self) -> usize {
        let d0 = self.pos;
        while self.bytes.get(self.pos).is_some_and(u8::is_ascii_digit) {
            self.pos += 1;
        }
        self.pos - d0
    }

    fn parse_number(&mut self) -> Result<String, String> {
        let start = self.pos;
        self.pos += usize::from(self.bytes.get(self.pos) == Some(&b'-'));
        match self.bytes.get(self.pos) {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => _ = self.eat_digits(),
            _ => return Err("invalid number".to_owned()),
        }
        if self.bytes.get(self.pos) == Some(&b'.') {
            self.pos += 1;
            (self.eat_digits() > 0)
                .then_some(())
                .ok_or("missing fraction digits")?;
        }
        if matches!(self.bytes.get(self.pos), Some(b'e' | b'E')) {
            self.pos += 1 + usize::from(matches!(self.bytes.get(self.pos + 1), Some(b'+' | b'-')));
            (self.eat_digits() > 0)
                .then_some(())
                .ok_or("missing exponent digits")?;
        }
        Ok(self.src[start..self.pos].to_owned())
    }

    fn parse_keyword(&mut self, kw: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        (self.bytes.get(self.pos..self.pos + kw.len()) == Some(kw))
            .then(|| {
                self.pos += kw.len();
                val
            })
            .ok_or_else(|| "unexpected keyword".to_owned())
    }

    fn parse_obj_key(&mut self) -> Result<String, String> {
        self.skip_ws();
        let key = self.parse_string()?;
        self.skip_ws();
        (self.bytes.get(self.pos) == Some(&b':'))
            .then_some(())
            .ok_or("expected ':' after object key")?;
        self.pos += 1;
        Ok(key)
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        const MAX_JSON_DEPTH: usize = 65_536;
        let mut stack = Vec::with_capacity(8);
        loop {
            self.skip_ws();
            let b = *self.bytes.get(self.pos).ok_or("unexpected end of json")?;
            let val = match b {
                b'{' | b'[' => {
                    let is_obj = b == b'{';
                    let close = if is_obj { b'}' } else { b']' };
                    self.pos += 1;
                    self.skip_ws();
                    if self.bytes.get(self.pos) == Some(&close) {
                        self.pos += 1;
                        if is_obj {
                            JsonVal::Obj(FastHashMap::default())
                        } else {
                            JsonVal::Arr(Vec::new())
                        }
                    } else if stack.len() >= MAX_JSON_DEPTH {
                        return Err("json nesting depth exceeded".to_owned());
                    } else {
                        let frame = if is_obj {
                            ParseFrame::Obj(
                                FastHashMap::with_capacity_and_hasher(4, Default::default()),
                                self.parse_obj_key()?,
                            )
                        } else {
                            ParseFrame::Arr(Vec::with_capacity(4))
                        };
                        stack.push(frame);
                        continue;
                    }
                }
                b'"' => JsonVal::Str(self.parse_string()?),
                b't' => self.parse_keyword(b"true", JsonVal::Bool(true))?,
                b'f' => self.parse_keyword(b"false", JsonVal::Bool(false))?,
                b'n' => self.parse_keyword(b"null", JsonVal::Null)?,
                b'-' | b'0'..=b'9' => JsonVal::Num(self.parse_number()?),
                _ => return Err("unexpected json token".to_owned()),
            };
            if let Some(done) = self.unwind_frames(&mut stack, val)? {
                return Ok(done);
            }
        }
    }

    fn unwind_frames(
        &mut self,
        stack: &mut Vec<ParseFrame>,
        mut val: JsonVal,
    ) -> Result<Option<JsonVal>, String> {
        while let Some(frame) = stack.pop() {
            self.skip_ws();
            match frame {
                ParseFrame::Arr(mut items) => {
                    items.push(val);
                    match self.bytes.get(self.pos) {
                        Some(&b',') => {
                            self.pos += 1;
                            stack.push(ParseFrame::Arr(items));
                            return Ok(None);
                        }
                        Some(&b']') => {
                            self.pos += 1;
                            val = JsonVal::Arr(items);
                        }
                        _ => return Err("expected ',' or ']' in array".to_owned()),
                    }
                }
                ParseFrame::Obj(mut map, key) => {
                    map.insert(key, val);
                    match self.bytes.get(self.pos) {
                        Some(&b',') => {
                            self.pos += 1;
                            let next_key = self.parse_obj_key()?;
                            stack.push(ParseFrame::Obj(map, next_key));
                            return Ok(None);
                        }
                        Some(&b'}') => {
                            self.pos += 1;
                            val = JsonVal::Obj(map);
                        }
                        _ => return Err("expected ',' or '}' in object".to_owned()),
                    }
                }
            }
        }
        Ok(Some(val))
    }
}

/// Parses a complete RFC-8259 JSON document using an explicit iterative stack.
pub(crate) fn parse_json(src: &str) -> Result<JsonVal, String> {
    let mut r = JsonReader {
        src,
        bytes: src.as_bytes(),
        pos: 0,
    };
    let val = r.parse_value()?;
    r.skip_ws();
    if r.pos != r.bytes.len() {
        return Err("trailing tokens after json value".to_owned());
    }
    Ok(val)
}

pub(crate) use crate::lsp_workspace::read_lsp_frame;
/// Writes a single LSP `Content-Length` framed UTF-8 JSON message without heap allocation.
pub(crate) fn write_lsp_frame(writer: &mut dyn Write, body: &str) -> std::io::Result<()> {
    let mut buf = [0u8; 48];
    let n = {
        let mut c = std::io::Cursor::new(&mut buf[..]);
        write!(c, "Content-Length: {}\r\n\r\n", body.len())?;
        c.position() as usize
    };
    writer.write_all(&buf[..n])?;
    writer.write_all(body.as_bytes())?;
    writer.flush()
}

/// Metadata for a single source line located without allocating or scanning past it.
pub(crate) struct LineSpan<'a> {
    pub(crate) text: &'a str,
    pub(crate) has_newline: bool,
    pub(crate) is_crlf: bool,
}

fn make_line_span(source: &str, start: usize, nl: Option<usize>) -> LineSpan<'_> {
    let bytes = source.as_bytes();
    let is_crlf = nl.is_some_and(|p| p > start && bytes[p - 1] == b'\r');
    let end = nl.map_or(bytes.len(), |p| p - usize::from(is_crlf));
    LineSpan {
        text: &source[start..end],
        has_newline: nl.is_some(),
        is_crlf,
    }
}

/// Precomputed byte-offset line index for `O(1)` line-span and UTF-16 position lookup.
#[derive(Clone, Debug)]
pub(crate) struct LineIndex {
    starts: Vec<u32>,
}

impl LineIndex {
    /// Builds a line-start table in a single linear byte scan (`O(source.len())`).
    #[must_use]
    pub(crate) fn new(source: &str) -> Self {
        let mut starts = Vec::with_capacity((source.len() / 32).max(8));
        starts.push(0);
        starts.extend(
            source
                .bytes()
                .enumerate()
                .filter_map(|(i, b)| (b == b'\n').then_some((i + 1) as u32)),
        );
        Self { starts }
    }

    /// Converts an LSP `(line, utf16_char)` position into a clamped UTF-8 byte offset (`O(1)` ASCII).
    #[must_use]
    pub(crate) fn lsp_pos_to_byte_offset(&self, src: &str, line: usize, col: usize) -> usize {
        let Some(&start_u32) = self.starts.get(line) else {
            return src.len();
        };
        let start = start_u32 as usize;
        let nl = self.starts.get(line + 1).map(|&n| n as usize - 1);
        let span = make_line_span(src, start, nl);
        start + utf16_col_to_byte_offset(span.text, col)
    }

    /// Shifts subsequent line offsets after a newline-free single-line replacement.
    pub(crate) fn apply_single_line_edit(&mut self, line: usize, old_len: usize, new_len: usize) {
        let delta = new_len as isize - old_len as isize;
        for s in self.starts.iter_mut().skip(line + 1).filter(|_| delta != 0) {
            *s = (*s as isize + delta) as u32;
        }
    }
}

fn utf16_col_to_byte_offset(line: &str, utf16_col: usize) -> usize {
    if line.is_ascii() {
        return utf16_col.min(line.len());
    }
    let mut u16_pos = 0usize;
    for (byte_i, ch) in line.char_indices() {
        let w = ch.len_utf16();
        if u16_pos >= utf16_col || u16_pos + w > utf16_col {
            return byte_i;
        }
        u16_pos += w;
    }
    line.len()
}

/// Returns the `line_idx`-th 0-based line slice (without line ending) in `O(bytes up to line_idx)`.
#[must_use]
pub(crate) fn line_span_at(source: &str, line_idx: usize) -> Option<LineSpan<'_>> {
    let (bytes, mut start) = (source.as_bytes(), 0usize);
    for _ in 0..line_idx {
        start += bytes[start..].iter().position(|&b| b == b'\n')? + 1;
    }
    Some(make_line_span(
        source,
        start,
        bytes[start..]
            .iter()
            .position(|&b| b == b'\n')
            .map(|r| start + r),
    ))
}

/// Converts an LSP UTF-16 `character` offset on `line` to a Unicode scalar column.
#[must_use]
pub(crate) fn utf16_col_to_scalar_col(line: &str, utf16_col: usize) -> usize {
    if line.is_ascii() {
        utf16_col.min(line.len())
    } else {
        line[..utf16_col_to_byte_offset(line, utf16_col)]
            .chars()
            .count()
    }
}

/// Converts a Unicode scalar column on `line` to an LSP UTF-16 `character` offset.
#[must_use]
pub(crate) fn scalar_col_to_utf16_col(line: &str, scalar_col: usize) -> usize {
    if line.is_ascii() {
        scalar_col.min(line.len())
    } else {
        line.chars().take(scalar_col).map(char::len_utf16).sum()
    }
}

/// Returns the LSP `(end_line, end_utf16_char)` position covering all of `source`.
#[must_use]
pub(crate) fn full_doc_end_position(source: &str) -> (usize, usize) {
    let (mut line, mut last) = (0usize, 0usize);
    for (idx, _) in source.bytes().enumerate().filter(|&(_, b)| b == b'\n') {
        line += 1;
        last = idx + 1;
    }
    let rest = &source[last..];
    let tail = rest.strip_suffix('\r').unwrap_or(rest);
    let cols = if tail.is_ascii() {
        tail.len()
    } else {
        tail.encode_utf16().count()
    };
    (line, cols)
}

/// Converts an LSP `(line, utf16_char)` position into a clamped UTF-8 byte offset.
#[must_use]
pub(crate) fn lsp_pos_to_byte_offset(source: &str, line_idx: usize, utf16_col: usize) -> usize {
    line_span_at(source, line_idx).map_or(source.len(), |s| {
        (s.text.as_ptr() as usize - source.as_ptr() as usize)
            + utf16_col_to_byte_offset(s.text, utf16_col)
    })
}
