//! Zero-dependency RFC-8259 JSON parser, LSP `Content-Length` stdio framing,
//! and UTF-16 <-> Unicode scalar line/column utilities for `zedc lsp`
//! (`R9-04`, `design/02-03 §5`).

#![forbid(unsafe_code)]

use std::io::{BufRead, Write};

use zed_hash::FastHashMap;

/// Parsed RFC-8259 JSON value for LSP JSON-RPC 2.0 requests and notifications.
pub(crate) enum JsonVal {
    Null,
    Bool,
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

    fn has_children(&self) -> bool {
        matches!(self, Self::Arr(v) if !v.is_empty())
            || matches!(self, Self::Obj(m) if !m.is_empty())
    }

    fn drain_nested(&mut self, stack: &mut Vec<Self>) {
        match self {
            Self::Arr(v) => stack.extend(std::mem::take(v).into_iter().filter(Self::has_children)),
            Self::Obj(m) => {
                stack.extend(std::mem::take(m).into_values().filter(Self::has_children))
            }
            Self::Null | Self::Bool | Self::Num(_) | Self::Str(_) => {}
        }
    }
}

impl Drop for JsonVal {
    fn drop(&mut self) {
        if !self.has_children() {
            return;
        }
        let mut stack = Vec::new();
        self.drain_nested(&mut stack);
        while let Some(mut node) = stack.pop() {
            node.drain_nested(&mut stack);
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
        if (0xD800..=0xDBFF).contains(&unit) {
            if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                return Err("unpaired high surrogate".to_owned());
            }
            self.pos += 2;
            let low = self.parse_hex4()?;
            if !(0xDC00..=0xDFFF).contains(&low) {
                return Err("invalid low surrogate".to_owned());
            }
            let code = 0x10000 + ((u32::from(unit) - 0xD800) << 10) + (u32::from(low) - 0xDC00);
            let ch = char::from_u32(code).ok_or("invalid surrogate scalar")?;
            out.push(ch);
            return Ok(());
        }
        let ch = char::from_u32(u32::from(unit)).ok_or("unpaired low surrogate")?;
        out.push(ch);
        Ok(())
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err("expected string quote".to_owned());
        }
        self.pos += 1;
        let mut out = String::new();
        while let Some(&b) = self.bytes.get(self.pos) {
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = *self.bytes.get(self.pos).ok_or("dangling escape")?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => self.parse_unicode_escape(&mut out)?,
                    _ => return Err("unknown string escape".to_owned()),
                }
                continue;
            }
            if b < 0x20 {
                return Err("unescaped control byte in string".to_owned());
            }
            let start = self.pos;
            self.pos += 1;
            while let Some(&c) = self.bytes.get(self.pos) {
                if c == b'"' || c == b'\\' || c < 0x20 {
                    break;
                }
                self.pos += 1;
            }
            out.push_str(&self.src[start..self.pos]);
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
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        match self.bytes.get(self.pos) {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => {
                self.eat_digits();
            }
            _ => return Err("invalid number".to_owned()),
        }
        if self.bytes.get(self.pos) == Some(&b'.') {
            self.pos += 1;
            if self.eat_digits() == 0 {
                return Err("missing fraction digits".to_owned());
            }
        }
        if matches!(self.bytes.get(self.pos), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.bytes.get(self.pos), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if self.eat_digits() == 0 {
                return Err("missing exponent digits".to_owned());
            }
        }
        Ok(self.src[start..self.pos].to_owned())
    }

    fn parse_keyword(&mut self, kw: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        if self.bytes.get(self.pos..self.pos + kw.len()) == Some(kw) {
            self.pos += kw.len();
            Ok(val)
        } else {
            Err("unexpected keyword".to_owned())
        }
    }

    fn parse_obj_key(&mut self) -> Result<String, String> {
        self.skip_ws();
        let key = self.parse_string()?;
        self.skip_ws();
        if self.bytes.get(self.pos) != Some(&b':') {
            return Err("expected ':' after object key".to_owned());
        }
        self.pos += 1;
        Ok(key)
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        let mut stack: Vec<ParseFrame> = Vec::new();
        loop {
            self.skip_ws();
            let b = *self.bytes.get(self.pos).ok_or("unexpected end of json")?;
            let val = match b {
                b'{' => {
                    self.pos += 1;
                    self.skip_ws();
                    if self.bytes.get(self.pos) == Some(&b'}') {
                        self.pos += 1;
                        JsonVal::Obj(FastHashMap::default())
                    } else {
                        let key = self.parse_obj_key()?;
                        stack.push(ParseFrame::Obj(FastHashMap::default(), key));
                        continue;
                    }
                }
                b'[' => {
                    self.pos += 1;
                    self.skip_ws();
                    if self.bytes.get(self.pos) == Some(&b']') {
                        self.pos += 1;
                        JsonVal::Arr(Vec::new())
                    } else {
                        stack.push(ParseFrame::Arr(Vec::new()));
                        continue;
                    }
                }
                b'"' => JsonVal::Str(self.parse_string()?),
                b't' => self.parse_keyword(b"true", JsonVal::Bool)?,
                b'f' => self.parse_keyword(b"false", JsonVal::Bool)?,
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

fn invalid_frame(msg: &str) -> std::io::Error {
    std::io::Error::new(std::io::ErrorKind::InvalidData, msg)
}

/// Reads a single LSP `Content-Length` framed UTF-8 JSON message from `reader`.
/// Returns `Ok(None)` on clean EOF before any header bytes.
pub(crate) fn read_lsp_frame(reader: &mut dyn BufRead) -> std::io::Result<Option<String>> {
    let mut content_length: Option<usize> = None;
    let mut saw_any = false;
    let mut header = String::new();
    loop {
        header.clear();
        let n = reader.read_line(&mut header)?;
        if n == 0 {
            return if saw_any {
                Err(invalid_frame("unexpected eof in lsp headers"))
            } else {
                Ok(None)
            };
        }
        let trimmed = header.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            if !saw_any {
                continue;
            }
            break;
        }
        saw_any = true;
        if let Some((name, val)) = trimmed.split_once(':')
            && name.trim().eq_ignore_ascii_case("Content-Length")
        {
            let Ok(parsed) = val.trim().parse::<usize>() else {
                return Err(invalid_frame("invalid Content-Length"));
            };
            content_length = Some(parsed);
        }
    }
    const MAX_LSP_FRAME_BYTES: usize = 64 * 1024 * 1024;
    let len = content_length.ok_or_else(|| invalid_frame("missing Content-Length header"))?;
    if len > MAX_LSP_FRAME_BYTES {
        return Err(invalid_frame("Content-Length exceeds maximum frame size"));
    }
    let mut buf = Vec::new();
    buf.try_reserve_exact(len)
        .map_err(|_| invalid_frame("Content-Length exceeds available memory"))?;
    buf.resize(len, 0u8);
    reader.read_exact(&mut buf)?;
    String::from_utf8(buf)
        .map(Some)
        .map_err(|_| invalid_frame("non-utf8 lsp body"))
}

/// Writes a single LSP `Content-Length` framed UTF-8 JSON message and flushes.
pub(crate) fn write_lsp_frame(writer: &mut dyn Write, body: &str) -> std::io::Result<()> {
    write!(writer, "Content-Length: {}\r\n\r\n{body}", body.len())?;
    writer.flush()
}

/// Metadata for a single source line located without allocating or scanning past it.
pub(crate) struct LineSpan<'a> {
    pub(crate) text: &'a str,
    pub(crate) has_newline: bool,
    pub(crate) is_crlf: bool,
}

/// Returns the `line_idx`-th 0-based line slice (without line ending) in
/// `O(bytes up to line_idx)` time with zero heap allocation.
#[must_use]
pub(crate) fn line_span_at(source: &str, line_idx: usize) -> Option<LineSpan<'_>> {
    let bytes = source.as_bytes();
    let mut cur_line = 0usize;
    let mut start = 0usize;
    while cur_line < line_idx {
        let rel = bytes[start..].iter().position(|&b| b == b'\n')?;
        start += rel + 1;
        cur_line += 1;
    }
    let (text_end, has_newline, is_crlf) = match bytes[start..].iter().position(|&b| b == b'\n') {
        Some(rel) => {
            let nl = start + rel;
            let cr = nl > start && bytes[nl - 1] == b'\r';
            (nl - usize::from(cr), true, cr)
        }
        None => (bytes.len(), false, false),
    };
    Some(LineSpan {
        text: &source[start..text_end],
        has_newline,
        is_crlf,
    })
}

/// Converts an LSP UTF-16 `character` offset on `line` to a Unicode scalar column.
#[must_use]
pub(crate) fn utf16_col_to_scalar_col(line: &str, utf16_col: usize) -> usize {
    let mut u16_pos = 0usize;
    let mut scalar_pos = 0usize;
    for ch in line.chars() {
        let w = ch.len_utf16();
        if u16_pos >= utf16_col || u16_pos + w > utf16_col {
            break;
        }
        u16_pos += w;
        scalar_pos += 1;
    }
    scalar_pos
}

/// Converts a Unicode scalar column on `line` to an LSP UTF-16 `character` offset.
#[must_use]
pub(crate) fn scalar_col_to_utf16_col(line: &str, scalar_col: usize) -> usize {
    line.chars().take(scalar_col).map(char::len_utf16).sum()
}

/// Returns the LSP `(end_line, end_utf16_char)` position covering all of `source`.
#[must_use]
pub(crate) fn full_doc_end_position(source: &str) -> (usize, usize) {
    let mut line = 0usize;
    let mut last_start = 0usize;
    for (idx, b) in source.bytes().enumerate() {
        if b == b'\n' {
            line += 1;
            last_start = idx + 1;
        }
    }
    let raw_tail = &source[last_start..];
    let tail = raw_tail.strip_suffix('\r').unwrap_or(raw_tail);
    (line, tail.encode_utf16().count())
}

/// Converts an LSP `(line, utf16_char)` position into a clamped UTF-8 byte offset.
#[must_use]
pub(crate) fn lsp_pos_to_byte_offset(source: &str, line_idx: usize, utf16_col: usize) -> usize {
    let Some(span) = line_span_at(source, line_idx) else {
        return source.len();
    };
    let start = span.text.as_ptr() as usize - source.as_ptr() as usize;
    let mut u16_pos = 0usize;
    for (byte_i, ch) in span.text.char_indices() {
        let w = ch.len_utf16();
        if u16_pos >= utf16_col || u16_pos + w > utf16_col {
            return start + byte_i;
        }
        u16_pos += w;
    }
    start + span.text.len()
}
