//! Deterministic zero-dependency RFC 8259 JSON builder and canonical source hashing
//! shared by all `zedc` agent-facing CLI subcommands (`R3-02h/diag-cli-agent`).

use std::fmt::Write as _;

use zed_hash::{Digest, Domain, Hasher};

/// Computes the canonical framed BLAKE3 digest of raw `.zed` source bytes.
#[must_use]
pub fn hash_source(source: &str) -> Digest {
    let mut hasher = Hasher::new(Domain::Source);
    hasher.write_bytes(source.as_bytes());
    hasher.finish()
}

/// Computes the lowercase 64-character BLAKE3 hex digest of raw `.zed` source text.
#[must_use]
pub fn hash_source_hex(source: &str) -> String {
    hash_source(source).to_hex()
}

/// Computes a framed BLAKE3 digest for a single AST or interface payload under `domain`.
#[must_use]
pub fn hash_framed_str(domain: Domain, tag: &str, payload: &str) -> Digest {
    let mut hasher = Hasher::new(domain);
    hasher.write_str(tag);
    hasher.write_str(payload);
    hasher.finish()
}

/// Appends a quoted, RFC 8259 escaped JSON string literal to `out`.
pub fn write_json_str(out: &mut String, text: &str) {
    out.push('"');
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Minimal deterministic JSON object/array writer with exact key ordering and zero allocations
/// beyond its single output [`String`] buffer.
#[derive(Clone, Debug, Default)]
pub struct JsonWriter {
    buf: String,
    need_comma: Vec<bool>,
}

impl JsonWriter {
    /// Creates a new writer pre-allocated with `capacity` bytes.
    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            buf: String::with_capacity(capacity),
            need_comma: Vec::with_capacity(8),
        }
    }

    /// Consumes the writer and returns the completed JSON string.
    #[must_use]
    pub fn finish(self) -> String {
        self.buf
    }

    /// Opens a JSON object `{`.
    pub fn begin_obj(&mut self) {
        self.emit_elem_sep();
        self.buf.push('{');
        self.need_comma.push(false);
    }

    /// Closes a JSON object `}`.
    pub fn end_obj(&mut self) {
        let _ = self.need_comma.pop();
        self.buf.push('}');
    }

    /// Opens a JSON array `[`.
    pub fn begin_arr(&mut self) {
        self.emit_elem_sep();
        self.buf.push('[');
        self.need_comma.push(false);
    }

    /// Closes a JSON array `]`.
    pub fn end_arr(&mut self) {
        let _ = self.need_comma.pop();
        self.buf.push(']');
    }

    /// Writes an object field key followed by `:`.
    pub fn key(&mut self, name: &str) {
        self.emit_elem_sep();
        write_json_str(&mut self.buf, name);
        self.buf.push(':');
        if let Some(flag) = self.need_comma.last_mut() {
            *flag = false;
        }
    }

    /// Writes a standalone JSON string element (inside an array or after [`Self::key`]).
    pub fn str_val(&mut self, value: &str) {
        self.emit_elem_sep();
        write_json_str(&mut self.buf, value);
    }

    /// Writes a pre-validated raw JSON literal (e.g. a batch rendered by `zed-diag`).
    pub fn raw_val(&mut self, raw_json: &str) {
        self.emit_elem_sep();
        self.buf.push_str(raw_json);
    }

    /// Writes `"name":"value"`.
    pub fn field_str(&mut self, name: &str, value: &str) {
        self.key(name);
        self.str_val(value);
    }

    /// Writes `"name":"value"` or `"name":null`.
    pub fn field_opt_str(&mut self, name: &str, value: Option<&str>) {
        self.key(name);
        match value {
            Some(v) => self.str_val(v),
            None => self.raw_val("null"),
        }
    }

    /// Writes `"name":<u64>`.
    pub fn field_u64(&mut self, name: &str, value: u64) {
        self.key(name);
        self.emit_elem_sep();
        let _ = write!(self.buf, "{value}");
    }

    /// Writes `"name":<usize>`.
    pub fn field_usize(&mut self, name: &str, value: usize) {
        self.key(name);
        self.emit_elem_sep();
        let _ = write!(self.buf, "{value}");
    }

    /// Writes `"name":true` or `"name":false`.
    pub fn field_bool(&mut self, name: &str, value: bool) {
        self.key(name);
        self.raw_val(if value { "true" } else { "false" });
    }

    /// Writes `"name":<raw_json>`.
    pub fn field_raw(&mut self, name: &str, raw_json: &str) {
        self.key(name);
        self.raw_val(raw_json);
    }

    /// Opens an object field value `"name":{`.
    pub fn begin_field_obj(&mut self, name: &str) {
        self.key(name);
        self.begin_obj();
    }

    /// Opens an array field value `"name":[`.
    pub fn begin_field_arr(&mut self, name: &str) {
        self.key(name);
        self.begin_arr();
    }

    fn emit_elem_sep(&mut self) {
        if let Some(flag) = self.need_comma.last_mut() {
            if *flag {
                self.buf.push(',');
            } else {
                *flag = true;
            }
        }
    }
}
