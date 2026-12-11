//! Leaf text matchers (`Literal`, `CharClass`, text `Scalar`), value arena
//! node builders, and diagnostic failure tracking for [`super::engine`].

#![forbid(unsafe_code)]

use zed_intern::SymId;

use super::compile::{CompiledUserGrammar, UserRuleId};
use super::ir::{CharClass, ScalarType};
use super::value::{ParsedField, ParsedNode, ParsedValueId, ScalarValue};

/// Value event pushed onto the engine's temporary capture stack.
#[derive(Clone, Copy, Debug)]
pub(super) enum CaptureEvent {
    Value(ParsedValueId),
    Field(SymId, ParsedValueId),
    Branch(u32),
}

/// Optional failure-capture context used ONLY on the diagnostic pass after a parse fails.
pub(super) struct DiagCollector {
    pub(super) target_pos: usize,
    pub(super) expected: Vec<String>,
    pub(super) open: Vec<UserRuleId>,
    pub(super) open_captured: bool,
}

impl DiagCollector {
    pub(super) fn new(target_pos: usize) -> Self {
        Self {
            target_pos,
            expected: Vec::new(),
            open: Vec::new(),
            open_captured: false,
        }
    }

    pub(super) fn record(&mut self, pos: usize, label: String, open_rules: &[UserRuleId]) {
        if pos != self.target_pos {
            return;
        }
        self.expected.push(label);
        if !self.open_captured {
            self.open.extend_from_slice(open_rules);
            self.open_captured = true;
        }
    }
}

/// Flat arena accumulator for constructing a [`super::value::ParsedDocument`].
pub(super) struct DocBuilder {
    pub(super) nodes: Vec<ParsedNode>,
    pub(super) fields: Vec<ParsedField>,
    pub(super) items: Vec<ParsedValueId>,
    pub(super) text_pool: String,
    pub(super) byte_pool: Vec<u8>,
}

impl DocBuilder {
    pub(super) fn with_input_hint(input_len: usize) -> Self {
        let approx = (input_len / 2).max(16);
        Self {
            nodes: Vec::with_capacity(approx),
            fields: Vec::with_capacity(approx),
            items: Vec::with_capacity(approx),
            text_pool: String::with_capacity(input_len),
            byte_pool: Vec::new(),
        }
    }

    pub(super) fn alloc_node(&mut self, node: ParsedNode) -> ParsedValueId {
        let id = ParsedValueId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(node);
        id
    }

    pub(super) fn alloc_token(&mut self, rule: SymId, slice: &str) -> ParsedValueId {
        let text_start = u32::try_from(self.text_pool.len()).unwrap_or(u32::MAX);
        let text_len = u32::try_from(slice.len()).unwrap_or(u32::MAX);
        self.text_pool.push_str(slice);
        self.alloc_node(ParsedNode::Token {
            rule,
            text_start,
            text_len,
        })
    }

    pub(super) fn alloc_list(&mut self, values: &[ParsedValueId]) -> ParsedValueId {
        let items_start = u32::try_from(self.items.len()).unwrap_or(u32::MAX);
        let items_len = u32::try_from(values.len()).unwrap_or(u32::MAX);
        self.items.extend_from_slice(values);
        self.alloc_node(ParsedNode::List {
            items_start,
            items_len,
        })
    }

    pub(super) fn alloc_struct(
        &mut self,
        rule: SymId,
        alt_index: u32,
        fields: &[ParsedField],
    ) -> ParsedValueId {
        let fields_start = u32::try_from(self.fields.len()).unwrap_or(u32::MAX);
        let fields_len = u32::try_from(fields.len()).unwrap_or(u32::MAX);
        self.fields.extend_from_slice(fields);
        self.alloc_node(ParsedNode::Struct {
            rule,
            alt_index,
            fields_start,
            fields_len,
        })
    }

    pub(super) fn alloc_bytes(&mut self, slice: &[u8]) -> ParsedValueId {
        let bytes_start = u32::try_from(self.byte_pool.len()).unwrap_or(u32::MAX);
        let bytes_len = u32::try_from(slice.len()).unwrap_or(u32::MAX);
        self.byte_pool.extend_from_slice(slice);
        self.alloc_node(ParsedNode::Bytes {
            bytes_start,
            bytes_len,
        })
    }
}

/// Skips ASCII phrase-level whitespace (`' '`, `'\t'`, `'\r'`, `'\n'`).
#[inline]
pub(super) fn skip_ascii_ws(bytes: &[u8], mut pos: usize) -> usize {
    while let Some(&b) = bytes.get(pos) {
        if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
            pos += 1;
        } else {
            break;
        }
    }
    pos
}

/// Matches a text `ScalarType` at `pos`, returning `(end_pos, ScalarValue)`.
pub(super) fn match_text_scalar(
    input: &str,
    pos: usize,
    sc: ScalarType,
) -> Option<(usize, ScalarValue)> {
    let rest = input.get(pos..)?;
    match sc {
        ScalarType::Bool => {
            if rest.starts_with("true") {
                Some((pos + 4, ScalarValue::Bool(true)))
            } else if rest.starts_with("false") {
                Some((pos + 5, ScalarValue::Bool(false)))
            } else {
                None
            }
        }
        ScalarType::Int
        | ScalarType::U8
        | ScalarType::U16
        | ScalarType::U32
        | ScalarType::U64
        | ScalarType::I8
        | ScalarType::I16
        | ScalarType::I32
        | ScalarType::I64 => {
            let end = scan_int_end(rest.as_bytes())?;
            let val = rest.get(..end)?.parse::<i64>().ok()?;
            Some((pos + end, ScalarValue::Int(val)))
        }
        ScalarType::F64 => {
            let (end, v) = scan_float_f64(rest)?;
            Some((pos + end, ScalarValue::from_f64(v)))
        }
        ScalarType::F32 => {
            let (end, v) = scan_float_f32(rest)?;
            Some((pos + end, ScalarValue::from_f32(v)))
        }
    }
}

fn scan_int_end(bytes: &[u8]) -> Option<usize> {
    let mut i = usize::from(bytes.first() == Some(&b'-'));
    let start_digits = i;
    while bytes.get(i).is_some_and(u8::is_ascii_digit) {
        i += 1;
    }
    (i > start_digits).then_some(i)
}

fn scan_float_f64(rest: &str) -> Option<(usize, f64)> {
    match scan_float_special(rest) {
        Some((len, SpecialFloat::NegInf)) => return Some((len, f64::NEG_INFINITY)),
        Some((len, SpecialFloat::PosInf)) => return Some((len, f64::INFINITY)),
        Some((len, SpecialFloat::Nan)) => return Some((len, f64::NAN)),
        None => {}
    }
    let end = scan_float_num_end(rest.as_bytes())?;
    rest.get(..end)?.parse::<f64>().ok().map(|v| (end, v))
}

fn scan_float_f32(rest: &str) -> Option<(usize, f32)> {
    match scan_float_special(rest) {
        Some((len, SpecialFloat::NegInf)) => return Some((len, f32::NEG_INFINITY)),
        Some((len, SpecialFloat::PosInf)) => return Some((len, f32::INFINITY)),
        Some((len, SpecialFloat::Nan)) => return Some((len, f32::NAN)),
        None => {}
    }
    let end = scan_float_num_end(rest.as_bytes())?;
    rest.get(..end)?.parse::<f32>().ok().map(|v| (end, v))
}

enum SpecialFloat {
    NegInf,
    PosInf,
    Nan,
}

fn scan_float_special(rest: &str) -> Option<(usize, SpecialFloat)> {
    if rest.starts_with("-inf") {
        Some((4, SpecialFloat::NegInf))
    } else if rest.starts_with("inf") {
        Some((3, SpecialFloat::PosInf))
    } else if rest.starts_with("-nan") {
        Some((4, SpecialFloat::Nan))
    } else if rest.starts_with("nan") {
        Some((3, SpecialFloat::Nan))
    } else {
        None
    }
}

fn scan_float_num_end(bytes: &[u8]) -> Option<usize> {
    let mut i = usize::from(bytes.first() == Some(&b'-'));
    let d0 = i;
    while bytes.get(i).is_some_and(u8::is_ascii_digit) {
        i += 1;
    }
    if i == d0 {
        return None;
    }
    if bytes.get(i) == Some(&b'.') && bytes.get(i + 1).is_some_and(u8::is_ascii_digit) {
        i += 1;
        while bytes.get(i).is_some_and(u8::is_ascii_digit) {
            i += 1;
        }
    }
    if matches!(bytes.get(i), Some(b'e' | b'E')) {
        let mut j = i + 1;
        if matches!(bytes.get(j), Some(b'+' | b'-')) {
            j += 1;
        }
        let e0 = j;
        while bytes.get(j).is_some_and(u8::is_ascii_digit) {
            j += 1;
        }
        if j > e0 {
            i = j;
        }
    }
    Some(i)
}

/// Matches a built-in [`CharClass`] at `pos`.
#[inline]
pub(super) fn match_char_class(input: &str, pos: usize, cc: CharClass) -> Option<usize> {
    let ch = input.get(pos..)?.chars().next()?;
    cc.matches(ch).then_some(pos + ch.len_utf8())
}

/// Converts a byte offset in `input` to its Unicode code-point offset.
#[must_use]
pub(super) fn byte_to_codepoint_offset(input: &str, byte_pos: usize) -> usize {
    let clamped = byte_pos.min(input.len());
    input.get(..clamped).map_or(0, |s| s.chars().count())
}

/// Formats a literal byte slice for `#syntaxError(expected:)` output.
pub(super) fn format_literal_expected(
    grammar: &CompiledUserGrammar,
    start: u32,
    len: u32,
) -> String {
    let slice = &grammar.lit_bytes[start as usize..(start + len) as usize];
    match std::str::from_utf8(slice) {
        Ok(s) => format!("{s:?}"),
        Err(_) => format!("bytes(len={len})"),
    }
}
