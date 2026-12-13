//! Numeric and string literal scanning helpers for the Zed lexer.

use super::string_rules::validate_triple_string_dedent;
use super::{Scanner, is_name_char};
use crate::token::{FloatSuffix, SyntaxError, TokenKind};

impl Scanner<'_> {
    pub(super) fn scan_number(&mut self) {
        let start = self.pos;
        if self.bytes[self.pos] == b'0'
            && let Some(prefix) = self.peek(1)
            && matches!(prefix, b'x' | b'X' | b'o' | b'O' | b'b' | b'B')
        {
            self.scan_radix_int(start, prefix);
            return;
        }
        self.scan_decimal_number(start);
    }

    fn scan_radix_int(&mut self, start: usize, prefix: u8) {
        self.pos += 2;
        let digits_start = self.pos;
        let is_digit: fn(u8) -> bool = match prefix {
            b'x' | b'X' => |b| b.is_ascii_hexdigit(),
            b'o' | b'O' => |b| matches!(b, b'0'..=b'7'),
            _ => |b| matches!(b, b'0' | b'1'),
        };
        let mut prev_under = false;
        let mut bad_under = false;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if is_digit(b) {
                prev_under = false;
                self.pos += 1;
            } else if b == b'_' {
                if self.pos == digits_start || prev_under {
                    bad_under = true;
                }
                prev_under = true;
                self.pos += 1;
            } else {
                break;
            }
        }
        let has_tail = self.consume_trailing_name_chars();
        let span = self.span(start, self.pos);
        if self.pos == digits_start || prev_under || bad_under || has_tail {
            self.errors.push(SyntaxError::InvalidNumber {
                reason: "malformed radix integer literal",
                repair: None,
                span,
            });
        } else {
            self.push_tok(start, self.pos, TokenKind::IntLit);
        }
    }

    fn scan_decimal_number(&mut self, start: usize) {
        let leading_zero = self.bytes[self.pos] == b'0'
            && self
                .peek(1)
                .is_some_and(|b| b.is_ascii_digit() || b == b'_');
        self.skip_digits_and_underscores();
        let mut has_dot = false;
        let mut has_exp = false;
        if self.starts_decimal_fraction() {
            has_dot = true;
            self.pos += 1;
            self.skip_digits_and_underscores();
        }
        let starts_e8m0 =
            self.src[self.pos..].starts_with("e8m0") && !self.peek(4).is_some_and(is_name_char);
        if !starts_e8m0 && matches!(self.peek(0), Some(b'e' | b'E')) {
            let mut look = 1usize;
            if matches!(self.peek(look), Some(b'+' | b'-')) {
                look += 1;
            }
            if self.peek(look).is_some_and(|b| b.is_ascii_digit()) {
                has_exp = true;
                self.pos += look;
                self.skip_digits_and_underscores();
            }
        }
        let suffix_start = self.pos;
        self.consume_trailing_name_chars();
        let suffix = &self.src[suffix_start..self.pos];
        let body = &self.src[start..suffix_start];
        let span = self.span(start, self.pos);

        if leading_zero {
            let trimmed = strip_leading_zeros(body);
            let repair = if !has_bad_underscores(&trimmed) {
                build_number_repair(&trimmed, has_dot || has_exp, suffix)
            } else {
                None
            };
            self.errors.push(SyntaxError::InvalidNumber {
                reason: "leading zeros are not allowed in decimal numbers",
                repair,
                span,
            });
            return;
        }
        if has_bad_underscores(body) {
            self.errors.push(SyntaxError::InvalidNumber {
                reason: "invalid underscore placement in number",
                repair: None,
                span,
            });
            return;
        }
        let is_real = has_dot || has_exp;
        self.finish_decimal_token(start, body, suffix, is_real, span);
    }

    fn finish_decimal_token(
        &mut self,
        start: usize,
        body: &str,
        suffix: &str,
        is_real: bool,
        span: zed_span::Span,
    ) {
        match suffix {
            "" => self.push_tok(
                start,
                self.pos,
                if is_real {
                    TokenKind::FloatLit
                } else {
                    TokenKind::IntLit
                },
            ),
            "r" => self.push_tok(start, self.pos, TokenKind::RatLit),
            s if FloatSuffix::is_valid_suffix(s) && is_real => {
                self.push_tok(start, self.pos, TokenKind::FloatLit);
            }
            s if FloatSuffix::is_valid_suffix(s) => {
                self.errors.push(SyntaxError::InvalidNumber {
                    reason: "float suffix requires a decimal point or exponent",
                    repair: Some(format!("{body}.0{suffix}")),
                    span,
                });
            }
            _ => {
                let repair = repair_bad_suffix(body, is_real, suffix);
                self.errors.push(SyntaxError::InvalidNumber {
                    reason: "invalid suffix on numeric literal",
                    repair,
                    span,
                });
            }
        }
    }

    fn starts_decimal_fraction(&self) -> bool {
        if self.peek(0) != Some(b'.') {
            return false;
        }
        let mut look = 1usize;
        while self.peek(look) == Some(b'_') {
            look += 1;
        }
        self.peek(look).is_some_and(|b| b.is_ascii_digit())
    }

    fn skip_digits_and_underscores(&mut self) {
        while self.pos < self.bytes.len()
            && (self.bytes[self.pos].is_ascii_digit() || self.bytes[self.pos] == b'_')
        {
            self.pos += 1;
        }
    }

    fn consume_trailing_name_chars(&mut self) -> bool {
        let before = self.pos;
        while self.pos < self.bytes.len() && is_name_char(self.bytes[self.pos]) {
            self.pos += 1;
        }
        self.pos > before
    }

    pub(super) fn scan_string(&mut self) {
        let start = self.pos;
        let triple = self.peek(1) == Some(b'"') && self.peek(2) == Some(b'"');
        self.pos += if triple { 3 } else { 1 };
        let mut stack = vec![StringFrame::new(triple, self.pos)];
        let mut single_line_depth = usize::from(!triple);

        while self.pos < self.bytes.len() {
            let allow_newline = single_line_depth == 0;
            let in_hole = stack.last().is_some_and(|f| f.brace_depth > 0);
            let done = if in_hole {
                self.step_string_hole(&mut stack, &mut single_line_depth, allow_newline)
            } else {
                self.step_string_text(&mut stack, &mut single_line_depth, allow_newline)
            };
            match done {
                StringStep::Continue => {}
                StringStep::Complete => {
                    self.push_tok(start, self.pos, TokenKind::StringLit);
                    return;
                }
                StringStep::Unterminated => break,
            }
        }
        let repair = match stack.as_slice() {
            [only]
                if only.brace_depth == 0
                    && !only.trailing_backslash
                    && !(only.triple && only.trailing_unescaped_quote) =>
            {
                Some(if only.triple { "\"\"\"" } else { "\"" }.to_owned())
            }
            _ => None,
        };
        self.errors.push(SyntaxError::UnterminatedString {
            repair,
            span: self.span(start, self.pos),
        });
    }

    fn step_string_text(
        &mut self,
        stack: &mut Vec<StringFrame>,
        single_line_depth: &mut usize,
        allow_newline: bool,
    ) -> StringStep {
        let b = self.bytes[self.pos];
        let triple = stack.last().is_some_and(|f| f.triple);
        if triple {
            if b == b'"' && self.peek(1) == Some(b'"') && self.peek(2) == Some(b'"') {
                let close_start = self.pos;
                self.pos += 3;
                if let Some(frame) = stack.pop()
                    && !self.suppress_outer_string_errors
                {
                    validate_triple_string_dedent(
                        self.file,
                        self.src,
                        frame.open_end,
                        close_start,
                        &frame.outside_line_starts,
                        &mut self.errors,
                    );
                }
                return if stack.is_empty() {
                    StringStep::Complete
                } else {
                    StringStep::Continue
                };
            }
        } else if b == b'"' {
            self.pos += 1;
            stack.pop();
            *single_line_depth -= 1;
            return if stack.is_empty() {
                StringStep::Complete
            } else {
                StringStep::Continue
            };
        }
        if !allow_newline && matches!(b, b'\n' | b'\r') {
            return StringStep::Unterminated;
        }
        if triple && matches!(b, b'\n' | b'\r') {
            self.pos += if b == b'\r' && self.peek(1) == Some(b'\n') {
                2
            } else {
                1
            };
            if let Some(frame) = stack.last_mut() {
                frame.trailing_backslash = false;
                frame.trailing_unescaped_quote = false;
                frame.outside_line_starts.push(self.pos);
            }
            return StringStep::Continue;
        }
        if b == b'\\' {
            let trailing = self.scan_escape();
            if let Some(frame) = stack.last_mut() {
                frame.trailing_backslash = trailing;
                frame.trailing_unescaped_quote = false;
            }
        } else if b == b'$' && self.peek(1) == Some(b'{') {
            self.pos += 2;
            if let Some(frame) = stack.last_mut() {
                frame.trailing_backslash = false;
                frame.trailing_unescaped_quote = false;
                frame.brace_depth = 1;
            }
        } else {
            if let Some(frame) = stack.last_mut() {
                frame.trailing_backslash = false;
                frame.trailing_unescaped_quote = triple && b == b'"';
            }
            self.advance_text_char();
        }
        StringStep::Continue
    }

    fn step_string_hole(
        &mut self,
        stack: &mut Vec<StringFrame>,
        single_line_depth: &mut usize,
        allow_newline: bool,
    ) -> StringStep {
        let b = self.bytes[self.pos];
        if !allow_newline && matches!(b, b'\n' | b'\r') {
            return StringStep::Unterminated;
        }
        match b {
            b'{' => {
                if let Some(frame) = stack.last_mut() {
                    frame.brace_depth += 1;
                }
                self.pos += 1;
            }
            b'}' => {
                if let Some(frame) = stack.last_mut() {
                    frame.brace_depth -= 1;
                }
                self.pos += 1;
            }
            b'"' => {
                let inner_triple = self.peek(1) == Some(b'"') && self.peek(2) == Some(b'"');
                self.pos += if inner_triple { 3 } else { 1 };
                if !inner_triple {
                    *single_line_depth += 1;
                }
                stack.push(StringFrame::new(inner_triple, self.pos));
            }
            b'/' if self.peek(1) == Some(b'/') => self.scan_line_comment(),
            b'/' if self.peek(1) == Some(b'*') => {
                if !self.scan_block_comment_bounded(allow_newline) && !allow_newline {
                    return StringStep::Unterminated;
                }
            }
            _ => self.advance_text_char(),
        }
        StringStep::Continue
    }

    fn scan_escape(&mut self) -> bool {
        let esc_start = self.pos;
        self.pos += 1;
        let Some(next) = self.peek(0) else {
            return true;
        };
        if matches!(next, b'n' | b't' | b'r' | b'0' | b'\\' | b'"' | b'$') {
            self.pos += 1;
            return false;
        }
        if next == b'u' && self.peek(1) == Some(b'{') {
            self.pos += 2;
            let hex_start = self.pos;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_hexdigit() {
                self.pos += 1;
            }
            let hex = &self.src[hex_start..self.pos];
            if self.peek(0) != Some(b'}') {
                if !self.suppress_outer_string_errors {
                    self.errors.push(SyntaxError::InvalidEscape {
                        reason: "unterminated `\\u{...}` unicode escape",
                        span: self.span(esc_start, self.pos),
                    });
                }
                return false;
            }
            self.pos += 1;
            let valid = !hex.is_empty()
                && hex.len() <= 6
                && u32::from_str_radix(hex, 16)
                    .ok()
                    .and_then(char::from_u32)
                    .is_some();
            if !valid && !self.suppress_outer_string_errors {
                self.errors.push(SyntaxError::InvalidEscape {
                    reason: "unicode escape must name a valid scalar value",
                    span: self.span(esc_start, self.pos),
                });
            }
            return false;
        }
        let trailing = matches!(next, b'\n' | b'\r');
        if !trailing {
            self.advance_text_char();
        }
        if !self.suppress_outer_string_errors {
            self.errors.push(SyntaxError::InvalidEscape {
                reason: "unknown escape sequence",
                span: self.span(esc_start, self.pos),
            });
        }
        trailing
    }
}

struct StringFrame {
    triple: bool,
    brace_depth: usize,
    open_end: usize,
    trailing_backslash: bool,
    trailing_unescaped_quote: bool,
    outside_line_starts: Vec<usize>,
}

impl StringFrame {
    const fn new(triple: bool, open_end: usize) -> Self {
        Self {
            triple,
            brace_depth: 0,
            open_end,
            trailing_backslash: false,
            trailing_unescaped_quote: false,
            outside_line_starts: Vec::new(),
        }
    }
}

enum StringStep {
    Continue,
    Complete,
    Unterminated,
}

fn has_bad_underscores(body: &str) -> bool {
    let bytes = body.as_bytes();
    for (idx, &b) in bytes.iter().enumerate() {
        if b != b'_' {
            continue;
        }
        let prev_ok = idx > 0 && bytes[idx - 1].is_ascii_digit();
        let next_ok = bytes.get(idx + 1).is_some_and(u8::is_ascii_digit);
        if !prev_ok || !next_ok {
            return true;
        }
    }
    false
}

fn strip_leading_zeros(body: &str) -> String {
    let split = body.find(['.', 'e', 'E']).unwrap_or(body.len());
    let (whole, rest) = body.split_at(split);
    let clean: String = whole
        .bytes()
        .filter(|&b| b != b'_')
        .skip_while(|&b| b == b'0')
        .map(char::from)
        .collect();
    let prefix = if clean.is_empty() {
        "0"
    } else {
        clean.as_str()
    };
    format!("{prefix}{rest}")
}

fn build_number_repair(clean_body: &str, is_real: bool, suffix: &str) -> Option<String> {
    match suffix {
        "" => Some(clean_body.to_owned()),
        "r" => Some(format!("{clean_body}r")),
        s if FloatSuffix::is_valid_suffix(s) && is_real => Some(format!("{clean_body}{suffix}")),
        s if FloatSuffix::is_valid_suffix(s) => Some(format!("{clean_body}.0{suffix}")),
        _ => None,
    }
}

fn repair_bad_suffix(body: &str, is_real: bool, suffix: &str) -> Option<String> {
    if suffix.starts_with('r') {
        Some(format!("{body}r"))
    } else if is_real && suffix.starts_with("f64") {
        Some(format!("{body}f64"))
    } else if is_real && suffix.starts_with("f32") {
        Some(format!("{body}f32"))
    } else {
        None
    }
}
