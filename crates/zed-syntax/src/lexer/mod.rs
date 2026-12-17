//! Single-pass `O(n)` lexer for Zed source text (`zed/grammar/lexical.peg`).
//!
//! Pure value-to-value pass: takes `(FileId, &str, &mut Interner)` and produces
//! tokens with exact byte spans, zero upfront whole-file hole scanning, zero
//! `unsafe`, and guaranteed UTF-8 boundary safety on every error.

mod literal;
mod nfc;
mod nfc_tables;
mod string_decode;
mod string_rules;

pub use string_decode::decode_string_literal;
pub(crate) use string_decode::{RawStringSegment, extract_string_segments};
pub(crate) use string_rules::{extract_direct_string_holes, lex_hole_slice};

use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};

use crate::token::{Keyword, SyntaxError, Token, TokenKind};

/// Maximum supported source file size (`u32::MAX - 1` bytes, matching [`zed_span::MAX_SOURCE_LEN`])
/// to prevent silent span or 1-based EOF line/column clamping.
pub const MAX_SOURCE_BYTES: usize = zed_span::MAX_SOURCE_LEN;

/// Output of [`lex_recovering`]: all tokens produced plus any lexical errors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lexed {
    /// Token stream terminated by [`TokenKind::Eof`].
    pub tokens: Vec<Token>,
    /// All lexical errors encountered in source order.
    pub errors: Vec<SyntaxError>,
}

/// Lexes `source` in a single `O(n)` pass, stopping at the first lexical error.
pub fn lex(file: FileId, source: &str, interner: &mut Interner) -> Result<Vec<Token>, SyntaxError> {
    let lexed = lex_recovering(file, source, interner);
    if let Some(err) = lexed.errors.into_iter().next() {
        return Err(err);
    }
    Ok(lexed.tokens)
}

/// Lexes `source` in a single `O(n)` pass, collecting every lexical error
/// without halting so downstream recovery sees all remaining tokens.
#[must_use]
pub fn lex_recovering(file: FileId, source: &str, interner: &mut Interner) -> Lexed {
    lex_recovering_bounded(file, source, interner, MAX_SOURCE_BYTES)
}

fn lex_recovering_bounded(
    file: FileId,
    source: &str,
    interner: &mut Interner,
    max_bytes: usize,
) -> Lexed {
    if source.len() > max_bytes {
        return Lexed {
            tokens: vec![make_tok(file, 0, 0, TokenKind::Eof)],
            errors: vec![SyntaxError::SourceTooLarge {
                len: source.len(),
                span: make_span(file, 0, 0),
            }],
        };
    }
    let mut errors = Vec::new();
    let mut pos = 0usize;
    if source.starts_with('\u{FEFF}') {
        errors.push(SyntaxError::ForbiddenBom {
            span: make_span(file, 0, 3),
        });
        pos = 3;
    }
    for (start, end) in nfc::find_non_nfc_spans(&source[pos..], pos) {
        errors.push(SyntaxError::NonNfcSource {
            span: make_span(file, start, end),
        });
    }
    let mut scanner = Scanner {
        file,
        src: source,
        bytes: source.as_bytes(),
        pos,
        tokens: Vec::with_capacity(source.len() / 4 + 1),
        errors,
        suppress_outer_string_errors: false,
    };
    scanner.run(interner);
    scanner.tokens.push(make_tok(
        file,
        scanner.bytes.len(),
        scanner.bytes.len(),
        TokenKind::Eof,
    ));
    Lexed {
        tokens: scanner.tokens,
        errors: scanner.errors,
    }
}

pub(super) struct Scanner<'a> {
    pub(super) file: FileId,
    pub(super) src: &'a str,
    pub(super) bytes: &'a [u8],
    pub(super) pos: usize,
    pub(super) tokens: Vec<Token>,
    pub(super) errors: Vec<SyntaxError>,
    pub(super) suppress_outer_string_errors: bool,
}

impl<'a> Scanner<'a> {
    pub(super) fn run(&mut self, interner: &mut Interner) {
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
                continue;
            }
            if b == b'/' && self.peek(1) == Some(b'/') {
                self.scan_line_comment();
                continue;
            }
            if b == b'/' && self.peek(1) == Some(b'*') {
                self.scan_block_comment();
                continue;
            }
            if b.is_ascii_alphabetic() || b == b'_' {
                self.scan_ident_or_keyword(interner);
                continue;
            }
            if b == b'#' {
                self.scan_atom(interner);
                continue;
            }
            if b == b'@' {
                self.scan_annot(interner);
                continue;
            }
            if b == b'~' {
                self.scan_infix(interner);
                continue;
            }
            if b.is_ascii_digit() {
                self.scan_number();
                continue;
            }
            if b == b'"' {
                self.scan_string();
                continue;
            }
            self.scan_punct();
        }
    }

    pub(super) fn peek(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    pub(super) fn span(&self, start: usize, end: usize) -> Span {
        make_span(self.file, start, end)
    }

    pub(super) fn push_tok(&mut self, start: usize, end: usize, kind: TokenKind) {
        self.tokens.push(make_tok(self.file, start, end, kind));
    }

    pub(super) fn scan_line_comment(&mut self) {
        self.pos += 2;
        while self.pos < self.bytes.len() && !matches!(self.bytes[self.pos], b'\n' | b'\r') {
            self.advance_text_char();
        }
    }

    pub(super) fn scan_block_comment(&mut self) {
        let _ = self.scan_block_comment_bounded(true);
    }

    pub(super) fn scan_block_comment_bounded(&mut self, allow_newline: bool) -> bool {
        let start = self.pos;
        self.pos += 2;
        let mut depth = 1usize;
        while self.pos < self.bytes.len() && depth > 0 {
            let b = self.bytes[self.pos];
            if !allow_newline && matches!(b, b'\n' | b'\r') {
                return false;
            }
            if b == b'/' && self.peek(1) == Some(b'*') {
                depth += 1;
                self.pos += 2;
            } else if b == b'*' && self.peek(1) == Some(b'/') {
                depth -= 1;
                self.pos += 2;
            } else {
                self.advance_text_char();
            }
        }
        if depth > 0 {
            if allow_newline {
                self.errors.push(SyntaxError::UnterminatedBlockComment {
                    unclosed_depth: u32::try_from(depth).unwrap_or(u32::MAX),
                    span: self.span(start, self.bytes.len()),
                });
            }
            return false;
        }
        true
    }

    pub(super) fn advance_text_char(&mut self) {
        let b = self.bytes[self.pos];
        if b < 0x80 {
            self.pos += 1;
            return;
        }
        if let Some(ch) = self.src.get(self.pos..).and_then(|s| s.chars().next()) {
            let start = self.pos;
            self.pos += ch.len_utf8();
            if is_bidi_control(ch) && !self.suppress_outer_string_errors {
                self.errors.push(SyntaxError::ForbiddenBidiChar {
                    ch,
                    span: self.span(start, self.pos),
                });
            }
        } else {
            self.pos += 1;
        }
    }

    fn scan_ident_or_keyword(&mut self, interner: &mut Interner) {
        let start = self.pos;
        if self.bytes[self.pos] == b'_' && !self.peek(1).is_some_and(is_name_char) {
            self.pos += 1;
            self.push_tok(start, self.pos, TokenKind::Underscore);
            return;
        }
        self.pos += 1;
        while self.pos < self.bytes.len() && is_name_char(self.bytes[self.pos]) {
            self.pos += 1;
        }
        let has_prime = self.peek(0) == Some(b'\'');
        if has_prime {
            self.pos += 1;
        }
        let text = &self.src[start..self.pos];
        if !has_prime && let Some(kw) = Keyword::lookup(text) {
            self.push_tok(start, self.pos, TokenKind::Kw(kw));
        } else {
            let sym = interner.intern(text);
            self.push_tok(start, self.pos, TokenKind::Ident(sym));
        }
    }

    fn scan_atom(&mut self, interner: &mut Interner) {
        let start = self.pos;
        self.pos += 1;
        if self.peek(0) == Some(b'_') && !self.peek(1).is_some_and(is_name_char) {
            self.pos += 1;
            self.push_tok(start, self.pos, TokenKind::WildAtom);
            return;
        }
        let name_start = self.pos;
        if self.scan_name_tail() {
            let sym = interner.intern(&self.src[name_start..self.pos]);
            self.push_tok(start, self.pos, TokenKind::Atom(sym));
        } else {
            self.errors.push(SyntaxError::InvalidAtom {
                span: self.span(start, self.pos),
            });
        }
    }

    fn scan_annot(&mut self, interner: &mut Interner) {
        let start = self.pos;
        self.pos += 1;
        let name_start = self.pos;
        if self.scan_name_tail() {
            let sym = interner.intern(&self.src[name_start..self.pos]);
            self.push_tok(start, self.pos, TokenKind::Annot(sym));
        } else {
            self.errors.push(SyntaxError::UnexpectedChar {
                ch: '@',
                span: self.span(start, self.pos),
            });
        }
    }

    fn scan_name_tail(&mut self) -> bool {
        let Some(first) = self.peek(0) else {
            return false;
        };
        let valid_start = first.is_ascii_alphabetic()
            || (first == b'_' && self.peek(1).is_some_and(is_name_char));
        if !valid_start {
            return false;
        }
        self.pos += 1;
        while self.pos < self.bytes.len() && is_name_char(self.bytes[self.pos]) {
            self.pos += 1;
        }
        if self.peek(0) == Some(b'\'') {
            self.pos += 1;
        }
        true
    }

    fn scan_infix(&mut self, interner: &mut Interner) {
        let start = self.pos;
        self.pos += 1;
        let body_start = self.pos;
        while self.pos < self.bytes.len() && !matches!(self.bytes[self.pos], b'~' | b'\n' | b'\r') {
            self.advance_text_char();
        }
        if self.peek(0) != Some(b'~') {
            self.errors.push(SyntaxError::InvalidInfix {
                reason: "unterminated `~name~` infix operator",
                span: self.span(start, self.pos),
            });
            return;
        }
        let body = &self.src[body_start..self.pos];
        self.pos += 1;
        let span = self.span(start, self.pos);
        if !is_valid_infix_name(body) {
            self.errors.push(SyntaxError::InvalidInfix {
                reason: "infix operator must wrap a single non-keyword identifier `~name~`",
                span,
            });
            return;
        }
        let sym = interner.intern(body);
        self.push_tok(start, self.pos, TokenKind::Infix(sym));
    }

    fn scan_punct(&mut self) {
        let start = self.pos;
        let b0 = self.bytes[self.pos];
        let b1 = self.peek(1);
        let b2 = self.peek(2);
        let three = match (b0, b1, b2) {
            (b'<', Some(b'-'), Some(b'>')) => Some(TokenKind::BiArrow),
            (b'-', Some(b'>'), Some(b'?')) => Some(TokenKind::PartialArrow),
            (b'.', Some(b'.'), Some(b'.')) => Some(TokenKind::DotDotDot),
            (b'.', Some(b'.'), Some(b'<')) => Some(TokenKind::DotDotLt),
            (b'.', Some(b'.'), Some(b'=')) => Some(TokenKind::DotDotEq),
            (b'&', Some(b'&'), Some(b'&')) => Some(TokenKind::AmpAmpAmp),
            (b'|', Some(b'|'), Some(b'|')) => Some(TokenKind::PipePipePipe),
            _ => None,
        };
        if let Some(kind) = three {
            self.pos += 3;
            self.push_tok(start, self.pos, kind);
            return;
        }
        let two = match (b0, b1) {
            (b'=', Some(b'=')) => Some(TokenKind::EqEq),
            (b'!', Some(b'=')) => Some(TokenKind::NotEq),
            (b'<', Some(b'=')) => Some(TokenKind::Le),
            (b'<', Some(b'-')) => Some(TokenKind::LeftArrow),
            (b'>', Some(b'=')) => Some(TokenKind::Ge),
            (b'>', Some(b'<')) => Some(TokenKind::Reduce),
            (b'-', Some(b'>')) => Some(TokenKind::Arrow),
            (b'+', Some(b'+')) => Some(TokenKind::PlusPlus),
            (b'&', Some(b'&')) => Some(TokenKind::AmpAmp),
            (b'|', Some(b'|')) => Some(TokenKind::PipePipe),
            (b':', Some(b':')) => Some(TokenKind::ColonColon),
            (b'.', Some(b'.')) => Some(TokenKind::DotDot),
            (b'?', Some(b'.')) => Some(TokenKind::QuestionDot),
            (b'*', Some(b'.')) => Some(TokenKind::StarDot),
            _ => None,
        };
        if let Some(kind) = two {
            self.pos += 2;
            self.push_tok(start, self.pos, kind);
            return;
        }
        let one = single_punct_kind(b0);
        if let Some(kind) = one {
            self.pos += 1;
            self.push_tok(start, self.pos, kind);
            return;
        }
        let ch = self.src[self.pos..].chars().next().unwrap_or('\u{FFFD}');
        self.pos += ch.len_utf8();
        let span = self.span(start, self.pos);
        if is_bidi_control(ch) {
            if !self.suppress_outer_string_errors {
                self.errors
                    .push(SyntaxError::ForbiddenBidiChar { ch, span });
            }
        } else {
            self.errors.push(SyntaxError::UnexpectedChar { ch, span });
        }
    }
}

pub(super) fn is_name_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

const fn single_punct_kind(b: u8) -> Option<TokenKind> {
    match b {
        b'=' => Some(TokenKind::Eq),
        b'+' => Some(TokenKind::Plus),
        b'-' => Some(TokenKind::Minus),
        b'*' => Some(TokenKind::Star),
        b'/' => Some(TokenKind::Slash),
        b'^' => Some(TokenKind::Caret),
        b'<' => Some(TokenKind::Lt),
        b'>' => Some(TokenKind::Gt),
        b'&' => Some(TokenKind::Amp),
        b'|' => Some(TokenKind::Pipe),
        b'!' => Some(TokenKind::Bang),
        b'\\' => Some(TokenKind::Backslash),
        b'?' => Some(TokenKind::Question),
        b'(' => Some(TokenKind::LParen),
        b')' => Some(TokenKind::RParen),
        b'{' => Some(TokenKind::LBrace),
        b'}' => Some(TokenKind::RBrace),
        b'[' => Some(TokenKind::LBracket),
        b']' => Some(TokenKind::RBracket),
        b',' => Some(TokenKind::Comma),
        b':' => Some(TokenKind::Colon),
        b';' => Some(TokenKind::Semi),
        b'.' => Some(TokenKind::Dot),
        _ => None,
    }
}

fn is_bidi_control(ch: char) -> bool {
    matches!(
        ch,
        '\u{061C}' | '\u{200E}' | '\u{200F}' | '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}'
    )
}

fn is_valid_infix_name(body: &str) -> bool {
    let bytes = body.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    let core = body.strip_suffix('\'').unwrap_or(body);
    let cbytes = core.as_bytes();
    let valid_start = first.is_ascii_alphabetic() || (first == b'_' && cbytes.len() > 1);
    if !valid_start || !cbytes.iter().all(|&b| is_name_char(b)) {
        return false;
    }
    Keyword::lookup(body).is_none()
}

pub(super) fn make_span(file: FileId, start: usize, end: usize) -> Span {
    Span::new(
        file,
        BytePos(u32::try_from(start).unwrap_or(u32::MAX)),
        BytePos(u32::try_from(end).unwrap_or(u32::MAX)),
    )
}

pub(super) fn make_tok(file: FileId, start: usize, end: usize, kind: TokenKind) -> Token {
    Token {
        kind,
        span: make_span(file, start, end),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_oversized_source_up_front() {
        assert_eq!(MAX_SOURCE_BYTES, zed_span::MAX_SOURCE_LEN);
        assert_eq!(MAX_SOURCE_BYTES, (u32::MAX - 1) as usize);
        let mut interner = Interner::new();
        let lexed = lex_recovering_bounded(FileId(0), "abcd", &mut interner, 3);
        assert_eq!(lexed.tokens.len(), 1);
        assert_eq!(lexed.tokens[0].kind, TokenKind::Eof);
        assert!(matches!(
            lexed.errors.as_slice(),
            [SyntaxError::SourceTooLarge { len: 4, .. }]
        ));
    }
}
