//! Exact byte-span and UTF-16 code-unit mapping from wrapped/linked effective
//! playground source back to visible user source.

#![forbid(unsafe_code)]

use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{Decl, Expr};
use zed_syntax::{SyntaxMode, Token, TokenKind, lex_recovering, parse_module_with_mode};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SpanChunk {
    pub(crate) eff_start: u32,
    pub(crate) eff_end: u32,
    pub(crate) user_start: u32,
}

/// Maps byte spans from wrapped + prelude-linked effective source back to user source.
#[derive(Clone, Debug)]
pub struct SpanMapper {
    chunks: Vec<SpanChunk>,
    user_len: u32,
    prelude_start: Option<u32>,
    was_wrapped: bool,
}

impl SpanMapper {
    #[must_use]
    pub fn identity(user_len: usize) -> Self {
        let len = u32::try_from(user_len).unwrap_or(u32::MAX);
        Self {
            chunks: vec![SpanChunk {
                eff_start: 0,
                eff_end: len,
                user_start: 0,
            }],
            user_len: len,
            prelude_start: None,
            was_wrapped: false,
        }
    }

    pub(crate) fn from_chunks(chunks: Vec<SpanChunk>, user_len: usize) -> Self {
        Self {
            chunks,
            user_len: u32::try_from(user_len).unwrap_or(u32::MAX),
            prelude_start: None,
            was_wrapped: true,
        }
    }

    pub fn set_prelude_start(&mut self, start: Option<u32>) {
        self.prelude_start = start;
    }

    #[must_use]
    pub const fn was_wrapped(&self) -> bool {
        self.was_wrapped
    }

    #[must_use]
    pub fn is_in_prelude(&self, eff_pos: u32) -> bool {
        self.prelude_start.is_some_and(|p| eff_pos >= p)
    }

    #[must_use]
    pub fn map_byte_offset(&self, eff_pos: u32) -> Option<u32> {
        if self.is_in_prelude(eff_pos) {
            return None;
        }
        if !self.was_wrapped {
            return (eff_pos <= self.user_len).then_some(eff_pos);
        }
        self.chunks.iter().find_map(|c| {
            (c.eff_start <= eff_pos && eff_pos <= c.eff_end)
                .then_some(c.user_start + (eff_pos - c.eff_start))
        })
    }

    #[must_use]
    pub fn is_in_user_code(&self, span: Span) -> bool {
        self.map_symbol_span(span, span.file).is_some()
    }

    /// Maps a non-empty AST/checker symbol span strictly inside user-written source.
    #[must_use]
    pub fn map_symbol_span(&self, span: Span, user_file: FileId) -> Option<Span> {
        if span.is_synthetic() || span.is_empty() || self.is_in_prelude(span.start.0) {
            return None;
        }
        if !self.was_wrapped {
            return (span.end.0 <= self.user_len)
                .then_some(Span::new(user_file, span.start, span.end));
        }
        self.chunks.iter().find_map(|c| {
            if c.eff_start <= span.start.0 && span.end.0 <= c.eff_end {
                let s = c.user_start + (span.start.0 - c.eff_start);
                let e = c.user_start + (span.end.0 - c.eff_start);
                Some(Span::new(user_file, BytePos(s), BytePos(e)))
            } else {
                None
            }
        })
    }

    /// Maps a diagnostic span back to `user_file`, clamping synthetic wrapper
    /// boundaries onto the nearest user script position and dropping prelude spans.
    #[must_use]
    pub fn map_diagnostic_span(&self, span: Span, user_file: FileId) -> Option<Span> {
        if span.is_synthetic() {
            return Some(Span::synthetic());
        }
        if self.is_in_prelude(span.start.0) {
            return None;
        }
        if !self.was_wrapped {
            let s = span.start.0.min(self.user_len);
            let e = span.end.0.min(self.user_len);
            return Some(Span::new(user_file, BytePos(s), BytePos(e.max(s))));
        }
        if let Some(exact) = self.map_symbol_span(span, user_file) {
            return Some(exact);
        }
        if span.is_empty()
            && let Some(pos) = self.map_byte_offset(span.start.0)
        {
            return Some(Span::new(user_file, BytePos(pos), BytePos(pos)));
        }
        let s = self.clamp_eff_to_user(span.start.0);
        let e = self.clamp_eff_to_user(span.end.0).max(s);
        Some(Span::new(user_file, BytePos(s), BytePos(e)))
    }

    fn clamp_eff_to_user(&self, eff_pos: u32) -> u32 {
        if let Some(exact) = self.map_byte_offset(eff_pos) {
            return exact;
        }
        let mut best = self.user_len;
        for c in &self.chunks {
            if eff_pos < c.eff_start {
                return c.user_start;
            }
            best = c.user_start + (c.eff_end - c.eff_start);
        }
        best.min(self.user_len)
    }
}

/// Fast UTF-8 byte offset -> UTF-16 code-unit offset index for JS string slicing.
pub struct Utf16Index {
    is_ascii: bool,
    non_ascii: Vec<(u32, u32)>,
}

impl Utf16Index {
    #[must_use]
    pub fn new(source: &str) -> Self {
        if source.is_ascii() {
            return Self {
                is_ascii: true,
                non_ascii: Vec::new(),
            };
        }
        let mut non_ascii = Vec::new();
        let mut byte_acc = 0u32;
        let mut utf16_acc = 0u32;
        for ch in source.chars() {
            let b_len = u32::try_from(ch.len_utf8()).unwrap_or(1);
            let u_len = u32::try_from(ch.len_utf16()).unwrap_or(1);
            byte_acc += b_len;
            utf16_acc += u_len;
            if b_len != u_len {
                non_ascii.push((byte_acc, byte_acc - utf16_acc));
            }
        }
        Self {
            is_ascii: false,
            non_ascii,
        }
    }

    #[must_use]
    pub fn byte_to_utf16(&self, byte_pos: u32) -> u32 {
        if self.is_ascii {
            return byte_pos;
        }
        let idx = self
            .non_ascii
            .partition_point(|&(b_end, _)| b_end <= byte_pos);
        let delta = idx.checked_sub(1).map_or(0, |i| self.non_ascii[i].1);
        byte_pos.saturating_sub(delta)
    }
}

/// Unwraps the synthetic `main` block emitted by `format_source_canonical_with_mode`
/// back into clean top-level script indentation without adding `main() { ... }`.
#[must_use]
pub fn unwrap_formatted_script(formatted: &str) -> Option<String> {
    let mut interner = zed_intern::Interner::new();
    let lexed = lex_recovering(FileId(0), formatted, &mut interner);
    let parsed = parse_module_with_mode(FileId(0), formatted, &mut interner, SyntaxMode::DotAssign);
    let (decl_sp, body_sp, is_block) = parsed.top_decls.iter().find_map(|&raw| {
        let mut cur = raw;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(cur) {
            cur = *decl;
        }
        if let Some(Decl::Function { name, body, .. }) = parsed.arena.decl(cur)
            && interner.resolve_or_empty(*name) == "main"
        {
            Some((
                parsed.arena.decl_span(raw)?,
                parsed.arena.expr_span(*body)?,
                matches!(parsed.arena.expr(*body), Some(Expr::Block { .. })),
            ))
        } else {
            None
        }
    })?;

    let prefix = &formatted[..decl_sp.start.as_usize()];
    let suffix = formatted[decl_sp.end.as_usize()..].trim_start_matches(';');
    let raw_body = &formatted[body_sp.start.as_usize()..body_sp.end.as_usize()];
    let unwrapped_body = if is_block {
        dedent_block_body(body_sp, raw_body, &lexed.tokens)?
    } else {
        raw_body.trim().to_owned()
    };

    let mut out = format!("{prefix}{unwrapped_body}{suffix}");
    if !out.ends_with('\n') {
        out.push('\n');
    }
    Some(out)
}

fn dedent_block_body(body_sp: Span, raw_body: &str, tokens: &[Token]) -> Option<String> {
    let inner = raw_body.strip_prefix('{')?.strip_suffix('}')?;
    let Some(multi) = inner.strip_prefix('\n') else {
        return Some(inner.trim().to_owned());
    };
    let mut cursor = body_sp.start.as_usize() + 2;
    let mut lines = Vec::new();
    for line in multi.strip_suffix('\n').unwrap_or(multi).split('\n') {
        let in_str = tokens.iter().any(|t| {
            t.kind == TokenKind::StringLit
                && t.span.start.as_usize() < cursor
                && cursor < t.span.end.as_usize()
        });
        lines.push(if in_str {
            line
        } else {
            line.strip_prefix("  ").unwrap_or(line)
        });
        cursor += line.len() + 1;
    }
    Some(lines.join("\n"))
}
