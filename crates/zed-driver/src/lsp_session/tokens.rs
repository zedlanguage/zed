//! Delta-encoded LSP semantic token classification (`textDocument/semanticTokens/full`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::DefKind;
use zed_span::{BytePos, FileId};
use zed_syntax::{TokenKind, lex};

use crate::pipeline::CompiledUnit;

/// Canonical LSP semantic-token legend aligned with VS Code / LSP 3.17.
pub const SEMANTIC_TOKEN_TYPES: &[&str] = &[
    "keyword",
    "function",
    "type",
    "parameter",
    "variable",
    "number",
    "string",
    "operator",
    "enumMember",
    "decorator",
];

/// Delta-encoded LSP semantic token tuple (`textDocument/semanticTokens/full`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SemanticTokenEntry {
    /// Line delta from the previous token (0-based for first token).
    pub delta_line: u32,
    /// Column delta from previous token on same line (or absolute 0-based col on new line).
    pub delta_start: u32,
    /// Token length in LSP UTF-16 code units.
    pub length: u32,
    /// Index into [`SEMANTIC_TOKEN_TYPES`].
    pub token_type: u32,
    /// Bitmask of LSP semantic token modifiers (`bit 0 = declaration`).
    pub modifiers: u32,
}

/// Computes delta-encoded semantic tokens over `source` in `O(T)` time.
#[must_use]
pub fn collect_semantic_tokens(source: &str, unit: &CompiledUnit) -> Vec<SemanticTokenEntry> {
    let Some(sf) = unit.sources.get(unit.file_id) else {
        return Vec::new();
    };
    let mut def_kinds: FastHashMap<&str, u32> = FastHashMap::default();
    for (_, info) in unit.staged.resolved.defs.iter_enumerated() {
        let name = unit.interner.resolve_or_empty(info.name);
        let tt = match info.kind {
            DefKind::Func | DefKind::Method { .. } | DefKind::Prelude { .. } => 1,
            DefKind::Struct | DefKind::Type | DefKind::TypeParam => 2,
            DefKind::Param => 3,
            DefKind::Value | DefKind::Field { .. } | DefKind::Local | DefKind::Import { .. } => 4,
        };
        def_kinds.insert(name, tt);
    }
    let mut lex_interner = Interner::new();
    let Ok(tokens) = lex(FileId(0), source, &mut lex_interner) else {
        return Vec::new();
    };
    let mut out = Vec::with_capacity(tokens.len());
    let (mut prev_line, mut prev_col) = (0u32, 0u32);
    for tok in tokens {
        if tok.kind == TokenKind::Eof || (tok.span.start.0 as usize) >= source.len() {
            continue;
        }
        let Some(token_type) = classify_token_type(tok.kind, &lex_interner, &def_kinds) else {
            continue;
        };
        let lc = sf.line_col(BytePos(tok.span.start.0));
        let line = lc.line.saturating_sub(1);
        let scalar_col = lc.col.saturating_sub(1) as usize;
        let col = sf.line_text(lc.line).map_or(scalar_col, |lt| {
            lt.chars().take(scalar_col).map(char::len_utf16).sum()
        }) as u32;
        let len = source
            .get(tok.span.start.0 as usize..tok.span.end.0 as usize)
            .map_or(0, |s| s.encode_utf16().count()) as u32;
        if len == 0 {
            continue;
        }
        let delta_line = line.saturating_sub(prev_line);
        let delta_start = if delta_line == 0 {
            col.saturating_sub(prev_col)
        } else {
            col
        };
        out.push(SemanticTokenEntry {
            delta_line,
            delta_start,
            length: len,
            token_type,
            modifiers: 0,
        });
        prev_line = line;
        prev_col = col;
    }
    out
}

fn classify_token_type(
    kind: TokenKind,
    interner: &Interner,
    def_kinds: &FastHashMap<&str, u32>,
) -> Option<u32> {
    match kind {
        TokenKind::Kw(_) => Some(0),
        TokenKind::Ident(sym) => Some(
            def_kinds
                .get(interner.resolve_or_empty(sym))
                .copied()
                .unwrap_or(4),
        ),
        TokenKind::IntLit | TokenKind::RatLit | TokenKind::FloatLit => Some(5),
        TokenKind::StringLit => Some(6),
        TokenKind::Atom(_) | TokenKind::WildAtom => Some(8),
        TokenKind::Annot(_) => Some(9),
        TokenKind::Plus
        | TokenKind::PlusPlus
        | TokenKind::Minus
        | TokenKind::Star
        | TokenKind::StarDot
        | TokenKind::Slash
        | TokenKind::Caret
        | TokenKind::Eq
        | TokenKind::EqEq
        | TokenKind::NotEq
        | TokenKind::Lt
        | TokenKind::Le
        | TokenKind::Gt
        | TokenKind::Ge
        | TokenKind::Amp
        | TokenKind::AmpAmp
        | TokenKind::AmpAmpAmp
        | TokenKind::Pipe
        | TokenKind::PipePipe
        | TokenKind::PipePipePipe
        | TokenKind::Bang
        | TokenKind::LeftArrow
        | TokenKind::Arrow
        | TokenKind::PartialArrow
        | TokenKind::Infix(_) => Some(7),
        _ => None,
    }
}
