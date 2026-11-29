//! Lexer, arena-backed AST, and surface syntax representation for Zed.
//!
//! Uses flat owning `Vec` arenas with `Copy` `u32` IDs (`ExprId`, `DeclId`)
//! and interned [`SymId`] names so parsing and downstream passes require zero
//! `Rc`/`Arc` wrappers or deep recursive cloning.

use thiserror::Error;
use zed_intern::{Interner, SymId};
use zed_span::{BytePos, FileId, Span};

/// Lexical or syntactic error returned by [`lex`] or the parser.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum SyntaxError {
    /// Encountered an unexpected character during lexing.
    #[error("unexpected character `{ch}` at byte {}", span.start.0)]
    UnexpectedChar {
        /// The unrecognized character.
        ch: char,
        /// Span of the character.
        span: Span,
    },
    /// Encountered an unterminated string literal.
    #[error("unterminated string literal at byte {}", span.start.0)]
    UnterminatedString {
        /// Span from the opening quote to end-of-file.
        span: Span,
    },
    /// Encountered an unexpected token while parsing.
    #[error("unexpected token `{found}` (expected {expected})")]
    UnexpectedToken {
        /// Human-readable description of what was expected.
        expected: &'static str,
        /// Human-readable description of what was found.
        found: String,
        /// Span of the unexpected token.
        span: Span,
    },
}

/// Token discriminant emitted by [`lex`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TokenKind {
    /// Identifier or keyword.
    Ident(SymId),
    /// Atom literal starting with `#` (stores the interned atom name without `#`).
    Atom(SymId),
    /// Integer literal token (raw lexeme slice in source).
    IntLit,
    /// Floating-point literal token.
    FloatLit,
    /// Quoted string literal.
    StringLit,
    /// `=`
    Eq,
    /// `==`
    EqEq,
    /// `!=`
    NotEq,
    /// `+`
    Plus,
    /// `-`
    Minus,
    /// `*`
    Star,
    /// `/`
    Slash,
    /// `<`
    Lt,
    /// `<=`
    Le,
    /// `>`
    Gt,
    /// `>=`
    Ge,
    /// `->`
    Arrow,
    /// `(`
    LParen,
    /// `)`
    RParen,
    /// `{`
    LBrace,
    /// `}`
    RBrace,
    /// `[`
    LBracket,
    /// `]`
    RBracket,
    /// `,`
    Comma,
    /// `:`
    Colon,
    /// `;`
    Semi,
    /// `.`
    Dot,
    /// `|`
    Pipe,
    /// End of file sentinel.
    Eof,
}

/// Single lexed token with its source [`Span`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token {
    /// Discriminant and payload.
    pub kind: TokenKind,
    /// Byte span in the source file.
    pub span: Span,
}

/// Lexes `source` in a single `O(n)` pass, interning identifiers and atoms into `interner`.
pub fn lex(file: FileId, source: &str, interner: &mut Interner) -> Result<Vec<Token>, SyntaxError> {
    let bytes = source.as_bytes();
    let mut i = 0usize;
    let mut tokens = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Line comment `// ...`
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        let start = i;
        if b.is_ascii_alphabetic() || b == b'_' {
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let text = &source[start..i];
            let sym = interner.intern(text);
            tokens.push(make_tok(file, start, i, TokenKind::Ident(sym)));
            continue;
        }
        if b == b'#' {
            i += 1;
            let name_start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let sym = interner.intern(&source[name_start..i]);
            tokens.push(make_tok(file, start, i, TokenKind::Atom(sym)));
            continue;
        }
        if b.is_ascii_digit() {
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
            }
            let mut kind = TokenKind::IntLit;
            if bytes.get(i) == Some(&b'.') && bytes.get(i + 1).is_some_and(u8::is_ascii_digit) {
                kind = TokenKind::FloatLit;
                i += 1;
                while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                }
            }
            tokens.push(make_tok(file, start, i, kind));
            continue;
        }
        if b == b'"' {
            i += 1;
            while i < bytes.len() && bytes[i] != b'"' {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if i >= bytes.len() {
                return Err(SyntaxError::UnterminatedString {
                    span: make_span(file, start, bytes.len()),
                });
            }
            i += 1;
            tokens.push(make_tok(file, start, i, TokenKind::StringLit));
            continue;
        }

        let two = bytes.get(i + 1).copied();
        let (kind, len) = match (b, two) {
            (b'=', Some(b'=')) => (TokenKind::EqEq, 2),
            (b'!', Some(b'=')) => (TokenKind::NotEq, 2),
            (b'<', Some(b'=')) => (TokenKind::Le, 2),
            (b'>', Some(b'=')) => (TokenKind::Ge, 2),
            (b'-', Some(b'>')) => (TokenKind::Arrow, 2),
            (b'=', _) => (TokenKind::Eq, 1),
            (b'+', _) => (TokenKind::Plus, 1),
            (b'-', _) => (TokenKind::Minus, 1),
            (b'*', _) => (TokenKind::Star, 1),
            (b'/', _) => (TokenKind::Slash, 1),
            (b'<', _) => (TokenKind::Lt, 1),
            (b'>', _) => (TokenKind::Gt, 1),
            (b'(', _) => (TokenKind::LParen, 1),
            (b')', _) => (TokenKind::RParen, 1),
            (b'{', _) => (TokenKind::LBrace, 1),
            (b'}', _) => (TokenKind::RBrace, 1),
            (b'[', _) => (TokenKind::LBracket, 1),
            (b']', _) => (TokenKind::RBracket, 1),
            (b',', _) => (TokenKind::Comma, 1),
            (b':', _) => (TokenKind::Colon, 1),
            (b';', _) => (TokenKind::Semi, 1),
            (b'.', _) => (TokenKind::Dot, 1),
            (b'|', _) => (TokenKind::Pipe, 1),
            _ => {
                let ch = source[i..].chars().next().unwrap_or('\u{FFFD}');
                return Err(SyntaxError::UnexpectedChar {
                    ch,
                    span: make_span(file, i, i + ch.len_utf8()),
                });
            }
        };
        i += len;
        tokens.push(make_tok(file, start, i, kind));
    }

    tokens.push(make_tok(file, bytes.len(), bytes.len(), TokenKind::Eof));
    Ok(tokens)
}

/// Compact arena handle for an expression node in [`AstArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExprId(pub u32);

/// Compact arena handle for a top-level declaration in [`AstArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DeclId(pub u32);

/// Binary operator on surface expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    /// `+`
    Add,
    /// `-`
    Sub,
    /// `*`
    Mul,
    /// `/`
    Div,
}

/// Surface expression node stored in [`AstArena`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    /// Integer literal parsed from source.
    Int(i64),
    /// Boolean literal.
    Bool(bool),
    /// Variable reference.
    Name(SymId),
    /// Atom literal (`#name`).
    Atom(SymId),
    /// Binary arithmetic expression.
    Binary {
        /// Operator kind.
        op: BinOp,
        /// Left operand handle.
        lhs: ExprId,
        /// Right operand handle.
        rhs: ExprId,
    },
}

/// Top-level binding declaration `name = expr;`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decl {
    /// Declared symbol name.
    pub name: SymId,
    /// Body expression handle.
    pub body: ExprId,
    /// Span covering the declaration.
    pub span: Span,
}

/// Flat owning arena storing parsed expressions and declarations with parallel span tables.
#[derive(Clone, Debug, Default)]
pub struct AstArena {
    exprs: Vec<Expr>,
    expr_spans: Vec<Span>,
    decls: Vec<Decl>,
}

impl AstArena {
    /// Creates an empty AST arena.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            exprs: Vec::new(),
            expr_spans: Vec::new(),
            decls: Vec::new(),
        }
    }

    /// Allocates an expression node with its source span.
    pub fn alloc_expr(&mut self, expr: Expr, span: Span) -> ExprId {
        let id = ExprId(u32::try_from(self.exprs.len()).unwrap_or(u32::MAX));
        self.exprs.push(expr);
        self.expr_spans.push(span);
        id
    }

    /// Allocates a top-level declaration.
    pub fn alloc_decl(&mut self, decl: Decl) -> DeclId {
        let id = DeclId(u32::try_from(self.decls.len()).unwrap_or(u32::MAX));
        self.decls.push(decl);
        id
    }

    /// Borrows an expression by handle.
    #[must_use]
    pub fn expr(&self, id: ExprId) -> Option<&Expr> {
        self.exprs.get(id.0 as usize)
    }

    /// Returns the source span of an expression handle.
    #[must_use]
    pub fn expr_span(&self, id: ExprId) -> Option<Span> {
        self.expr_spans.get(id.0 as usize).copied()
    }

    /// Returns all declarations in source order.
    #[must_use]
    pub fn decls(&self) -> &[Decl] {
        &self.decls
    }
}

fn make_span(file: FileId, start: usize, end: usize) -> Span {
    Span::new(
        file,
        BytePos(u32::try_from(start).unwrap_or(u32::MAX)),
        BytePos(u32::try_from(end).unwrap_or(u32::MAX)),
    )
}

fn make_tok(file: FileId, start: usize, end: usize, kind: TokenKind) -> Token {
    Token {
        kind,
        span: make_span(file, start, end),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lexes_l1_binding_atoms_and_comments() {
        let mut interner = Interner::new();
        let src = "// comment\nanswer = 40 + 2; // #ok\nstatus = #ok;\n";
        let tokens = lex(FileId(0), src, &mut interner).unwrap();
        let answer = interner.get("answer").unwrap();
        let status = interner.get("status").unwrap();
        let ok = interner.get("ok").unwrap();
        let kinds: Vec<TokenKind> = tokens.into_iter().map(|t| t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                TokenKind::Ident(answer),
                TokenKind::Eq,
                TokenKind::IntLit,
                TokenKind::Plus,
                TokenKind::IntLit,
                TokenKind::Semi,
                TokenKind::Ident(status),
                TokenKind::Eq,
                TokenKind::Atom(ok),
                TokenKind::Semi,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn ast_arena_allocates_handles() {
        let mut arena = AstArena::new();
        let mut interner = Interner::new();
        let lhs = arena.alloc_expr(Expr::Int(40), Span::synthetic());
        let rhs = arena.alloc_expr(Expr::Int(2), Span::synthetic());
        let sum = arena.alloc_expr(
            Expr::Binary {
                op: BinOp::Add,
                lhs,
                rhs,
            },
            Span::synthetic(),
        );
        let main = interner.intern("main");
        let _decl = arena.alloc_decl(Decl {
            name: main,
            body: sum,
            span: Span::synthetic(),
        });
        assert_eq!(arena.decls().len(), 1);
        assert!(matches!(
            arena.expr(sum),
            Some(Expr::Binary { op: BinOp::Add, .. })
        ));
        assert_eq!(arena.expr_span(sum), Some(Span::synthetic()));
    }

    #[test]
    fn lexes_all_punctuation_floats_strings_and_reports_errors() {
        let mut interner = Interner::new();
        let src = r#"1.5 "hi\"!" == != <= >= -> - * / < > ( ) { } [ ] , : . |"#;
        let toks = lex(FileId(0), src, &mut interner).unwrap();
        let kinds: Vec<TokenKind> = toks.into_iter().map(|t| t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                TokenKind::FloatLit,
                TokenKind::StringLit,
                TokenKind::EqEq,
                TokenKind::NotEq,
                TokenKind::Le,
                TokenKind::Ge,
                TokenKind::Arrow,
                TokenKind::Minus,
                TokenKind::Star,
                TokenKind::Slash,
                TokenKind::Lt,
                TokenKind::Gt,
                TokenKind::LParen,
                TokenKind::RParen,
                TokenKind::LBrace,
                TokenKind::RBrace,
                TokenKind::LBracket,
                TokenKind::RBracket,
                TokenKind::Comma,
                TokenKind::Colon,
                TokenKind::Dot,
                TokenKind::Pipe,
                TokenKind::Eof,
            ]
        );
        assert!(matches!(
            lex(FileId(0), "\"unterminated", &mut interner),
            Err(SyntaxError::UnterminatedString { .. })
        ));
        assert!(matches!(
            lex(FileId(0), "@", &mut interner),
            Err(SyntaxError::UnexpectedChar { ch: '@', .. })
        ));
    }
}
