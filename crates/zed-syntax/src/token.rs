//! Lexical tokens, reserved keywords, float suffixes, and structured syntax errors.

use thiserror::Error;
use zed_intern::SymId;
use zed_span::Span;

/// Lexical or syntactic error returned by the lexer or parser.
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
    /// Encountered a forbidden Unicode bidirectional control character.
    #[error("forbidden bidirectional control character U+{:04X} at byte {}", *ch as u32, span.start.0)]
    ForbiddenBidiChar {
        /// The forbidden bidirectional control character.
        ch: char,
        /// Span of the character.
        span: Span,
    },
    /// Encountered an unterminated string literal.
    #[error("unterminated string literal at byte {}", span.start.0)]
    UnterminatedString {
        /// Span from the opening quote to end-of-file or line break.
        span: Span,
    },
    /// Encountered an unterminated nested block comment (`/* ... */`).
    #[error("unterminated block comment at byte {}", span.start.0)]
    UnterminatedBlockComment {
        /// Span from the opening `/*` to end-of-file.
        span: Span,
    },
    /// Encountered a malformed escape sequence inside a string literal.
    #[error("invalid string escape sequence: {reason}")]
    InvalidEscape {
        /// Human-readable reason the escape sequence is invalid.
        reason: &'static str,
        /// Span of the escape sequence.
        span: Span,
    },
    /// Encountered a malformed numeric literal (such as a leading zero or conflicting suffix).
    #[error("invalid numeric literal: {reason}")]
    InvalidNumber {
        /// Explanation of what was invalid.
        reason: &'static str,
        /// Optional valid replacement spelling guaranteed to lex cleanly.
        repair: Option<String>,
        /// Span of the malformed numeric literal.
        span: Span,
    },
    /// Encountered a malformed infix operator (`~name~`).
    #[error("invalid infix operator: {reason}")]
    InvalidInfix {
        /// Explanation of what was invalid.
        reason: &'static str,
        /// Span of the malformed infix token.
        span: Span,
    },
    /// Encountered `#` without a valid atom name.
    #[error("expected an atom name after `#` at byte {}", span.start.0)]
    InvalidAtom {
        /// Span of the `#` token.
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

impl SyntaxError {
    /// Returns the source [`Span`] associated with this error.
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::UnexpectedChar { span, .. }
            | Self::ForbiddenBidiChar { span, .. }
            | Self::UnterminatedString { span }
            | Self::UnterminatedBlockComment { span }
            | Self::InvalidEscape { span, .. }
            | Self::InvalidNumber { span, .. }
            | Self::InvalidInfix { span, .. }
            | Self::InvalidAtom { span }
            | Self::UnexpectedToken { span, .. } => *span,
        }
    }
}

/// All 37 reserved keywords defined by `zed/grammar/lexical.peg`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Keyword {
    /// `as`
    As,
    /// `asc`
    Asc,
    /// `break`
    Break,
    /// `desc`
    Desc,
    /// `div`
    Div,
    /// `else`
    Else,
    /// `emit`
    Emit,
    /// `false`
    False,
    /// `for`
    For,
    /// `grammar`
    Grammar,
    /// `if`
    If,
    /// `import`
    Import,
    /// `in`
    In,
    /// `initial`
    Initial,
    /// `interface`
    Interface,
    /// `into`
    Into,
    /// `is`
    Is,
    /// `law`
    Law,
    /// `local`
    Local,
    /// `loop`
    Loop,
    /// `match`
    Match,
    /// `matching`
    Matching,
    /// `mod`
    Mod,
    /// `not`
    Not,
    /// `positional`
    Positional,
    /// `proof`
    Proof,
    /// `return`
    Return,
    /// `struct`
    Struct,
    /// `test`
    Test,
    /// `this`
    This,
    /// `true`
    True,
    /// `type`
    Type,
    /// `unordered`
    Unordered,
    /// `until`
    Until,
    /// `while`
    While,
    /// `with`
    With,
    /// `without`
    Without,
}

impl Keyword {
    /// Looks up a Zed keyword by its exact ASCII spelling.
    #[must_use]
    pub fn lookup(word: &str) -> Option<Self> {
        match word {
            "as" => Some(Self::As),
            "asc" => Some(Self::Asc),
            "break" => Some(Self::Break),
            "desc" => Some(Self::Desc),
            "div" => Some(Self::Div),
            "else" => Some(Self::Else),
            "emit" => Some(Self::Emit),
            "false" => Some(Self::False),
            "for" => Some(Self::For),
            "grammar" => Some(Self::Grammar),
            "if" => Some(Self::If),
            "import" => Some(Self::Import),
            "in" => Some(Self::In),
            "initial" => Some(Self::Initial),
            "interface" => Some(Self::Interface),
            "into" => Some(Self::Into),
            "is" => Some(Self::Is),
            "law" => Some(Self::Law),
            "local" => Some(Self::Local),
            "loop" => Some(Self::Loop),
            "match" => Some(Self::Match),
            "matching" => Some(Self::Matching),
            "mod" => Some(Self::Mod),
            "not" => Some(Self::Not),
            "positional" => Some(Self::Positional),
            "proof" => Some(Self::Proof),
            "return" => Some(Self::Return),
            "struct" => Some(Self::Struct),
            "test" => Some(Self::Test),
            "this" => Some(Self::This),
            "true" => Some(Self::True),
            "type" => Some(Self::Type),
            "unordered" => Some(Self::Unordered),
            "until" => Some(Self::Until),
            "while" => Some(Self::While),
            "with" => Some(Self::With),
            "without" => Some(Self::Without),
            _ => None,
        }
    }

    /// Returns the canonical ASCII spelling of this keyword.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::As => "as",
            Self::Asc => "asc",
            Self::Break => "break",
            Self::Desc => "desc",
            Self::Div => "div",
            Self::Else => "else",
            Self::Emit => "emit",
            Self::False => "false",
            Self::For => "for",
            Self::Grammar => "grammar",
            Self::If => "if",
            Self::Import => "import",
            Self::In => "in",
            Self::Initial => "initial",
            Self::Interface => "interface",
            Self::Into => "into",
            Self::Is => "is",
            Self::Law => "law",
            Self::Local => "local",
            Self::Loop => "loop",
            Self::Match => "match",
            Self::Matching => "matching",
            Self::Mod => "mod",
            Self::Not => "not",
            Self::Positional => "positional",
            Self::Proof => "proof",
            Self::Return => "return",
            Self::Struct => "struct",
            Self::Test => "test",
            Self::This => "this",
            Self::True => "true",
            Self::Type => "type",
            Self::Unordered => "unordered",
            Self::Until => "until",
            Self::While => "while",
            Self::With => "with",
            Self::Without => "without",
        }
    }
}

/// Optional floating-point width suffix on a float literal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FloatSuffix {
    /// Unsuffixed decimal float (`f64` default carrier).
    Default,
    /// IEEE 754 binary16 (`f16`).
    F16,
    /// Brain float 16 (`bf16`).
    Bf16,
    /// IEEE 754 binary32 (`f32`).
    F32,
    /// IEEE 754 binary64 (`f64`).
    F64,
}

impl FloatSuffix {
    /// Splits a float literal lexeme into `(digits_and_exp, suffix)`.
    #[must_use]
    pub fn split(lexeme: &str) -> (&str, Self) {
        if let Some(stem) = lexeme.strip_suffix("bf16") {
            (stem, Self::Bf16)
        } else if let Some(stem) = lexeme.strip_suffix("f16") {
            (stem, Self::F16)
        } else if let Some(stem) = lexeme.strip_suffix("f32") {
            (stem, Self::F32)
        } else if let Some(stem) = lexeme.strip_suffix("f64") {
            (stem, Self::F64)
        } else {
            (lexeme, Self::Default)
        }
    }
}

/// Compact `Copy` token discriminant emitted by [`crate::lex`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TokenKind {
    /// Non-keyword identifier (including optional trailing prime `'`).
    Ident(SymId),
    /// Reserved Zed keyword.
    Kw(Keyword),
    /// Wildcard `_`.
    Underscore,
    /// Atom literal starting with `#` (stores the interned name without `#`).
    Atom(SymId),
    /// Wildcard atom `#_`.
    WildAtom,
    /// Annotation literal starting with `@` (stores the interned name without `@`).
    Annot(SymId),
    /// Infix operator `~name~` (stores the interned name without `~`).
    Infix(SymId),
    /// Integer literal token (decimal, `0x`, `0o`, or `0b`).
    IntLit,
    /// Exact rational literal token (`...r`).
    RatLit,
    /// Floating-point literal token (`f16`, `bf16`, `f32`, `f64`, or unsuffixed).
    FloatLit,
    /// Quoted single-line or triple-quoted string literal.
    StringLit,
    /// `=`
    Eq,
    /// `==`
    EqEq,
    /// `!=`
    NotEq,
    /// `+`
    Plus,
    /// `++`
    PlusPlus,
    /// `-`
    Minus,
    /// `*`
    Star,
    /// `*.`
    StarDot,
    /// `/`
    Slash,
    /// `^`
    Caret,
    /// `<`
    Lt,
    /// `<=`
    Le,
    /// `<-`
    LeftArrow,
    /// `>`
    Gt,
    /// `>=`
    Ge,
    /// `><`
    Reduce,
    /// `->`
    Arrow,
    /// `->?`
    PartialArrow,
    /// `&`
    Amp,
    /// `&&`
    AmpAmp,
    /// `|`
    Pipe,
    /// `||`
    PipePipe,
    /// `!`
    Bang,
    /// `\`
    Backslash,
    /// `?`
    Question,
    /// `?.`
    QuestionDot,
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
    /// `::`
    ColonColon,
    /// `;`
    Semi,
    /// `.`
    Dot,
    /// `..`
    DotDot,
    /// `..=`
    DotDotEq,
    /// `..<`
    DotDotLt,
    /// `...`
    DotDotDot,
    /// End of file sentinel.
    Eof,
}

impl TokenKind {
    /// Returns a concise human-readable token description for diagnostics.
    #[must_use]
    pub const fn describe(self) -> &'static str {
        match self {
            Self::Ident(_) => "identifier",
            Self::Kw(kw) => kw.as_str(),
            Self::Underscore => "_",
            Self::Atom(_) => "atom",
            Self::WildAtom => "#_",
            Self::Annot(_) => "annotation",
            Self::Infix(_) => "infix operator",
            Self::IntLit => "integer literal",
            Self::RatLit => "rational literal",
            Self::FloatLit => "float literal",
            Self::StringLit => "string literal",
            Self::Eq => "=",
            Self::EqEq => "==",
            Self::NotEq => "!=",
            Self::Plus => "+",
            Self::PlusPlus => "++",
            Self::Minus => "-",
            Self::Star => "*",
            Self::StarDot => "*.",
            Self::Slash => "/",
            Self::Caret => "^",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::LeftArrow => "<-",
            Self::Gt => ">",
            Self::Ge => ">=",
            Self::Reduce => "><",
            Self::Arrow => "->",
            Self::PartialArrow => "->?",
            Self::Amp => "&",
            Self::AmpAmp => "&&",
            Self::Pipe => "|",
            Self::PipePipe => "||",
            Self::Bang => "!",
            Self::Backslash => "\\",
            Self::Question => "?",
            Self::QuestionDot => "?.",
            Self::LParen => "(",
            Self::RParen => ")",
            Self::LBrace => "{",
            Self::RBrace => "}",
            Self::LBracket => "[",
            Self::RBracket => "]",
            Self::Comma => ",",
            Self::Colon => ":",
            Self::ColonColon => "::",
            Self::Semi => ";",
            Self::Dot => ".",
            Self::DotDot => "..",
            Self::DotDotEq => "..=",
            Self::DotDotLt => "..<",
            Self::DotDotDot => "...",
            Self::Eof => "end of file",
        }
    }
}

/// Single lexed token with its source [`Span`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token {
    /// Discriminant and compact payload.
    pub kind: TokenKind,
    /// Byte span in the source file.
    pub span: Span,
}
