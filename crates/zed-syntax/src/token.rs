//! Lexical tokens, reserved keywords, and float suffixes.

use zed_intern::SymId;
use zed_span::Span;

pub use crate::error::SyntaxError;

/// All 36 reserved keywords defined by `zed/grammar/lexical.peg`.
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
    /// IEEE 754 binary128 (`f128`).
    F128,
    /// NVIDIA TensorFloat-32 (`tf32`).
    Tf32,
    /// IEEE binary8 E4M3 (`f8e4m3`).
    F8E4M3,
    /// OCP MX / NVIDIA E4M3FN (`f8e4m3fn`).
    F8E4M3Fn,
    /// AMD CDNA3 E4M3FNUZ (`f8e4m3fnuz`).
    F8E4M3Fnuz,
    /// IEEE / OCP MX E5M2 (`f8e5m2` or alias `bf8`).
    F8E5M2,
    /// AMD CDNA3 E5M2FNUZ (`f8e5m2fnuz`).
    F8E5M2Fnuz,
    /// OCP MX FP6 E2M3 (`f6e2m3`).
    F6E2M3,
    /// OCP MX FP6 E3M2 (`f6e3m2`).
    F6E3M2,
    /// OCP MX / NVFP4 FP4 E2M1 (`f4e2m1`).
    F4E2M1,
    /// OCP MX pure-exponent shared scale (`e8m0`).
    E8M0,
}

impl FloatSuffix {
    /// Returns `true` iff `suffix` is a valid Zed floating-point literal width suffix.
    #[must_use]
    pub fn is_valid_suffix(suffix: &str) -> bool {
        matches!(
            suffix,
            "f16"
                | "bf16"
                | "f32"
                | "f64"
                | "f128"
                | "tf32"
                | "f8e4m3"
                | "f8e4m3fn"
                | "f8e4m3fnuz"
                | "f8e5m2"
                | "bf8"
                | "f8e5m2fnuz"
                | "f6e2m3"
                | "f6e3m2"
                | "f4e2m1"
                | "f8e8m0"
                | "e8m0"
        )
    }

    /// Splits a float literal lexeme into `(digits_and_exp, suffix)`.
    #[must_use]
    pub fn split(lexeme: &str) -> (&str, Self) {
        const TABLE: [(&str, FloatSuffix); 17] = [
            ("f8e4m3fnuz", FloatSuffix::F8E4M3Fnuz),
            ("f8e5m2fnuz", FloatSuffix::F8E5M2Fnuz),
            ("f8e4m3fn", FloatSuffix::F8E4M3Fn),
            ("f8e4m3", FloatSuffix::F8E4M3),
            ("f8e5m2", FloatSuffix::F8E5M2),
            ("f6e2m3", FloatSuffix::F6E2M3),
            ("f6e3m2", FloatSuffix::F6E3M2),
            ("f4e2m1", FloatSuffix::F4E2M1),
            ("f8e8m0", FloatSuffix::E8M0),
            ("e8m0", FloatSuffix::E8M0),
            ("f128", FloatSuffix::F128),
            ("tf32", FloatSuffix::Tf32),
            ("bf16", FloatSuffix::Bf16),
            ("f16", FloatSuffix::F16),
            ("f32", FloatSuffix::F32),
            ("f64", FloatSuffix::F64),
            ("bf8", FloatSuffix::F8E5M2),
        ];
        for (sfx, kind) in TABLE {
            if let Some(stem) = lexeme.strip_suffix(sfx) {
                return (stem, kind);
            }
        }
        (lexeme, Self::Default)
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
    /// Floating-point literal token (with any of the 16 float suffixes, or unsuffixed).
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
    /// `<->`
    BiArrow,
    /// `&`
    Amp,
    /// `&&`
    AmpAmp,
    /// `&&&`
    AmpAmpAmp,
    /// `|`
    Pipe,
    /// `||`
    PipePipe,
    /// `|||`
    PipePipePipe,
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
            Self::BiArrow => "<->",
            Self::Amp => "&",
            Self::AmpAmp => "&&",
            Self::AmpAmpAmp => "&&&",
            Self::Pipe => "|",
            Self::PipePipe => "||",
            Self::PipePipePipe => "|||",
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn syn_1_f8e8m0_suffix_alias_maps_to_e8m0() {
        assert!(FloatSuffix::is_valid_suffix("f8e8m0"));
        assert!(FloatSuffix::is_valid_suffix("e8m0"));
        assert_eq!(FloatSuffix::split("1.0f8e8m0"), ("1.0", FloatSuffix::E8M0));
        assert_eq!(FloatSuffix::split("1.0e8m0"), ("1.0", FloatSuffix::E8M0));
    }
}
