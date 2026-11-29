//! Lexer, flat-arena AST, Pratt/RD parser, minimal-parentheses formatter,
//! PEG grammar verifier, and reference corpus harness for Zed.
//!
//! All passes are pure value-to-value pipelines with flat `Vec`-backed arenas
//! and `Copy` `u32` handles: zero `Box<Expr>` recursion, zero `Rc`/`Arc`,
//! zero global state, and `#![forbid(unsafe_code)]`.

pub mod ast;
pub mod compat;
pub mod corpus;
pub mod format;
pub mod lexer;
pub mod parser;
pub mod peg;
pub mod token;

// Root compatibility re-exports matching the Wave-0 (`a0f6e8d36`) public API
// consumed by `zed-check` and `zed-driver`.
pub use compat::{AstArena, BinOp, Decl, DeclId, Expr, ExprId};
pub use lexer::{Lexed, lex, lex_recovering};
pub use token::{FloatSuffix, Keyword, SyntaxError, Token, TokenKind};

// Ergonomic re-exports for the modular L0–L2+ surface frontend and M0-03 tools.
pub use ast::{PatId, StmtId, TypeId};
pub use corpus::{CorpusEntry, CorpusError, CorpusLexSummary, CorpusManifest, ProgramLayout};
pub use format::{format_expr, format_module, format_pat, format_stmt, format_type};
pub use parser::{ParseOutput, parse_expr, parse_module, parse_pat, parse_type};
pub use peg::{
    LEXICAL_EXTERNAL_RULES, PegAlt, PegError, PegExpr, PegGrammar, PegReport, PegRule, RuleSummary,
    SYNTAX_EXTERNAL_RULES, parse_peg, verify_peg,
};
