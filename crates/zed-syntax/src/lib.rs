//! Lexer, flat-arena AST, Pratt/RD parser, minimal-parentheses formatter,
//! structured syntax diagnostics, PEG grammar verifier, and corpus harness for Zed.
//!
//! All passes are pure value-to-value pipelines with flat `Vec`-backed arenas
//! and `Copy` `u32` handles: zero `Box<Expr>` recursion, zero `Rc`/`Arc`,
//! zero global state, and `#![forbid(unsafe_code)]`.

pub mod ast;
pub mod ast_eq;
pub mod compat;
pub mod corpus;
pub mod diag;
mod diag_convert;
pub mod error;
pub mod format;
pub mod lexer;
pub mod parser;
pub mod peg;
pub mod token;
pub mod user_grammar;

// Root compatibility re-exports matching the Wave-0 (`a0f6e8d36`) public API
// consumed by `zed-check` and `zed-driver`.
pub use compat::{AstArena, BinOp, Decl, DeclId, Expr, ExprId};
pub use error::SyntaxError;
pub use lexer::{Lexed, decode_string_literal, lex, lex_recovering};
pub use token::{FloatSuffix, Keyword, Token, TokenKind};

// Ergonomic re-exports for the modular L0–L2+ surface frontend, diagnostics, and M0-03 tools.
pub use ast::{
    BoundaryItem, FrameLookbackSite, GenVarUpdate, GenVarUpdateKind, IndexKey, InitTarget,
    InitialInfo, LoopKind, LoopSyntaxSummary, PatId, SortDir, StepLocalInfo, StmtId, StopKind,
    StopSite, TypeId, analyze_loop_syntax, extract_mut_root_var, is_primed_name, primed_base_name,
};
pub use ast_eq::{
    AstMismatch, ast_structurally_equal, check_exprs_structurally_equal,
    check_modules_structurally_equal,
};
pub use corpus::{CorpusEntry, CorpusError, CorpusLexSummary, CorpusManifest, ProgramLayout};
pub use diag::{
    RepairApplyError, SyntaxDiag, SyntaxEdit, SyntaxLabel, SyntaxRepair, SyntaxSeverity,
    syntax_error_to_diag, syntax_errors_to_diags,
};
pub use format::{
    CANON_INDENT_WIDTH, CANON_LINE_WIDTH, CanonicalFormatError, CanonicalFormatOutput, DocArena,
    DocId, format_expr, format_module, format_module_canonical, format_pat,
    format_source_canonical, format_stmt, format_type, verify_formatted_ast_equality,
};
pub use parser::{ParseOutput, parse_expr, parse_module, parse_pat, parse_type};
pub use peg::{
    ClauseId, CompiledPeg, LEXICAL_EXTERNAL_RULES, MatchId, MatchNode, PegAlt, PegError,
    PegExecError, PegExpr, PegGrammar, PegParseResult, PegParseStats, PegReport, PegRule, PegTree,
    RuleId, RuleSummary, SYNTAX_EXTERNAL_RULES, parse_peg, verify_peg,
};
