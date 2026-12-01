//! Pure-Rust parser and static verifier for Zed's normative PEG grammar files.
//!
//! Parses `zed/grammar/*.peg` (`lexical.peg`, `syntax.peg`, `notation.peg`) and
//! statically checks syntactic well-formedness, duplicate rule definitions,
//! undefined nonterminal references, and unguarded (unproductive) left-recursion
//! in strict `O(V + E)` time using `zed-intern` dense symbol IDs.

mod compile;
mod engine;
mod memo;
mod parse;
mod tree;
mod verify;
mod verify_expr;

use thiserror::Error;

pub use compile::{ClauseId, CompiledPeg, PegExecError, RuleId};
pub use engine::{PegParseResult, PegParseStats};
pub use parse::parse_peg;
pub use tree::{MatchId, MatchNode, PegTree};
pub use verify::verify_peg;

/// Built-in terminal / lexical token names referenced by `syntax.peg` and
/// `notation.peg` (defined in `lexical.peg` or produced by the lexer).
pub const SYNTAX_EXTERNAL_RULES: &[&str] = &[
    "END", "IDENT", "INT", "FLOAT", "RAT", "STRING", "ATOM", "ANNOT", "INFIX", "WILD", "HEAD",
];

/// Built-in primitive recognized inside `lexical.peg`.
pub const LEXICAL_EXTERNAL_RULES: &[&str] = &["ANY"];

/// A parsed `.peg` grammar file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PegGrammar {
    /// Rules in source declaration order.
    pub rules: Vec<PegRule>,
}

/// A single PEG rule definition (`Name = Alt1 | Alt2 ...`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PegRule {
    /// Nonterminal name.
    pub name: String,
    /// 1-based line number of the initial rule header.
    pub line: usize,
    /// Ordered alternatives; each alternative records its expression and layer tag.
    pub alternatives: Vec<PegAlt>,
}

/// One ordered-choice alternative of a PEG rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PegAlt {
    /// Body expression of this alternative.
    pub expr: PegExpr,
    /// Minimum language layer (`L1`, `L2`, ...), if tagged at line end.
    pub layer: Option<u8>,
    /// 1-based line number where this alternative appears.
    pub line: usize,
}

/// Parsed PEG expression node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PegExpr {
    /// Ordered choice `a | b | ...`.
    Choice(Vec<PegExpr>),
    /// Sequence `a b ...`.
    Seq(Vec<PegExpr>),
    /// Separated list `item % sep` (equivalent to `item (sep item)*`).
    SepList {
        /// Element expression.
        item: Box<PegExpr>,
        /// Separator expression.
        sep: Box<PegExpr>,
    },
    /// Zero-or-more repetition `e*`.
    ZeroOrMore(Box<PegExpr>),
    /// One-or-more repetition `e+`.
    OneOrMore(Box<PegExpr>),
    /// Optional `e?`.
    Optional(Box<PegExpr>),
    /// Positive lookahead `&e`.
    AndPred(Box<PegExpr>),
    /// Negative lookahead `!e`.
    NotPred(Box<PegExpr>),
    /// Transparent nonterminal reference `~Name`.
    Transparent(String),
    /// Nonterminal reference `Name`.
    Ref(String),
    /// Wrapper call such as `nest(e)` or `head(e)`.
    Wrapper {
        /// Wrapper name (`nest` or `head`).
        name: String,
        /// Inner expression.
        inner: Box<PegExpr>,
    },
    /// Quoted string literal `'...'` or `"..."`.
    Literal(String),
    /// Character class `[...]`.
    CharClass(String),
}

impl Drop for PegExpr {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        drain_peg_children(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_peg_children(&mut node, &mut stack);
        }
    }
}

fn drain_peg_children(expr: &mut PegExpr, stack: &mut Vec<PegExpr>) {
    match expr {
        PegExpr::Choice(xs) | PegExpr::Seq(xs) => stack.append(xs),
        PegExpr::SepList { item, sep } => {
            stack.push(std::mem::replace(
                item.as_mut(),
                PegExpr::Literal(String::new()),
            ));
            stack.push(std::mem::replace(
                sep.as_mut(),
                PegExpr::Literal(String::new()),
            ));
        }
        PegExpr::ZeroOrMore(e)
        | PegExpr::OneOrMore(e)
        | PegExpr::Optional(e)
        | PegExpr::AndPred(e)
        | PegExpr::NotPred(e)
        | PegExpr::Wrapper { inner: e, .. } => {
            stack.push(std::mem::replace(
                e.as_mut(),
                PegExpr::Literal(String::new()),
            ));
        }
        PegExpr::Transparent(_) | PegExpr::Ref(_) | PegExpr::Literal(_) | PegExpr::CharClass(_) => {
        }
    }
}

/// Summary of one verified rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleSummary {
    /// Rule name.
    pub name: String,
    /// 1-based definition line.
    pub line: usize,
    /// Number of top-level alternatives.
    pub alternative_count: usize,
    /// Distinct layer tags attached to the rule's alternatives.
    pub layers: Vec<u8>,
    /// Whether the rule can match the empty string.
    pub nullable: bool,
    /// Whether the rule belongs to a guarded left-recursive SCC.
    pub left_recursive: bool,
}

/// Verification report returned by [`verify_peg`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PegReport {
    /// Per-rule summaries in declaration order.
    pub rules: Vec<RuleSummary>,
    /// Guarded (productive) left-recursive strongly connected components.
    pub left_recursive_sccs: Vec<Vec<String>>,
}

/// Errors produced while parsing or statically verifying a `.peg` grammar.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PegError {
    /// Lexical or syntactic error in a `.peg` file.
    #[error("line {line}, col {col}: {message}")]
    Syntax {
        /// 1-based line number.
        line: usize,
        /// 1-based byte column.
        col: usize,
        /// Human-readable description.
        message: String,
    },
    /// A rule name was defined more than once.
    #[error("duplicate PEG rule `{name}` at line {line} (first defined at line {first_line})")]
    DuplicateRule {
        /// Duplicated rule name.
        name: String,
        /// First definition line.
        first_line: usize,
        /// Duplicate definition line.
        line: usize,
    },
    /// A rule referenced a nonterminal that is neither defined nor external.
    #[error("undefined PEG nonterminal `{target}` referenced in `{rule}` at line {line}")]
    UndefinedRule {
        /// Rule containing the broken reference.
        rule: String,
        /// Missing nonterminal name.
        target: String,
        /// 1-based line number of the reference.
        line: usize,
    },
    /// A left-recursive cycle has no non-left-recursive base alternative.
    #[error("unguarded left-recursion in PEG cycle: {}", cycle.join(" -> "))]
    UnguardedLeftRecursion {
        /// Sorted member rule names of the unproductive cycle.
        cycle: Vec<String>,
    },
}
