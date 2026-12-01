//! Flat arena compiler lowering a [`PegGrammar`] into a compact executable
//! representation (`CompiledPeg`) with `Copy` `u32` handles and zero heap trees.

use thiserror::Error;
use zed_intern::Interner;

use super::{PegExpr, PegGrammar};

/// Compact `Copy` handle for a compiled PEG rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RuleId(pub u32);

/// Compact `Copy` handle for a compiled PEG clause.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClauseId(pub u32);

/// Errors produced when compiling or executing a [`CompiledPeg`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PegExecError {
    /// Grammar contains a duplicate rule definition.
    #[error("duplicate PEG rule `{name}`")]
    DuplicateRule {
        /// Duplicated rule name.
        name: String,
    },
    /// Grammar references a rule that is neither defined nor built-in (`ANY`).
    #[error("undefined PEG rule `{target}` referenced in `{rule}`")]
    UndefinedRule {
        /// Enclosing rule name.
        rule: String,
        /// Missing target rule name.
        target: String,
    },
    /// Requested top rule name does not exist in the compiled grammar.
    #[error("unknown top PEG rule `{name}`")]
    UnknownTopRule {
        /// Requested rule name.
        name: String,
    },
    /// Malformed character class escape or range during compilation.
    #[error("invalid character class `[{raw}]`: {reason}")]
    InvalidCharClass {
        /// Raw character class body.
        raw: String,
        /// Explanation.
        reason: &'static str,
    },
    /// Input size exceeds the 32-bit byte-offset limit of the PEG engine.
    #[error("PEG input size {input_len} exceeds 32-bit offset limit for {rules} rules")]
    TableOverflow {
        /// Number of rules.
        rules: usize,
        /// Input byte length.
        input_len: usize,
    },
    /// PEG rule recursion depth exceeded the engine safety limit.
    #[error("PEG recursion depth exceeds maximum limit of {limit}")]
    NestingTooDeep {
        /// Maximum supported rule recursion depth.
        limit: u32,
    },
}

/// Flattened PEG clause stored inside [`CompiledPeg`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CompiledClause {
    Choice { start: u32, len: u32 },
    Seq { start: u32, len: u32 },
    SepList { item: ClauseId, sep: ClauseId },
    ZeroOrMore(ClauseId),
    OneOrMore(ClauseId),
    Optional(ClauseId),
    AndPred(ClauseId),
    NotPred(ClauseId),
    RuleRef { rule: RuleId, transparent: bool },
    Literal { start: u32, len: u32 },
    CharClass { start: u32, len: u32 },
    Any,
}

/// Flat arena-compiled PEG grammar ready for O(1) cycle-closing packrat execution.
#[derive(Clone, Debug)]
pub struct CompiledPeg {
    interner: Interner,
    sym_to_rule: Vec<u32>,
    pub(crate) rule_names: Vec<String>,
    pub(crate) rule_clauses: Vec<ClauseId>,
    pub(crate) clauses: Vec<CompiledClause>,
    pub(crate) children: Vec<ClauseId>,
    pub(crate) lit_bytes: Vec<u8>,
    pub(crate) char_ranges: Vec<(char, char)>,
}

impl CompiledPeg {
    /// Compiles a parsed [`PegGrammar`] into flat arena tables.
    pub fn compile(grammar: &PegGrammar) -> Result<Self, PegExecError> {
        let mut interner = Interner::new();
        let mut sym_to_rule = Vec::with_capacity(grammar.rules.len());
        let mut rule_names = Vec::with_capacity(grammar.rules.len());
        for (idx, rule) in grammar.rules.iter().enumerate() {
            let sym = interner.intern(&rule.name);
            let slot = sym.0 as usize;
            if slot >= sym_to_rule.len() {
                sym_to_rule.resize(slot + 1, u32::MAX);
            }
            if sym_to_rule[slot] != u32::MAX {
                return Err(PegExecError::DuplicateRule {
                    name: rule.name.clone(),
                });
            }
            sym_to_rule[slot] = u32::try_from(idx).unwrap_or(u32::MAX);
            rule_names.push(rule.name.clone());
        }

        let mut compiled = Self {
            interner,
            sym_to_rule,
            rule_names,
            rule_clauses: Vec::with_capacity(grammar.rules.len()),
            clauses: Vec::new(),
            children: Vec::new(),
            lit_bytes: Vec::new(),
            char_ranges: Vec::new(),
        };

        for rule in &grammar.rules {
            let clause = if rule.alternatives.len() == 1 {
                compiled.lower_expr(&rule.name, &rule.alternatives[0].expr)?
            } else {
                let mut alt_ids = Vec::with_capacity(rule.alternatives.len());
                for alt in &rule.alternatives {
                    alt_ids.push(compiled.lower_expr(&rule.name, &alt.expr)?);
                }
                let start = u32::try_from(compiled.children.len()).unwrap_or(u32::MAX);
                let len = u32::try_from(alt_ids.len()).unwrap_or(u32::MAX);
                compiled.children.extend(alt_ids);
                compiled.push_clause(CompiledClause::Choice { start, len })
            };
            compiled.rule_clauses.push(clause);
        }

        Ok(compiled)
    }

    /// Looks up a compiled rule by name in `O(1)`.
    #[must_use]
    pub fn rule_id(&self, name: &str) -> Option<RuleId> {
        let sym = self.interner.get(name)?;
        let idx = *self.sym_to_rule.get(sym.0 as usize)?;
        (idx != u32::MAX).then_some(RuleId(idx))
    }

    /// Returns the name of `rule`.
    #[must_use]
    pub fn rule_name(&self, rule: RuleId) -> Option<&str> {
        self.rule_names.get(rule.0 as usize).map(String::as_str)
    }

    /// Returns the number of compiled rules.
    #[must_use]
    pub fn rule_count(&self) -> usize {
        self.rule_names.len()
    }

    fn push_clause(&mut self, clause: CompiledClause) -> ClauseId {
        let id = ClauseId(u32::try_from(self.clauses.len()).unwrap_or(u32::MAX));
        self.clauses.push(clause);
        id
    }

    fn lower_expr(&mut self, owner: &str, root: &PegExpr) -> Result<ClauseId, PegExecError> {
        let mut work = vec![LowerStep::Enter(root)];
        let mut results: Vec<ClauseId> = Vec::new();
        while let Some(step) = work.pop() {
            match step {
                LowerStep::Enter(expr) => self.lower_enter(owner, expr, &mut work, &mut results)?,
                LowerStep::Choice(count) => self.finish_clause_list(count, true, &mut results),
                LowerStep::Seq(count) => self.finish_clause_list(count, false, &mut results),
                LowerStep::SepList => {
                    let sep = results.pop().unwrap_or(ClauseId(0));
                    let item = results.pop().unwrap_or(ClauseId(0));
                    results.push(self.push_clause(CompiledClause::SepList { item, sep }));
                }
                LowerStep::Unary(op) => {
                    let c = results.pop().unwrap_or(ClauseId(0));
                    let clause = match op {
                        LowerUnary::ZeroOrMore => CompiledClause::ZeroOrMore(c),
                        LowerUnary::OneOrMore => CompiledClause::OneOrMore(c),
                        LowerUnary::Optional => CompiledClause::Optional(c),
                        LowerUnary::AndPred => CompiledClause::AndPred(c),
                        LowerUnary::NotPred => CompiledClause::NotPred(c),
                    };
                    results.push(self.push_clause(clause));
                }
            }
        }
        Ok(results.pop().unwrap_or(ClauseId(0)))
    }

    fn lower_enter<'a>(
        &mut self,
        owner: &str,
        expr: &'a PegExpr,
        work: &mut Vec<LowerStep<'a>>,
        results: &mut Vec<ClauseId>,
    ) -> Result<(), PegExecError> {
        match expr {
            PegExpr::Choice(xs) => {
                work.push(LowerStep::Choice(xs.len()));
                for x in xs.iter().rev() {
                    work.push(LowerStep::Enter(x));
                }
            }
            PegExpr::Seq(xs) => {
                work.push(LowerStep::Seq(xs.len()));
                for x in xs.iter().rev() {
                    work.push(LowerStep::Enter(x));
                }
            }
            PegExpr::SepList { item, sep } => {
                work.push(LowerStep::SepList);
                work.push(LowerStep::Enter(sep));
                work.push(LowerStep::Enter(item));
            }
            PegExpr::ZeroOrMore(e) => {
                work.push(LowerStep::Unary(LowerUnary::ZeroOrMore));
                work.push(LowerStep::Enter(e));
            }
            PegExpr::OneOrMore(e) => {
                work.push(LowerStep::Unary(LowerUnary::OneOrMore));
                work.push(LowerStep::Enter(e));
            }
            PegExpr::Optional(e) => {
                work.push(LowerStep::Unary(LowerUnary::Optional));
                work.push(LowerStep::Enter(e));
            }
            PegExpr::AndPred(e) => {
                work.push(LowerStep::Unary(LowerUnary::AndPred));
                work.push(LowerStep::Enter(e));
            }
            PegExpr::NotPred(e) => {
                work.push(LowerStep::Unary(LowerUnary::NotPred));
                work.push(LowerStep::Enter(e));
            }
            PegExpr::Wrapper { inner, .. } => work.push(LowerStep::Enter(inner)),
            PegExpr::Ref(name) => results.push(self.lower_ref(owner, name, false)?),
            PegExpr::Transparent(name) => results.push(self.lower_ref(owner, name, true)?),
            PegExpr::Literal(raw) => results.push(self.lower_literal(raw)),
            PegExpr::CharClass(raw) => results.push(self.lower_char_class(raw)?),
        }
        Ok(())
    }

    fn finish_clause_list(&mut self, count: usize, is_choice: bool, results: &mut Vec<ClauseId>) {
        let base = results.len().saturating_sub(count);
        let start = u32::try_from(self.children.len()).unwrap_or(u32::MAX);
        let len = u32::try_from(count).unwrap_or(u32::MAX);
        self.children.extend(results.drain(base..));
        let clause = if is_choice {
            CompiledClause::Choice { start, len }
        } else {
            CompiledClause::Seq { start, len }
        };
        results.push(self.push_clause(clause));
    }

    fn lower_literal(&mut self, raw: &str) -> ClauseId {
        let unescaped = unescape_peg_literal(raw);
        let start = u32::try_from(self.lit_bytes.len()).unwrap_or(u32::MAX);
        let len = u32::try_from(unescaped.len()).unwrap_or(u32::MAX);
        self.lit_bytes.extend_from_slice(unescaped.as_bytes());
        self.push_clause(CompiledClause::Literal { start, len })
    }

    fn lower_char_class(&mut self, raw: &str) -> Result<ClauseId, PegExecError> {
        let ranges = parse_char_class_ranges(raw)?;
        let start = u32::try_from(self.char_ranges.len()).unwrap_or(u32::MAX);
        let len = u32::try_from(ranges.len()).unwrap_or(u32::MAX);
        self.char_ranges.extend(ranges);
        Ok(self.push_clause(CompiledClause::CharClass { start, len }))
    }

    fn lower_ref(
        &mut self,
        owner: &str,
        name: &str,
        transparent: bool,
    ) -> Result<ClauseId, PegExecError> {
        if name == "ANY" {
            return Ok(self.push_clause(CompiledClause::Any));
        }
        let Some(rule) = self.rule_id(name) else {
            return Err(PegExecError::UndefinedRule {
                rule: owner.to_owned(),
                target: name.to_owned(),
            });
        };
        Ok(self.push_clause(CompiledClause::RuleRef { rule, transparent }))
    }
}

enum LowerUnary {
    ZeroOrMore,
    OneOrMore,
    Optional,
    AndPred,
    NotPred,
}

enum LowerStep<'a> {
    Enter(&'a PegExpr),
    Choice(usize),
    Seq(usize),
    SepList,
    Unary(LowerUnary),
}

fn unescape_peg_literal(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut chars = raw.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('r') => out.push('\r'),
                Some('0') => out.push('\0'),
                Some('u') if chars.as_str().starts_with('{') => {
                    if let Some(decoded) = parse_unicode_escape(&mut chars) {
                        out.push(decoded);
                    }
                }
                Some(other) => out.push(other),
                None => {}
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn parse_char_class_ranges(raw: &str) -> Result<Vec<(char, char)>, PegExecError> {
    let mut ranges = Vec::new();
    let mut chars = raw.chars();
    while let Some(lo) = next_class_char(raw, &mut chars)? {
        if chars.as_str().starts_with('-')
            && chars.as_str().len() > 1
            && let Some(hi) = {
                let _ = chars.next(); // consume `-`
                next_class_char(raw, &mut chars)?
            }
        {
            if lo > hi {
                return Err(PegExecError::InvalidCharClass {
                    raw: raw.to_owned(),
                    reason: "inverted character range",
                });
            }
            ranges.push((lo, hi));
        } else {
            ranges.push((lo, lo));
        }
    }
    Ok(ranges)
}

fn next_class_char(
    raw: &str,
    chars: &mut std::str::Chars<'_>,
) -> Result<Option<char>, PegExecError> {
    let Some(ch) = chars.next() else {
        return Ok(None);
    };
    if ch != '\\' {
        return Ok(Some(ch));
    }
    match chars.next() {
        Some('n') => Ok(Some('\n')),
        Some('t') => Ok(Some('\t')),
        Some('r') => Ok(Some('\r')),
        Some('0') => Ok(Some('\0')),
        Some('u') if chars.as_str().starts_with('{') => parse_unicode_escape(chars)
            .map(Some)
            .ok_or_else(|| PegExecError::InvalidCharClass {
                raw: raw.to_owned(),
                reason: "invalid `\\u{...}` escape in character class",
            }),
        Some(other) => Ok(Some(other)),
        None => Err(PegExecError::InvalidCharClass {
            raw: raw.to_owned(),
            reason: "trailing backslash in character class",
        }),
    }
}

fn parse_unicode_escape(chars: &mut std::str::Chars<'_>) -> Option<char> {
    let _ = chars.next(); // caller verified leading `{`
    let mut hex = String::new();
    for c in chars.by_ref() {
        if c == '}' {
            let code = u32::from_str_radix(&hex, 16).ok()?;
            return char::from_u32(code);
        }
        hex.push(c);
    }
    None
}
