//! Normative `UnitText` parser (`§4.2`).
//!
//! Grammar (`design/04-type-system-and-verification/04-facets-units-and-security.md §4.2`):
//! ```text
//! Nonzero     = "0"* ("1".."9") digit*
//! UnitName    = alpha (alpha | digit | "_")* | "°" alpha* | "%" | "℃" | "′" | "″" | "'" | "\""
//! UnitKind    = "#" alpha (alpha | digit | "_")*
//! UnitPower   = "-"? digit+ | "(" "-"? digit+ "/" Nonzero ")"
//! UnitFactor  = UnitName ("^" UnitPower)?
//! UnitProduct = UnitFactor sep (" " | "*" | "·")
//! UnitLinear  = (UnitProduct | "1") ("/" (UnitFactor | "(" UnitProduct ")"))?
//! UnitLog     = ("log10" | "log2" | "log") "(" UnitLinear ")"
//! UnitText    = UnitLog | UnitLinear (" " UnitKind)? | UnitKind | ""
//! ```

use zed_num::Rat;

pub use crate::units::parse_num::fold_unit_lookalikes;
use crate::units::parse_num::{
    collapse_slash_spaces, is_unit_alpha, parse_unit_power, suggest_parenthesized_denom,
};
use crate::units::{LogBase, UnitError};

/// One parsed `UnitFactor = UnitName ("^" UnitPower)?`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedUnitFactor {
    /// Raw unit spelling as written in `UnitText`.
    pub name: String,
    /// Exact rational exponent (default `1`).
    pub power: Rat,
}

/// Parsed linear unit product/quotient (`UnitLinear`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedUnitLinear {
    /// Numerator factors (empty represents dimensionless `"1"`).
    pub numerator: Vec<ParsedUnitFactor>,
    /// Denominator factors (empty when there is no `/` division).
    pub denominator: Vec<ParsedUnitFactor>,
}

/// Parsed top-level `UnitText` AST (`§4.2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParsedUnitText {
    /// Empty string `""` (dimensionless `1`, no kind).
    Empty,
    /// Bare kind `"#ratio"` (dimensionless `1` with trailing kind).
    KindOnly {
        /// Kind atom name without leading `#`.
        kind: String,
    },
    /// Linear unit with optional trailing kind (`"m^2 s^-1"`, `"N m #torque"`, `"1/s"`).
    Linear {
        /// Linear factors.
        linear: ParsedUnitLinear,
        /// Optional trailing kind atom name without leading `#`.
        kind: Option<String>,
    },
    /// Logarithmic unit (`"log(m)"`, `"log10(mol/L)"`, `"log2(1/s)"`, `"log(1)"`).
    Log {
        /// Logarithm base (`e`, `2`, `10`).
        base: LogBase,
        /// Inner linear unit.
        inner: ParsedUnitLinear,
    },
}

/// Returns `true` iff `name` matches the normative `UnitName` grammar (`§4.2`)
/// and contains no forbidden Greek capital Kappa (`U+039A`).
#[must_use]
pub fn is_valid_unit_name(name: &str) -> bool {
    if name.is_empty() || name.contains('\u{039A}') {
        return false;
    }
    let mut cur = Cursor::new(name);
    parse_unit_name(&mut cur).is_ok() && cur.is_eof()
}

/// Parses a compile-time `UnitText` string strictly according to `§4.2`, returning
/// structured errors with closed repair suggestions on malformed input.
pub fn parse_unit_text(input: &str) -> Result<ParsedUnitText, UnitError> {
    if input.contains('\u{039A}') {
        return Err(parse_err(
            input,
            "Greek capital Kappa `Κ` (U+039A) is forbidden in unit text; use Latin `K`",
            vec![input.replace('\u{039A}', "K")],
        ));
    }
    if input.is_empty() {
        return Ok(ParsedUnitText::Empty);
    }
    if let Some(rest) = input.strip_prefix("ln(")
        && rest.ends_with(')')
    {
        return Err(parse_err(
            input,
            "use `log(...)` instead of `ln(...)` for natural logarithmic units",
            vec![format!("log({rest}")],
        ));
    }
    if input.starts_with('#') {
        let mut cur = Cursor::new(input);
        let kind = parse_unit_kind(&mut cur)?;
        if !cur.is_eof() {
            return Err(parse_err(
                input,
                "unexpected trailing characters after kind atom",
                Vec::new(),
            ));
        }
        return Ok(ParsedUnitText::KindOnly { kind });
    }
    if let Some((base, prefix_len)) = match_log_prefix(input) {
        return parse_unit_log(input, base, prefix_len);
    }
    let mut cur = Cursor::new(input);
    let linear = parse_unit_linear(&mut cur, false)?;
    let kind = if cur.peek_str(" #") {
        cur.advance_bytes(1);
        Some(parse_unit_kind(&mut cur)?)
    } else {
        None
    };
    if !cur.is_eof() {
        return Err(unexpected_tail_error(input, cur.rest(), kind.is_some()));
    }
    Ok(ParsedUnitText::Linear { linear, kind })
}

pub(crate) struct Cursor<'a> {
    pub(crate) input: &'a str,
    pub(crate) pos: usize,
}

impl<'a> Cursor<'a> {
    pub(crate) const fn new(input: &'a str) -> Self {
        Self { input, pos: 0 }
    }

    pub(crate) fn rest(&self) -> &'a str {
        &self.input[self.pos..]
    }

    pub(crate) fn is_eof(&self) -> bool {
        self.pos >= self.input.len()
    }

    pub(crate) fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    pub(crate) fn peek_str(&self, s: &str) -> bool {
        self.rest().starts_with(s)
    }

    pub(crate) fn next_char(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos += ch.len_utf8();
        Some(ch)
    }

    pub(crate) fn advance_bytes(&mut self, n: usize) {
        self.pos = self.pos.saturating_add(n).min(self.input.len());
    }
}

pub(crate) fn parse_err(input: &str, reason: impl Into<String>, repairs: Vec<String>) -> UnitError {
    UnitError::ParseError {
        input: input.to_owned(),
        reason: reason.into(),
        repairs,
    }
}

fn match_log_prefix(input: &str) -> Option<(LogBase, usize)> {
    if input.starts_with("log10(") {
        Some((LogBase::Base10, 6))
    } else if input.starts_with("log2(") {
        Some((LogBase::Base2, 5))
    } else if input.starts_with("log(") {
        Some((LogBase::Natural, 4))
    } else {
        None
    }
}

fn parse_unit_log(
    input: &str,
    base: LogBase,
    prefix_len: usize,
) -> Result<ParsedUnitText, UnitError> {
    let mut cur = Cursor::new(input);
    cur.advance_bytes(prefix_len);
    let inner = parse_unit_linear(&mut cur, true)?;
    if cur.peek_str(" #") {
        return Err(parse_err(
            input,
            "logarithmic unit cannot carry a kind atom inside `log(...)`",
            Vec::new(),
        ));
    }
    if cur.peek() != Some(')') {
        return Err(parse_err(
            input,
            "expected closing `)` for logarithmic unit",
            Vec::new(),
        ));
    }
    cur.advance_bytes(1);
    if !cur.is_eof() {
        return Err(parse_err(
            input,
            "logarithmic unit cannot be combined with trailing factors or kinds",
            Vec::new(),
        ));
    }
    Ok(ParsedUnitText::Log { base, inner })
}

fn parse_unit_linear(cur: &mut Cursor<'_>, in_log: bool) -> Result<ParsedUnitLinear, UnitError> {
    let numerator = if cur.peek() == Some('1') && is_one_boundary(cur.rest()) {
        cur.advance_bytes(1);
        Vec::new()
    } else {
        parse_unit_product(cur, in_log)?
    };
    if cur.peek_str(" /") {
        return Err(parse_err(
            cur.input,
            "spaces are not allowed around `/`",
            vec![collapse_slash_spaces(cur.input)],
        ));
    }
    let denominator = if cur.peek() == Some('/') {
        cur.advance_bytes(1);
        if cur.peek() == Some(' ') {
            return Err(parse_err(
                cur.input,
                "spaces are not allowed around `/`",
                vec![collapse_slash_spaces(cur.input)],
            ));
        }
        parse_denominator(cur, in_log)?
    } else {
        Vec::new()
    };
    Ok(ParsedUnitLinear {
        numerator,
        denominator,
    })
}

fn is_one_boundary(rest: &str) -> bool {
    match rest[1..].chars().next() {
        None => true,
        Some('/' | ')') => true,
        Some(' ') => rest[1..].starts_with(" #") || rest[1..].starts_with(" /"),
        _ => false,
    }
}

fn parse_denominator(
    cur: &mut Cursor<'_>,
    in_log: bool,
) -> Result<Vec<ParsedUnitFactor>, UnitError> {
    if cur.peek() == Some('(') {
        cur.advance_bytes(1);
        let prod = parse_unit_product(cur, false)?;
        if cur.peek() != Some(')') {
            return Err(parse_err(
                cur.input,
                "expected closing `)` after denominator product",
                Vec::new(),
            ));
        }
        cur.advance_bytes(1);
        return Ok(prod);
    }
    let den_start = cur.pos;
    let first = parse_unit_factor(cur)?;
    let has_more_factors = is_product_sep(cur.peek())
        && !cur.peek_str(" #")
        && !cur.peek_str(" /")
        && !(in_log && cur.peek() == Some(')'));
    if has_more_factors {
        let repair = suggest_parenthesized_denom(cur.input, den_start);
        return Err(parse_err(
            cur.input,
            "multi-factor denominator must be parenthesized",
            vec![repair],
        ));
    }
    Ok(vec![first])
}

fn parse_unit_product(
    cur: &mut Cursor<'_>,
    in_log: bool,
) -> Result<Vec<ParsedUnitFactor>, UnitError> {
    let mut factors = vec![parse_unit_factor(cur)?];
    loop {
        if cur.peek_str(" #") || cur.peek_str(" /") {
            break;
        }
        let Some(sep) = cur.peek() else {
            break;
        };
        if !is_product_sep(Some(sep)) || (in_log && cur.rest().starts_with(')')) {
            break;
        }
        cur.next_char();
        factors.push(parse_unit_factor(cur)?);
    }
    Ok(factors)
}

fn is_product_sep(ch: Option<char>) -> bool {
    matches!(ch, Some(' ' | '*' | '\u{00B7}'))
}

fn parse_unit_factor(cur: &mut Cursor<'_>) -> Result<ParsedUnitFactor, UnitError> {
    let name = parse_unit_name(cur)?;
    let power = if cur.peek() == Some('^') {
        cur.advance_bytes(1);
        parse_unit_power(cur)?
    } else {
        Rat::one()
    };
    Ok(ParsedUnitFactor { name, power })
}

fn parse_unit_name(cur: &mut Cursor<'_>) -> Result<String, UnitError> {
    let start = cur.pos;
    let Some(first) = cur.peek() else {
        return Err(parse_err(cur.input, "expected unit name", Vec::new()));
    };
    match first {
        '%' | '\u{2103}' | '\u{2032}' | '\u{2033}' | '\'' | '"' => {
            cur.next_char();
            Ok(cur.input[start..cur.pos].to_owned())
        }
        '\u{00B0}' => {
            cur.next_char();
            while cur.peek().is_some_and(is_unit_alpha) {
                cur.next_char();
            }
            Ok(cur.input[start..cur.pos].to_owned())
        }
        c if is_unit_alpha(c) => {
            cur.next_char();
            while cur
                .peek()
                .is_some_and(|ch| is_unit_alpha(ch) || ch.is_ascii_digit() || ch == '_')
            {
                cur.next_char();
            }
            Ok(cur.input[start..cur.pos].to_owned())
        }
        _ => Err(parse_err(
            cur.input,
            format!("unexpected character `{first}` where unit name was expected"),
            Vec::new(),
        )),
    }
}

fn parse_unit_kind(cur: &mut Cursor<'_>) -> Result<String, UnitError> {
    if cur.peek() != Some('#') {
        return Err(parse_err(
            cur.input,
            "expected `#` for unit kind",
            Vec::new(),
        ));
    }
    cur.advance_bytes(1);
    let start = cur.pos;
    if !cur.peek().is_some_and(is_unit_alpha) {
        return Err(parse_err(
            cur.input,
            "kind atom after `#` must start with a letter",
            Vec::new(),
        ));
    }
    cur.next_char();
    while cur
        .peek()
        .is_some_and(|ch| is_unit_alpha(ch) || ch.is_ascii_digit() || ch == '_')
    {
        cur.next_char();
    }
    Ok(cur.input[start..cur.pos].to_owned())
}

fn unexpected_tail_error(input: &str, rest: &str, already_has_kind: bool) -> UnitError {
    if already_has_kind && rest.starts_with(" #") {
        return parse_err(input, "at most one kind atom is allowed", Vec::new());
    }
    parse_err(
        input,
        format!("unexpected trailing text `{rest}`"),
        Vec::new(),
    )
}
