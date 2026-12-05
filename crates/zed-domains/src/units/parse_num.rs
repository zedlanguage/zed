//! Numeric exponent parsing, closed repair suggestions, and Unicode lookalike
//! folding helpers for [`super::parse`] (`§4.2`, `§4.4`).

use zed_num::{Int, Rat};

use crate::units::UnitError;
use crate::units::parse::{Cursor, parse_err};

/// Folds Unicode lookalike unit code points for `O(t log t)` collision checking (`§4.4`).
///
/// Maps `U+00B5` (`µ`) -> `U+03BC` (`μ`), `U+212B` (`Å`) -> `U+00C5` (`Å`),
/// `U+2126` (`Ω`) -> `U+03A9` (`Ω`), `U+2103` (`℃`) -> `"°C"`,
/// `U+212A` (`K`) -> `'K'`, and `U+039A` (`Κ`) -> `'K'`.
#[must_use]
pub fn fold_unit_lookalikes(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\u{00B5}' => out.push('\u{03BC}'),
            '\u{212B}' => out.push('\u{00C5}'),
            '\u{2126}' => out.push('\u{03A9}'),
            '\u{2103}' => out.push_str("°C"),
            '\u{212A}' | '\u{039A}' => out.push('K'),
            other => out.push(other),
        }
    }
    out
}

/// Returns `true` iff `ch` is a Unicode letter (`alpha` = General Category `L`,
/// excluding non-letter `Alphabetic` symbols like Roman numerals and circled letters).
#[must_use]
pub(crate) fn is_unit_alpha(ch: char) -> bool {
    ch.is_alphabetic()
        && !matches!(
            ch,
            '\u{16EE}'..='\u{16F0}'
                | '\u{2160}'..='\u{2188}'
                | '\u{24B6}'..='\u{24E9}'
                | '\u{3007}'
                | '\u{3021}'..='\u{3029}'
                | '\u{3038}'..='\u{303A}'
        )
}

pub(crate) fn parse_unit_power(cur: &mut Cursor<'_>) -> Result<Rat, UnitError> {
    if cur.peek() == Some('(') {
        cur.advance_bytes(1);
        let num = parse_signed_int(cur)?;
        if cur.peek() != Some('/') {
            return Err(parse_err(
                cur.input,
                "expected `/` in rational unit exponent",
                Vec::new(),
            ));
        }
        cur.advance_bytes(1);
        let den = parse_nonzero_int(cur)?;
        if cur.peek() != Some(')') {
            return Err(parse_err(
                cur.input,
                "expected closing `)` in rational unit exponent",
                Vec::new(),
            ));
        }
        cur.advance_bytes(1);
        return Ok(Rat::new(num, den).unwrap_or(Rat::zero()));
    }
    let exp_start = cur.pos;
    let int_part = parse_signed_int(cur)?;
    if cur.peek() == Some('.') {
        cur.advance_bytes(1);
        let frac_start = cur.pos;
        while cur.peek().is_some_and(|c| c.is_ascii_digit()) {
            cur.next_char();
        }
        let frac_str = &cur.input[frac_start..cur.pos];
        let repairs = if !frac_str.is_empty() {
            decimal_exp_repair(cur.input, exp_start, cur.pos, &int_part, frac_str)
        } else {
            Vec::new()
        };
        return Err(parse_err(
            cur.input,
            "decimal exponents are forbidden; write an exact rational `(p/q)`",
            repairs,
        ));
    }
    Ok(Rat::from_int(int_part))
}

fn parse_signed_int(cur: &mut Cursor<'_>) -> Result<Int, UnitError> {
    let neg = if cur.peek() == Some('-') {
        cur.advance_bytes(1);
        true
    } else {
        false
    };
    let digits = read_ascii_digits(cur)?;
    let val = parse_unsigned_decimal(digits);
    Ok(if neg { val.neg() } else { val })
}

fn parse_nonzero_int(cur: &mut Cursor<'_>) -> Result<Int, UnitError> {
    let digits = read_ascii_digits(cur)?;
    if !digits.bytes().any(|b| b != b'0') {
        return Err(parse_err(
            cur.input,
            "exponent denominator must be non-zero",
            Vec::new(),
        ));
    }
    Ok(parse_unsigned_decimal(digits))
}

fn read_ascii_digits<'a>(cur: &mut Cursor<'a>) -> Result<&'a str, UnitError> {
    let start = cur.pos;
    while cur.peek().is_some_and(|c| c.is_ascii_digit()) {
        cur.next_char();
    }
    if cur.pos == start {
        return Err(parse_err(
            cur.input,
            "expected integer exponent",
            Vec::new(),
        ));
    }
    Ok(&cur.input[start..cur.pos])
}

fn parse_unsigned_decimal(digits: &str) -> Int {
    if digits.len() <= 18
        && let Ok(small) = digits.parse::<i64>()
    {
        return Int::from(small);
    }
    let ten = Int::from(10);
    let mut acc = Int::zero();
    for b in digits.bytes() {
        acc = acc.mul(&ten).add(&Int::from(i64::from(b - b'0')));
    }
    acc
}

pub(crate) fn collapse_slash_spaces(input: &str) -> String {
    let mut out = input.to_owned();
    while out.contains(" /") {
        out = out.replace(" /", "/");
    }
    while out.contains("/ ") {
        out = out.replace("/ ", "/");
    }
    out
}

pub(crate) fn suggest_parenthesized_denom(input: &str, den_start: usize) -> String {
    let prefix = &input[..den_start];
    let tail = &input[den_start..];
    if let Some(kind_idx) = tail.find(" #") {
        let den_body = &tail[..kind_idx];
        let kind_tail = &tail[kind_idx..];
        format!("{prefix}({den_body}){kind_tail}")
    } else {
        format!("{prefix}({tail})")
    }
}

fn decimal_exp_repair(
    input: &str,
    exp_start: usize,
    exp_end: usize,
    int_part: &Int,
    frac_str: &str,
) -> Vec<String> {
    let neg = input[exp_start..].starts_with('-');
    let ten = Int::from(10);
    let mut scale = Int::one();
    for _ in 0..frac_str.len() {
        scale = scale.mul(&ten);
    }
    let frac_int = parse_unsigned_decimal(frac_str);
    let total_num = int_part.abs().mul(&scale).add(&frac_int);
    let signed_num = if neg { total_num.neg() } else { total_num };
    let r = Rat::new(signed_num, scale).unwrap_or(Rat::zero());
    let replacement = if r.is_integer() {
        format!("{}", r.num_ref())
    } else {
        format!("({}/{})", r.num_ref(), r.den_ref())
    };
    vec![format!(
        "{}{replacement}{}",
        &input[..exp_start],
        &input[exp_end..]
    )]
}
