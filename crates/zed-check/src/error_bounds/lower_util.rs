//! Exact decimal literal parsing, carrier exactness predicates, and topological
//! output compaction helpers for `zed-check::error_bounds`.

#![forbid(unsafe_code)]

use zed_num::{Int, Rat};
use zed_span::Span;
use zed_syntax::ast::{BinOp, UnaryOp};

use crate::lit::parse_int_lexeme;

use super::{ErrorBoundRefusal, LoweredNode, LoweredOp, NumericCarrier};

/// Maximum decimal scientific exponent permitted during exact literal parsing.
const MAX_DEC_EXP: i32 = 4096;

/// Parses a surface float literal (with optional `f16`/`bf16`/`f32`/`f64` suffix
/// and scientific notation) as an exact [`Rat`] without lossy `f64` pre-rounding.
#[must_use]
pub(super) fn parse_decimal_rat(raw: &str) -> Option<Rat> {
    let body = raw
        .strip_suffix("bf16")
        .or_else(|| raw.strip_suffix("f16"))
        .or_else(|| raw.strip_suffix("f32"))
        .or_else(|| raw.strip_suffix("f64"))
        .unwrap_or(raw)
        .replace('_', "");
    let (mant_str, exp10) = match body.find(['e', 'E']) {
        Some(idx) => {
            let e: i32 = body[idx + 1..].parse().ok()?;
            if e.unsigned_abs() > MAX_DEC_EXP.unsigned_abs() {
                return None;
            }
            (&body[..idx], e)
        }
        None => (body.as_str(), 0i32),
    };
    let (neg, unsigned) = match mant_str.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, mant_str.strip_prefix('+').unwrap_or(mant_str)),
    };
    let (digits, frac_len) = match unsigned.split_once('.') {
        Some((w, f)) => {
            let mut combined = String::with_capacity(w.len() + f.len());
            combined.push_str(w);
            combined.push_str(f);
            (combined, i32::try_from(f.len()).ok()?)
        }
        None => (unsigned.to_owned(), 0i32),
    };
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let mant = parse_int_lexeme(&digits, neg)?;
    let total_exp = exp10.checked_sub(frac_len)?;
    if total_exp.unsigned_abs() > MAX_DEC_EXP.unsigned_abs() {
        return None;
    }
    let scale = pow10_int(total_exp.unsigned_abs());
    if total_exp >= 0 {
        Some(Rat::from_int(mant.mul(&scale)))
    } else {
        Rat::new(mant, scale).ok()
    }
}

fn pow10_int(mut exp: u32) -> Int {
    let mut base = Int::from(10);
    let mut acc = Int::one();
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc.mul(&base);
        }
        exp >>= 1;
        if exp > 0 {
            base = base.mul(&base);
        }
    }
    acc
}

/// Returns `true` iff `c` is represented with zero rounding error in `carrier`.
#[must_use]
pub fn is_exact_const_in_carrier(c: &Rat, carrier: NumericCarrier) -> bool {
    if c.is_zero() || matches!(carrier, NumericCarrier::Exact) {
        return true;
    }
    let den = c.den_ref();
    let db = den.bit_len();
    if db > 2049 {
        return false;
    }
    let k = (db - 1) as u16;
    if *den != Int::pow2(k) {
        return false;
    }
    match carrier {
        NumericCarrier::Fixed {
            int_bits,
            frac_bits,
            signed,
        } => is_exact_fixed(c.num_ref(), k, int_bits, frac_bits, signed),
        NumericCarrier::F16 => is_exact_bin_float(c.num_ref(), i64::from(k), 11, -14, 15),
        NumericCarrier::Bf16 => is_exact_bin_float(c.num_ref(), i64::from(k), 8, -126, 127),
        NumericCarrier::F32 => is_exact_bin_float(c.num_ref(), i64::from(k), 24, -126, 127),
        NumericCarrier::F64 => is_exact_bin_float(c.num_ref(), i64::from(k), 53, -1022, 1023),
        NumericCarrier::ExtFloat(fmt) => {
            let s = fmt.spec();
            is_exact_bin_float(
                c.num_ref(),
                i64::from(k),
                u64::from(s.precision),
                i64::from(s.emin),
                i64::from(s.emax),
            )
        }
        NumericCarrier::Exact => true,
    }
}

fn is_exact_fixed(num: &Int, k: u16, int_bits: u16, frac_bits: u16, signed: bool) -> bool {
    let tot = u32::from(int_bits) + u32::from(frac_bits);
    if (signed && int_bits == 0) || !(1..=128).contains(&tot) || k > frac_bits {
        return false;
    }
    if !signed && num.is_negative() {
        return false;
    }
    let scaled = num.mul(&Int::pow2(frac_bits - k));
    if signed {
        let half = Int::pow2((tot - 1) as u16);
        scaled >= half.neg() && scaled < half
    } else {
        scaled < Int::pow2(tot as u16)
    }
}

fn is_exact_bin_float(num: &Int, k: i64, prec: u64, e_min: i64, e_max: i64) -> bool {
    let abs_n = num.abs();
    let nb = abs_n.bit_len();
    if nb > 2048 {
        return false;
    }
    let e = (nb as i64 - 1) - k;
    if e > e_max {
        return false;
    }
    let mut cur = abs_n;
    let two = Int::from(2);
    let mut tz = 0u64;
    while cur.is_positive() {
        let half = cur.div_floor(&two).unwrap_or_default();
        if half.mul(&two) != cur {
            break;
        }
        cur = half;
        tz += 1;
    }
    let sig_bits = nb.saturating_sub(tz);
    if e >= e_min {
        sig_bits <= prec
    } else {
        k - (tz as i64) <= (prec as i64 - 1) - e_min
    }
}

pub(super) fn finish_unary_op(
    op: UnaryOp,
    val_stack: &mut Vec<u32>,
    span: Span,
) -> Result<LoweredOp, ErrorBoundRefusal> {
    let a = val_stack.pop().unwrap_or(0);
    match op {
        UnaryOp::Neg => Ok(LoweredOp::Neg(a)),
        _ => Err(ErrorBoundRefusal::UnsupportedExpr {
            span,
            detail: "unsupported unary operator inside `@approx`".to_owned(),
        }),
    }
}

pub(super) fn finish_binary_op(
    op: BinOp,
    val_stack: &mut Vec<u32>,
    span: Span,
) -> Result<LoweredOp, ErrorBoundRefusal> {
    let b = val_stack.pop().unwrap_or(0);
    let a = val_stack.pop().unwrap_or(0);
    match op {
        BinOp::Add => Ok(LoweredOp::Add(a, b)),
        BinOp::Sub => Ok(LoweredOp::Sub(a, b)),
        BinOp::Mul => Ok(LoweredOp::Mul(a, b)),
        BinOp::Div => Ok(LoweredOp::Div(a, b)),
        _ => Err(ErrorBoundRefusal::UnsupportedExpr {
            span,
            detail: "unsupported binary operator inside `@approx`".to_owned(),
        }),
    }
}

pub(super) fn finish_call_op(
    cname: &str,
    arity: usize,
    val_stack: &mut Vec<u32>,
    span: Span,
) -> Result<LoweredOp, ErrorBoundRefusal> {
    match (cname, arity) {
        ("abs", 1) => Ok(LoweredOp::Abs(val_stack.pop().unwrap_or(0))),
        ("sqrt", 1) => Ok(LoweredOp::Sqrt(val_stack.pop().unwrap_or(0))),
        ("exp", 1) => Ok(LoweredOp::Exp(val_stack.pop().unwrap_or(0))),
        ("log", 1) => Ok(LoweredOp::Log(val_stack.pop().unwrap_or(0))),
        ("sin", 1) => Ok(LoweredOp::Sin(val_stack.pop().unwrap_or(0))),
        ("cos", 1) => Ok(LoweredOp::Cos(val_stack.pop().unwrap_or(0))),
        ("fma", 3) => {
            let c = val_stack.pop().unwrap_or(0);
            let b = val_stack.pop().unwrap_or(0);
            let a = val_stack.pop().unwrap_or(0);
            Ok(LoweredOp::Fma(a, b, c))
        }
        _ => Err(ErrorBoundRefusal::UnsupportedExpr {
            span,
            detail: format!("unsupported call `{cname}` (arity {arity}) inside `@approx`"),
        }),
    }
}

pub(super) fn compact_output_last(nodes: &[LoweredNode], out_id: u32) -> Vec<LoweredNode> {
    let n = nodes.len();
    let mut keep = vec![false; n];
    let mut work = vec![out_id as usize];
    while let Some(idx) = work.pop() {
        if idx >= n || keep[idx] {
            continue;
        }
        keep[idx] = true;
        match &nodes[idx].op {
            LoweredOp::Input { .. } | LoweredOp::Const(_) => {}
            LoweredOp::Neg(a)
            | LoweredOp::Abs(a)
            | LoweredOp::Sqrt(a)
            | LoweredOp::Exp(a)
            | LoweredOp::Log(a)
            | LoweredOp::Sin(a)
            | LoweredOp::Cos(a) => work.push(*a as usize),
            LoweredOp::Add(a, b)
            | LoweredOp::Sub(a, b)
            | LoweredOp::Mul(a, b)
            | LoweredOp::Div(a, b) => {
                work.push(*a as usize);
                work.push(*b as usize);
            }
            LoweredOp::Fma(a, b, c) => {
                work.push(*a as usize);
                work.push(*b as usize);
                work.push(*c as usize);
            }
        }
    }
    let mut remap = vec![0u32; n];
    let mut out = Vec::with_capacity(n);
    for (i, node) in nodes.iter().enumerate() {
        if keep[i] && i != out_id as usize {
            remap[i] = u32::try_from(out.len()).unwrap_or(u32::MAX);
            out.push(remap_node(node, &remap));
        }
    }
    remap[out_id as usize] = u32::try_from(out.len()).unwrap_or(u32::MAX);
    out.push(remap_node(&nodes[out_id as usize], &remap));
    out
}

fn remap_node(node: &LoweredNode, r: &[u32]) -> LoweredNode {
    let op = match &node.op {
        LoweredOp::Input { .. } | LoweredOp::Const(_) => node.op.clone(),
        LoweredOp::Neg(a) => LoweredOp::Neg(r[*a as usize]),
        LoweredOp::Abs(a) => LoweredOp::Abs(r[*a as usize]),
        LoweredOp::Add(a, b) => LoweredOp::Add(r[*a as usize], r[*b as usize]),
        LoweredOp::Sub(a, b) => LoweredOp::Sub(r[*a as usize], r[*b as usize]),
        LoweredOp::Mul(a, b) => LoweredOp::Mul(r[*a as usize], r[*b as usize]),
        LoweredOp::Div(a, b) => LoweredOp::Div(r[*a as usize], r[*b as usize]),
        LoweredOp::Fma(a, b, c) => LoweredOp::Fma(r[*a as usize], r[*b as usize], r[*c as usize]),
        LoweredOp::Sqrt(a) => LoweredOp::Sqrt(r[*a as usize]),
        LoweredOp::Exp(a) => LoweredOp::Exp(r[*a as usize]),
        LoweredOp::Log(a) => LoweredOp::Log(r[*a as usize]),
        LoweredOp::Sin(a) => LoweredOp::Sin(r[*a as usize]),
        LoweredOp::Cos(a) => LoweredOp::Cos(r[*a as usize]),
    };
    LoweredNode {
        op,
        carrier: node.carrier,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decimal_parser_edges() {
        assert_eq!(
            parse_decimal_rat("-2.5f64"),
            Rat::new(Int::from(-5), Int::from(2)).ok()
        );
        assert_eq!(
            parse_decimal_rat("1e2"),
            Some(Rat::from_int(Int::from(100)))
        );
        assert!(parse_decimal_rat("bad").is_none());
        assert!(parse_decimal_rat("1e-5000").is_none());
        assert!(parse_decimal_rat("0.0001e-4095").is_none());
        assert!(parse_decimal_rat("1.0e-2147483648").is_none());
    }
}
