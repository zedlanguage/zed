//! Static domain verification and exact interval transfer for flooring integer
//! root and logarithm primitives (`isqrt`, `iroot`, `ilog2`, `ilog`, `design/04-05 §8.1`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::{Bound, Interval};
use zed_num::Int;
use zed_span::Span;

use super::eval::{exact_ilog, exact_ilog2, exact_iroot, exact_isqrt};
use super::{E_ALG_INT_DOMAIN, E_ALG_INVALID_OP};

/// Exact flooring integer root and logarithm primitives (`§8.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExactIntOp {
    /// `isqrt(n: int[0..])`
    Isqrt,
    /// `iroot(k: int[1..], n: int[0..])`
    Iroot,
    /// `ilog2(n: int[1..])`
    Ilog2,
    /// `ilog(b: int[2..], n: int[1..])`
    Ilog,
}

impl ExactIntOp {
    /// Parses a Zed function identifier into an [`ExactIntOp`].
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "isqrt" => Some(Self::Isqrt),
            "iroot" => Some(Self::Iroot),
            "ilog2" => Some(Self::Ilog2),
            "ilog" => Some(Self::Ilog),
            _ => None,
        }
    }

    /// Returns expected argument count (`1` or `2`).
    #[must_use]
    pub const fn arity(self) -> usize {
        match self {
            Self::Isqrt | Self::Ilog2 => 1,
            Self::Iroot | Self::Ilog => 2,
        }
    }
}

/// Static domain verification and exact interval transfer for flooring integer
/// root and logarithm primitives (`isqrt`, `iroot`, `ilog2`, `ilog`, `§8.1`).
pub fn check_exact_int_domain_call(
    op: ExactIntOp,
    args: &[Interval],
    span: Span,
) -> Result<Interval, Box<DiagDoc>> {
    if args.len() != op.arity() {
        return Err(Box::new(DiagDoc::error(
            E_ALG_INVALID_OP,
            span,
            format!(
                "exact integer op expects {} argument(s), found {}",
                op.arity(),
                args.len(),
            ),
        )));
    }
    match op {
        ExactIntOp::Isqrt => check_isqrt_interval(&args[0], span),
        ExactIntOp::Iroot => check_iroot_interval(&args[0], &args[1], span),
        ExactIntOp::Ilog2 => check_ilog2_interval(&args[0], span),
        ExactIntOp::Ilog => check_ilog_interval(&args[0], &args[1], span),
    }
}

fn check_isqrt_interval(n: &Interval, span: Span) -> Result<Interval, Box<DiagDoc>> {
    require_int_lower(n, 0, "isqrt", "n", "int[0..]", span)?;
    let lo = match n.lo() {
        Some(Bound::Finite(v)) => Bound::Finite(exact_isqrt(v)),
        _ => Bound::Finite(Int::zero()),
    };
    let hi = match n.hi() {
        Some(Bound::Finite(v)) => Bound::Finite(exact_isqrt(v)),
        _ => Bound::PosInf,
    };
    Ok(Interval::closed(lo, hi))
}

fn check_iroot_interval(k: &Interval, n: &Interval, span: Span) -> Result<Interval, Box<DiagDoc>> {
    require_int_lower(k, 1, "iroot", "k", "int[1..]", span)?;
    require_int_lower(n, 0, "iroot", "n", "int[0..]", span)?;
    let lo = match (k.hi(), n.lo()) {
        (Some(Bound::Finite(kh)), Some(Bound::Finite(nl))) => {
            Bound::Finite(exact_iroot_big(kh, nl))
        }
        (_, Some(Bound::Finite(nl))) if nl.is_positive() => Bound::Finite(Int::one()),
        _ => Bound::Finite(Int::zero()),
    };
    let hi = match (k.lo(), n.hi()) {
        (Some(Bound::Finite(kl)), Some(Bound::Finite(nh))) => {
            Bound::Finite(exact_iroot_big(kl, nh))
        }
        _ => Bound::PosInf,
    };
    Ok(Interval::closed(lo, hi))
}

fn exact_iroot_big(k: &Int, n: &Int) -> Int {
    if !n.is_positive() {
        return Int::zero();
    }
    if *n == Int::one() {
        return Int::one();
    }
    let max_exp = Int::from(exact_ilog2(n));
    if *k > max_exp {
        return Int::one();
    }
    exact_iroot(k.to_u32().unwrap_or(1).max(1), n)
}

fn check_ilog2_interval(n: &Interval, span: Span) -> Result<Interval, Box<DiagDoc>> {
    require_int_lower(n, 1, "ilog2", "n", "int[1..]", span)?;
    let lo = match n.lo() {
        Some(Bound::Finite(v)) => Bound::Finite(Int::from(exact_ilog2(v))),
        _ => Bound::Finite(Int::zero()),
    };
    let hi = match n.hi() {
        Some(Bound::Finite(v)) => Bound::Finite(Int::from(exact_ilog2(v))),
        _ => Bound::PosInf,
    };
    Ok(Interval::closed(lo, hi))
}

fn check_ilog_interval(b: &Interval, n: &Interval, span: Span) -> Result<Interval, Box<DiagDoc>> {
    require_int_lower(b, 2, "ilog", "b", "int[2..]", span)?;
    require_int_lower(n, 1, "ilog", "n", "int[1..]", span)?;
    let lo = match (b.hi(), n.lo()) {
        (Some(Bound::Finite(bh)), Some(Bound::Finite(nl))) => {
            Bound::Finite(Int::from(exact_ilog(bh, nl)))
        }
        _ => Bound::Finite(Int::zero()),
    };
    let hi = match (b.lo(), n.hi()) {
        (Some(Bound::Finite(bl)), Some(Bound::Finite(nh))) => {
            Bound::Finite(Int::from(exact_ilog(bl, nh)))
        }
        _ => Bound::PosInf,
    };
    Ok(Interval::closed(lo, hi))
}

fn require_int_lower(
    iv: &Interval,
    min_val: i64,
    fn_name: &str,
    param_name: &str,
    expected_ty: &str,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let ok = match iv.lo() {
        Some(Bound::Finite(v)) => *v >= Int::from(min_val),
        _ => false,
    };
    if ok {
        Ok(())
    } else {
        Err(Box::new(
            DiagDoc::error(
                E_ALG_INT_DOMAIN,
                span,
                format!(
                    "`{fn_name}` parameter `{param_name}` requires `{expected_ty}`, but static domain \
                        is `{iv}`",
                ),
            )
            .with_note("out-of-domain arguments to exact integer roots/logarithms are static type errors"),
        ))
    }
}
