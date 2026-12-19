//! `@approx(...)` argument parsing and carrier-independent validation
//! (`design/04-05 §4.1`): closed named-parameter set, duplicate and positional
//! rejection, exact constant tolerance classification (negative, NaN, infinite,
//! zero-without-companion), and closed `prefer:` / `strategy:` vocabularies.

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, BinOp, CallArg, Expr, ExprId, UnaryOp};

use crate::lit::{parse_int_lexeme, parse_rat_lit};

use super::{
    ApproxAnnotSpec, ApproxPreferHint, ApproxStrategy, E_APPROX_BELOW_ROUNDOFF,
    E_APPROX_DUPLICATE_PARAM, E_APPROX_MISSING_TOLERANCE, E_APPROX_NEGATIVE_TOLERANCE,
    E_APPROX_NONCONST_TOLERANCE, E_APPROX_NONFINITE_TOLERANCE, E_APPROX_POSITIONAL_ARG,
    E_APPROX_UNKNOWN_PARAM, E_APPROX_UNKNOWN_PREFER, E_APPROX_UNKNOWN_STRATEGY,
    E_APPROX_ZERO_TOLERANCE,
};

const PARAMS: [&str; 4] = ["relErr", "absErr", "prefer", "strategy"];
const MAX_DECIMAL_EXP: i64 = 2000;

/// Exact classification of a constant tolerance expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ToleranceValue {
    /// Finite exact rational value within `[-f64::MAX, f64::MAX]`.
    Finite(Rat),
    /// Strictly positive or negative non-zero decimal below `10^-2000` (never inflated).
    Underflow {
        /// `true` when negated (`-1e-3000`).
        negative: bool,
    },
    /// Positive or negative infinity (`1.0 / 0.0`, `inf`, or exceeding `f64::MAX`).
    Infinite {
        /// `true` for `-inf`.
        negative: bool,
    },
    /// Not-a-number (`0.0 / 0.0`, `nan`).
    NaN,
    /// Not a compile-time numeric constant.
    NonConst,
}

/// Parses and validates `@approx` arguments, returning the contract (when every
/// argument is valid) together with all diagnostics.
#[must_use]
pub fn parse_approx_args(
    ast: &AstArena,
    interner: &Interner,
    annot: &Annot,
) -> (Option<ApproxAnnotSpec>, Vec<DiagDoc>) {
    let mut diags = Vec::new();
    let mut seen: [Option<Span>; 4] = [None; 4];
    let mut rel: Option<(Rat, Span)> = None;
    let mut abs: Option<(Rat, Span)> = None;
    let mut prefer = None;
    let mut strategy = None;
    for arg in &annot.args {
        let Some(label) = arg.label.and_then(|s| interner.resolve(s)) else {
            diags.push(positional_diag(arg, "positional"));
            continue;
        };
        let Some(slot) = PARAMS.iter().position(|p| *p == label) else {
            diags.push(unknown_param_diag(arg, label));
            continue;
        };
        if let Some(first) = seen[slot] {
            diags.push(
                DiagDoc::error(
                    E_APPROX_DUPLICATE_PARAM,
                    arg.span,
                    format!("duplicate `@approx` parameter `{label}`"),
                )
                .with_secondary_label(first, "first occurrence here")
                .with_repair(RepairOption::single(
                    arg.span,
                    "",
                    "remove the duplicate argument",
                )),
            );
            continue;
        }
        seen[slot] = Some(arg.span);
        let Some(val) = arg.value else {
            diags.push(positional_diag(arg, label));
            continue;
        };
        match slot {
            0 | 1 => {
                if let Some(r) = validate_tolerance(ast, interner, label, val, arg.span, &mut diags)
                {
                    if slot == 0 {
                        rel = Some((r, arg.span));
                    } else {
                        abs = Some((r, arg.span));
                    }
                }
            }
            2 => prefer = parse_vocab(ast, interner, arg, ApproxPreferHint::from_atom, &mut diags),
            _ => strategy = parse_vocab(ast, interner, arg, ApproxStrategy::from_atom, &mut diags),
        }
    }
    check_companions(annot, seen, rel.as_ref(), abs.as_ref(), &mut diags);
    if !diags.is_empty() {
        return (None, diags);
    }
    let spec = ApproxAnnotSpec {
        rel_err: rel.map(|(r, _)| r).filter(Rat::is_positive),
        abs_err: abs.map(|(r, _)| r).filter(Rat::is_positive),
        prefer,
        strategy,
        span: annot.span,
    };
    (Some(spec), diags)
}

fn check_companions(
    annot: &Annot,
    seen: [Option<Span>; 4],
    rel: Option<&(Rat, Span)>,
    abs: Option<&(Rat, Span)>,
    diags: &mut Vec<DiagDoc>,
) {
    if seen[0].is_none() && seen[1].is_none() {
        diags.push(
            DiagDoc::error(
                E_APPROX_MISSING_TOLERANCE,
                annot.span,
                "`@approx(...)` requires at least one of `relErr:` or `absErr:`",
            )
            .with_repair(
                RepairOption::single(
                    annot.span,
                    "@approx(relErr: 1e-6)",
                    "state a relative budget",
                )
                .with_safety(RepairSafety::PrecisionOrOrderRelaxing),
            ),
        );
        return;
    }
    let pos = |t: Option<&(Rat, Span)>| t.is_some_and(|(r, _)| r.is_positive());
    for (zero, other, name) in [(rel, abs, "relErr"), (abs, rel, "absErr")] {
        if let Some((r, sp)) = zero
            && r.is_zero()
            && !pos(other)
        {
            diags.push(
                DiagDoc::error(
                    E_APPROX_ZERO_TOLERANCE,
                    *sp,
                    format!("zero `{name}` requires a strictly positive companion tolerance"),
                )
                .with_note("a zero-only budget demands the exact result: remove `@approx` instead"),
            );
        }
    }
}

fn positional_diag(arg: &CallArg, what: &str) -> DiagDoc {
    DiagDoc::error(
        E_APPROX_POSITIONAL_ARG,
        arg.span,
        format!("`@approx` argument `{what}` must be written as `name: value`"),
    )
    .with_note("accepted parameters: `relErr:`, `absErr:`, `prefer:`, `strategy:`")
}

fn unknown_param_diag(arg: &CallArg, label: &str) -> DiagDoc {
    let lower = label.to_ascii_lowercase();
    let suggestion = PARAMS
        .iter()
        .find(|p| {
            let pl = p.to_ascii_lowercase();
            lower.starts_with(&pl[..3]) || pl.starts_with(&lower)
        })
        .copied();
    let mut doc = DiagDoc::error(
        E_APPROX_UNKNOWN_PARAM,
        arg.span,
        format!("unknown `@approx` parameter `{label}`"),
    )
    .with_note("accepted parameters: `relErr:`, `absErr:`, `prefer:`, `strategy:`");
    if let Some(s) = suggestion {
        doc = doc.with_repair(RepairOption::single(
            arg.span,
            s,
            format!("rename to `{s}`"),
        ));
    }
    doc
}

fn validate_tolerance(
    ast: &AstArena,
    interner: &Interner,
    label: &str,
    val: ExprId,
    span: Span,
    diags: &mut Vec<DiagDoc>,
) -> Option<Rat> {
    match classify_tolerance(ast, interner, val) {
        ToleranceValue::Finite(r) if r.is_negative() => {
            let fixed = r.abs();
            diags.push(
                DiagDoc::error(
                    E_APPROX_NEGATIVE_TOLERANCE,
                    span,
                    format!("`{label}` must be non-negative, got {r}"),
                )
                .with_repair(RepairOption::single(
                    span,
                    format!("{label}: {fixed}"),
                    "use the magnitude",
                )),
            );
            None
        }
        ToleranceValue::Finite(r) => Some(r),
        ToleranceValue::Underflow { negative: true } => {
            diags.push(DiagDoc::error(
                E_APPROX_NEGATIVE_TOLERANCE,
                span,
                format!("`{label}` must be non-negative"),
            ));
            None
        }
        ToleranceValue::Underflow { negative: false } => {
            diags.push(DiagDoc::error(
                E_APPROX_BELOW_ROUNDOFF,
                span,
                format!("`{label}` underflows below representable error budgets (< 1e-{MAX_DECIMAL_EXP})"),
            ));
            None
        }
        ToleranceValue::Infinite { .. } | ToleranceValue::NaN => {
            diags.push(
                DiagDoc::error(
                    E_APPROX_NONFINITE_TOLERANCE,
                    span,
                    format!("`{label}` must be finite (NaN and infinite budgets are meaningless)"),
                )
                .with_note("an unbounded budget is not a contract: state a finite tolerance"),
            );
            None
        }
        ToleranceValue::NonConst => {
            diags.push(DiagDoc::error(
                E_APPROX_NONCONST_TOLERANCE,
                span,
                format!("`{label}` must be a compile-time numeric constant"),
            ));
            None
        }
    }
}

fn parse_vocab<T>(
    ast: &AstArena,
    interner: &Interner,
    arg: &CallArg,
    parse: fn(&str) -> Option<T>,
    diags: &mut Vec<DiagDoc>,
) -> Option<T> {
    let name = arg.value.and_then(|v| match ast.expr(v) {
        Some(Expr::Atom(s) | Expr::Name(s)) => interner.resolve(*s),
        _ => None,
    });
    let parsed = name.map(|n| n.trim_start_matches('#')).and_then(parse);
    if parsed.is_none() {
        let is_prefer = arg.label.and_then(|s| interner.resolve(s)) == Some("prefer");
        let (code, list) = if is_prefer {
            (
                E_APPROX_UNKNOWN_PREFER,
                "#fixed, #f32, #f16, #bf16, #fp8, #i8, #i4, #t1_58, #speed, #area, #fast",
            )
        } else {
            (
                E_APPROX_UNKNOWN_STRATEGY,
                concat!(
                    "#auto, #poly, #lut, #newton, #cordic, #strassen, ",
                    "#quantize, #ozaki2, #tf32, #pwl, #schraudolph",
                ),
            )
        };
        diags.push(
            DiagDoc::error(
                code,
                arg.span,
                format!("unrecognized `@approx` atom `{}`", name.unwrap_or("?")),
            )
            .with_note(format!("accepted atoms: {list}")),
        );
    }
    parsed
}

/// Iteratively classifies a constant tolerance expression exactly.
#[must_use]
pub(crate) fn classify_tolerance(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
) -> ToleranceValue {
    let mut neg = false;
    let mut cur = root;
    loop {
        match ast.expr(cur) {
            Some(Expr::Unary {
                op: UnaryOp::Neg,
                operand,
            }) => {
                neg = !neg;
                cur = *operand;
            }
            Some(Expr::Binary {
                op: BinOp::Div,
                lhs,
                rhs,
            }) => return apply_sign(classify_div(ast, interner, *lhs, *rhs), neg),
            Some(e) => return apply_sign(classify_leaf(e, interner), neg),
            None => return ToleranceValue::NonConst,
        }
    }
}

fn apply_sign(v: ToleranceValue, neg: bool) -> ToleranceValue {
    match v {
        ToleranceValue::Finite(r) if neg => ToleranceValue::Finite(r.neg()),
        ToleranceValue::Underflow { negative } if neg => ToleranceValue::Underflow {
            negative: !negative,
        },
        ToleranceValue::Infinite { negative } if neg => ToleranceValue::Infinite {
            negative: !negative,
        },
        other => other,
    }
}

fn exceeds_f64_max(r: &Rat) -> bool {
    r.abs().cmp_f64(f64::MAX) == Some(std::cmp::Ordering::Greater)
}

fn classify_div(ast: &AstArena, interner: &Interner, lhs: ExprId, rhs: ExprId) -> ToleranceValue {
    let part = |mut id: ExprId| {
        let mut neg = false;
        while let Some(Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        }) = ast.expr(id)
        {
            neg = !neg;
            id = *operand;
        }
        let v = ast
            .expr(id)
            .map_or(ToleranceValue::NonConst, |e| classify_leaf(e, interner));
        apply_sign(v, neg)
    };
    match (part(lhs), part(rhs)) {
        (ToleranceValue::Finite(a), ToleranceValue::Finite(b)) => match a.div(&b) {
            Ok(q) if exceeds_f64_max(&q) => ToleranceValue::Infinite {
                negative: q.is_negative(),
            },
            Ok(q) => ToleranceValue::Finite(q),
            Err(_) if a.is_zero() => ToleranceValue::NaN,
            Err(_) => ToleranceValue::Infinite {
                negative: a.is_negative(),
            },
        },
        (ToleranceValue::Finite(a), ToleranceValue::Underflow { negative: rn }) => {
            if a.is_zero() {
                ToleranceValue::Finite(Rat::zero())
            } else {
                ToleranceValue::Infinite {
                    negative: a.is_negative() ^ rn,
                }
            }
        }
        (ToleranceValue::Underflow { negative: ln }, ToleranceValue::Finite(b)) => {
            if b.is_zero() {
                ToleranceValue::Infinite { negative: ln }
            } else {
                ToleranceValue::Underflow {
                    negative: ln ^ b.is_negative(),
                }
            }
        }
        (ToleranceValue::NaN, _) | (_, ToleranceValue::NaN) => ToleranceValue::NaN,
        _ => ToleranceValue::NonConst,
    }
}

fn classify_leaf(e: &Expr, interner: &Interner) -> ToleranceValue {
    let raw = match e {
        Expr::Int(s) | Expr::Float(s) | Expr::Rat(s) => interner.resolve(*s),
        Expr::Name(s) => {
            return match interner.resolve(*s) {
                Some("inf" | "infinity" | "Infinity") => {
                    ToleranceValue::Infinite { negative: false }
                }
                Some("nan" | "NaN") => ToleranceValue::NaN,
                _ => ToleranceValue::NonConst,
            };
        }
        _ => None,
    };
    raw.and_then(parse_decimal_exact)
        .unwrap_or(ToleranceValue::NonConst)
}

/// Exactly parses a decimal numeric lexeme (`1e-4`, `2.5E3f32`, `0.125r`, `0x10`).
fn parse_decimal_exact(raw: &str) -> Option<ToleranceValue> {
    let clean = raw.replace('_', "");
    if clean.starts_with("0x") || clean.starts_with("0o") || clean.starts_with("0b") {
        return parse_int_lexeme(&clean, false).map(|i| ToleranceValue::Finite(Rat::from_int(i)));
    }
    let body = ["bf16", "f64", "f32", "f16", "r"]
        .iter()
        .find_map(|s| clean.strip_suffix(s))
        .unwrap_or(&clean);
    let (mant, exp) = match body.find(['e', 'E']) {
        Some(i) => (&body[..i], body[i + 1..].parse::<i64>().ok()?),
        None => (body, 0),
    };
    let m = parse_rat_lit(mant)?;
    if m.is_zero() {
        return Some(ToleranceValue::Finite(Rat::zero()));
    }
    if exp.unsigned_abs() > MAX_DECIMAL_EXP.unsigned_abs() {
        return Some(if exp > 0 {
            ToleranceValue::Infinite {
                negative: m.is_negative(),
            }
        } else {
            ToleranceValue::Underflow {
                negative: m.is_negative(),
            }
        });
    }
    let scale = pow10_rat(exp.unsigned_abs());
    let v = if exp >= 0 {
        m.mul(&scale)
    } else {
        m.div(&scale).ok()?
    };
    if exceeds_f64_max(&v) {
        return Some(ToleranceValue::Infinite {
            negative: v.is_negative(),
        });
    }
    Some(ToleranceValue::Finite(v))
}

fn pow10_rat(mut exp: u64) -> Rat {
    let mut base = Rat::from_int(Int::from(10));
    let mut acc = Rat::one();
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
