//! Real-vs-complex elementary function separation (`sqrt`/`exp`/`log`/`pow` vs
//! C99 `csqrt`/`cexp`/`clog`/`cpow`, `log1p`/`expm1`/`hypot`, `design/04-05 §8.1`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption};
use zed_domains::units::Unit;
use zed_domains::{Bound, Interval};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;

use crate::unit_check::UnitCheckEnv;

use super::laws::embed_same_carrier;
use super::model::{AlgebraType, DivisionAlgebraKind};
use super::ops::{fmt_opt_unit, normalize_algebra_unit, unit_mismatch_diag};
use super::{E_ALG_INVALID_OP, E_ALG_REAL_DOMAIN_NO_COMPLEX, E_ALG_UNIT_MISMATCH};

/// Real-valued and C99 principal-branch complex elementary functions (`§8.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ElementaryFn {
    /// Real `sqrt(x)` (never silently returns `complex`).
    Sqrt,
    /// Real `exp(x)`.
    Exp,
    /// Real `log(x)`.
    Log,
    /// Real `pow(x, y)`.
    Pow,
    /// Real `sin(x)`.
    Sin,
    /// Real `cos(x)`.
    Cos,
    /// Real `tan(x)`.
    Tan,
    /// Real `asin(x)`.
    Asin,
    /// Real `acos(x)`.
    Acos,
    /// Real `atan(x)`.
    Atan,
    /// Cancellation-safe `log1p(x) = ln(1 + x)`.
    Log1p,
    /// Cancellation-safe `expm1(x) = exp(x) - 1`.
    Expm1,
    /// Overflow/underflow-safe `hypot(x, y) = sqrt(x^2 + y^2)`.
    Hypot,
    /// C99 principal-branch complex `csqrt(z) -> complex(T)`.
    Csqrt,
    /// C99 complex exponential `cexp(z) -> complex(T)`.
    Cexp,
    /// C99 principal-branch complex logarithm `clog(z) -> complex(T)`.
    Clog,
    /// C99 principal-branch complex power `cpow(z, w) -> complex(T)`.
    Cpow,
}

impl ElementaryFn {
    /// Parses a Zed function identifier into an [`ElementaryFn`].
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "sqrt" => Some(Self::Sqrt),
            "exp" => Some(Self::Exp),
            "log" => Some(Self::Log),
            "pow" => Some(Self::Pow),
            "sin" => Some(Self::Sin),
            "cos" => Some(Self::Cos),
            "tan" => Some(Self::Tan),
            "asin" => Some(Self::Asin),
            "acos" => Some(Self::Acos),
            "atan" => Some(Self::Atan),
            "log1p" => Some(Self::Log1p),
            "expm1" => Some(Self::Expm1),
            "hypot" => Some(Self::Hypot),
            "csqrt" => Some(Self::Csqrt),
            "cexp" => Some(Self::Cexp),
            "clog" => Some(Self::Clog),
            "cpow" => Some(Self::Cpow),
            _ => None,
        }
    }

    /// Returns `true` for the four C99 complex elementary functions (`csqrt`, `cexp`, `clog`, `cpow`).
    #[must_use]
    pub const fn is_complex_c99(self) -> bool {
        matches!(self, Self::Csqrt | Self::Cexp | Self::Clog | Self::Cpow)
    }

    /// Returns the expected argument count (`1` or `2`).
    #[must_use]
    pub const fn arity(self) -> usize {
        match self {
            Self::Pow | Self::Hypot | Self::Cpow => 2,
            _ => 1,
        }
    }

    /// Canonical Zed surface name.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Sqrt => "sqrt",
            Self::Exp => "exp",
            Self::Log => "log",
            Self::Pow => "pow",
            Self::Sin => "sin",
            Self::Cos => "cos",
            Self::Tan => "tan",
            Self::Asin => "asin",
            Self::Acos => "acos",
            Self::Atan => "atan",
            Self::Log1p => "log1p",
            Self::Expm1 => "expm1",
            Self::Hypot => "hypot",
            Self::Csqrt => "csqrt",
            Self::Cexp => "cexp",
            Self::Clog => "clog",
            Self::Cpow => "cpow",
        }
    }

    /// Corresponding C99 complex variant name when one exists.
    #[must_use]
    pub const fn complex_counterpart(self) -> Option<&'static str> {
        match self {
            Self::Sqrt => Some("csqrt"),
            Self::Exp => Some("cexp"),
            Self::Log => Some("clog"),
            Self::Pow => Some("cpow"),
            _ => None,
        }
    }
}

/// Verified outcome of an elementary function call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElementaryCallResult {
    /// Resulting algebra type (real elementary calls **never** promote to `complex`).
    pub ty: AlgebraType,
    /// `true` when static real input bounds can cross an out-of-domain branch (`NaN` / `#NaN`).
    pub may_yield_nan: bool,
}

/// Checks a real-valued or C99 complex elementary function call (`design/04-05 §8.1`).
///
/// Real-valued functions **never** silently promote to `complex`; complex inputs
/// are statically rejected with C99 repairs (`csqrt`, `cexp`, `clog`, `cpow`).
pub fn check_elementary_call(
    func: ElementaryFn,
    args: &[AlgebraType],
    arg_intervals: &[Option<Interval>],
    env: &UnitCheckEnv,
    interner: &Interner,
    span: Span,
) -> Result<ElementaryCallResult, Box<DiagDoc>> {
    if args.len() != func.arity() {
        return Err(Box::new(DiagDoc::error(
            E_ALG_INVALID_OP,
            span,
            format!(
                "`{}` expects {} argument(s), found {}",
                func.name(),
                func.arity(),
                args.len(),
            ),
        )));
    }
    if func.is_complex_c99() {
        return check_c99_complex_call(func, args, env, interner, span);
    }
    validate_real_elem_args(func, args, span)?;
    let carrier = if args.len() == 2 {
        embed_same_carrier(&args[0], &args[1], span)?.1
    } else {
        args[0].carrier
    };
    let u0 = normalize_algebra_unit(args[0].unit.as_ref(), env, interner, span)?;
    let out_unit = check_real_elem_unit(func, u0.as_ref(), args.get(1), env, interner, span)?;
    Ok(ElementaryCallResult {
        ty: AlgebraType {
            kind: DivisionAlgebraKind::Real,
            carrier,
            unit: out_unit,
        },
        may_yield_nan: real_elem_may_nan(func, arg_intervals),
    })
}

fn validate_real_elem_args(
    func: ElementaryFn,
    args: &[AlgebraType],
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    for arg in args {
        if arg.kind != DivisionAlgebraKind::Real {
            let mut diag = DiagDoc::error(
                E_ALG_REAL_DOMAIN_NO_COMPLEX,
                span,
                format!(
                    "real elementary function `{}` cannot take `{}` argument and never silently \
                        promotes to `complex`",
                    func.name(),
                    arg.kind.display_name(),
                ),
            );
            if let Some(alt) = func.complex_counterpart() {
                diag = diag.with_repair(RepairOption::single(
                    span,
                    alt,
                    format!("use C99 complex `{alt}`"),
                ));
            }
            return Err(Box::new(diag));
        }
        if !arg.carrier.is_float() {
            return Err(Box::new(DiagDoc::error(
                E_ALG_INVALID_OP,
                span,
                format!(
                    "`{}` requires a floating-point carrier, found `{}`",
                    func.name(),
                    arg.carrier.display_name(),
                ),
            )));
        }
    }
    Ok(())
}

fn check_c99_complex_call(
    func: ElementaryFn,
    args: &[AlgebraType],
    env: &UnitCheckEnv,
    interner: &Interner,
    span: Span,
) -> Result<ElementaryCallResult, Box<DiagDoc>> {
    for arg in args {
        if !arg.carrier.is_float() {
            return Err(Box::new(DiagDoc::error(
                E_ALG_INVALID_OP,
                span,
                format!(
                    "C99 complex `{}` requires a float carrier, found `{}`",
                    func.name(),
                    arg.carrier.display_name(),
                ),
            )));
        }
        if matches!(
            arg.kind,
            DivisionAlgebraKind::Quat | DivisionAlgebraKind::Oct
        ) {
            return Err(Box::new(DiagDoc::error(
                E_ALG_INVALID_OP,
                span,
                format!(
                    "C99 complex `{}` is defined on `real`/`complex`, not `{}`",
                    func.name(),
                    arg.kind.display_name(),
                ),
            )));
        }
    }
    let carrier = if args.len() == 2 {
        embed_same_carrier(&args[0], &args[1], span)?.1
    } else {
        args[0].carrier
    };
    let u0 = normalize_algebra_unit(args[0].unit.as_ref(), env, interner, span)?;
    let out_unit = if func == ElementaryFn::Csqrt {
        sqrt_opt_unit(u0.as_ref())
    } else {
        require_dimensionless(func.name(), u0.as_ref(), args.get(1), env, interner, span)?;
        None
    };
    Ok(ElementaryCallResult {
        ty: AlgebraType {
            kind: DivisionAlgebraKind::Complex,
            carrier,
            unit: out_unit,
        },
        may_yield_nan: false,
    })
}

fn check_real_elem_unit(
    func: ElementaryFn,
    u0: Option<&Unit>,
    arg1: Option<&AlgebraType>,
    env: &UnitCheckEnv,
    interner: &Interner,
    span: Span,
) -> Result<Option<Unit>, Box<DiagDoc>> {
    match func {
        ElementaryFn::Sqrt => Ok(sqrt_opt_unit(u0)),
        ElementaryFn::Hypot => {
            let u1 = arg1
                .map(|a| normalize_algebra_unit(a.unit.as_ref(), env, interner, span))
                .transpose()?
                .flatten();
            if u0 != u1.as_ref() {
                return Err(unit_mismatch_diag(
                    "hypot",
                    u0,
                    u1.as_ref(),
                    env,
                    interner,
                    span,
                ));
            }
            Ok(u0.cloned())
        }
        ElementaryFn::Sin | ElementaryFn::Cos | ElementaryFn::Tan => {
            check_trig_input_unit(func.name(), u0, env, interner, span)?;
            Ok(None)
        }
        ElementaryFn::Asin | ElementaryFn::Acos | ElementaryFn::Atan => {
            require_dimensionless(func.name(), u0, None, env, interner, span)?;
            Ok(env
                .registry()
                .op_context()
                .rad_axis
                .map(|rad| Unit::axis(rad, None)))
        }
        _ => {
            require_dimensionless(func.name(), u0, arg1, env, interner, span)?;
            Ok(None)
        }
    }
}

fn check_trig_input_unit(
    name: &str,
    u0: Option<&Unit>,
    env: &UnitCheckEnv,
    interner: &Interner,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let Some(u) = u0 else {
        return Ok(());
    };
    let is_plain_rad = u.kind.is_none()
        && env
            .registry()
            .op_context()
            .rad_axis
            .is_some_and(|rad| u.vec.as_single_axis() == Some((rad, &Rat::one())));
    if is_plain_rad {
        return Ok(());
    }
    Err(Box::new(DiagDoc::error(
        E_ALG_UNIT_MISMATCH,
        span,
        format!(
            "`{name}` requires dimensionless `1` or `rad` (no kind), found `{}`",
            fmt_opt_unit(Some(u), env, interner),
        ),
    )))
}

fn sqrt_opt_unit(u: Option<&Unit>) -> Option<Unit> {
    u.and_then(|unit| {
        let s = unit.vec.sqrt();
        (!s.is_one()).then(|| Unit::linear(s, None))
    })
}

fn require_dimensionless(
    name: &str,
    u0: Option<&Unit>,
    arg1: Option<&AlgebraType>,
    env: &UnitCheckEnv,
    interner: &Interner,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    if u0.is_some() {
        return Err(Box::new(DiagDoc::error(
            E_ALG_UNIT_MISMATCH,
            span,
            format!(
                "`{name}` requires dimensionless argument, found `{}`",
                fmt_opt_unit(u0, env, interner),
            ),
        )));
    }
    if let Some(a1) = arg1
        && normalize_algebra_unit(a1.unit.as_ref(), env, interner, span)?.is_some()
    {
        return Err(Box::new(DiagDoc::error(
            E_ALG_UNIT_MISMATCH,
            span,
            format!("`{name}` requires dimensionless second argument"),
        )));
    }
    Ok(())
}

fn real_elem_may_nan(func: ElementaryFn, ivs: &[Option<Interval>]) -> bool {
    let lo0 = ivs
        .first()
        .and_then(|opt| opt.as_ref())
        .and_then(|iv| match iv.lo() {
            Some(Bound::Finite(v)) => Some(v),
            _ => None,
        });
    let hi0 = ivs
        .first()
        .and_then(|opt| opt.as_ref())
        .and_then(|iv| match iv.hi() {
            Some(Bound::Finite(v)) => Some(v),
            _ => None,
        });
    match func {
        ElementaryFn::Sqrt | ElementaryFn::Pow => !lo0.is_some_and(|v| !v.is_negative()),
        ElementaryFn::Log => !lo0.is_some_and(|v| v.is_positive()),
        ElementaryFn::Log1p => !lo0.is_some_and(|v| *v > Int::from(-1)),
        ElementaryFn::Asin | ElementaryFn::Acos => {
            !(lo0.is_some_and(|v| *v >= Int::from(-1)) && hi0.is_some_and(|v| *v <= Int::one()))
        }
        _ => false,
    }
}
