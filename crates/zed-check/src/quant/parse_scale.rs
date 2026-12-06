//! Surface AST scale and rounding argument parsers for `Quant(...)`
//! (`design/04-05 §6`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Type as AstType, TypeArg, TypeId as AstTypeId};
use zed_types::quant::{QuantRounding, QuantScale, ScaleCarrier, StochasticSeed, ZeroPointMode};

use super::E_QUANT_INVALID_SPEC;
use super::guard::check_stochastic_rounding_seed;
use super::parse_ty::{parse_type_u16, parse_type_u32};

pub(super) fn parse_quant_scale_ty(
    ast: &AstArena,
    interner: &Interner,
    tid: AstTypeId,
    span: Span,
) -> Result<QuantScale, Box<DiagDoc>> {
    match ast.ty(tid) {
        Some(AstType::Atom(sym)) if interner.resolve(*sym) == Some("none") => Ok(QuantScale::None),
        Some(AstType::AtomApply { name, args }) => match interner.resolve(*name) {
            Some("perTensor") => parse_per_tensor_scale(ast, interner, args, span),
            Some("perChannel") => parse_per_channel_scale(ast, interner, args, span),
            Some("group") => parse_group_scale(ast, interner, args, span),
            Some("mx") => parse_mx_scale(ast, interner, args, span),
            Some("nvfp4") => parse_nvfp4_scale(ast, interner, args, span),
            other => Err(Box::new(DiagDoc::error(
                E_QUANT_INVALID_SPEC,
                span,
                format!(
                    "unknown `Quant` scale descriptor `#{}`",
                    other.unwrap_or("?")
                ),
            ))),
        },
        _ => Err(Box::new(DiagDoc::error(
            E_QUANT_INVALID_SPEC,
            span,
            "`Quant` `scale:` must be `#none`, `#perTensor(...)`, `#perChannel(...)`, `#group(...)`, `#mx(...)`, or `#nvfp4(...)`",
        ))),
    }
}

pub(super) fn parse_quant_rounding_ty(
    ast: &AstArena,
    interner: &Interner,
    tid: AstTypeId,
    span: Span,
) -> Result<QuantRounding, Box<DiagDoc>> {
    match ast.ty(tid) {
        Some(AstType::Atom(sym)) => match interner.resolve(*sym) {
            Some("nearestEven") => Ok(QuantRounding::NearestEven),
            Some("nearestAway") => Ok(QuantRounding::NearestAway),
            Some("toZero") => Ok(QuantRounding::ToZero),
            Some("stochastic") => {
                check_stochastic_rounding_seed(false, span)?;
                Ok(QuantRounding::NearestEven)
            }
            other => Err(Box::new(DiagDoc::error(
                E_QUANT_INVALID_SPEC,
                span,
                format!("unknown rounding atom `#{}`", other.unwrap_or("?")),
            ))),
        },
        Some(AstType::AtomApply { name, args })
            if interner.resolve(*name) == Some("stochastic") =>
        {
            parse_stochastic_rounding_args(ast, interner, args, span)
        }
        _ => Err(Box::new(DiagDoc::error(
            E_QUANT_INVALID_SPEC,
            span,
            "invalid `Quant` `rounding:` descriptor",
        ))),
    }
}

fn parse_stochastic_rounding_args(
    ast: &AstArena,
    interner: &Interner,
    args: &[TypeArg],
    span: Span,
) -> Result<QuantRounding, Box<DiagDoc>> {
    let mut seed_ty: Option<AstTypeId> = None;
    for (idx, a) in args.iter().enumerate() {
        match a.name.and_then(|s| interner.resolve(s)) {
            Some("seed") => seed_ty = Some(a.ty),
            None if idx == 0 => seed_ty = Some(a.ty),
            other => return Err(err_unknown_arg("#stochastic", other, idx, span)),
        }
    }
    let Some(stid) = seed_ty else {
        check_stochastic_rounding_seed(false, span)?;
        return Ok(QuantRounding::NearestEven);
    };
    let seed = match ast.ty(stid) {
        Some(AstType::LitInt { neg: false, text }) => {
            let v = interner
                .resolve(*text)
                .and_then(|s| s.replace('_', "").parse::<u64>().ok())
                .ok_or_else(|| {
                    Box::new(DiagDoc::error(
                        E_QUANT_INVALID_SPEC,
                        span,
                        "invalid stochastic seed literal",
                    ))
                })?;
            StochasticSeed::Const(v)
        }
        Some(AstType::Name(path)) if path.len() == 1 => StochasticSeed::Dynamic(path[0]),
        _ => {
            return Err(Box::new(DiagDoc::error(
                E_QUANT_INVALID_SPEC,
                span,
                "`#stochastic(seed:)` expects a `u64` constant or seed parameter",
            )));
        }
    };
    Ok(QuantRounding::Stochastic { seed })
}

fn parse_per_tensor_scale(
    ast: &AstArena,
    interner: &Interner,
    args: &[TypeArg],
    span: Span,
) -> Result<QuantScale, Box<DiagDoc>> {
    let mut scale_type = None;
    let mut zp = ZeroPointMode::Symmetric;
    for (idx, a) in args.iter().enumerate() {
        match a.name.and_then(|s| interner.resolve(s)) {
            Some("type" | "dtype" | "scaleType" | "ty") => {
                scale_type = Some(parse_scale_carrier(ast, interner, a.ty, span)?);
            }
            Some("zeroPoint") => zp = parse_zp(ast, interner, a.ty, span)?,
            None if idx == 0 => {
                scale_type = Some(parse_scale_carrier(ast, interner, a.ty, span)?);
            }
            None if idx == 1 => zp = parse_zp(ast, interner, a.ty, span)?,
            other => return Err(err_unknown_arg("#perTensor", other, idx, span)),
        }
    }
    let st = scale_type.ok_or_else(|| {
        Box::new(DiagDoc::error(
            E_QUANT_INVALID_SPEC,
            span,
            "`#perTensor` requires a scale carrier type",
        ))
    })?;
    Ok(QuantScale::PerTensor {
        scale_type: st,
        zero_point: zp,
    })
}

fn parse_per_channel_scale(
    ast: &AstArena,
    interner: &Interner,
    args: &[TypeArg],
    span: Span,
) -> Result<QuantScale, Box<DiagDoc>> {
    let mut axis = 0u16;
    let mut scale_type = None;
    let mut zp = ZeroPointMode::Symmetric;
    for (idx, a) in args.iter().enumerate() {
        match a.name.and_then(|s| interner.resolve(s)) {
            Some("axis") => axis = parse_type_u16(ast, interner, a.ty, span)?,
            Some("type" | "dtype" | "scaleType" | "ty") => {
                scale_type = Some(parse_scale_carrier(ast, interner, a.ty, span)?);
            }
            Some("zeroPoint") => zp = parse_zp(ast, interner, a.ty, span)?,
            None if idx == 0 => axis = parse_type_u16(ast, interner, a.ty, span)?,
            None if idx == 1 => {
                scale_type = Some(parse_scale_carrier(ast, interner, a.ty, span)?);
            }
            None if idx == 2 => zp = parse_zp(ast, interner, a.ty, span)?,
            other => return Err(err_unknown_arg("#perChannel", other, idx, span)),
        }
    }
    let st = scale_type.ok_or_else(|| {
        Box::new(DiagDoc::error(
            E_QUANT_INVALID_SPEC,
            span,
            "`#perChannel` requires a scale carrier type",
        ))
    })?;
    Ok(QuantScale::PerChannel {
        axis,
        scale_type: st,
        zero_point: zp,
    })
}

fn parse_group_scale(
    ast: &AstArena,
    interner: &Interner,
    args: &[TypeArg],
    span: Span,
) -> Result<QuantScale, Box<DiagDoc>> {
    let mut size = 0u32;
    let mut scale_type = None;
    let mut zp = ZeroPointMode::Symmetric;
    for (idx, a) in args.iter().enumerate() {
        match a.name.and_then(|s| interner.resolve(s)) {
            Some("size") => size = parse_type_u32(ast, interner, a.ty, span)?,
            Some("type" | "dtype" | "scaleType" | "ty") => {
                scale_type = Some(parse_scale_carrier(ast, interner, a.ty, span)?);
            }
            Some("zeroPoint") => zp = parse_zp(ast, interner, a.ty, span)?,
            None if idx == 0 => size = parse_type_u32(ast, interner, a.ty, span)?,
            None if idx == 1 => {
                scale_type = Some(parse_scale_carrier(ast, interner, a.ty, span)?);
            }
            None if idx == 2 => zp = parse_zp(ast, interner, a.ty, span)?,
            other => return Err(err_unknown_arg("#group", other, idx, span)),
        }
    }
    let st = scale_type.ok_or_else(|| {
        Box::new(DiagDoc::error(
            E_QUANT_INVALID_SPEC,
            span,
            "`#group` requires a scale carrier type",
        ))
    })?;
    Ok(QuantScale::Group {
        size,
        scale_type: st,
        zero_point: zp,
    })
}

fn parse_mx_scale(
    ast: &AstArena,
    interner: &Interner,
    args: &[TypeArg],
    span: Span,
) -> Result<QuantScale, Box<DiagDoc>> {
    let mut block = 0u32;
    let mut scale_type = ScaleCarrier::E8M0;
    for (idx, a) in args.iter().enumerate() {
        match a.name.and_then(|s| interner.resolve(s)) {
            Some("block") => block = parse_type_u32(ast, interner, a.ty, span)?,
            Some("type" | "dtype" | "scaleType" | "ty") => {
                scale_type = parse_scale_carrier(ast, interner, a.ty, span)?;
            }
            None if idx == 0 => block = parse_type_u32(ast, interner, a.ty, span)?,
            None if idx == 1 => scale_type = parse_scale_carrier(ast, interner, a.ty, span)?,
            other => return Err(err_unknown_arg("#mx", other, idx, span)),
        }
    }
    Ok(QuantScale::Mx {
        block_size: block,
        scale_type,
    })
}

fn parse_nvfp4_scale(
    ast: &AstArena,
    interner: &Interner,
    args: &[TypeArg],
    span: Span,
) -> Result<QuantScale, Box<DiagDoc>> {
    let mut block = 0u32;
    let mut scale_type = ScaleCarrier::Fp8E4M3;
    let mut outer_type = ScaleCarrier::F32;
    for (idx, a) in args.iter().enumerate() {
        match a.name.and_then(|s| interner.resolve(s)) {
            Some("block") => block = parse_type_u32(ast, interner, a.ty, span)?,
            Some("type" | "dtype" | "scaleType" | "ty") => {
                scale_type = parse_scale_carrier(ast, interner, a.ty, span)?;
            }
            Some("outer") => outer_type = parse_scale_carrier(ast, interner, a.ty, span)?,
            None if idx == 0 => block = parse_type_u32(ast, interner, a.ty, span)?,
            None if idx == 1 => scale_type = parse_scale_carrier(ast, interner, a.ty, span)?,
            None if idx == 2 => outer_type = parse_scale_carrier(ast, interner, a.ty, span)?,
            other => return Err(err_unknown_arg("#nvfp4", other, idx, span)),
        }
    }
    Ok(QuantScale::NvFp4 {
        block_size: block,
        scale_type,
        outer_type,
    })
}

fn err_unknown_arg(kind: &str, name: Option<&str>, idx: usize, span: Span) -> Box<DiagDoc> {
    let msg = match name {
        Some(n) => format!("unknown `{kind}` parameter `{n}`"),
        None => format!("unexpected extra positional argument #{idx} in `{kind}`"),
    };
    Box::new(DiagDoc::error(E_QUANT_INVALID_SPEC, span, msg))
}

fn parse_scale_carrier(
    ast: &AstArena,
    interner: &Interner,
    tid: AstTypeId,
    span: Span,
) -> Result<ScaleCarrier, Box<DiagDoc>> {
    let raw = match ast.ty(tid) {
        Some(AstType::Name(path)) if path.len() == 1 => interner.resolve(path[0]).unwrap_or(""),
        Some(AstType::Atom(sym)) => interner.resolve(*sym).unwrap_or(""),
        _ => "",
    };
    ScaleCarrier::parse(raw).ok_or_else(|| {
        Box::new(DiagDoc::error(
            E_QUANT_INVALID_SPEC,
            span,
            format!("invalid quantization scale carrier `{raw}`"),
        ))
    })
}

fn parse_zp(
    ast: &AstArena,
    interner: &Interner,
    tid: AstTypeId,
    span: Span,
) -> Result<ZeroPointMode, Box<DiagDoc>> {
    if let Some(AstType::Atom(sym)) = ast.ty(tid) {
        match interner.resolve(*sym) {
            Some("symmetric") => return Ok(ZeroPointMode::Symmetric),
            Some("asymmetric") => return Ok(ZeroPointMode::Asymmetric),
            _ => {}
        }
    }
    Err(Box::new(DiagDoc::error(
        E_QUANT_INVALID_SPEC,
        span,
        "`zeroPoint:` must be `#symmetric` or `#asymmetric`",
    )))
}
