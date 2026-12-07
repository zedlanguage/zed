//! Expression-position parser for inline `Quant(elem:, scale:, rounding:)` specs
//! passed to `quantize(to: Quant(...))` (`design/04-05 §6`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};
use zed_types::quant::{
    QuantElem, QuantRounding, QuantScale, QuantSpec, ScaleCarrier, StochasticSeed, ZeroPointMode,
};

use super::E_QUANT_INVALID_SPEC;
use super::guard::{diag_stochastic_seed_required, quant_type_error_to_diag};

#[derive(Clone, Copy, PartialEq, Eq)]
enum AffineScaleKind {
    PerTensor,
    PerChannel,
    Group,
}

/// Parses an inline `Quant(elem:, scale:, rounding:)` call-expression argument list
/// into a validated [`QuantSpec`], emitting structured diagnostics on malformed specs.
pub(super) fn parse_quant_spec_expr(
    ast: &AstArena,
    interner: &Interner,
    args: &[CallArg],
    span: Span,
) -> Result<QuantSpec, Box<DiagDoc>> {
    let mut elem: Option<QuantElem> = None;
    let mut scale = QuantScale::None;
    let mut rounding = QuantRounding::NearestEven;
    for (idx, arg) in args.iter().enumerate() {
        let lbl = arg.label.and_then(|s| interner.resolve(s));
        let val = req_val(arg)?;
        match (lbl, idx) {
            (Some("elem"), _) | (None, 0) => {
                elem = Some(parse_elem_expr(ast, interner, val, arg.span)?);
            }
            (Some("scale"), _) | (None, 1) => {
                scale = parse_scale_expr(ast, interner, val, arg.span)?;
            }
            (Some("rounding"), _) | (None, 2) => {
                rounding = parse_rounding_expr(ast, interner, val, arg.span)?;
            }
            (other, _) => return Err(err_unknown_arg("Quant", other, idx, arg.span)),
        }
    }
    let Some(e) = elem else {
        return Err(invalid_spec(
            span,
            "`Quant(...)` requires an explicit `elem:` carrier atom",
        ));
    };
    QuantSpec::new(e, scale, rounding).map_err(|err| Box::new(quant_type_error_to_diag(&err, span)))
}

fn parse_elem_expr(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    span: Span,
) -> Result<QuantElem, Box<DiagDoc>> {
    let Some(Expr::Atom(sym)) = ast.expr(eid) else {
        return Err(invalid_spec(
            span,
            "`Quant` `elem:` must be a carrier atom such as `#fp4_e2m1` or `#i8`",
        ));
    };
    let name = interner.resolve(*sym).unwrap_or("");
    QuantElem::parse(name).map_err(|e| Box::new(quant_type_error_to_diag(&e, span)))
}

fn parse_scale_expr(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    span: Span,
) -> Result<QuantScale, Box<DiagDoc>> {
    match ast.expr(eid) {
        Some(Expr::Atom(sym)) if interner.resolve(*sym) == Some("none") => Ok(QuantScale::None),
        Some(Expr::Call { callee, args }) => {
            let Some(Expr::Atom(sym)) = ast.expr(*callee) else {
                return Err(invalid_scale_diag(span));
            };
            match interner.resolve(*sym) {
                Some("perTensor") => {
                    parse_affine_scale_expr(AffineScaleKind::PerTensor, ast, interner, args, span)
                }
                Some("perChannel") => {
                    parse_affine_scale_expr(AffineScaleKind::PerChannel, ast, interner, args, span)
                }
                Some("group") => {
                    parse_affine_scale_expr(AffineScaleKind::Group, ast, interner, args, span)
                }
                Some("mx") => parse_block_scale_expr(false, ast, interner, args),
                Some("nvfp4") => parse_block_scale_expr(true, ast, interner, args),
                other => Err(invalid_spec(
                    span,
                    format!(
                        "unknown `Quant` scale descriptor `#{}`",
                        other.unwrap_or("?")
                    ),
                )),
            }
        }
        _ => Err(invalid_scale_diag(span)),
    }
}

fn parse_affine_scale_expr(
    kind: AffineScaleKind,
    ast: &AstArena,
    interner: &Interner,
    args: &[CallArg],
    span: Span,
) -> Result<QuantScale, Box<DiagDoc>> {
    let tag = match kind {
        AffineScaleKind::PerTensor => "#perTensor",
        AffineScaleKind::PerChannel => "#perChannel",
        AffineScaleKind::Group => "#group",
    };
    let offset = usize::from(kind != AffineScaleKind::PerTensor);
    let mut lead = 0u32;
    let mut scale_type: Option<ScaleCarrier> = None;
    let mut zp = ZeroPointMode::Symmetric;
    for (idx, a) in args.iter().enumerate() {
        let lbl = a.label.and_then(|s| interner.resolve(s));
        let val = req_val(a)?;
        match (lbl, idx) {
            (Some("axis"), _) | (None, 0) if kind == AffineScaleKind::PerChannel => {
                lead = u32::from(parse_expr_u16(ast, interner, val, a.span)?);
            }
            (Some("size"), _) | (None, 0) if kind == AffineScaleKind::Group => {
                lead = parse_expr_u32(ast, interner, val, a.span)?;
            }
            (Some("type" | "dtype" | "scaleType" | "ty"), _) | (None, _)
                if lbl.is_some() || idx == offset =>
            {
                scale_type = Some(parse_scale_carrier_expr(ast, interner, val, a.span)?);
            }
            (Some("zeroPoint"), _) | (None, _) if lbl.is_some() || idx == offset + 1 => {
                zp = parse_zp_expr(ast, interner, val, a.span)?;
            }
            (other, _) => return Err(err_unknown_arg(tag, other, idx, a.span)),
        }
    }
    let Some(st) = scale_type else {
        return Err(invalid_spec(
            span,
            format!("`{tag}` requires a scale carrier type"),
        ));
    };
    Ok(match kind {
        AffineScaleKind::PerTensor => QuantScale::PerTensor {
            scale_type: st,
            zero_point: zp,
        },
        AffineScaleKind::PerChannel => QuantScale::PerChannel {
            axis: lead as u16,
            scale_type: st,
            zero_point: zp,
        },
        AffineScaleKind::Group => QuantScale::Group {
            size: lead,
            scale_type: st,
            zero_point: zp,
        },
    })
}

fn parse_block_scale_expr(
    is_nvfp4: bool,
    ast: &AstArena,
    interner: &Interner,
    args: &[CallArg],
) -> Result<QuantScale, Box<DiagDoc>> {
    let tag = if is_nvfp4 { "#nvfp4" } else { "#mx" };
    let mut block = 0u32;
    let mut scale_type = if is_nvfp4 {
        ScaleCarrier::Fp8E4M3
    } else {
        ScaleCarrier::E8M0
    };
    let mut outer_type = ScaleCarrier::F32;
    for (idx, a) in args.iter().enumerate() {
        let lbl = a.label.and_then(|s| interner.resolve(s));
        let val = req_val(a)?;
        match (lbl, idx) {
            (Some("block"), _) | (None, 0) => {
                block = parse_expr_u32(ast, interner, val, a.span)?;
            }
            (Some("type" | "dtype" | "scaleType" | "ty"), _) | (None, 1) => {
                scale_type = parse_scale_carrier_expr(ast, interner, val, a.span)?;
            }
            (Some("outer"), _) | (None, 2) if is_nvfp4 => {
                outer_type = parse_scale_carrier_expr(ast, interner, val, a.span)?;
            }
            (other, _) => return Err(err_unknown_arg(tag, other, idx, a.span)),
        }
    }
    if is_nvfp4 {
        Ok(QuantScale::NvFp4 {
            block_size: block,
            scale_type,
            outer_type,
        })
    } else {
        Ok(QuantScale::Mx {
            block_size: block,
            scale_type,
        })
    }
}

fn parse_rounding_expr(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    span: Span,
) -> Result<QuantRounding, Box<DiagDoc>> {
    match ast.expr(eid) {
        Some(Expr::Atom(sym)) => match interner.resolve(*sym) {
            Some("nearestEven") => Ok(QuantRounding::NearestEven),
            Some("nearestAway") => Ok(QuantRounding::NearestAway),
            Some("toZero") => Ok(QuantRounding::ToZero),
            Some("stochastic") => Err(diag_stochastic_seed_required(span)),
            other => Err(invalid_spec(
                span,
                format!("unknown rounding atom `#{}`", other.unwrap_or("?")),
            )),
        },
        Some(Expr::Call { callee, args }) if matches!(ast.expr(*callee), Some(Expr::Atom(s)) if interner.resolve(*s) == Some("stochastic")) => {
            parse_stochastic_rounding_expr(ast, interner, args, span)
        }
        _ => Err(invalid_spec(span, "invalid `Quant` `rounding:` descriptor")),
    }
}

fn parse_stochastic_rounding_expr(
    ast: &AstArena,
    interner: &Interner,
    args: &[CallArg],
    span: Span,
) -> Result<QuantRounding, Box<DiagDoc>> {
    let mut seed: Option<StochasticSeed> = None;
    for (idx, a) in args.iter().enumerate() {
        let lbl = a.label.and_then(|s| interner.resolve(s).map(|n| (s, n)));
        match (lbl, a.value) {
            (Some((_, "seed")), Some(veid)) | (None, Some(veid)) if lbl.is_some() || idx == 0 => {
                seed = Some(parse_seed_val(ast, interner, veid, a.span)?);
            }
            (Some((lsym, "seed")), None) => {
                seed = Some(StochasticSeed::Dynamic(lsym));
            }
            (other, _) => {
                return Err(err_unknown_arg(
                    "#stochastic",
                    other.map(|(_, n)| n),
                    idx,
                    a.span,
                ));
            }
        }
    }
    let Some(s) = seed else {
        return Err(diag_stochastic_seed_required(span));
    };
    Ok(QuantRounding::Stochastic { seed: s })
}

fn parse_seed_val(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    span: Span,
) -> Result<StochasticSeed, Box<DiagDoc>> {
    match ast.expr(eid) {
        Some(Expr::Int(text)) => interner
            .resolve(*text)
            .and_then(|s| s.replace('_', "").parse::<u64>().ok())
            .map(StochasticSeed::Const)
            .ok_or_else(|| invalid_spec(span, "invalid stochastic seed literal")),
        Some(Expr::Name(sym)) => Ok(StochasticSeed::Dynamic(*sym)),
        _ => Err(invalid_spec(
            span,
            "`#stochastic(seed:)` expects a `u64` constant or seed parameter",
        )),
    }
}

fn req_val(arg: &CallArg) -> Result<ExprId, Box<DiagDoc>> {
    arg.value.ok_or_else(|| {
        invalid_spec(
            arg.span,
            "missing value for inline `Quant(...)` specification argument",
        )
    })
}

fn parse_expr_u16(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    span: Span,
) -> Result<u16, Box<DiagDoc>> {
    let v = parse_expr_u32(ast, interner, eid, span)?;
    u16::try_from(v)
        .map_err(|_| invalid_spec(span, format!("integer argument `{v}` overflows `u16`")))
}

fn parse_expr_u32(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    span: Span,
) -> Result<u32, Box<DiagDoc>> {
    if let Some(Expr::Int(text)) = ast.expr(eid)
        && let Some(raw) = interner.resolve(*text)
        && let Ok(v) = raw.replace('_', "").parse::<u32>()
    {
        return Ok(v);
    }
    Err(invalid_spec(span, "expected non-negative integer literal"))
}

fn parse_scale_carrier_expr(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    span: Span,
) -> Result<ScaleCarrier, Box<DiagDoc>> {
    let raw = match ast.expr(eid) {
        Some(Expr::Name(sym) | Expr::Atom(sym)) => interner.resolve(*sym).unwrap_or(""),
        _ => "",
    };
    ScaleCarrier::parse(raw)
        .ok_or_else(|| invalid_spec(span, format!("invalid quantization scale carrier `{raw}`")))
}

fn parse_zp_expr(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    span: Span,
) -> Result<ZeroPointMode, Box<DiagDoc>> {
    if let Some(Expr::Atom(sym)) = ast.expr(eid) {
        match interner.resolve(*sym) {
            Some("symmetric") => return Ok(ZeroPointMode::Symmetric),
            Some("asymmetric") => return Ok(ZeroPointMode::Asymmetric),
            _ => {}
        }
    }
    Err(invalid_spec(
        span,
        "`zeroPoint:` must be `#symmetric` or `#asymmetric`",
    ))
}

fn invalid_scale_diag(span: Span) -> Box<DiagDoc> {
    invalid_spec(
        span,
        "`Quant` `scale:` must be `#none`, `#perTensor(...)`, `#perChannel(...)`, `#group(...)`, `#mx(...)`, or `#nvfp4(...)`",
    )
}

fn invalid_spec(span: Span, msg: impl Into<String>) -> Box<DiagDoc> {
    Box::new(DiagDoc::error(E_QUANT_INVALID_SPEC, span, msg.into()))
}

fn err_unknown_arg(kind: &str, name: Option<&str>, idx: usize, span: Span) -> Box<DiagDoc> {
    let msg = match name {
        Some(n) => format!("unknown `{kind}` parameter `{n}`"),
        None => format!("unexpected extra positional argument #{idx} in `{kind}`"),
    };
    invalid_spec(span, msg)
}
