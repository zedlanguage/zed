//! Surface AST type parser for `Fixed(m, n)`, `UFixed(m, n)`, `Quant(elem, scale, rounding)`,
//! and quantized tensor types `[QuantType]` (`design/04-05 §5–§6`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Type as AstType, TypeArg, TypeId as AstTypeId};
use zed_types::quant::{FixedSpec, QuantElem, QuantRounding, QuantScale, QuantSpec};

use super::E_QUANT_INVALID_SPEC;
use super::guard::quant_type_error_to_diag;
use super::parse_scale::{parse_quant_rounding_ty, parse_quant_scale_ty};

/// Parsed fixed-point or quantized carrier type from a surface AST type expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuantCarrierType {
    /// Fixed-point scalar (`Fixed(m, n)` / `UFixed(m, n)`).
    Fixed(FixedSpec),
    /// Scalar or elementwise quantized carrier (`Quant(...)`).
    Quant(QuantSpec),
    /// Quantized tensor/array carrier (`[Quant(...)]`).
    QuantTensor(QuantSpec),
}

/// Parses an AST type expression into [`QuantCarrierType`], resolving known type aliases.
///
/// Returns `Ok(None)` for ordinary non-`Fixed`/non-`Quant` types, `Ok(Some(_))` for valid
/// descriptors, and `Err(Box<DiagDoc>)` for malformed `Fixed`/`UFixed`/`Quant` types.
pub fn parse_ast_quant_or_fixed_type(
    ast: &AstArena,
    ty_id: AstTypeId,
    interner: &Interner,
    fixed_aliases: &FastHashMap<SymId, FixedSpec>,
    quant_aliases: &FastHashMap<SymId, QuantSpec>,
) -> Result<Option<QuantCarrierType>, Box<DiagDoc>> {
    let mut cur = ty_id;
    let mut wrapped_array = false;
    while let Some(AstType::Array(elem_ty)) = ast.ty(cur) {
        wrapped_array = true;
        cur = *elem_ty;
    }
    let span = ast.type_span(cur).unwrap_or_else(Span::synthetic);
    let inner = match ast.ty(cur) {
        Some(AstType::Name(path)) if path.len() == 1 => {
            if let Some(&fs) = fixed_aliases.get(&path[0]) {
                Some(QuantCarrierType::Fixed(fs))
            } else {
                quant_aliases
                    .get(&path[0])
                    .copied()
                    .map(QuantCarrierType::Quant)
            }
        }
        Some(AstType::Apply { path, args }) if path.len() == 1 => match interner.resolve(path[0]) {
            Some("Fixed") => Some(QuantCarrierType::Fixed(parse_fixed_args(
                ast, interner, args, true, span,
            )?)),
            Some("UFixed") => Some(QuantCarrierType::Fixed(parse_fixed_args(
                ast, interner, args, false, span,
            )?)),
            Some("Quant") => Some(QuantCarrierType::Quant(parse_quant_args(
                ast, interner, args, span,
            )?)),
            _ => None,
        },
        _ => None,
    };
    Ok(match (wrapped_array, inner) {
        (true, Some(QuantCarrierType::Quant(qs) | QuantCarrierType::QuantTensor(qs))) => {
            Some(QuantCarrierType::QuantTensor(qs))
        }
        (true, _) => None,
        (false, other) => other,
    })
}

fn parse_fixed_args(
    ast: &AstArena,
    interner: &Interner,
    args: &[TypeArg],
    signed: bool,
    span: Span,
) -> Result<FixedSpec, Box<DiagDoc>> {
    let mut int_bits: Option<u16> = None;
    let mut frac_bits: Option<u16> = None;
    for (idx, arg) in args.iter().enumerate() {
        let val = parse_type_u16(ast, interner, arg.ty, span)?;
        match arg.name.and_then(|s| interner.resolve(s)) {
            Some("intBits") => int_bits = Some(val),
            Some("fracBits") => frac_bits = Some(val),
            None if idx == 0 => int_bits = Some(val),
            None if idx == 1 => frac_bits = Some(val),
            Some(other) => {
                return Err(Box::new(DiagDoc::error(
                    E_QUANT_INVALID_SPEC,
                    span,
                    format!("unknown `Fixed` parameter `{other}`"),
                )));
            }
            None => {
                return Err(Box::new(DiagDoc::error(
                    E_QUANT_INVALID_SPEC,
                    span,
                    "`Fixed` accepts exactly two arguments `(intBits:, fracBits:)`",
                )));
            }
        }
    }
    let (Some(m), Some(n)) = (int_bits, frac_bits) else {
        return Err(Box::new(DiagDoc::error(
            E_QUANT_INVALID_SPEC,
            span,
            "`Fixed` requires both `intBits:` and `fracBits:` integer literals",
        )));
    };
    FixedSpec::new(m, n, signed).map_err(|e| Box::new(quant_type_error_to_diag(&e, span)))
}

fn parse_quant_args(
    ast: &AstArena,
    interner: &Interner,
    args: &[TypeArg],
    span: Span,
) -> Result<QuantSpec, Box<DiagDoc>> {
    let mut elem: Option<QuantElem> = None;
    let mut scale = QuantScale::None;
    let mut rounding = QuantRounding::NearestEven;
    for (idx, arg) in args.iter().enumerate() {
        match arg.name.and_then(|s| interner.resolve(s)) {
            Some("elem") => elem = Some(parse_quant_elem_ty(ast, interner, arg.ty, span)?),
            Some("scale") => scale = parse_quant_scale_ty(ast, interner, arg.ty, span)?,
            Some("rounding") => rounding = parse_quant_rounding_ty(ast, interner, arg.ty, span)?,
            None if idx == 0 => elem = Some(parse_quant_elem_ty(ast, interner, arg.ty, span)?),
            None if idx == 1 => scale = parse_quant_scale_ty(ast, interner, arg.ty, span)?,
            None if idx == 2 => rounding = parse_quant_rounding_ty(ast, interner, arg.ty, span)?,
            Some(other) => {
                return Err(Box::new(DiagDoc::error(
                    E_QUANT_INVALID_SPEC,
                    span,
                    format!("unknown `Quant` parameter `{other}`"),
                )));
            }
            None => {
                return Err(Box::new(DiagDoc::error(
                    E_QUANT_INVALID_SPEC,
                    span,
                    "`Quant` accepts at most `(elem:, scale:, rounding:)`",
                )));
            }
        }
    }
    let Some(e) = elem else {
        return Err(Box::new(DiagDoc::error(
            E_QUANT_INVALID_SPEC,
            span,
            "`Quant(...)` requires an explicit `elem:` carrier atom",
        )));
    };
    QuantSpec::new(e, scale, rounding).map_err(|err| Box::new(quant_type_error_to_diag(&err, span)))
}

fn parse_quant_elem_ty(
    ast: &AstArena,
    interner: &Interner,
    tid: AstTypeId,
    span: Span,
) -> Result<QuantElem, Box<DiagDoc>> {
    let Some(AstType::Atom(sym)) = ast.ty(tid) else {
        return Err(Box::new(DiagDoc::error(
            E_QUANT_INVALID_SPEC,
            span,
            "`Quant` `elem:` must be a carrier atom such as `#fp4_e2m1` or `#i8`",
        )));
    };
    let name = interner.resolve(*sym).unwrap_or("");
    QuantElem::parse(name).map_err(|e| Box::new(quant_type_error_to_diag(&e, span)))
}

pub(super) fn parse_type_u16(
    ast: &AstArena,
    interner: &Interner,
    tid: AstTypeId,
    span: Span,
) -> Result<u16, Box<DiagDoc>> {
    let v = parse_type_u32(ast, interner, tid, span)?;
    u16::try_from(v).map_err(|_| {
        Box::new(DiagDoc::error(
            E_QUANT_INVALID_SPEC,
            span,
            format!("integer argument `{v}` overflows `u16`"),
        ))
    })
}

pub(super) fn parse_type_u32(
    ast: &AstArena,
    interner: &Interner,
    tid: AstTypeId,
    span: Span,
) -> Result<u32, Box<DiagDoc>> {
    if let Some(AstType::LitInt { neg: false, text }) = ast.ty(tid)
        && let Some(raw) = interner.resolve(*text)
        && let Ok(v) = raw.replace('_', "").parse::<u32>()
    {
        return Ok(v);
    }
    Err(Box::new(DiagDoc::error(
        E_QUANT_INVALID_SPEC,
        span,
        "expected non-negative integer literal",
    )))
}
