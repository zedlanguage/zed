//! Strictly iterative, type-directed converter from `zed-codegen::mlir` surface
//! stdout into canonical wire format matching `format_word_canonical`.

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_intern::Interner;
use zed_rt::CANON_NAN_BITS;
use zed_types::{TypeArena, TypeId, TypeNode};

use crate::llvm_oracle::LlvmOracleError;

/// Maximum nested container depth accepted while parsing MLIR surface output.
const MAX_SURFACE_DEPTH: usize = 128;

enum WorkStep<'a> {
    Static(&'static str),
    FieldPrefix(u32),
    Value {
        tok: &'a str,
        ty: Option<TypeId>,
        depth: usize,
    },
}

/// Converts surface stdout emitted by `zed-codegen::mlir` into canonical wire format
/// matching `format_word_canonical`, guided by the entry function's static return type.
pub fn mlir_surface_to_canonical(
    surface: &str,
    ret_ty: Option<TypeId>,
    arena: &TypeArena,
    interner: &Interner,
) -> Result<String, LlvmOracleError> {
    let mut out = String::with_capacity(surface.len().saturating_add(16));
    let mut stack = vec![WorkStep::Value {
        tok: surface.trim(),
        ty: ret_ty,
        depth: 0,
    }];
    while let Some(step) = stack.pop() {
        match step {
            WorkStep::Static(s) => out.push_str(s),
            WorkStep::FieldPrefix(id) => {
                let _ = write!(out, "{id}=");
            }
            WorkStep::Value { tok, ty, depth } => {
                process_value_step(tok, ty, depth, arena, interner, &mut out, &mut stack)?;
            }
        }
    }
    Ok(out)
}

fn process_value_step<'a>(
    tok: &'a str,
    ty: Option<TypeId>,
    depth: usize,
    arena: &TypeArena,
    interner: &Interner,
    out: &mut String,
    stack: &mut Vec<WorkStep<'a>>,
) -> Result<(), LlvmOracleError> {
    if depth > MAX_SURFACE_DEPTH {
        return Err(parse_err(tok, "surface nesting depth exceeded"));
    }
    if tok == "()" {
        out.push_str("unit");
        return Ok(());
    }
    if tok == "true" {
        out.push_str("bool:true");
        return Ok(());
    }
    if tok == "false" {
        out.push_str("bool:false");
        return Ok(());
    }
    if let Some(atom_name) = tok.strip_prefix('#') {
        let sym = interner
            .get(atom_name)
            .ok_or_else(|| parse_err(tok, "unknown interned atom name"))?;
        let _ = write!(out, "atom:{}", sym.0);
        return Ok(());
    }
    if let Some(inner) = tok.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        return push_tuple_work(inner, ty, depth + 1, arena, out, stack);
    }
    if let Some(inner) = tok.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        return push_array_work(inner, ty, depth + 1, arena, out, stack);
    }
    if let Some(inner) = tok.strip_prefix('{').and_then(|s| s.strip_suffix('}')) {
        return push_record_work(inner, ty, depth + 1, arena, interner, out, stack);
    }
    write_numeric_scalar(tok, ty, arena, out)
}

fn push_tuple_work<'a>(
    inner: &'a str,
    ty: Option<TypeId>,
    depth: usize,
    arena: &TypeArena,
    out: &mut String,
    stack: &mut Vec<WorkStep<'a>>,
) -> Result<(), LlvmOracleError> {
    let elem_tys = ty.and_then(|id| match arena.get(id) {
        Some(TypeNode::Tuple(ts)) => Some(ts.as_ref()),
        _ => None,
    });
    let parts = split_top_level(inner)?;
    out.push_str("tuple:(");
    stack.push(WorkStep::Static(")"));
    for (idx, part) in parts.into_iter().enumerate().rev() {
        let child_ty = elem_tys.and_then(|ts| ts.get(idx).copied());
        stack.push(WorkStep::Value {
            tok: part,
            ty: child_ty,
            depth,
        });
        if idx > 0 {
            stack.push(WorkStep::Static(","));
        }
    }
    Ok(())
}

fn push_array_work<'a>(
    inner: &'a str,
    ty: Option<TypeId>,
    depth: usize,
    arena: &TypeArena,
    out: &mut String,
    stack: &mut Vec<WorkStep<'a>>,
) -> Result<(), LlvmOracleError> {
    let elem_ty = ty.and_then(|id| match arena.get(id) {
        Some(TypeNode::Array { elem, .. }) => Some(*elem),
        _ => None,
    });
    let parts = split_top_level(inner)?;
    out.push_str("array:[");
    stack.push(WorkStep::Static("]"));
    for (idx, part) in parts.into_iter().enumerate().rev() {
        stack.push(WorkStep::Value {
            tok: part,
            ty: elem_ty,
            depth,
        });
        if idx > 0 {
            stack.push(WorkStep::Static(","));
        }
    }
    Ok(())
}

fn push_record_work<'a>(
    inner: &'a str,
    ty: Option<TypeId>,
    depth: usize,
    arena: &TypeArena,
    interner: &Interner,
    out: &mut String,
    stack: &mut Vec<WorkStep<'a>>,
) -> Result<(), LlvmOracleError> {
    let rec_ty = ty.and_then(|id| match arena.get(id) {
        Some(TypeNode::Record(rec)) => Some(rec),
        _ => None,
    });
    let parts = split_top_level(inner)?;
    let mut entries: Vec<(u32, &'a str, Option<TypeId>)> = Vec::with_capacity(parts.len());
    for part in parts {
        let (k, v) = part
            .split_once(':')
            .ok_or_else(|| parse_err(part, "expected `field: value` in record"))?;
        let key_name = k.trim();
        let sym = interner
            .get(key_name)
            .ok_or_else(|| parse_err(key_name, "unknown record field symbol"))?;
        let f_ty = rec_ty.and_then(|r| r.field(sym));
        entries.push((sym.0, v.trim(), f_ty));
    }
    entries.sort_unstable_by_key(|(id, _, _)| *id);
    out.push_str("record:{");
    stack.push(WorkStep::Static("}"));
    for (idx, (id, val_tok, f_ty)) in entries.into_iter().enumerate().rev() {
        stack.push(WorkStep::Value {
            tok: val_tok,
            ty: f_ty,
            depth,
        });
        stack.push(WorkStep::FieldPrefix(id));
        if idx > 0 {
            stack.push(WorkStep::Static(","));
        }
    }
    Ok(())
}

fn write_numeric_scalar(
    tok: &str,
    ty: Option<TypeId>,
    arena: &TypeArena,
    out: &mut String,
) -> Result<(), LlvmOracleError> {
    let want_float = ty_expects_float(ty, arena)
        || tok == "NaN"
        || tok == "inf"
        || tok == "-inf"
        || tok == "-0"
        || tok.contains('.')
        || tok.contains('e')
        || tok.contains('E');
    if want_float {
        let bits = if tok == "NaN" {
            CANON_NAN_BITS
        } else {
            let v: f64 = tok
                .parse()
                .map_err(|_| parse_err(tok, "invalid f64 literal"))?;
            if v.is_nan() {
                CANON_NAN_BITS
            } else {
                v.to_bits()
            }
        };
        let _ = write!(out, "f64:0x{bits:016x}");
    } else {
        let n: i64 = tok
            .parse()
            .map_err(|_| parse_err(tok, "invalid i64 literal"))?;
        let _ = write!(out, "int:{n}");
    }
    Ok(())
}

fn ty_expects_float(ty: Option<TypeId>, arena: &TypeArena) -> bool {
    let Some(id) = ty else {
        return false;
    };
    match arena.get(id) {
        Some(TypeNode::Float(_)) => true,
        Some(TypeNode::Union(members)) => {
            let has_float = members
                .iter()
                .any(|&m| matches!(arena.get(m), Some(TypeNode::Float(_))));
            let has_int = members
                .iter()
                .any(|&m| matches!(arena.get(m), Some(TypeNode::Int(_))));
            has_float && !has_int
        }
        _ => false,
    }
}

fn split_top_level(inner: &str) -> Result<Vec<&str>, LlvmOracleError> {
    let trimmed = inner.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in trimmed.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => {
                depth = depth
                    .checked_sub(1)
                    .ok_or_else(|| parse_err(trimmed, "unbalanced closing delimiter"))?;
            }
            ',' if depth == 0 => {
                parts.push(trimmed[start..idx].trim());
                start = idx + 1;
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Err(parse_err(trimmed, "unbalanced opening delimiter"));
    }
    parts.push(trimmed[start..].trim());
    Ok(parts)
}

fn parse_err(raw: &str, detail: &str) -> LlvmOracleError {
    LlvmOracleError::MlirOutputParse {
        raw: raw.to_owned(),
        detail: detail.to_owned(),
    }
}
