//! Binary wire parser and canonical serializer for `ZUG1` binary grammars.

#![forbid(unsafe_code)]

use crate::word::CANON_NAN_BITS;

use super::print::lookup_field;
use super::{
    RtEndian, RtGExpr, RtGrammarOutcome, RtGrammarProgram, RtGrammarSyntaxError, RtGrammarVal,
    RtRepeatKind, RtScalarType,
};

pub(super) fn parse_bytes_impl(
    prog: &RtGrammarProgram,
    rule_idx: u32,
    input: &[u8],
) -> RtGrammarOutcome {
    if (rule_idx as usize) >= prog.rules.len() {
        return RtGrammarOutcome::Invalid;
    }
    let mut pos = 0usize;
    match parse_bin_rule(prog, rule_idx, input, &mut pos, 0) {
        Ok(val) if pos == input.len() => RtGrammarOutcome::Ok(val),
        Ok(_) => RtGrammarOutcome::SyntaxError(RtGrammarSyntaxError {
            pos: pos as i64,
            expected: "end of bytes".to_owned(),
        }),
        Err((err_pos, expected)) => RtGrammarOutcome::SyntaxError(RtGrammarSyntaxError {
            pos: err_pos as i64,
            expected,
        }),
    }
}

fn parse_bin_rule(
    prog: &RtGrammarProgram,
    rule_idx: u32,
    input: &[u8],
    pos: &mut usize,
    depth: u32,
) -> Result<RtGrammarVal, (usize, String)> {
    if depth > 64 {
        return Err((*pos, "binary depth limit".to_owned()));
    }
    let rule = &prog.rules[rule_idx as usize];
    let mut fields: Vec<(u32, RtGrammarVal)> = Vec::new();
    let seq_children = match prog.exprs[rule.root_expr as usize] {
        RtGExpr::Seq { start, len } => {
            &prog.children[start as usize..start as usize + usize::from(len)]
        }
        _ => std::slice::from_ref(&rule.root_expr),
    };
    for &item_idx in seq_children {
        parse_bin_item(prog, item_idx, input, pos, &mut fields, depth + 1)?;
    }
    fields.sort_by_key(|(k, _)| *k);
    Ok(RtGrammarVal::Record(fields))
}

fn parse_bin_item(
    prog: &RtGrammarProgram,
    expr_idx: u32,
    input: &[u8],
    pos: &mut usize,
    fields: &mut Vec<(u32, RtGrammarVal)>,
    depth: u32,
) -> Result<(), (usize, String)> {
    let RtGExpr::Item {
        capture_sym,
        primary,
        repeat,
        endian,
        length_field_sym,
        tagged_field_sym,
        tags_start,
        tags_len,
        ..
    } = prog.exprs[expr_idx as usize]
    else {
        let _ = parse_bin_primary(prog, expr_idx, RtEndian::None, input, pos, depth)?;
        return Ok(());
    };
    let val = if let Some(len_sym) = length_field_sym {
        let count =
            find_int_field(fields, len_sym).ok_or_else(|| (*pos, "length field".to_owned()))?;
        let n = usize::try_from(count).map_err(|_| (*pos, "non-negative length".to_owned()))?;
        let mut items = Vec::with_capacity(n.min(65_536));
        for _ in 0..n {
            items.push(parse_bin_primary(prog, primary, endian, input, pos, depth)?);
        }
        RtGrammarVal::List(items)
    } else if let Some(tag_sym) = tagged_field_sym {
        let tag_val =
            find_int_field(fields, tag_sym).ok_or_else(|| (*pos, "tag field".to_owned()))?;
        let tags = &prog.tags[tags_start as usize..tags_start as usize + usize::from(tags_len)];
        let arm_idx = tags
            .iter()
            .position(|&t| t == tag_val)
            .ok_or_else(|| (*pos, "valid union tag".to_owned()))?;
        let alt_expr = select_choice_arm(prog, primary, arm_idx)
            .ok_or_else(|| (*pos, "tagged choice arm".to_owned()))?;
        parse_bin_primary(prog, alt_expr, endian, input, pos, depth)?
    } else if repeat == RtRepeatKind::Once {
        parse_bin_primary(prog, primary, endian, input, pos, depth)?
    } else {
        return Err((*pos, "bounded binary repetition".to_owned()));
    };
    if let Some(sym) = capture_sym {
        fields.push((sym, val));
    }
    Ok(())
}

fn parse_bin_primary(
    prog: &RtGrammarProgram,
    expr_idx: u32,
    endian: RtEndian,
    input: &[u8],
    pos: &mut usize,
    depth: u32,
) -> Result<RtGrammarVal, (usize, String)> {
    match &prog.exprs[expr_idx as usize] {
        RtGExpr::BytesLit(lit) => {
            if input.get(*pos..).is_some_and(|r| r.starts_with(lit)) {
                *pos += lit.len();
                Ok(RtGrammarVal::Bytes(lit.clone()))
            } else {
                Err((*pos, "bytes literal".to_owned()))
            }
        }
        RtGExpr::Scalar(sc) => decode_bin_scalar(*sc, endian, input, pos),
        RtGExpr::RuleRef(ri) => parse_bin_rule(prog, *ri, input, pos, depth + 1),
        RtGExpr::Item {
            primary,
            endian: ie,
            ..
        } => {
            let eff = if *ie == RtEndian::None { endian } else { *ie };
            parse_bin_primary(prog, *primary, eff, input, pos, depth)
        }
        _ => Err((*pos, "binary primary".to_owned())),
    }
}

fn take_bytes<'a>(input: &'a [u8], pos: &mut usize, n: usize) -> Result<&'a [u8], (usize, String)> {
    let end = pos
        .checked_add(n)
        .ok_or_else(|| (*pos, "scalar bytes".to_owned()))?;
    let s = input
        .get(*pos..end)
        .ok_or_else(|| (*pos, "scalar bytes".to_owned()))?;
    *pos = end;
    Ok(s)
}

fn decode_bin_scalar(
    sc: RtScalarType,
    endian: RtEndian,
    input: &[u8],
    pos: &mut usize,
) -> Result<RtGrammarVal, (usize, String)> {
    let big = endian != RtEndian::Little;
    Ok(match sc {
        RtScalarType::U8 => RtGrammarVal::Int(i64::from(take_bytes(input, pos, 1)?[0])),
        RtScalarType::I8 => RtGrammarVal::Int(i64::from(take_bytes(input, pos, 1)?[0] as i8)),
        RtScalarType::Bool => match take_bytes(input, pos, 1)?[0] {
            0 => RtGrammarVal::Bool(false),
            1 => RtGrammarVal::Bool(true),
            _ => return Err((pos.saturating_sub(1), "bool byte 0 or 1".to_owned())),
        },
        RtScalarType::U16 | RtScalarType::I16 => {
            let b = take_bytes(input, pos, 2)?;
            let u = if big {
                u16::from_be_bytes([b[0], b[1]])
            } else {
                u16::from_le_bytes([b[0], b[1]])
            };
            let v = if sc == RtScalarType::U16 {
                i64::from(u)
            } else {
                i64::from(u as i16)
            };
            RtGrammarVal::Int(v)
        }
        RtScalarType::U32 | RtScalarType::I32 | RtScalarType::F32 => {
            let b = take_bytes(input, pos, 4)?;
            let a = [b[0], b[1], b[2], b[3]];
            let u = if big {
                u32::from_be_bytes(a)
            } else {
                u32::from_le_bytes(a)
            };
            match sc {
                RtScalarType::U32 => RtGrammarVal::Int(i64::from(u)),
                RtScalarType::I32 => RtGrammarVal::Int(i64::from(u as i32)),
                _ => canon_f64_val(f64::from(f32::from_bits(u))),
            }
        }
        RtScalarType::I64 | RtScalarType::Int | RtScalarType::U64 | RtScalarType::F64 => {
            let b = take_bytes(input, pos, 8)?;
            let a = [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]];
            let u = if big {
                u64::from_be_bytes(a)
            } else {
                u64::from_le_bytes(a)
            };
            if sc == RtScalarType::F64 {
                canon_f64_val(f64::from_bits(u))
            } else {
                RtGrammarVal::Int(u.cast_signed())
            }
        }
    })
}

fn canon_f64_val(f: f64) -> RtGrammarVal {
    RtGrammarVal::F64(if f.is_nan() {
        f64::from_bits(CANON_NAN_BITS)
    } else {
        f
    })
}

pub(super) fn serialize_bytes_impl(
    prog: &RtGrammarProgram,
    rule_idx: u32,
    val: &RtGrammarVal,
) -> RtGrammarOutcome {
    if (rule_idx as usize) >= prog.rules.len() {
        return RtGrammarOutcome::Invalid;
    }
    let mut out = Vec::new();
    if encode_bin_rule(prog, rule_idx, val, &mut out, 0) {
        RtGrammarOutcome::Ok(RtGrammarVal::Bytes(out))
    } else {
        RtGrammarOutcome::Invalid
    }
}

fn encode_bin_rule(
    prog: &RtGrammarProgram,
    rule_idx: u32,
    val: &RtGrammarVal,
    out: &mut Vec<u8>,
    depth: u32,
) -> bool {
    if depth > 64 {
        return false;
    }
    let RtGrammarVal::Record(fields) = val else {
        return false;
    };
    let rule = &prog.rules[rule_idx as usize];
    let seq_children = match prog.exprs[rule.root_expr as usize] {
        RtGExpr::Seq { start, len } => {
            &prog.children[start as usize..start as usize + usize::from(len)]
        }
        _ => std::slice::from_ref(&rule.root_expr),
    };
    seq_children
        .iter()
        .all(|&item_idx| encode_bin_item(prog, item_idx, fields, out, depth + 1))
}

fn encode_bin_item(
    prog: &RtGrammarProgram,
    expr_idx: u32,
    fields: &[(u32, RtGrammarVal)],
    out: &mut Vec<u8>,
    depth: u32,
) -> bool {
    let RtGExpr::Item {
        capture_sym,
        primary,
        endian,
        length_field_sym,
        tagged_field_sym,
        tags_start,
        tags_len,
        ..
    } = prog.exprs[expr_idx as usize]
    else {
        return emit_bytes_lit(&prog.exprs[expr_idx as usize], out);
    };
    let Some(sym) = capture_sym else {
        return emit_bytes_lit(&prog.exprs[primary as usize], out);
    };
    let Some(fval) = lookup_field(fields, sym) else {
        return false;
    };
    if let Some(len_sym) = length_field_sym {
        let Some(expected_len) = find_int_field(fields, len_sym) else {
            return false;
        };
        let RtGrammarVal::List(items) = fval else {
            return false;
        };
        return items.len() as i64 == expected_len
            && items
                .iter()
                .all(|it| encode_bin_primary(prog, primary, endian, it, out, depth));
    }
    if let Some(tag_sym) = tagged_field_sym {
        let Some(tag_val) = find_int_field(fields, tag_sym) else {
            return false;
        };
        let tags = &prog.tags[tags_start as usize..tags_start as usize + usize::from(tags_len)];
        let Some(arm_idx) = tags.iter().position(|&t| t == tag_val) else {
            return false;
        };
        let Some(alt_expr) = select_choice_arm(prog, primary, arm_idx) else {
            return false;
        };
        return encode_bin_primary(prog, alt_expr, endian, fval, out, depth);
    }
    encode_bin_primary(prog, primary, endian, fval, out, depth)
}

fn emit_bytes_lit(expr: &RtGExpr, out: &mut Vec<u8>) -> bool {
    let RtGExpr::BytesLit(b) = expr else {
        return false;
    };
    out.extend_from_slice(b);
    true
}

fn encode_bin_primary(
    prog: &RtGrammarProgram,
    expr_idx: u32,
    endian: RtEndian,
    val: &RtGrammarVal,
    out: &mut Vec<u8>,
    depth: u32,
) -> bool {
    match &prog.exprs[expr_idx as usize] {
        RtGExpr::Scalar(sc) => encode_bin_scalar(*sc, endian, val, out),
        RtGExpr::RuleRef(ri) => encode_bin_rule(prog, *ri, val, out, depth + 1),
        RtGExpr::Item {
            primary,
            endian: ie,
            ..
        } => {
            let eff = if *ie == RtEndian::None { endian } else { *ie };
            encode_bin_primary(prog, *primary, eff, val, out, depth)
        }
        _ => false,
    }
}

fn push_u16_end(out: &mut Vec<u8>, v: u16, big: bool) {
    out.extend_from_slice(&if big {
        v.to_be_bytes()
    } else {
        v.to_le_bytes()
    });
}

fn push_u32_end(out: &mut Vec<u8>, v: u32, big: bool) {
    out.extend_from_slice(&if big {
        v.to_be_bytes()
    } else {
        v.to_le_bytes()
    });
}

fn push_u64_end(out: &mut Vec<u8>, v: u64, big: bool) {
    out.extend_from_slice(&if big {
        v.to_be_bytes()
    } else {
        v.to_le_bytes()
    });
}

fn encode_bin_scalar(
    sc: RtScalarType,
    endian: RtEndian,
    val: &RtGrammarVal,
    out: &mut Vec<u8>,
) -> bool {
    let big = endian != RtEndian::Little;
    match (sc, val) {
        (RtScalarType::U8, RtGrammarVal::Int(n)) => u8::try_from(*n).is_ok_and(|v| {
            out.push(v);
            true
        }),
        (RtScalarType::I8, RtGrammarVal::Int(n)) => i8::try_from(*n).is_ok_and(|v| {
            out.push(v as u8);
            true
        }),
        (RtScalarType::Bool, RtGrammarVal::Bool(b)) => {
            out.push(u8::from(*b));
            true
        }
        (RtScalarType::U16, RtGrammarVal::Int(n)) => u16::try_from(*n).is_ok_and(|v| {
            push_u16_end(out, v, big);
            true
        }),
        (RtScalarType::I16, RtGrammarVal::Int(n)) => i16::try_from(*n).is_ok_and(|v| {
            push_u16_end(out, v as u16, big);
            true
        }),
        (RtScalarType::U32, RtGrammarVal::Int(n)) => u32::try_from(*n).is_ok_and(|v| {
            push_u32_end(out, v, big);
            true
        }),
        (RtScalarType::I32, RtGrammarVal::Int(n)) => i32::try_from(*n).is_ok_and(|v| {
            push_u32_end(out, v as u32, big);
            true
        }),
        (RtScalarType::I64 | RtScalarType::Int | RtScalarType::U64, RtGrammarVal::Int(n)) => {
            push_u64_end(out, n.cast_unsigned(), big);
            true
        }
        (RtScalarType::F32, RtGrammarVal::F64(f)) => {
            push_u32_end(out, (*f as f32).to_bits(), big);
            true
        }
        (RtScalarType::F64, RtGrammarVal::F64(f)) => {
            push_u64_end(out, f.to_bits(), big);
            true
        }
        _ => false,
    }
}

fn find_int_field(fields: &[(u32, RtGrammarVal)], sym: u32) -> Option<i64> {
    fields.iter().find_map(|(k, v)| match (*k == sym, v) {
        (true, RtGrammarVal::Int(n)) => Some(*n),
        _ => None,
    })
}

fn select_choice_arm(prog: &RtGrammarProgram, expr_idx: u32, arm_idx: usize) -> Option<u32> {
    match prog.exprs[expr_idx as usize] {
        RtGExpr::Choice { start, len } if arm_idx < usize::from(len) => {
            Some(prog.children[start as usize + arm_idx])
        }
        RtGExpr::Item { primary, .. } => select_choice_arm(prog, primary, arm_idx),
        _ => None,
    }
}
