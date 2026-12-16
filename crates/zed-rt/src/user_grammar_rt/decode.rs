//! Bounds-checked `ZUG1` compiled user-grammar bytecode decoder.

#![forbid(unsafe_code)]

use crate::word::CANON_NAN_BITS;

use super::{
    RtCharClass, RtEndian, RtGExpr, RtGrammarMode, RtGrammarProgram, RtGrammarRule, RtGrammarVal,
    RtRepeatKind, RtRuleKind, RtScalarType, ZUG1_MAGIC,
};

struct Cursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.pos.checked_add(n)?;
        let slice = self.bytes.get(self.pos..end)?;
        self.pos = end;
        Some(slice)
    }

    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }

    fn u16(&mut self) -> Option<u16> {
        let b = self.take(2)?;
        Some(u16::from_le_bytes([b[0], b[1]]))
    }

    fn u32(&mut self) -> Option<u32> {
        let b = self.take(4)?;
        Some(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn u32_len(&mut self) -> Option<usize> {
        usize::try_from(self.u32()?).ok()
    }

    fn i64(&mut self) -> Option<i64> {
        let b = self.take(8)?;
        Some(i64::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        ]))
    }
}

/// Decodes and validates a compiled `ZUG1` bytecode blob in `O(|blob|)` time.
#[must_use]
pub fn decode_zug1(blob: &[u8]) -> Option<RtGrammarProgram> {
    let mut cur = Cursor::new(blob);
    if cur.take(4)? != ZUG1_MAGIC {
        return None;
    }
    let mode = match cur.u8()? {
        0 => RtGrammarMode::Text,
        1 => RtGrammarMode::Binary,
        _ => return None,
    };
    let syntax_error_sym = cur.u32()?;
    let pos_sym = cur.u32()?;
    let expected_sym = cur.u32()?;
    let none_sym = cur.u32()?;
    let rules = decode_rules(&mut cur)?;
    let exprs = decode_exprs(&mut cur)?;
    let children_len = cur.u32_len()?;
    let mut children = Vec::with_capacity(children_len.min(65_536));
    for _ in 0..children_len {
        children.push(cur.u32()?);
    }
    let tags_len = cur.u32_len()?;
    let mut tags = Vec::with_capacity(tags_len.min(65_536));
    for _ in 0..tags_len {
        tags.push(cur.i64()?);
    }
    if cur.pos != blob.len() {
        return None;
    }
    let prog = RtGrammarProgram {
        mode,
        syntax_error_sym,
        pos_sym,
        expected_sym,
        none_sym,
        rules,
        exprs,
        children,
        tags,
    };
    validate_program(&prog).then_some(prog)
}

fn decode_rules(cur: &mut Cursor<'_>) -> Option<Vec<RtGrammarRule>> {
    let rules_len = cur.u32_len()?;
    let mut rules = Vec::with_capacity(rules_len.min(4096));
    for _ in 0..rules_len {
        let name_len = usize::from(cur.u16()?);
        let name = std::str::from_utf8(cur.take(name_len)?).ok()?.to_owned();
        let kind = match cur.u8()? {
            0 => RtRuleKind::StructPhrase,
            1 => RtRuleKind::StructBinary,
            2 => RtRuleKind::Token,
            3 => RtRuleKind::Union,
            _ => return None,
        };
        let is_lr = cur.u8()? != 0;
        let root_expr = cur.u32()?;
        let fields_len = usize::from(cur.u16()?);
        let mut field_syms = Vec::with_capacity(fields_len);
        for _ in 0..fields_len {
            field_syms.push(cur.u32()?);
        }
        rules.push(RtGrammarRule {
            name,
            kind,
            is_lr,
            root_expr,
            field_syms,
        });
    }
    Some(rules)
}

fn decode_exprs(cur: &mut Cursor<'_>) -> Option<Vec<RtGExpr>> {
    let exprs_len = cur.u32_len()?;
    let mut exprs = Vec::with_capacity(exprs_len.min(65_536));
    for _ in 0..exprs_len {
        let expr = match cur.u8()? {
            0 => {
                let len = usize::from(cur.u16()?);
                RtGExpr::Literal(std::str::from_utf8(cur.take(len)?).ok()?.to_owned())
            }
            1 => {
                let len = usize::from(cur.u16()?);
                RtGExpr::BytesLit(cur.take(len)?.to_vec())
            }
            2 => RtGExpr::CharClass(match cur.u8()? {
                0 => RtCharClass::Alpha,
                1 => RtCharClass::Digit,
                2 => RtCharClass::Alnum,
                3 => RtCharClass::Space,
                4 => RtCharClass::Any,
                _ => return None,
            }),
            3 => RtGExpr::Scalar(decode_scalar(cur.u8()?)?),
            4 => RtGExpr::RuleRef(cur.u32()?),
            5 => RtGExpr::Seq {
                start: cur.u32()?,
                len: cur.u16()?,
            },
            6 => RtGExpr::Choice {
                start: cur.u32()?,
                len: cur.u16()?,
            },
            7 => decode_item_expr(cur)?,
            8 => decode_bitfield_expr(cur)?,
            _ => return None,
        };
        exprs.push(expr);
    }
    Some(exprs)
}

const fn decode_scalar(tag: u8) -> Option<RtScalarType> {
    match tag {
        0 => Some(RtScalarType::Int),
        1 => Some(RtScalarType::U8),
        2 => Some(RtScalarType::U16),
        3 => Some(RtScalarType::U32),
        4 => Some(RtScalarType::U64),
        5 => Some(RtScalarType::I8),
        6 => Some(RtScalarType::I16),
        7 => Some(RtScalarType::I32),
        8 => Some(RtScalarType::I64),
        9 => Some(RtScalarType::F32),
        10 => Some(RtScalarType::F64),
        11 => Some(RtScalarType::Bool),
        _ => None,
    }
}

fn decode_item_expr(cur: &mut Cursor<'_>) -> Option<RtGExpr> {
    let opt_u32 = |v: u32| (v != u32::MAX).then_some(v);
    let capture_sym = opt_u32(cur.u32()?);
    let primary = cur.u32()?;
    let repeat = match cur.u8()? {
        0 => RtRepeatKind::Once,
        1 => RtRepeatKind::ZeroOrMore,
        2 => RtRepeatKind::OneOrMore,
        3 => RtRepeatKind::Optional,
        _ => return None,
    };
    let sep = opt_u32(cur.u32()?);
    let endian = match cur.u8()? {
        0 => RtEndian::None,
        1 => RtEndian::Big,
        2 => RtEndian::Little,
        _ => return None,
    };
    let length_field_sym = opt_u32(cur.u32()?);
    let tagged_field_sym = opt_u32(cur.u32()?);
    let tags_start = cur.u32()?;
    let tags_len = cur.u16()?;
    Some(RtGExpr::Item {
        capture_sym,
        primary,
        repeat,
        sep,
        endian,
        length_field_sym,
        tagged_field_sym,
        tags_start,
        tags_len,
    })
}

fn decode_bitfield_expr(cur: &mut Cursor<'_>) -> Option<RtGExpr> {
    let raw_cap = cur.u32()?;
    let capture_sym = (raw_cap != u32::MAX).then_some(raw_cap);
    let scalar = decode_scalar(cur.u8()?)?;
    let bits = cur.u8()?;
    let order = cur.u8()?;
    if bits == 0 || bits > 64 || order > 1 {
        return None;
    }
    Some(RtGExpr::BitField {
        capture_sym,
        scalar,
        bits,
        lsb: order == 1,
    })
}

fn validate_program(prog: &RtGrammarProgram) -> bool {
    let (rlen, elen, clen, tlen) = (
        prog.rules.len(),
        prog.exprs.len(),
        prog.children.len(),
        prog.tags.len(),
    );
    if prog.rules.iter().any(|r| (r.root_expr as usize) >= elen) {
        return false;
    }
    for e in &prog.exprs {
        match *e {
            RtGExpr::RuleRef(ri) if (ri as usize) >= rlen => return false,
            RtGExpr::Seq { start, len } | RtGExpr::Choice { start, len } => {
                let end = (start as usize).saturating_add(usize::from(len));
                if end > clen
                    || prog.children[start as usize..end]
                        .iter()
                        .any(|&c| (c as usize) >= elen)
                {
                    return false;
                }
            }
            RtGExpr::Item {
                primary,
                sep,
                tags_start,
                tags_len,
                ..
            } => {
                let tend = (tags_start as usize).saturating_add(usize::from(tags_len));
                if (primary as usize) >= elen
                    || sep.is_some_and(|s| (s as usize) >= elen)
                    || tend > tlen
                {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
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

fn canon_f64_val(f: f64) -> RtGrammarVal {
    RtGrammarVal::F64(if f.is_nan() {
        f64::from_bits(CANON_NAN_BITS)
    } else {
        f
    })
}

pub(super) fn decode_bin_scalar(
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
            let a = [b[0], b[1]];
            let u = if big {
                u16::from_be_bytes(a)
            } else {
                u16::from_le_bytes(a)
            };
            RtGrammarVal::Int(if sc == RtScalarType::U16 {
                i64::from(u)
            } else {
                i64::from(u as i16)
            })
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

fn push_be_or_le<const N: usize>(out: &mut Vec<u8>, be: [u8; N], le: [u8; N], big: bool) -> bool {
    out.extend_from_slice(if big { &be } else { &le });
    true
}

pub(super) fn encode_bin_scalar(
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
        (RtScalarType::U16, RtGrammarVal::Int(n)) => u16::try_from(*n)
            .is_ok_and(|v| push_be_or_le(out, v.to_be_bytes(), v.to_le_bytes(), big)),
        (RtScalarType::I16, RtGrammarVal::Int(n)) => i16::try_from(*n)
            .is_ok_and(|v| push_be_or_le(out, v.to_be_bytes(), v.to_le_bytes(), big)),
        (RtScalarType::U32, RtGrammarVal::Int(n)) => u32::try_from(*n)
            .is_ok_and(|v| push_be_or_le(out, v.to_be_bytes(), v.to_le_bytes(), big)),
        (RtScalarType::I32, RtGrammarVal::Int(n)) => i32::try_from(*n)
            .is_ok_and(|v| push_be_or_le(out, v.to_be_bytes(), v.to_le_bytes(), big)),
        (RtScalarType::I64 | RtScalarType::Int | RtScalarType::U64, RtGrammarVal::Int(n)) => {
            let v = n.cast_unsigned();
            push_be_or_le(out, v.to_be_bytes(), v.to_le_bytes(), big)
        }
        (RtScalarType::F32, RtGrammarVal::F64(f)) => {
            let v = if f.is_nan() {
                0x7fc0_0000u32
            } else {
                (*f as f32).to_bits()
            };
            push_be_or_le(out, v.to_be_bytes(), v.to_le_bytes(), big)
        }
        (RtScalarType::F64, RtGrammarVal::F64(f)) => {
            let v = if f.is_nan() {
                crate::word::CANON_NAN_BITS
            } else {
                f.to_bits()
            };
            push_be_or_le(out, v.to_be_bytes(), v.to_le_bytes(), big)
        }
        _ => false,
    }
}
