//! Sub-byte and cross-byte bitfield codecs (`with bits(1..=64)` and
//! `with bitorder(#msb | #lsb)`) for `ZUG1` binary grammars.

#![forbid(unsafe_code)]

use super::print::lookup_field;
use super::{RtGExpr, RtGrammarVal, RtScalarType};

/// Handles `RtGExpr::BitField` parsing or fails closed if a non-bitfield item is misaligned.
pub(super) fn try_parse_bitfield(
    expr: &RtGExpr,
    input: &[u8],
    pos: &mut usize,
    bit_off: &mut u8,
    fields: &mut Vec<(u32, RtGrammarVal)>,
) -> Result<bool, (usize, String)> {
    if let RtGExpr::BitField {
        capture_sym,
        scalar,
        bits,
        lsb,
    } = *expr
    {
        let v = read_bitfield(scalar, bits, lsb, input, pos, bit_off)?;
        if let Some(sym) = capture_sym {
            fields.push((sym, v));
        }
        return Ok(true);
    }
    if *bit_off != 0 {
        return Err((*pos, "byte-aligned binary item".to_owned()));
    }
    Ok(false)
}

/// Handles `RtGExpr::BitField` encoding (`Some(ok)`) or rejects misaligned non-bitfield items.
pub(super) fn try_encode_bitfield(
    expr: &RtGExpr,
    fields: &[(u32, RtGrammarVal)],
    out: &mut Vec<u8>,
    bit_off: &mut u8,
) -> Option<bool> {
    if let RtGExpr::BitField {
        capture_sym,
        scalar,
        bits,
        lsb,
    } = *expr
    {
        let Some(sym) = capture_sym else {
            return Some(false);
        };
        let Some(fval) = lookup_field(fields, sym) else {
            return Some(false);
        };
        return Some(write_bitfield(scalar, bits, lsb, fval, out, bit_off));
    }
    if *bit_off != 0 {
        return Some(false);
    }
    None
}

/// Reads an exact `bits`-wide (`1..=64`) MSB-first or LSB-first bitfield from `input`,
/// advancing `(pos, bit_off)`.
pub(super) fn read_bitfield(
    sc: RtScalarType,
    bits: u8,
    lsb: bool,
    input: &[u8],
    pos: &mut usize,
    bit_off: &mut u8,
) -> Result<RtGrammarVal, (usize, String)> {
    if bits == 0 || bits > 64 || *bit_off >= 8 {
        return Err((*pos, "valid bitfield width".to_owned()));
    }
    let avail_bits = input
        .len()
        .saturating_sub(*pos)
        .saturating_mul(8)
        .saturating_sub(usize::from(*bit_off));
    if avail_bits < usize::from(bits) {
        return Err((*pos, "bitfield".to_owned()));
    }
    let acc = read_bits_u64(input, pos, bit_off, bits, lsb);
    match sc {
        RtScalarType::Bool => Ok(RtGrammarVal::Bool(acc != 0)),
        RtScalarType::I8 | RtScalarType::I16 | RtScalarType::I32 | RtScalarType::I64 => {
            let signed = if bits == 64 {
                acc as i64
            } else {
                let shift = 64 - bits;
                ((acc << shift) as i64) >> shift
            };
            Ok(RtGrammarVal::Int(signed))
        }
        RtScalarType::U8
        | RtScalarType::U16
        | RtScalarType::U32
        | RtScalarType::U64
        | RtScalarType::Int => i64::try_from(acc)
            .map(RtGrammarVal::Int)
            .map_err(|_| (*pos, "bitfield fits in i64".to_owned())),
        RtScalarType::F32 | RtScalarType::F64 => Err((*pos, "integer bitfield".to_owned())),
    }
}

/// Validates exact bit-width bounds and writes a `bits`-wide (`1..=64`) MSB-first or
/// LSB-first bitfield into `out`, advancing `bit_off`.
pub(super) fn write_bitfield(
    sc: RtScalarType,
    bits: u8,
    lsb: bool,
    val: &RtGrammarVal,
    out: &mut Vec<u8>,
    bit_off: &mut u8,
) -> bool {
    if bits == 0 || bits > 64 || *bit_off >= 8 {
        return false;
    }
    let Some(raw) = encode_bitfield_value(sc, bits, val) else {
        return false;
    };
    write_bits_u64(out, bit_off, raw, bits, lsb);
    true
}

fn read_bits_u64(input: &[u8], pos: &mut usize, bit_off: &mut u8, bits: u8, lsb: bool) -> u64 {
    let mut acc = 0u64;
    for i in 0..bits {
        let byte = input[*pos];
        let shift = if lsb { *bit_off } else { 7 - *bit_off };
        let bit = u64::from((byte >> shift) & 1);
        if lsb {
            acc |= bit << i;
        } else {
            acc = (acc << 1) | bit;
        }
        *bit_off += 1;
        if *bit_off == 8 {
            *bit_off = 0;
            *pos += 1;
        }
    }
    acc
}

fn write_bits_u64(out: &mut Vec<u8>, bit_off: &mut u8, raw: u64, bits: u8, lsb: bool) {
    for step in 0..bits {
        if *bit_off == 0 {
            out.push(0);
        }
        let src_bit = if lsb { step } else { bits - 1 - step };
        let bit = ((raw >> src_bit) & 1) as u8;
        let dst_shift = if lsb { *bit_off } else { 7 - *bit_off };
        if let Some(last) = out.last_mut() {
            *last |= bit << dst_shift;
        }
        *bit_off += 1;
        if *bit_off == 8 {
            *bit_off = 0;
        }
    }
}

fn encode_bitfield_value(sc: RtScalarType, bits: u8, val: &RtGrammarVal) -> Option<u64> {
    match sc {
        RtScalarType::Bool => match *val {
            RtGrammarVal::Bool(b) => Some(u64::from(b)),
            _ => None,
        },
        RtScalarType::I8 | RtScalarType::I16 | RtScalarType::I32 | RtScalarType::I64 => {
            let RtGrammarVal::Int(n) = *val else {
                return None;
            };
            if bits < 64 {
                let min_v = -(1i64 << (bits - 1));
                let max_v = (1i64 << (bits - 1)) - 1;
                if n < min_v || n > max_v {
                    return None;
                }
                let mask = (1u64 << bits) - 1;
                Some((n as u64) & mask)
            } else {
                Some(n as u64)
            }
        }
        RtScalarType::U8
        | RtScalarType::U16
        | RtScalarType::U32
        | RtScalarType::U64
        | RtScalarType::Int => {
            let RtGrammarVal::Int(n) = *val else {
                return None;
            };
            if n < 0 {
                return None;
            }
            let u = n as u64;
            if bits < 63 && u > (1u64 << bits) - 1 {
                return None;
            }
            Some(u)
        }
        RtScalarType::F32 | RtScalarType::F64 => None,
    }
}
