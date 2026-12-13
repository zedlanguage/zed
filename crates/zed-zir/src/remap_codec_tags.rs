//! Tag and Entry-10 bit-swizzle binary/text codec helpers extracted from
//! [`crate::remap_codec`] and [`crate::remap_text`] to stay strictly within per-file LOC limits.

use std::fmt::Write as _;

use zed_num::Int;

use crate::codec_bin_dec_reader::BinReader;
use crate::codec_bin_nodes::{write_int, write_len, write_u64};
use crate::codec_text_lex::{TextLexer, parse_int_str};
use crate::codec_text_ops::write_int_text;
use crate::error::CodecError;
use crate::remap::{ZirEdgeInvertibility, ZirProofGrade, ZirWitnessDetail};

pub(crate) fn write_bit_swizzle_text(
    out: &mut String,
    width_bits: u8,
    basis_masks: &[u64],
    inverse_masks: &[u64],
    outer_affine: Option<&(Int, Int)>,
) {
    let _ = write!(out, "bit-swizzle {width_bits} (basis");
    for &m in basis_masks {
        let _ = write!(out, " {m}");
    }
    out.push_str(") (inv");
    for &m in inverse_masks {
        let _ = write!(out, " {m}");
    }
    match outer_affine {
        None => out.push_str(") (outer none)"),
        Some((stride, offset)) => {
            out.push_str(") (outer ");
            write_int_text(out, stride);
            out.push(' ');
            write_int_text(out, offset);
            out.push(')');
        }
    }
}

pub(crate) fn parse_bit_swizzle_text(
    lex: &mut TextLexer<'_>,
) -> Result<ZirWitnessDetail, CodecError> {
    let w_u32 = lex.parse_u32()?;
    let width_bits =
        u8::try_from(w_u32).map_err(|_| lex.err(format!("invalid bit-swizzle width `{w_u32}`")))?;
    let basis_masks = parse_u64_list_clause(lex, "basis")?;
    let inverse_masks = parse_u64_list_clause(lex, "inv")?;
    let outer_affine = parse_outer_affine_clause(lex)?;
    Ok(ZirWitnessDetail::BitSwizzle {
        width_bits,
        basis_masks,
        inverse_masks,
        outer_affine,
    })
}

fn parse_outer_affine_clause(lex: &mut TextLexer<'_>) -> Result<Option<(Int, Int)>, CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw("outer")?;
    let tok = lex.next_atom()?;
    let out = if tok == "none" {
        None
    } else {
        let stride =
            parse_int_str(tok).ok_or_else(|| lex.err(format!("invalid outer stride `{tok}`")))?;
        let off_tok = lex.next_atom()?;
        let offset = parse_int_str(off_tok)
            .ok_or_else(|| lex.err(format!("invalid outer offset `{off_tok}`")))?;
        Some((stride, offset))
    };
    lex.expect_rparen()?;
    Ok(out)
}

fn parse_u64_list_clause(lex: &mut TextLexer<'_>, kw: &str) -> Result<Vec<u64>, CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw(kw)?;
    let mut vals = Vec::new();
    while !lex.peek_rparen() {
        vals.push(lex.parse_u64()?);
    }
    lex.expect_rparen()?;
    Ok(vals)
}

pub(crate) fn write_bit_swizzle_detail(
    out: &mut Vec<u8>,
    width_bits: u8,
    basis_masks: &[u64],
    inverse_masks: &[u64],
    outer_affine: Option<&(Int, Int)>,
) {
    out.push(17);
    out.push(width_bits);
    write_len(out, basis_masks.len());
    for &m in basis_masks {
        write_u64(out, m);
    }
    write_len(out, inverse_masks.len());
    for &m in inverse_masks {
        write_u64(out, m);
    }
    match outer_affine {
        None => out.push(0),
        Some((stride, offset)) => {
            out.push(1);
            write_int(out, stride);
            write_int(out, offset);
        }
    }
}

pub(crate) fn read_bit_swizzle_detail(
    r: &mut BinReader<'_>,
) -> Result<ZirWitnessDetail, CodecError> {
    let width_bits = r.read_u8()?;
    let basis_len = r.read_count(8)?;
    let mut basis_masks = Vec::with_capacity(basis_len);
    for _ in 0..basis_len {
        basis_masks.push(r.read_u64()?);
    }
    let inv_len = r.read_count(8)?;
    let mut inverse_masks = Vec::with_capacity(inv_len);
    for _ in 0..inv_len {
        inverse_masks.push(r.read_u64()?);
    }
    let outer_off = r.pos;
    let outer_affine = match r.read_u8()? {
        0 => None,
        1 => Some((r.read_int()?, r.read_int()?)),
        tag => {
            return Err(CodecError::UnknownTag {
                offset: outer_off,
                what: "bit_swizzle_outer_affine",
                tag,
            });
        }
    };
    Ok(ZirWitnessDetail::BitSwizzle {
        width_bits,
        basis_masks,
        inverse_masks,
        outer_affine,
    })
}

pub(crate) const fn encode_inv(inv: ZirEdgeInvertibility) -> u8 {
    match inv {
        ZirEdgeInvertibility::Bijective => 1,
        ZirEdgeInvertibility::Injective => 2,
        ZirEdgeInvertibility::FinitelyInvertible => 3,
        ZirEdgeInvertibility::Backlinked => 4,
    }
}

pub(crate) fn decode_inv(r: &mut BinReader<'_>) -> Result<ZirEdgeInvertibility, CodecError> {
    let off = r.pos;
    match r.read_u8()? {
        1 => Ok(ZirEdgeInvertibility::Bijective),
        2 => Ok(ZirEdgeInvertibility::Injective),
        3 => Ok(ZirEdgeInvertibility::FinitelyInvertible),
        4 => Ok(ZirEdgeInvertibility::Backlinked),
        tag => Err(CodecError::UnknownTag {
            offset: off,
            what: "edge_invertibility",
            tag,
        }),
    }
}

pub(crate) const fn encode_grade(g: ZirProofGrade) -> u8 {
    match g {
        ZirProofGrade::Axiom => 1,
        ZirProofGrade::CheckedExhaustive => 2,
        ZirProofGrade::Proved => 3,
        ZirProofGrade::Bounded => 4,
        ZirProofGrade::Obligated => 5,
        ZirProofGrade::Assumed => 6,
        ZirProofGrade::Unknown => 7,
    }
}

pub(crate) fn decode_grade(r: &mut BinReader<'_>) -> Result<ZirProofGrade, CodecError> {
    let off = r.pos;
    match r.read_u8()? {
        1 => Ok(ZirProofGrade::Axiom),
        2 => Ok(ZirProofGrade::CheckedExhaustive),
        3 => Ok(ZirProofGrade::Proved),
        4 => Ok(ZirProofGrade::Bounded),
        5 => Ok(ZirProofGrade::Obligated),
        6 => Ok(ZirProofGrade::Assumed),
        7 => Ok(ZirProofGrade::Unknown),
        tag => Err(CodecError::UnknownTag {
            offset: off,
            what: "proof_grade",
            tag,
        }),
    }
}
