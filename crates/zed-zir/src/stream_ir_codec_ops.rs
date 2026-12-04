//! Operator, effect, order, key-extractor, and witness binary codec helpers
//! supporting [`crate::stream_ir_codec`] (`R5-03/ddg-zir-ir`).

#![forbid(unsafe_code)]

use zed_hash::Digest;

use crate::codec_bin_dec_reader::BinReader;
use crate::codec_bin_nodes::{write_u32, write_u64};
use crate::error::CodecError;
use crate::remap::{ZirCatalogEntry, ZirEdgeInvertibility, ZirProofGrade};
use crate::stream_ir::{
    KeyExtractorOp, OrderTag, StreamEffect, StreamFoldOp, StreamInjectivityWitness, StreamMapOp,
    StreamPredOp,
};

pub(crate) fn write_order(out: &mut Vec<u8>, order: OrderTag) {
    match order {
        OrderTag::Lex => out.push(0),
        OrderTag::Wave => out.push(1),
        OrderTag::Arrival => out.push(2),
        OrderTag::CustomComparator(fp) => {
            out.push(3);
            write_u64(out, fp);
        }
    }
}

pub(crate) fn read_order(r: &mut BinReader<'_>) -> Result<OrderTag, CodecError> {
    let off = r.pos;
    match r.read_u8()? {
        0 => Ok(OrderTag::Lex),
        1 => Ok(OrderTag::Wave),
        2 => Ok(OrderTag::Arrival),
        3 => Ok(OrderTag::CustomComparator(r.read_u64()?)),
        tag => Err(CodecError::UnknownTag {
            offset: off,
            what: "stream_order",
            tag,
        }),
    }
}

pub(crate) fn write_effect(out: &mut Vec<u8>, effect: StreamEffect) {
    match effect {
        StreamEffect::Pure => out.push(0),
        StreamEffect::MayFailPure { failure_tag } => {
            out.push(1);
            write_u32(out, failure_tag);
        }
        StreamEffect::Impure { port_id } => {
            out.push(2);
            write_u32(out, port_id);
        }
    }
}

pub(crate) fn read_effect(r: &mut BinReader<'_>) -> Result<StreamEffect, CodecError> {
    let off = r.pos;
    match r.read_u8()? {
        0 => Ok(StreamEffect::Pure),
        1 => Ok(StreamEffect::MayFailPure {
            failure_tag: r.read_u32()?,
        }),
        2 => Ok(StreamEffect::Impure {
            port_id: r.read_u32()?,
        }),
        tag => Err(CodecError::UnknownTag {
            offset: off,
            what: "stream_effect",
            tag,
        }),
    }
}

pub(crate) fn write_map_op(out: &mut Vec<u8>, op: StreamMapOp) {
    match op {
        StreamMapOp::Identity => out.push(0),
        StreamMapOp::AddConst(c) => {
            out.push(1);
            write_u64(out, c.cast_unsigned());
        }
        StreamMapOp::MulConst(c) => {
            out.push(2);
            write_u64(out, c.cast_unsigned());
        }
        StreamMapOp::CheckedDivConst(d) => {
            out.push(3);
            write_u64(out, d.cast_unsigned());
        }
        StreamMapOp::KeyAffine { slope, offset } => {
            out.push(4);
            write_u64(out, slope.cast_unsigned());
            write_u64(out, offset.cast_unsigned());
        }
        StreamMapOp::KeyMod { modulus } => {
            out.push(5);
            write_u64(out, modulus.cast_unsigned());
        }
        StreamMapOp::TagValue(t) => {
            out.push(6);
            write_u32(out, t);
        }
        StreamMapOp::ExternalPort { port_id } => {
            out.push(7);
            write_u32(out, port_id);
        }
    }
}

pub(crate) fn read_map_op(r: &mut BinReader<'_>) -> Result<StreamMapOp, CodecError> {
    let off = r.pos;
    match r.read_u8()? {
        0 => Ok(StreamMapOp::Identity),
        1 => Ok(StreamMapOp::AddConst(r.read_i64()?)),
        2 => Ok(StreamMapOp::MulConst(r.read_i64()?)),
        3 => Ok(StreamMapOp::CheckedDivConst(r.read_i64()?)),
        4 => Ok(StreamMapOp::KeyAffine {
            slope: r.read_i64()?,
            offset: r.read_i64()?,
        }),
        5 => Ok(StreamMapOp::KeyMod {
            modulus: r.read_i64()?,
        }),
        6 => Ok(StreamMapOp::TagValue(r.read_u32()?)),
        7 => Ok(StreamMapOp::ExternalPort {
            port_id: r.read_u32()?,
        }),
        tag => Err(CodecError::UnknownTag {
            offset: off,
            what: "stream_map_op",
            tag,
        }),
    }
}

pub(crate) fn write_pred_op(out: &mut Vec<u8>, pred: StreamPredOp) {
    match pred {
        StreamPredOp::AlwaysTrue => out.push(0),
        StreamPredOp::ValueGt(t) => {
            out.push(1);
            write_u64(out, t.cast_unsigned());
        }
        StreamPredOp::ValueLt(t) => {
            out.push(2);
            write_u64(out, t.cast_unsigned());
        }
        StreamPredOp::ValueModEq { modulus, rem } => {
            out.push(3);
            write_u64(out, modulus.cast_unsigned());
            write_u64(out, rem.cast_unsigned());
        }
        StreamPredOp::KeyGe(t) => {
            out.push(4);
            write_u64(out, t.cast_unsigned());
        }
        StreamPredOp::KeyLt(t) => {
            out.push(5);
            write_u64(out, t.cast_unsigned());
        }
    }
}

pub(crate) fn read_pred_op(r: &mut BinReader<'_>) -> Result<StreamPredOp, CodecError> {
    let off = r.pos;
    match r.read_u8()? {
        0 => Ok(StreamPredOp::AlwaysTrue),
        1 => Ok(StreamPredOp::ValueGt(r.read_i64()?)),
        2 => Ok(StreamPredOp::ValueLt(r.read_i64()?)),
        3 => Ok(StreamPredOp::ValueModEq {
            modulus: r.read_i64()?,
            rem: r.read_i64()?,
        }),
        4 => Ok(StreamPredOp::KeyGe(r.read_i64()?)),
        5 => Ok(StreamPredOp::KeyLt(r.read_i64()?)),
        tag => Err(CodecError::UnknownTag {
            offset: off,
            what: "stream_pred_op",
            tag,
        }),
    }
}

pub(crate) fn write_key_extractor(out: &mut Vec<u8>, ke: KeyExtractorOp) {
    match ke {
        KeyExtractorOp::IdentityKey => out.push(0),
        KeyExtractorOp::AffineKey { slope, offset } => {
            out.push(1);
            write_u64(out, slope.cast_unsigned());
            write_u64(out, offset.cast_unsigned());
        }
        KeyExtractorOp::ModBucket { modulus } => {
            out.push(2);
            write_u64(out, modulus.cast_unsigned());
        }
        KeyExtractorOp::ValueAsKey => out.push(3),
        KeyExtractorOp::CustomKey { op_hash } => {
            out.push(4);
            out.extend_from_slice(op_hash.as_bytes());
        }
    }
}

pub(crate) fn read_key_extractor(r: &mut BinReader<'_>) -> Result<KeyExtractorOp, CodecError> {
    let off = r.pos;
    match r.read_u8()? {
        0 => Ok(KeyExtractorOp::IdentityKey),
        1 => Ok(KeyExtractorOp::AffineKey {
            slope: r.read_i64()?,
            offset: r.read_i64()?,
        }),
        2 => Ok(KeyExtractorOp::ModBucket {
            modulus: r.read_i64()?,
        }),
        3 => Ok(KeyExtractorOp::ValueAsKey),
        4 => {
            let mut raw = [0u8; 32];
            raw.copy_from_slice(r.read_slice(32)?);
            Ok(KeyExtractorOp::CustomKey {
                op_hash: Digest::from_bytes(raw),
            })
        }
        tag => Err(CodecError::UnknownTag {
            offset: off,
            what: "stream_key_extractor",
            tag,
        }),
    }
}

pub(crate) fn write_inv(out: &mut Vec<u8>, inv: ZirEdgeInvertibility) {
    out.push(match inv {
        ZirEdgeInvertibility::Bijective => 0,
        ZirEdgeInvertibility::Injective => 1,
        ZirEdgeInvertibility::FinitelyInvertible => 2,
        ZirEdgeInvertibility::Backlinked => 3,
    });
}

pub(crate) fn read_inv(r: &mut BinReader<'_>) -> Result<ZirEdgeInvertibility, CodecError> {
    let off = r.pos;
    match r.read_u8()? {
        0 => Ok(ZirEdgeInvertibility::Bijective),
        1 => Ok(ZirEdgeInvertibility::Injective),
        2 => Ok(ZirEdgeInvertibility::FinitelyInvertible),
        3 => Ok(ZirEdgeInvertibility::Backlinked),
        tag => Err(CodecError::UnknownTag {
            offset: off,
            what: "stream_invertibility",
            tag,
        }),
    }
}

pub(crate) fn write_witness(out: &mut Vec<u8>, witness: Option<&StreamInjectivityWitness>) {
    match witness {
        None => out.push(0),
        Some(w) => {
            out.push(1);
            out.push(w.catalog_entry.number());
            write_inv(out, w.invertibility);
            out.push(match w.grade {
                ZirProofGrade::Axiom => 0,
                ZirProofGrade::CheckedExhaustive => 1,
                ZirProofGrade::Proved => 2,
                ZirProofGrade::Bounded => 3,
                ZirProofGrade::Obligated => 4,
                ZirProofGrade::Assumed => 5,
                ZirProofGrade::Unknown => 6,
            });
            out.push(u8::from(w.requires_collision_atom));
            out.extend_from_slice(w.cert_digest.as_bytes());
        }
    }
}

pub(crate) fn read_witness(
    r: &mut BinReader<'_>,
) -> Result<Option<StreamInjectivityWitness>, CodecError> {
    let off = r.pos;
    match r.read_u8()? {
        0 => Ok(None),
        1 => {
            let e_off = r.pos;
            let num = r.read_u8()?;
            let catalog_entry =
                ZirCatalogEntry::from_number(num).ok_or(CodecError::UnknownTag {
                    offset: e_off,
                    what: "stream_catalog_entry",
                    tag: num,
                })?;
            let invertibility = read_inv(r)?;
            let g_off = r.pos;
            let grade = match r.read_u8()? {
                0 => ZirProofGrade::Axiom,
                1 => ZirProofGrade::CheckedExhaustive,
                2 => ZirProofGrade::Proved,
                3 => ZirProofGrade::Bounded,
                4 => ZirProofGrade::Obligated,
                5 => ZirProofGrade::Assumed,
                6 => ZirProofGrade::Unknown,
                tag => {
                    return Err(CodecError::UnknownTag {
                        offset: g_off,
                        what: "stream_proof_grade",
                        tag,
                    });
                }
            };
            let requires_collision_atom = r.read_bool()?;
            let mut raw = [0u8; 32];
            raw.copy_from_slice(r.read_slice(32)?);
            Ok(Some(StreamInjectivityWitness {
                catalog_entry,
                invertibility,
                grade,
                requires_collision_atom,
                cert_digest: Digest::from_bytes(raw),
            }))
        }
        tag => Err(CodecError::UnknownTag {
            offset: off,
            what: "opt_stream_witness",
            tag,
        }),
    }
}

pub(crate) fn write_fold_op(out: &mut Vec<u8>, op: StreamFoldOp) {
    out.push(match op {
        StreamFoldOp::SumWeighted => 0,
        StreamFoldOp::CountWeighted => 1,
        StreamFoldOp::MinValue => 2,
        StreamFoldOp::MaxValue => 3,
    });
}

pub(crate) fn read_fold_op(r: &mut BinReader<'_>) -> Result<StreamFoldOp, CodecError> {
    let off = r.pos;
    match r.read_u8()? {
        0 => Ok(StreamFoldOp::SumWeighted),
        1 => Ok(StreamFoldOp::CountWeighted),
        2 => Ok(StreamFoldOp::MinValue),
        3 => Ok(StreamFoldOp::MaxValue),
        tag => Err(CodecError::UnknownTag {
            offset: off,
            what: "stream_fold_op",
            tag,
        }),
    }
}
