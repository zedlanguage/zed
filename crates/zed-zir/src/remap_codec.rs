//! Versioned binary encoder and anti-OOM iterative decoder for [`ZirModule::remaps`].

use zed_hash::Digest;
use zed_intern::SymId;
use zed_num::Rat;

use crate::codec_bin::SymEncoder;
use crate::codec_bin_dec_reader::BinReader;
use crate::codec_bin_nodes::{write_int, write_len, write_u32};
use crate::error::CodecError;
use crate::ir::{NodeId, ZirModule};
use crate::keypath_codec::{read_transform, write_transform};
use crate::remap::{
    EmptyLevelPolicy, NodeRemapInfo, RemapMoveKind, ZirCatalogEntry, ZirClassesMode,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirProofGrade, ZirRemapOp, ZirWitnessDetail,
};

/// Minimum encoded byte width of one [`ZirInjectivityCert`] node (44 bytes).
const MIN_CERT_BYTES: usize = 44;

/// Records all symbols referenced by `module.remaps` into `syms` iteratively.
pub(crate) fn collect_remap_syms(module: &ZirModule, syms: &mut SymEncoder) {
    if module.remaps.is_empty() {
        return;
    }
    let mut stack: Vec<&ZirInjectivityCert> = Vec::new();
    for info in &module.remaps {
        if let Some(cert) = &info.cert {
            stack.push(cert);
        }
    }
    while let Some(cert) = stack.pop() {
        match cert.detail {
            ZirWitnessDetail::Tagged(s) | ZirWitnessDetail::UniqueField { field: s, .. } => {
                syms.record(s);
            }
            _ => {}
        }
        for sub in &cert.sub_witnesses {
            stack.push(sub);
        }
    }
}

/// Appends the binary remaps section to `out`.
pub(crate) fn write_remaps(out: &mut Vec<u8>, module: &ZirModule, syms: &SymEncoder) {
    write_len(out, module.remaps.len());
    for info in &module.remaps {
        write_u32(out, info.node.0);
        write_remap_op(out, info.op);
        write_transform(out, &info.lineage);
        out.push(match info.empty_level_policy {
            EmptyLevelPolicy::PreserveEmpty => 0,
            EmptyLevelPolicy::DropExplicit => 1,
        });
        out.push(u8::from(info.may_collide));
        match &info.cert {
            None => out.push(0),
            Some(cert) => {
                out.push(1);
                write_cert_iter(out, cert, syms);
            }
        }
    }
}

fn write_remap_op(out: &mut Vec<u8>, op: ZirRemapOp) {
    match op {
        ZirRemapOp::Reindex {
            move_kind,
            has_val_fn,
        } => {
            out.push(0);
            match move_kind {
                RemapMoveKind::Repack => out.push(0),
                RemapMoveKind::Widen => out.push(1),
                RemapMoveKind::Truncate { reduced } => {
                    out.push(2);
                    out.push(u8::from(reduced));
                }
            }
            out.push(u8::from(has_val_fn));
        }
        ZirRemapOp::Group => out.push(1),
        ZirRemapOp::Discard { top_down } => {
            out.push(2);
            out.push(u8::from(top_down));
        }
        ZirRemapOp::Inverse => out.push(3),
        ZirRemapOp::Image => out.push(4),
        ZirRemapOp::Classes(mode) => {
            out.push(5);
            out.push(match mode {
                ZirClassesMode::PairSeq => 0,
                ZirClassesMode::PairSet => 1,
                ZirClassesMode::LinkMap => 2,
                ZirClassesMode::AdjMap => 3,
            });
        }
    }
}

fn write_cert_iter(out: &mut Vec<u8>, root: &ZirInjectivityCert, syms: &SymEncoder) {
    let mut stack = vec![root];
    while let Some(cert) = stack.pop() {
        write_u32(out, cert.catalog_version);
        out.push(cert.entry.number());
        out.push(encode_inv(cert.invertibility));
        out.push(u8::from(cert.requires_collision_atom));
        out.extend_from_slice(cert.digest.as_bytes());
        write_detail(out, &cert.detail, syms);
        write_len(out, cert.sub_witnesses.len());
        for sub in cert.sub_witnesses.iter().rev() {
            stack.push(sub);
        }
    }
}

fn write_detail(out: &mut Vec<u8>, detail: &ZirWitnessDetail, syms: &SymEncoder) {
    match detail {
        ZirWitnessDetail::Identity => out.push(1),
        ZirWitnessDetail::Tagged(s) => {
            out.push(2);
            write_u32(out, syms.lookup(*s));
        }
        ZirWitnessDetail::Permutation(order) => {
            out.push(3);
            write_len(out, order.len());
            for &c in order {
                write_u32(out, c);
            }
        }
        ZirWitnessDetail::ComponentProduct { groups } => {
            out.push(4);
            write_u32(out, *groups);
        }
        ZirWitnessDetail::Residue { output_arity } => {
            out.push(5);
            write_u32(out, *output_arity);
        }
        ZirWitnessDetail::MonotoneIntAffine { slope, offset } => {
            out.push(6);
            write_int(out, slope);
            write_int(out, offset);
        }
        ZirWitnessDetail::MonotoneRatAffine { slope, offset } => {
            out.push(7);
            write_int(out, slope.num_ref());
            write_int(out, slope.den_ref());
            write_int(out, offset.num_ref());
            write_int(out, offset.den_ref());
        }
        ZirWitnessDetail::MonotonePower { exp } => {
            out.push(8);
            write_u32(out, *exp);
        }
        ZirWitnessDetail::PiecewiseMonotone { branch_count } => {
            out.push(9);
            write_u32(out, *branch_count);
        }
        ZirWitnessDetail::ContiguousMod { modulus } => {
            out.push(10);
            write_int(out, modulus);
        }
        ZirWitnessDetail::EuclideanStride { stride } => {
            out.push(11);
            write_int(out, stride);
        }
        ZirWitnessDetail::EuclideanUnpack { divisor } => {
            out.push(12);
            write_int(out, divisor);
        }
        ZirWitnessDetail::AffineRank { rank, rows } => {
            out.push(13);
            write_u32(out, *rank);
            write_u32(out, *rows);
        }
        ZirWitnessDetail::VerifiedCall { target_id, grade } => {
            out.push(14);
            write_u32(out, *target_id);
            out.push(encode_grade(*grade));
        }
        ZirWitnessDetail::UniqueField {
            field,
            grade,
            transactional,
        } => {
            out.push(15);
            write_u32(out, syms.lookup(*field));
            out.push(encode_grade(*grade));
            out.push(u8::from(*transactional));
        }
        ZirWitnessDetail::ExhaustiveLiteral { entry_count } => {
            out.push(16);
            write_u32(out, *entry_count);
        }
    }
}

/// Decodes the bounds-checked binary remaps section into `module.remaps`.
pub(crate) fn read_remaps(
    r: &mut BinReader<'_>,
    syms: &[SymId],
    module: &mut ZirModule,
) -> Result<(), CodecError> {
    let count = r.read_count(9)?;
    module.remaps.reserve(count);
    for _ in 0..count {
        let node = NodeId(r.read_u32()?);
        let op = read_remap_op(r)?;
        let lineage = read_transform(r)?;
        let pol_off = r.pos;
        let empty_level_policy = match r.read_u8()? {
            0 => EmptyLevelPolicy::PreserveEmpty,
            1 => EmptyLevelPolicy::DropExplicit,
            tag => {
                return Err(CodecError::UnknownTag {
                    offset: pol_off,
                    what: "empty_level_policy",
                    tag,
                });
            }
        };
        let may_collide = r.read_bool()?;
        let has_cert = r.read_bool()?;
        let cert = if has_cert {
            Some(read_cert_iter(r, syms)?)
        } else {
            None
        };
        module.remaps.push(NodeRemapInfo {
            node,
            op,
            cert,
            lineage,
            empty_level_policy,
            may_collide,
        });
    }
    Ok(())
}

fn read_remap_op(r: &mut BinReader<'_>) -> Result<ZirRemapOp, CodecError> {
    let off = r.pos;
    match r.read_u8()? {
        0 => {
            let m_off = r.pos;
            let move_kind = match r.read_u8()? {
                0 => RemapMoveKind::Repack,
                1 => RemapMoveKind::Widen,
                2 => RemapMoveKind::Truncate {
                    reduced: r.read_bool()?,
                },
                tag => {
                    return Err(CodecError::UnknownTag {
                        offset: m_off,
                        what: "remap_move_kind",
                        tag,
                    });
                }
            };
            let has_val_fn = r.read_bool()?;
            Ok(ZirRemapOp::Reindex {
                move_kind,
                has_val_fn,
            })
        }
        1 => Ok(ZirRemapOp::Group),
        2 => Ok(ZirRemapOp::Discard {
            top_down: r.read_bool()?,
        }),
        3 => Ok(ZirRemapOp::Inverse),
        4 => Ok(ZirRemapOp::Image),
        5 => {
            let m_off = r.pos;
            let mode = match r.read_u8()? {
                0 => ZirClassesMode::PairSeq,
                1 => ZirClassesMode::PairSet,
                2 => ZirClassesMode::LinkMap,
                3 => ZirClassesMode::AdjMap,
                tag => {
                    return Err(CodecError::UnknownTag {
                        offset: m_off,
                        what: "classes_mode",
                        tag,
                    });
                }
            };
            Ok(ZirRemapOp::Classes(mode))
        }
        tag => Err(CodecError::UnknownTag {
            offset: off,
            what: "remap_op",
            tag,
        }),
    }
}

struct CertFrame {
    cert: ZirInjectivityCert,
    remaining: usize,
}

fn read_cert_iter(r: &mut BinReader<'_>, syms: &[SymId]) -> Result<ZirInjectivityCert, CodecError> {
    let mut parents: Vec<CertFrame> = Vec::new();
    let mut pending_certs: usize = 1;
    loop {
        let mut cur = read_cert_header(r, syms, &mut pending_certs)?;
        loop {
            if cur.remaining > 0 {
                parents.push(cur);
                break;
            }
            if let Some(mut parent) = parents.pop() {
                parent.cert.sub_witnesses.push(cur.cert);
                parent.remaining -= 1;
                cur = parent;
            } else {
                return Ok(cur.cert);
            }
        }
    }
}

fn read_cert_header(
    r: &mut BinReader<'_>,
    syms: &[SymId],
    pending_certs: &mut usize,
) -> Result<CertFrame, CodecError> {
    *pending_certs = pending_certs.saturating_sub(1);
    let catalog_version = r.read_u32()?;
    let entry_off = r.pos;
    let entry_raw = r.read_u8()?;
    let entry = ZirCatalogEntry::from_number(entry_raw).ok_or(CodecError::UnknownTag {
        offset: entry_off,
        what: "catalog_entry",
        tag: entry_raw,
    })?;
    let invertibility = decode_inv(r)?;
    let requires_collision_atom = r.read_bool()?;
    let digest_bytes = r.read_slice(32)?;
    let mut arr = [0u8; 32];
    arr.copy_from_slice(digest_bytes);
    let digest = Digest::from_bytes(arr);
    let detail = read_detail(r, syms)?;
    let sub_off = r.pos;
    let sub_count = r.read_u32()? as usize;
    let next_pending = pending_certs.saturating_add(sub_count);
    if next_pending > r.remaining() / MIN_CERT_BYTES {
        return Err(CodecError::Truncated {
            offset: sub_off,
            needed: next_pending.saturating_mul(MIN_CERT_BYTES),
            remaining: r.remaining(),
        });
    }
    *pending_certs = next_pending;
    Ok(CertFrame {
        cert: ZirInjectivityCert {
            catalog_version,
            entry,
            invertibility,
            requires_collision_atom,
            digest,
            detail,
            sub_witnesses: Vec::with_capacity(sub_count),
        },
        remaining: sub_count,
    })
}

fn read_detail(r: &mut BinReader<'_>, syms: &[SymId]) -> Result<ZirWitnessDetail, CodecError> {
    let off = r.pos;
    match r.read_u8()? {
        1 => Ok(ZirWitnessDetail::Identity),
        2 => Ok(ZirWitnessDetail::Tagged(r.read_sym(syms)?)),
        3 => {
            let len = r.read_count(4)?;
            let mut order = Vec::with_capacity(len);
            for _ in 0..len {
                order.push(r.read_u32()?);
            }
            Ok(ZirWitnessDetail::Permutation(order))
        }
        4 => Ok(ZirWitnessDetail::ComponentProduct {
            groups: r.read_u32()?,
        }),
        5 => Ok(ZirWitnessDetail::Residue {
            output_arity: r.read_u32()?,
        }),
        6 => Ok(ZirWitnessDetail::MonotoneIntAffine {
            slope: r.read_int()?,
            offset: r.read_int()?,
        }),
        7 => read_rat_affine_detail(r, off),
        8 => Ok(ZirWitnessDetail::MonotonePower { exp: r.read_u32()? }),
        9 => Ok(ZirWitnessDetail::PiecewiseMonotone {
            branch_count: r.read_u32()?,
        }),
        10 => Ok(ZirWitnessDetail::ContiguousMod {
            modulus: r.read_int()?,
        }),
        11 => Ok(ZirWitnessDetail::EuclideanStride {
            stride: r.read_int()?,
        }),
        12 => Ok(ZirWitnessDetail::EuclideanUnpack {
            divisor: r.read_int()?,
        }),
        13 => Ok(ZirWitnessDetail::AffineRank {
            rank: r.read_u32()?,
            rows: r.read_u32()?,
        }),
        14 => Ok(ZirWitnessDetail::VerifiedCall {
            target_id: r.read_u32()?,
            grade: decode_grade(r)?,
        }),
        15 => Ok(ZirWitnessDetail::UniqueField {
            field: r.read_sym(syms)?,
            grade: decode_grade(r)?,
            transactional: r.read_bool()?,
        }),
        16 => Ok(ZirWitnessDetail::ExhaustiveLiteral {
            entry_count: r.read_u32()?,
        }),
        tag => Err(CodecError::UnknownTag {
            offset: off,
            what: "witness_detail",
            tag,
        }),
    }
}

fn read_rat_affine_detail(
    r: &mut BinReader<'_>,
    off: usize,
) -> Result<ZirWitnessDetail, CodecError> {
    let sn = r.read_int()?;
    let sd = r.read_int()?;
    let slope = Rat::new(sn, sd).map_err(|_| CodecError::InvalidRatDenominator { offset: off })?;
    let on = r.read_int()?;
    let od = r.read_int()?;
    let offset = Rat::new(on, od).map_err(|_| CodecError::InvalidRatDenominator { offset: off })?;
    Ok(ZirWitnessDetail::MonotoneRatAffine { slope, offset })
}

const fn encode_inv(inv: ZirEdgeInvertibility) -> u8 {
    match inv {
        ZirEdgeInvertibility::Bijective => 1,
        ZirEdgeInvertibility::Injective => 2,
        ZirEdgeInvertibility::FinitelyInvertible => 3,
        ZirEdgeInvertibility::Backlinked => 4,
    }
}

fn decode_inv(r: &mut BinReader<'_>) -> Result<ZirEdgeInvertibility, CodecError> {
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

const fn encode_grade(g: ZirProofGrade) -> u8 {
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

fn decode_grade(r: &mut BinReader<'_>) -> Result<ZirProofGrade, CodecError> {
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
