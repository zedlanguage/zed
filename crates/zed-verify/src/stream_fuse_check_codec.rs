//! Canonical deterministic binary codec and BLAKE3 digests for [`StreamFuseCert`]
//! (`R5-02a/stream-fuse`, `KIND_STREAM_FUSE_CERT = 5`).
//!
//! Layout: `b"ZEDVCERT"`, little-endian `u16` format version (`CERT_FORMAT_VERSION`),
//! `u8` kind tag (`KIND_STREAM_FUSE_CERT = 5`), `before_digest`, `after_digest`,
//! `final_chain_digest`, bounded `steps` sequence, and trailing 32-byte `cert_digest`.

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_zir::{
    ArrangementKey, OrderTag, StreamInjectivityWitness, StreamStageId, WaveScopeDepth,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirProofGrade,
};

use crate::cert::CERT_FORMAT_VERSION;
use crate::cert_codec::CERT_MAGIC;
use crate::cert_error::CertError;
use crate::codec::{Reader, Writer};

use super::{StreamFuseCert, StreamFuseStep, StreamFuseStepKind};

/// Reserved kind tag of an encoded [`StreamFuseCert`] inside `b"ZEDVCERT"`.
pub const KIND_STREAM_FUSE_CERT: u8 = 5;

/// Framed `Domain::Zir` BLAKE3 tag for whole [`StreamFuseCert`] digests.
pub const STREAM_FUSE_CERT_HASH_TAG: &str = "zed.verify.stream_fuse.cert.v1";

/// Framed `Domain::Zir` BLAKE3 tag for rolling per-step transcript digests.
pub const STREAM_FUSE_STEP_HASH_TAG: &str = "zed.verify.stream_fuse.step.v1";

/// Hard anti-OOM upper bound on transformation steps in one [`StreamFuseCert`].
pub const MAX_STREAM_FUSE_STEPS: usize = 65_536;

/// Hard anti-OOM upper bound on stage identifiers inside one `PushPullFuse` chain.
pub const MAX_FUSED_CHAIN_STEPS: usize = 4_096;

/// Minimum encoded byte size of one [`StreamFuseStep`] (`2` digests + kind tag + 2 varints).
const MIN_STEP_ENCODED_BYTES: usize = 67;

/// Computes the canonical rolling transcript digest for one [`StreamFuseStep`].
#[must_use]
pub fn compute_stream_fuse_step_digest(
    before_chain_digest: Digest,
    kind: &StreamFuseStepKind,
) -> Digest {
    let mut w = Writer::default();
    w.digest(&before_chain_digest);
    write_step_kind(&mut w, kind);
    let payload = w.into_bytes();
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(STREAM_FUSE_STEP_HASH_TAG);
    h.write_bytes(&payload);
    h.finish()
}

/// Computes the canonical framed `Domain::Zir` BLAKE3-256 digest committing
/// `(before_digest, after_digest, final_chain_digest, steps)`.
#[must_use]
pub fn compute_stream_fuse_cert_digest(cert: &StreamFuseCert) -> Digest {
    let mut w = Writer::default();
    write_cert_body(&mut w, cert);
    let payload = w.into_bytes();
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(STREAM_FUSE_CERT_HASH_TAG);
    h.write_bytes(&payload);
    h.finish()
}

/// Encodes `cert` into its unique canonical binary byte string.
#[must_use]
pub fn encode_stream_fuse_cert(cert: &StreamFuseCert) -> Vec<u8> {
    let mut w = Writer::default();
    w.raw(&CERT_MAGIC);
    w.raw(&CERT_FORMAT_VERSION.to_le_bytes());
    w.tag(KIND_STREAM_FUSE_CERT);
    write_cert_body(&mut w, cert);
    w.digest(&cert.cert_digest);
    w.into_bytes()
}

/// Decodes a canonical [`StreamFuseCert`] byte string with strict anti-OOM bounds.
///
/// # Errors
/// Returns [`CertError`] on malformed, truncated, non-canonical, oversized, or
/// trailing-byte input.
pub fn decode_stream_fuse_cert(bytes: &[u8]) -> Result<StreamFuseCert, CertError> {
    let mut r = Reader::new(bytes);
    let hdr = r.take(CERT_MAGIC.len())?;
    if hdr != CERT_MAGIC {
        return Err(CertError::BadMagic);
    }
    let ver_bytes = r.take(2)?;
    let ver = u16::from_le_bytes([ver_bytes[0], ver_bytes[1]]);
    if ver != CERT_FORMAT_VERSION {
        return Err(CertError::UnsupportedVersion { found: ver });
    }
    let kind = r.byte()?;
    if kind != KIND_STREAM_FUSE_CERT {
        return Err(CertError::WrongKind {
            expected: KIND_STREAM_FUSE_CERT,
            found: kind,
        });
    }
    let before_digest = r.digest()?;
    let after_digest = r.digest()?;
    let final_chain_digest = r.digest()?;
    let count_offset = r.offset();
    let step_count = r.count_min(MIN_STEP_ENCODED_BYTES)?;
    if step_count > MAX_STREAM_FUSE_STEPS {
        return Err(CertError::LengthExceedsInput {
            offset: count_offset,
            declared: step_count as u64,
        });
    }
    let mut steps = Vec::with_capacity(step_count);
    for _ in 0..step_count {
        steps.push(read_step(&mut r)?);
    }
    let cert_digest = r.digest()?;
    r.finish()?;
    Ok(StreamFuseCert {
        before_digest,
        after_digest,
        final_chain_digest,
        steps,
        cert_digest,
    })
}

fn write_cert_body(w: &mut Writer, cert: &StreamFuseCert) {
    w.digest(&cert.before_digest);
    w.digest(&cert.after_digest);
    w.digest(&cert.final_chain_digest);
    w.count(cert.steps.len());
    for step in &cert.steps {
        write_step_kind(w, &step.kind);
        w.digest(&step.before_chain_digest);
        w.digest(&step.after_chain_digest);
    }
}

fn write_step_kind(w: &mut Writer, kind: &StreamFuseStepKind) {
    match kind {
        StreamFuseStepKind::ShareArrangement {
            duplicate_stage,
            canonical_stage,
            arrangement_key,
            region_id,
            scope,
            order,
        } => {
            w.tag(0);
            w.u32v(duplicate_stage.0);
            w.u32v(canonical_stage.0);
            w.digest(&arrangement_key.0);
            w.u32v(*region_id);
            w.uvarint(u64::from(scope.0));
            write_order_tag(w, *order);
        }
        StreamFuseStepKind::OneSidedJoin {
            join_stage,
            is_semijoin,
            ephemeral_stream,
            indexed_arrangement,
            eliminated_arrangement,
        } => {
            w.tag(1);
            w.u32v(join_stage.0);
            w.tag(u8::from(*is_semijoin));
            w.u32v(ephemeral_stream.0);
            w.u32v(indexed_arrangement.0);
            write_opt_stage(w, *eliminated_arrangement);
        }
        StreamFuseStepKind::ElideDistinct {
            distinct_stage,
            upstream_stage,
            witness_stage,
            witness,
        } => {
            w.tag(2);
            w.u32v(distinct_stage.0);
            w.u32v(upstream_stage.0);
            write_opt_stage(w, *witness_stage);
            write_opt_witness(w, witness.as_ref());
        }
        StreamFuseStepKind::PushPullFuse {
            stage_ids,
            has_terminal_fold,
        } => {
            w.tag(3);
            w.count(stage_ids.len());
            for id in stage_ids {
                w.u32v(id.0);
            }
            w.tag(u8::from(*has_terminal_fold));
        }
    }
}

fn write_order_tag(w: &mut Writer, order: OrderTag) {
    match order {
        OrderTag::Lex => w.tag(0),
        OrderTag::Wave => w.tag(1),
        OrderTag::Arrival => w.tag(2),
        OrderTag::CustomComparator(fp) => {
            w.tag(3);
            w.uvarint(fp);
        }
    }
}

fn write_opt_stage(w: &mut Writer, stage: Option<StreamStageId>) {
    match stage {
        None => w.tag(0),
        Some(id) => {
            w.tag(1);
            w.u32v(id.0);
        }
    }
}

fn write_opt_witness(w: &mut Writer, witness: Option<&StreamInjectivityWitness>) {
    match witness {
        None => w.tag(0),
        Some(wit) => {
            w.tag(1);
            w.tag(wit.catalog_entry.number());
            w.tag(match wit.invertibility {
                ZirEdgeInvertibility::Bijective => 0,
                ZirEdgeInvertibility::Injective => 1,
                ZirEdgeInvertibility::FinitelyInvertible => 2,
                ZirEdgeInvertibility::Backlinked => 3,
            });
            w.tag(match wit.grade {
                ZirProofGrade::Axiom => 0,
                ZirProofGrade::CheckedExhaustive => 1,
                ZirProofGrade::Proved => 2,
                ZirProofGrade::Bounded => 3,
                ZirProofGrade::Obligated => 4,
                ZirProofGrade::Assumed => 5,
                ZirProofGrade::Unknown => 6,
            });
            w.tag(u8::from(wit.requires_collision_atom));
            w.digest(&wit.cert_digest);
        }
    }
}

fn read_step(r: &mut Reader<'_>) -> Result<StreamFuseStep, CertError> {
    let kind = read_step_kind(r)?;
    let before_chain_digest = r.digest()?;
    let after_chain_digest = r.digest()?;
    Ok(StreamFuseStep {
        kind,
        before_chain_digest,
        after_chain_digest,
    })
}

fn read_step_kind(r: &mut Reader<'_>) -> Result<StreamFuseStepKind, CertError> {
    let tag_off = r.offset();
    match r.byte()? {
        0 => {
            let duplicate_stage = StreamStageId(r.u32v()?);
            let canonical_stage = StreamStageId(r.u32v()?);
            let arrangement_key = ArrangementKey(r.digest()?);
            let region_id = r.u32v()?;
            let scope_off = r.offset();
            let scope_u64 = r.uvarint()?;
            let scope = u16::try_from(scope_u64)
                .map(WaveScopeDepth)
                .map_err(|_| CertError::VarintOutOfRange { offset: scope_off })?;
            let order = read_order_tag(r)?;
            Ok(StreamFuseStepKind::ShareArrangement {
                duplicate_stage,
                canonical_stage,
                arrangement_key,
                region_id,
                scope,
                order,
            })
        }
        1 => {
            let join_stage = StreamStageId(r.u32v()?);
            let is_semijoin = read_bool(r)?;
            let ephemeral_stream = StreamStageId(r.u32v()?);
            let indexed_arrangement = StreamStageId(r.u32v()?);
            let eliminated_arrangement = read_opt_stage(r)?;
            Ok(StreamFuseStepKind::OneSidedJoin {
                join_stage,
                is_semijoin,
                ephemeral_stream,
                indexed_arrangement,
                eliminated_arrangement,
            })
        }
        2 => {
            let distinct_stage = StreamStageId(r.u32v()?);
            let upstream_stage = StreamStageId(r.u32v()?);
            let witness_stage = read_opt_stage(r)?;
            let witness = read_opt_witness(r)?;
            Ok(StreamFuseStepKind::ElideDistinct {
                distinct_stage,
                upstream_stage,
                witness_stage,
                witness,
            })
        }
        3 => {
            let count_off = r.offset();
            let count = r.count_min(1)?;
            if count > MAX_FUSED_CHAIN_STEPS {
                return Err(CertError::LengthExceedsInput {
                    offset: count_off,
                    declared: count as u64,
                });
            }
            let mut stage_ids = Vec::with_capacity(count);
            for _ in 0..count {
                stage_ids.push(StreamStageId(r.u32v()?));
            }
            let has_terminal_fold = read_bool(r)?;
            Ok(StreamFuseStepKind::PushPullFuse {
                stage_ids,
                has_terminal_fold,
            })
        }
        tag => Err(CertError::InvalidTag {
            offset: tag_off,
            tag,
        }),
    }
}

fn read_bool(r: &mut Reader<'_>) -> Result<bool, CertError> {
    let off = r.offset();
    match r.byte()? {
        0 => Ok(false),
        1 => Ok(true),
        tag => Err(CertError::InvalidTag { offset: off, tag }),
    }
}

fn read_order_tag(r: &mut Reader<'_>) -> Result<OrderTag, CertError> {
    let off = r.offset();
    match r.byte()? {
        0 => Ok(OrderTag::Lex),
        1 => Ok(OrderTag::Wave),
        2 => Ok(OrderTag::Arrival),
        3 => Ok(OrderTag::CustomComparator(r.uvarint()?)),
        tag => Err(CertError::InvalidTag { offset: off, tag }),
    }
}

fn read_opt_stage(r: &mut Reader<'_>) -> Result<Option<StreamStageId>, CertError> {
    let off = r.offset();
    match r.byte()? {
        0 => Ok(None),
        1 => Ok(Some(StreamStageId(r.u32v()?))),
        tag => Err(CertError::InvalidTag { offset: off, tag }),
    }
}

fn read_opt_witness(r: &mut Reader<'_>) -> Result<Option<StreamInjectivityWitness>, CertError> {
    let off = r.offset();
    match r.byte()? {
        0 => Ok(None),
        1 => {
            let entry_off = r.offset();
            let entry_num = r.byte()?;
            let catalog_entry =
                ZirCatalogEntry::from_number(entry_num).ok_or(CertError::InvalidTag {
                    offset: entry_off,
                    tag: entry_num,
                })?;
            let inv_off = r.offset();
            let invertibility = match r.byte()? {
                0 => ZirEdgeInvertibility::Bijective,
                1 => ZirEdgeInvertibility::Injective,
                2 => ZirEdgeInvertibility::FinitelyInvertible,
                3 => ZirEdgeInvertibility::Backlinked,
                tag => {
                    return Err(CertError::InvalidTag {
                        offset: inv_off,
                        tag,
                    });
                }
            };
            let grade_off = r.offset();
            let grade = match r.byte()? {
                0 => ZirProofGrade::Axiom,
                1 => ZirProofGrade::CheckedExhaustive,
                2 => ZirProofGrade::Proved,
                3 => ZirProofGrade::Bounded,
                4 => ZirProofGrade::Obligated,
                5 => ZirProofGrade::Assumed,
                6 => ZirProofGrade::Unknown,
                tag => {
                    return Err(CertError::InvalidTag {
                        offset: grade_off,
                        tag,
                    });
                }
            };
            let requires_collision_atom = read_bool(r)?;
            let cert_digest = r.digest()?;
            Ok(Some(StreamInjectivityWitness {
                catalog_entry,
                invertibility,
                grade,
                requires_collision_atom,
                cert_digest,
            }))
        }
        tag => Err(CertError::InvalidTag { offset: off, tag }),
    }
}
