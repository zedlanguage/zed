//! Canonical deterministic binary codec and framed `Domain::Zir` BLAKE3 digest
//! for [`RecFuseCert`] (`R4-02b/rec-fuse`).
//!
//! Layout: `b"ZEDVCERT"`, little-endian `u16` format version (`CERT_FORMAT_VERSION`),
//! `u8` kind tag (`KIND_REC_FUSE_CERT = 4`), `before_digest`, `after_digest`,
//! bounded `steps` sequence, and trailing 32-byte `cert_digest`.

use zed_hash::{Digest, Domain, Hasher};
use zed_zir::{FuncId, NodeId, RegionId, ValueId};

use crate::cert::CERT_FORMAT_VERSION;
use crate::cert_codec::CERT_MAGIC;
use crate::cert_error::CertError;
use crate::codec::{Reader, Writer};

use super::{ContainerFuseSubKind, RecFuseCert, RecFuseKind, RecFuseStep, RecFuseWitness};

/// Kind tag of an encoded [`RecFuseCert`] inside `b"ZEDVCERT"`.
pub const KIND_REC_FUSE_CERT: u8 = 4;
/// Framed `Domain::Zir` BLAKE3 domain-separation tag for [`RecFuseCert`].
pub const REC_FUSE_CERT_HASH_TAG: &str = "zed.verify.rec_fuse.cert.v1";
/// Hard anti-OOM upper bound on certified fusion steps in a single [`RecFuseCert`].
pub const MAX_REC_FUSE_STEPS: usize = 65_536;

/// Minimum encoded byte size of one [`RecFuseStep`] (2 digests + tags + 8 varints).
const MIN_STEP_ENCODED_BYTES: usize = 74;

/// Computes the canonical framed `Domain::Zir` BLAKE3-256 digest committing
/// `(before_digest, after_digest, steps)`.
#[must_use]
pub fn compute_rec_fuse_cert_digest(cert: &RecFuseCert) -> Digest {
    let mut w = Writer::default();
    write_cert_body(&mut w, cert);
    let payload = w.into_bytes();
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(REC_FUSE_CERT_HASH_TAG);
    h.write_bytes(&payload);
    h.finish()
}

/// Encodes `cert` into its unique canonical binary byte string.
#[must_use]
pub fn encode_rec_fuse_cert(cert: &RecFuseCert) -> Vec<u8> {
    let mut w = Writer::default();
    w.raw(&CERT_MAGIC);
    w.raw(&CERT_FORMAT_VERSION.to_le_bytes());
    w.tag(KIND_REC_FUSE_CERT);
    write_cert_body(&mut w, cert);
    w.digest(&cert.cert_digest);
    w.into_bytes()
}

/// Decodes a canonical [`RecFuseCert`] byte string with strict anti-OOM bounds.
///
/// # Errors
/// Returns [`CertError`] on malformed, truncated, non-canonical, oversized, or
/// trailing-byte input.
pub fn decode_rec_fuse_cert(bytes: &[u8]) -> Result<RecFuseCert, CertError> {
    let mut r = Reader::new(bytes);
    let magic = r.take(CERT_MAGIC.len())?;
    if magic != CERT_MAGIC {
        return Err(CertError::BadMagic);
    }
    let ver_bytes = r.take(2)?;
    let ver = u16::from_le_bytes([ver_bytes[0], ver_bytes[1]]);
    if ver != CERT_FORMAT_VERSION {
        return Err(CertError::UnsupportedVersion { found: ver });
    }
    let kind = r.byte()?;
    if kind != KIND_REC_FUSE_CERT {
        return Err(CertError::WrongKind {
            expected: KIND_REC_FUSE_CERT,
            found: kind,
        });
    }
    let before_digest = r.digest()?;
    let after_digest = r.digest()?;
    let count_offset = r.offset();
    let step_count = r.count_min(MIN_STEP_ENCODED_BYTES)?;
    if step_count > MAX_REC_FUSE_STEPS {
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
    Ok(RecFuseCert {
        before_digest,
        after_digest,
        steps,
        cert_digest,
    })
}

fn write_cert_body(w: &mut Writer, cert: &RecFuseCert) {
    w.digest(&cert.before_digest);
    w.digest(&cert.after_digest);
    w.count(cert.steps.len());
    for step in &cert.steps {
        write_step(w, step);
    }
}

fn write_step(w: &mut Writer, step: &RecFuseStep) {
    w.tag(match step.kind {
        RecFuseKind::RecDeforest => 0,
        RecFuseKind::TrmcStageFuse => 1,
        RecFuseKind::RecContainerFuse => 2,
    });
    write_witness(w, &step.witness);
    w.digest(&step.before_step_digest);
    w.digest(&step.after_step_digest);
}

fn write_witness(w: &mut Writer, witness: &RecFuseWitness) {
    match *witness {
        RecFuseWitness::RecDeforest {
            caller_func,
            caller_region,
            producer_func,
            consumer_func,
            producer_call,
            consumer_call,
            intermediate_value,
            consumer_list_slot,
            fused_theta,
            deforested_allocs,
        } => {
            w.tag(0);
            w.u32v(caller_func.0);
            w.u32v(caller_region.0);
            w.u32v(producer_func.0);
            w.u32v(consumer_func.0);
            w.u32v(producer_call.0);
            w.u32v(consumer_call.0);
            w.u32v(intermediate_value.0);
            w.u32v(consumer_list_slot);
            w.u32v(fused_theta.0);
            w.u32v(deforested_allocs);
        }
        RecFuseWitness::TrmcStageFuse {
            caller_func,
            caller_region,
            stage1_func,
            stage2_func,
            stage1_call,
            stage2_call,
            intermediate_value,
            hole_field_index,
            fused_theta,
            deforested_allocs,
        } => {
            w.tag(1);
            w.u32v(caller_func.0);
            w.u32v(caller_region.0);
            w.u32v(stage1_func.0);
            w.u32v(stage2_func.0);
            w.u32v(stage1_call.0);
            w.u32v(stage2_call.0);
            w.u32v(intermediate_value.0);
            w.u32v(hole_field_index);
            w.u32v(fused_theta.0);
            w.u32v(deforested_allocs);
        }
        RecFuseWitness::RecContainerFuse { .. } => write_container_witness(w, witness),
    }
}

fn write_container_witness(w: &mut Writer, witness: &RecFuseWitness) {
    if let RecFuseWitness::RecContainerFuse {
        sub_kind,
        caller_func,
        caller_region,
        producer_node,
        consumer_node,
        intermediate_value,
        aux_node,
        fused_node,
        is_affine_layout,
        uses_linear_stride,
        deforested_allocs,
    } = *witness
    {
        w.tag(2);
        w.tag(match sub_kind {
            ContainerFuseSubKind::ThetaStreamToFold => 0,
            ContainerFuseSubKind::ReindexMapFold => 1,
        });
        w.u32v(caller_func.0);
        w.u32v(caller_region.0);
        w.u32v(producer_node.0);
        w.u32v(consumer_node.0);
        w.u32v(intermediate_value.0);
        match aux_node {
            None => w.tag(0),
            Some(n) => {
                w.tag(1);
                w.u32v(n.0);
            }
        }
        w.u32v(fused_node.0);
        w.tag(u8::from(is_affine_layout));
        w.tag(u8::from(uses_linear_stride));
        w.u32v(deforested_allocs);
    }
}

fn read_step(r: &mut Reader<'_>) -> Result<RecFuseStep, CertError> {
    let kind_offset = r.offset();
    let kind = match r.byte()? {
        0 => RecFuseKind::RecDeforest,
        1 => RecFuseKind::TrmcStageFuse,
        2 => RecFuseKind::RecContainerFuse,
        tag => {
            return Err(CertError::InvalidTag {
                offset: kind_offset,
                tag,
            });
        }
    };
    let witness = read_witness(r)?;
    let before_step_digest = r.digest()?;
    let after_step_digest = r.digest()?;
    Ok(RecFuseStep {
        kind,
        witness,
        before_step_digest,
        after_step_digest,
    })
}

fn read_witness(r: &mut Reader<'_>) -> Result<RecFuseWitness, CertError> {
    let tag_offset = r.offset();
    match r.byte()? {
        0 => Ok(RecFuseWitness::RecDeforest {
            caller_func: FuncId(r.u32v()?),
            caller_region: RegionId(r.u32v()?),
            producer_func: FuncId(r.u32v()?),
            consumer_func: FuncId(r.u32v()?),
            producer_call: NodeId(r.u32v()?),
            consumer_call: NodeId(r.u32v()?),
            intermediate_value: ValueId(r.u32v()?),
            consumer_list_slot: r.u32v()?,
            fused_theta: NodeId(r.u32v()?),
            deforested_allocs: r.u32v()?,
        }),
        1 => Ok(RecFuseWitness::TrmcStageFuse {
            caller_func: FuncId(r.u32v()?),
            caller_region: RegionId(r.u32v()?),
            stage1_func: FuncId(r.u32v()?),
            stage2_func: FuncId(r.u32v()?),
            stage1_call: NodeId(r.u32v()?),
            stage2_call: NodeId(r.u32v()?),
            intermediate_value: ValueId(r.u32v()?),
            hole_field_index: r.u32v()?,
            fused_theta: NodeId(r.u32v()?),
            deforested_allocs: r.u32v()?,
        }),
        2 => read_container_witness(r),
        tag => Err(CertError::InvalidTag {
            offset: tag_offset,
            tag,
        }),
    }
}

fn read_container_witness(r: &mut Reader<'_>) -> Result<RecFuseWitness, CertError> {
    let sub_offset = r.offset();
    let sub_kind = match r.byte()? {
        0 => ContainerFuseSubKind::ThetaStreamToFold,
        1 => ContainerFuseSubKind::ReindexMapFold,
        tag => {
            return Err(CertError::InvalidTag {
                offset: sub_offset,
                tag,
            });
        }
    };
    let caller_func = FuncId(r.u32v()?);
    let caller_region = RegionId(r.u32v()?);
    let producer_node = NodeId(r.u32v()?);
    let consumer_node = NodeId(r.u32v()?);
    let intermediate_value = ValueId(r.u32v()?);
    let opt_offset = r.offset();
    let aux_node = match r.byte()? {
        0 => None,
        1 => Some(NodeId(r.u32v()?)),
        tag => {
            return Err(CertError::InvalidTag {
                offset: opt_offset,
                tag,
            });
        }
    };
    let fused_node = NodeId(r.u32v()?);
    let is_affine_layout = read_bool(r)?;
    let uses_linear_stride = read_bool(r)?;
    let deforested_allocs = r.u32v()?;
    Ok(RecFuseWitness::RecContainerFuse {
        sub_kind,
        caller_func,
        caller_region,
        producer_node,
        consumer_node,
        intermediate_value,
        aux_node,
        fused_node,
        is_affine_layout,
        uses_linear_stride,
        deforested_allocs,
    })
}

fn read_bool(r: &mut Reader<'_>) -> Result<bool, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => Ok(false),
        1 => Ok(true),
        tag => Err(CertError::InvalidTag { offset, tag }),
    }
}
