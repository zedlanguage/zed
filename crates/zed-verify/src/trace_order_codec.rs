#![forbid(unsafe_code)]

//! Canonical deterministic binary codec and framed `Domain::Cert` BLAKE3 digest
//! for [`TraceOrderCert`] (`R5-03/ddg-trace-cert`, `KIND_TRACE_ORDER_CERT = 6`).

use zed_hash::{Digest, Domain, Hasher};
use zed_num::Int;
use zed_zir::{NodeId, RegionId, ValueId};

use crate::cert::CERT_FORMAT_VERSION;
use crate::cert_codec::CERT_MAGIC;
use crate::cert_error::CertError;
use crate::codec::{Reader, Writer};
use crate::termination::TerminationCert;
use crate::termination_codec::write_termination_cert_body;
use crate::termination_decode::read_termination_cert_body;
use crate::trace_order::{
    DisjointWriteWitness, GenLagWitness, GenPlanRef, HyperplaneWitness, TraceOrderCert,
    WaveDelayWitness,
};

/// Kind tag of an encoded [`TraceOrderCert`] inside `b"ZEDVCERT"`.
pub const KIND_TRACE_ORDER_CERT: u8 = 6;
/// Framed `Domain::Cert` BLAKE3 domain-separation tag for [`TraceOrderCert`].
pub const TRACE_ORDER_CERT_HASH_TAG: &str = "zed.verify.trace_order.cert.v2";

/// Computes the canonical framed `Domain::Cert` BLAKE3-256 digest of `cert`'s payload.
#[must_use]
pub fn compute_trace_order_cert_digest(cert: &TraceOrderCert) -> Digest {
    let mut w = Writer::default();
    write_payload(&mut w, cert);
    let payload = w.into_bytes();
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(TRACE_ORDER_CERT_HASH_TAG);
    h.write_bytes(&payload);
    h.finish()
}

/// Encodes `cert` into its unique canonical binary representation.
#[must_use]
pub fn encode_trace_order_cert(cert: &TraceOrderCert) -> Vec<u8> {
    let mut w = Writer::default();
    w.raw(&CERT_MAGIC);
    w.raw(&CERT_FORMAT_VERSION.to_le_bytes());
    w.tag(KIND_TRACE_ORDER_CERT);
    write_payload(&mut w, cert);
    w.digest(&cert.cert_digest);
    w.into_bytes()
}

/// Decodes a canonical [`TraceOrderCert`] byte string with full bounds and
/// anti-OOM checks.
///
/// # Errors
/// Returns [`CertError`] on bad magic, version, kind, truncation, overflow,
/// non-canonical varint/integer encoding, invalid tags, or trailing bytes.
pub fn decode_trace_order_cert(bytes: &[u8]) -> Result<TraceOrderCert, CertError> {
    let mut r = Reader::new(bytes);
    if r.take(CERT_MAGIC.len())? != CERT_MAGIC {
        return Err(CertError::BadMagic);
    }
    let ver = r.take(2)?;
    let found = u16::from_le_bytes([ver[0], ver[1]]);
    if found != CERT_FORMAT_VERSION {
        return Err(CertError::UnsupportedVersion { found });
    }
    let kind = r.byte()?;
    if kind != KIND_TRACE_ORDER_CERT {
        return Err(CertError::WrongKind {
            expected: KIND_TRACE_ORDER_CERT,
            found: kind,
        });
    }
    let module_alpha_hash = r.digest()?;
    let disjoint_witnesses = read_disjoint_witnesses(&mut r)?;
    let hyperplane_witnesses = read_hyperplane_witnesses(&mut r)?;
    let gen_lag_witnesses = read_gen_lag_witnesses(&mut r)?;
    let wave_delay_witnesses = read_wave_delay_witnesses(&mut r)?;
    let termination_certs = read_termination_certs(&mut r)?;
    let cert_digest = r.digest()?;
    r.finish()?;
    Ok(TraceOrderCert {
        module_alpha_hash,
        disjoint_witnesses,
        hyperplane_witnesses,
        gen_lag_witnesses,
        wave_delay_witnesses,
        termination_certs,
        cert_digest,
    })
}

fn write_payload(w: &mut Writer, cert: &TraceOrderCert) {
    w.digest(&cert.module_alpha_hash);
    w.count(cert.disjoint_witnesses.len());
    for dw in &cert.disjoint_witnesses {
        w.u32v(dw.witness_id);
        w.u32v(dw.target_value.0);
        w.u32v(dw.region.0);
        w.count(dw.partition_keys.len());
        for &k in &dw.partition_keys {
            w.uvarint(k);
        }
    }
    w.count(cert.hyperplane_witnesses.len());
    for hp in &cert.hyperplane_witnesses {
        w.u32v(hp.schedule_id);
        w.u32v(hp.target_value.0);
        w.u32v(hp.region.0);
        write_i64_vec(w, &hp.normal);
        w.count(hp.deps.len());
        for dep in &hp.deps {
            write_i64_vec(w, dep);
        }
    }
    w.count(cert.gen_lag_witnesses.len());
    for gl in &cert.gen_lag_witnesses {
        w.u32v(gl.target_value.0);
        w.u32v(gl.theta_node.0);
        match gl.plan {
            GenPlanRef::FramePlan(idx) => {
                w.tag(1);
                w.u32v(idx);
            }
            GenPlanRef::ThetaPlan(idx) => {
                w.tag(2);
                w.u32v(idx);
            }
        }
        w.u32v(gl.var_slot);
    }
    w.count(cert.wave_delay_witnesses.len());
    for wd in &cert.wave_delay_witnesses {
        w.u32v(wd.target_value.0);
        w.u32v(wd.plan_index);
        w.u32v(wd.stage_id);
    }
    w.count(cert.termination_certs.len());
    for tc in &cert.termination_certs {
        write_termination_cert_body(w, tc);
    }
}

fn write_i64_vec(w: &mut Writer, vals: &[i64]) {
    w.count(vals.len());
    for &v in vals {
        w.int(&Int::from(v));
    }
}

fn read_disjoint_witnesses(r: &mut Reader<'_>) -> Result<Vec<DisjointWriteWitness>, CertError> {
    let count = r.count_min(4)?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let witness_id = r.u32v()?;
        let target_value = ValueId(r.u32v()?);
        let region = RegionId(r.u32v()?);
        let k_count = r.count_min(1)?;
        let mut partition_keys = Vec::with_capacity(k_count);
        for _ in 0..k_count {
            partition_keys.push(r.uvarint()?);
        }
        out.push(DisjointWriteWitness {
            witness_id,
            target_value,
            region,
            partition_keys,
        });
    }
    Ok(out)
}

fn read_hyperplane_witnesses(r: &mut Reader<'_>) -> Result<Vec<HyperplaneWitness>, CertError> {
    let count = r.count_min(5)?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let schedule_id = r.u32v()?;
        let target_value = ValueId(r.u32v()?);
        let region = RegionId(r.u32v()?);
        let normal = read_i64_vec(r)?;
        let dep_count = r.count_min(1)?;
        let mut deps = Vec::with_capacity(dep_count);
        for _ in 0..dep_count {
            deps.push(read_i64_vec(r)?);
        }
        out.push(HyperplaneWitness {
            schedule_id,
            target_value,
            region,
            normal,
            deps,
        });
    }
    Ok(out)
}

fn read_gen_lag_witnesses(r: &mut Reader<'_>) -> Result<Vec<GenLagWitness>, CertError> {
    let count = r.count_min(5)?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let target_value = ValueId(r.u32v()?);
        let theta_node = NodeId(r.u32v()?);
        let offset = r.offset();
        let tag = r.byte()?;
        let plan_idx = r.u32v()?;
        let plan = match tag {
            1 => GenPlanRef::FramePlan(plan_idx),
            2 => GenPlanRef::ThetaPlan(plan_idx),
            _ => {
                return Err(CertError::InvalidTag { offset, tag });
            }
        };
        let var_slot = r.u32v()?;
        out.push(GenLagWitness {
            target_value,
            theta_node,
            plan,
            var_slot,
        });
    }
    Ok(out)
}

fn read_wave_delay_witnesses(r: &mut Reader<'_>) -> Result<Vec<WaveDelayWitness>, CertError> {
    let count = r.count_min(3)?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let target_value = ValueId(r.u32v()?);
        let plan_index = r.u32v()?;
        let stage_id = r.u32v()?;
        out.push(WaveDelayWitness {
            target_value,
            plan_index,
            stage_id,
        });
    }
    Ok(out)
}

fn read_i64_vec(r: &mut Reader<'_>) -> Result<Vec<i64>, CertError> {
    let count = r.count_min(1)?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let offset = r.offset();
        let val = r
            .int()?
            .as_small()
            .ok_or(CertError::VarintOutOfRange { offset })?;
        out.push(val);
    }
    Ok(out)
}

fn read_termination_certs(r: &mut Reader<'_>) -> Result<Vec<TerminationCert>, CertError> {
    let count = r.count_min(36)?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(read_termination_cert_body(r)?);
    }
    Ok(out)
}
