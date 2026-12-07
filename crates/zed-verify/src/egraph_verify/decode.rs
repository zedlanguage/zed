#![forbid(unsafe_code)]

//! Canonical fail-closed binary decoder for [`super::EGraphCert`]
//! (`R7-02a/egraph-cert`).
//!
//! Enforces anti-OOM pre-allocation bounds (`count_min`), canonical rational
//! and IEEE float encodings, trailing-byte refusal, and framed BLAKE3 digest
//! integrity before returning a decoded certificate.

use zed_hash::Digest;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_zir::{ValueId, VersionRank};

use crate::cert::CERT_FORMAT_VERSION;
use crate::cert_codec::CERT_MAGIC;
use crate::cert_error::CertError;
use crate::codec::Reader;

use super::error::EGraphVerifyError;
use super::term::{CertAcOp, CertBinOp, CertNode, CertSort, CertTermId, CertUnaryOp};
use super::types::{
    CertJustification, CertLawFlags, CertRewriteSafety, CertStep, EGraphCert,
    TraceOrderPreservationWitness, VersionPreservationEntry,
};
use super::{
    KIND_EGRAPH_CERT, MAX_CERT_ARITY, MAX_CERT_CHAIN_LEN, MAX_CERT_PRESERVED_VERSIONS,
    MAX_CERT_STEPS, MAX_CERT_TERMS,
};

/// Decodes a canonical binary [`EGraphCert`], enforcing anti-OOM bounds,
/// canonical float/rational encodings, trailing-byte refusal, and digest integrity.
pub fn decode_egraph_cert(bytes: &[u8]) -> Result<EGraphCert, EGraphVerifyError> {
    let mut r = Reader::new(bytes);
    if r.take(CERT_MAGIC.len())? != CERT_MAGIC {
        return Err(CertError::BadMagic.into());
    }
    let ver_bytes = r.take(2)?;
    let version = u16::from_le_bytes([ver_bytes[0], ver_bytes[1]]);
    if version != CERT_FORMAT_VERSION {
        return Err(CertError::UnsupportedVersion { found: version }.into());
    }
    let kind = r.byte()?;
    if kind != KIND_EGRAPH_CERT {
        return Err(CertError::WrongKind {
            expected: KIND_EGRAPH_CERT,
            found: kind,
        }
        .into());
    }
    let mut cert = read_cert_body(&mut r)?;
    let stored_digest = r.digest()?;
    r.finish()?;
    cert.cert_digest = stored_digest;
    if !cert.verify_digest() {
        return Err(EGraphVerifyError::DigestMismatch);
    }
    Ok(cert)
}

fn read_cert_body(r: &mut Reader<'_>) -> Result<EGraphCert, EGraphVerifyError> {
    let term_count = read_capped_count(r, 2, MAX_CERT_TERMS, "terms")?;
    let mut terms = Vec::with_capacity(term_count);
    for _ in 0..term_count {
        terms.push(read_node(r)?);
    }
    let initial_root = CertTermId(r.u32v()?);
    let final_root = CertTermId(r.u32v()?);

    let sv_count = read_capped_count(r, 1, MAX_CERT_TERMS, "secret_vars")?;
    let mut secret_vars = Vec::with_capacity(sv_count);
    for _ in 0..sv_count {
        secret_vars.push(r.u32v()?);
    }

    let sr_count = read_capped_count(r, 1, MAX_CERT_TERMS, "secret_roots")?;
    let mut secret_roots = Vec::with_capacity(sr_count);
    for _ in 0..sr_count {
        secret_roots.push(CertTermId(r.u32v()?));
    }

    let flag_off = r.offset();
    let flag_bits = r.byte()?;
    let active_flags = CertLawFlags::from_bits(flag_bits).ok_or(CertError::InvalidTag {
        tag: flag_bits,
        offset: flag_off,
    })?;

    let step_count = read_capped_count(r, 3, MAX_CERT_STEPS, "steps")?;
    let mut steps = Vec::with_capacity(step_count);
    for _ in 0..step_count {
        steps.push(read_step(r)?);
    }

    let tw_off = r.offset();
    let trace_preservation = match r.byte()? {
        0 => None,
        1 => Some(read_trace_witness(r)?),
        tag => {
            return Err(CertError::InvalidTag {
                tag,
                offset: tw_off,
            }
            .into());
        }
    };

    let vs_count = read_capped_count(r, 2, MAX_CERT_TERMS, "var_sorts")?;
    let mut var_sorts = Vec::with_capacity(vs_count);
    for _ in 0..vs_count {
        let var_id = r.u32v()?;
        let s_off = r.offset();
        let s_tag = r.byte()?;
        let sort = CertSort::from_tag(s_tag).ok_or(CertError::InvalidTag {
            tag: s_tag,
            offset: s_off,
        })?;
        var_sorts.push((var_id, sort));
    }

    Ok(EGraphCert {
        terms,
        initial_root,
        final_root,
        secret_vars,
        secret_roots,
        active_flags,
        steps,
        trace_preservation,
        var_sorts,
        cert_digest: Digest::ZERO,
    })
}

fn read_node(r: &mut Reader<'_>) -> Result<CertNode, EGraphVerifyError> {
    let off = r.offset();
    let tag = r.byte()?;
    if tag <= 6 {
        read_scalar_node(r, tag, off)
    } else {
        read_compound_node(r, tag, off)
    }
}

fn read_scalar_node(
    r: &mut Reader<'_>,
    tag: u8,
    off: usize,
) -> Result<CertNode, EGraphVerifyError> {
    match tag {
        1 => Ok(CertNode::ConstInt(r.int()?)),
        2 => read_canonical_rat(r),
        3 => read_canonical_f64(r),
        4 => read_canonical_f32(r),
        5 => Ok(CertNode::ConstBool(read_bool(r)?)),
        6 => Ok(CertNode::Var(r.u32v()?)),
        _ => Err(CertError::InvalidTag { tag, offset: off }.into()),
    }
}

fn read_canonical_rat(r: &mut Reader<'_>) -> Result<CertNode, EGraphVerifyError> {
    let rat_off = r.offset();
    let num = r.int()?;
    let den = r.int()?;
    let Ok(rat) = Rat::new(num.clone(), den.clone()) else {
        return Err(EGraphVerifyError::NonCanonicalRat { offset: rat_off });
    };
    if den <= Int::zero() || rat.num_ref() != &num || rat.den_ref() != &den {
        return Err(EGraphVerifyError::NonCanonicalRat { offset: rat_off });
    }
    Ok(CertNode::ConstRat(rat))
}

fn read_canonical_f64(r: &mut Reader<'_>) -> Result<CertNode, EGraphVerifyError> {
    let f_off = r.offset();
    let mut raw = [0u8; 8];
    raw.copy_from_slice(r.take(8)?);
    let bits = u64::from_le_bytes(raw);
    let f = CanonF64::from_bits(bits);
    if f.to_bits() != bits {
        return Err(EGraphVerifyError::NonCanonicalFloat { offset: f_off });
    }
    Ok(CertNode::ConstF64(f))
}

fn read_canonical_f32(r: &mut Reader<'_>) -> Result<CertNode, EGraphVerifyError> {
    let f_off = r.offset();
    let mut raw = [0u8; 4];
    raw.copy_from_slice(r.take(4)?);
    let bits = u32::from_le_bytes(raw);
    let f = CanonF32::from_bits(bits);
    if f.to_bits() != bits {
        return Err(EGraphVerifyError::NonCanonicalFloat { offset: f_off });
    }
    Ok(CertNode::ConstF32(f))
}

fn read_compound_node(
    r: &mut Reader<'_>,
    tag: u8,
    off: usize,
) -> Result<CertNode, EGraphVerifyError> {
    match tag {
        7 => {
            let op_off = r.offset();
            let op_tag = r.byte()?;
            let op = CertUnaryOp::from_tag(op_tag).ok_or(CertError::InvalidTag {
                tag: op_tag,
                offset: op_off,
            })?;
            Ok(CertNode::Unary(op, CertTermId(r.u32v()?)))
        }
        8 => {
            let op_off = r.offset();
            let op_tag = r.byte()?;
            let op = CertBinOp::from_tag(op_tag).ok_or(CertError::InvalidTag {
                tag: op_tag,
                offset: op_off,
            })?;
            Ok(CertNode::Binary(
                op,
                CertTermId(r.u32v()?),
                CertTermId(r.u32v()?),
            ))
        }
        9 => {
            let op_off = r.offset();
            let op_tag = r.byte()?;
            let op = CertAcOp::from_tag(op_tag).ok_or(CertError::InvalidTag {
                tag: op_tag,
                offset: op_off,
            })?;
            let args = read_term_vec(r, MAX_CERT_ARITY, "ac_args")?;
            Ok(CertNode::AcMulti(op, args))
        }
        10 => Ok(CertNode::CtSelect {
            cond: CertTermId(r.u32v()?),
            then_val: CertTermId(r.u32v()?),
            else_val: CertTermId(r.u32v()?),
        }),
        11 => {
            let op_tag = r.u32v()?;
            let args = read_term_vec(r, MAX_CERT_ARITY, "op_args")?;
            Ok(CertNode::Op { tag: op_tag, args })
        }
        _ => Err(CertError::InvalidTag { tag, offset: off }.into()),
    }
}

fn read_term_vec(
    r: &mut Reader<'_>,
    limit: usize,
    field: &'static str,
) -> Result<Vec<CertTermId>, EGraphVerifyError> {
    let n = read_capped_count(r, 1, limit, field)?;
    let mut args = Vec::with_capacity(n);
    for _ in 0..n {
        args.push(CertTermId(r.u32v()?));
    }
    Ok(args)
}

fn read_step(r: &mut Reader<'_>) -> Result<CertStep, EGraphVerifyError> {
    let lhs = CertTermId(r.u32v()?);
    let rhs = CertTermId(r.u32v()?);
    let j_off = r.offset();
    let justification = match r.byte()? {
        0 => CertJustification::Reflexivity,
        1 => CertJustification::Rule {
            rule_id: r.u32v()?,
            forward: read_bool(r)?,
            safety: read_safety(r)?,
        },
        2 => CertJustification::ConstantFold {
            forward: read_bool(r)?,
            safety: read_safety(r)?,
        },
        3 => CertJustification::AcCanonicalize {
            forward: read_bool(r)?,
        },
        4 => CertJustification::Congruence {
            child_proofs: read_u32_vec(r, MAX_CERT_ARITY, "child_proofs")?,
        },
        5 => CertJustification::Chain {
            step_ids: read_u32_vec(r, MAX_CERT_CHAIN_LEN, "chain_steps")?,
        },
        tag => {
            return Err(CertError::InvalidTag { tag, offset: j_off }.into());
        }
    };
    Ok(CertStep {
        lhs,
        rhs,
        justification,
    })
}

fn read_u32_vec(
    r: &mut Reader<'_>,
    limit: usize,
    field: &'static str,
) -> Result<Vec<u32>, EGraphVerifyError> {
    let n = read_capped_count(r, 1, limit, field)?;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(r.u32v()?);
    }
    Ok(out)
}

fn read_trace_witness(
    r: &mut Reader<'_>,
) -> Result<TraceOrderPreservationWitness, EGraphVerifyError> {
    let before_module_alpha_hash = r.digest()?;
    let before_trace_cert_digest = r.digest()?;
    let after_module_alpha_hash = r.digest()?;
    let after_trace_cert_digest = r.digest()?;
    let count = read_capped_count(r, 4, MAX_CERT_PRESERVED_VERSIONS, "preserved_versions")?;
    let mut preserved_versions = Vec::with_capacity(count);
    for _ in 0..count {
        let after_value = ValueId(r.u32v()?);
        let before_value = ValueId(r.u32v()?);
        let epoch = r.uvarint()?;
        let step = r.uvarint()?;
        preserved_versions.push(VersionPreservationEntry {
            after_value,
            before_value,
            expected_rank: VersionRank::new(epoch, step),
        });
    }
    Ok(TraceOrderPreservationWitness {
        before_module_alpha_hash,
        before_trace_cert_digest,
        after_module_alpha_hash,
        after_trace_cert_digest,
        preserved_versions,
    })
}

fn read_bool(r: &mut Reader<'_>) -> Result<bool, EGraphVerifyError> {
    let off = r.offset();
    match r.byte()? {
        0 => Ok(false),
        1 => Ok(true),
        tag => Err(CertError::InvalidTag { tag, offset: off }.into()),
    }
}

fn read_safety(r: &mut Reader<'_>) -> Result<CertRewriteSafety, EGraphVerifyError> {
    let off = r.offset();
    let tag = r.byte()?;
    CertRewriteSafety::from_tag(tag)
        .ok_or_else(|| CertError::InvalidTag { tag, offset: off }.into())
}

fn read_capped_count(
    r: &mut Reader<'_>,
    min_elem_bytes: usize,
    limit: usize,
    field: &'static str,
) -> Result<usize, EGraphVerifyError> {
    let count = r.count_min(min_elem_bytes)?;
    if count > limit {
        return Err(EGraphVerifyError::LimitExceeded {
            field,
            count,
            limit,
        });
    }
    Ok(count)
}
