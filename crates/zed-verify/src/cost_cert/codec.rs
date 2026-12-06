//! Canonical deterministic binary codec (`KIND_COST_CERT = 10`) and
//! domain-separated `Domain::Cert` BLAKE3 digest for [`super::CostCert`].

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_num::Rat;

use crate::cert::CERT_FORMAT_VERSION;
use crate::cert_codec::CERT_MAGIC;
use crate::cert_error::CertError;
use crate::codec::{Reader, Writer};

use super::expr::{
    CostExpr, CostMonomial, CostTerm, ExpFactor, MAX_COST_TERMS, MAX_MONO_FACTORS, SizeVar,
};
use super::{
    CostBoundsSummary, CostCert, CostClaim, CostClaimKind, MAX_REASON_BYTES, MemoryContract,
};

/// Kind tag of an encoded [`CostCert`] inside `b"ZEDVCERT"`.
pub const KIND_COST_CERT: u8 = 10;
/// Framed `Domain::Cert` BLAKE3 domain-separation tag for [`CostCert`].
pub const COST_CERT_HASH_TAG: &str = "zed.verify.cost.cert.v1";

/// Computes the canonical framed `Domain::Cert` BLAKE3-256 digest of `cert`.
#[must_use]
pub fn cost_cert_digest(cert: &CostCert) -> Digest {
    let mut w = Writer::default();
    write_cert_payload(&mut w, cert);
    let payload = w.into_bytes();
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(COST_CERT_HASH_TAG);
    h.write_bytes(&payload);
    h.finish()
}

/// Encodes `cert` into its canonical deterministic binary representation.
#[must_use]
pub fn encode_cost_cert(cert: &CostCert) -> Vec<u8> {
    let mut w = Writer::default();
    w.raw(&CERT_MAGIC);
    w.raw(&CERT_FORMAT_VERSION.to_le_bytes());
    w.tag(KIND_COST_CERT);
    write_cert_payload(&mut w, cert);
    w.into_bytes()
}

/// Decodes a canonical [`CostCert`], rejecting malformed headers, unknown tags,
/// non-canonical numbers/expressions, oversized counts, and trailing bytes.
pub fn decode_cost_cert(bytes: &[u8]) -> Result<CostCert, CertError> {
    let mut r = Reader::new(bytes);
    if r.take(8)? != CERT_MAGIC {
        return Err(CertError::BadMagic);
    }
    let ver_bytes = r.take(2)?;
    let version = u16::from_le_bytes([ver_bytes[0], ver_bytes[1]]);
    if version != CERT_FORMAT_VERSION {
        return Err(CertError::UnsupportedVersion { found: version });
    }
    let kind = r.byte()?;
    if kind != KIND_COST_CERT {
        return Err(CertError::WrongKind {
            expected: KIND_COST_CERT,
            found: kind,
        });
    }
    let cert = read_cert_payload(&mut r)?;
    r.finish()?;
    Ok(cert)
}

fn write_cert_payload(w: &mut Writer, cert: &CostCert) {
    w.digest(&cert.subject_digest);
    write_cost_expr(w, &cert.summary.work_lb);
    write_cost_expr(w, &cert.summary.work_ub);
    write_cost_expr(w, &cert.summary.depth_ub);
    write_cost_expr(w, &cert.summary.alloc_bytes_ub);
    w.uvarint(cert.summary.stack_bytes_ub);
    w.tag(u8::from(cert.summary.fused));
    write_opt_u64(w, cert.summary.preallocated_bytes);
    write_opt_claim(w, cert.work_claim.as_ref());
    write_opt_claim(w, cert.depth_claim.as_ref());
    w.tag(u8::from(cert.memory_contract.noalloc));
    write_opt_u64(w, cert.memory_contract.preallocated_bytes);
    w.tag(u8::from(cert.memory_contract.fused));
    write_opt_u64(w, cert.memory_contract.stack_bytes_limit);
    w.tag(u8::from(cert.unit_cost_required));
    match &cert.super_linearithmic_reason {
        None => w.tag(0),
        Some(s) => {
            w.tag(1);
            w.count(s.len());
            w.raw(s.as_bytes());
        }
    }
}

fn read_cert_payload(r: &mut Reader<'_>) -> Result<CostCert, CertError> {
    let subject_digest = r.digest()?;
    let work_lb = read_cost_expr(r)?;
    let work_ub = read_cost_expr(r)?;
    let depth_ub = read_cost_expr(r)?;
    let alloc_bytes_ub = read_cost_expr(r)?;
    let stack_bytes_ub = r.uvarint()?;
    let fused = read_bool(r)?;
    let preallocated_bytes = read_opt_u64(r)?;
    let work_claim = read_opt_claim(r)?;
    let depth_claim = read_opt_claim(r)?;
    let memory_contract = MemoryContract {
        noalloc: read_bool(r)?,
        preallocated_bytes: read_opt_u64(r)?,
        fused: read_bool(r)?,
        stack_bytes_limit: read_opt_u64(r)?,
    };
    let unit_cost_required = read_bool(r)?;
    let super_linearithmic_reason = read_opt_reason(r)?;
    Ok(CostCert {
        subject_digest,
        summary: CostBoundsSummary {
            work_lb,
            work_ub,
            depth_ub,
            alloc_bytes_ub,
            stack_bytes_ub,
            fused,
            preallocated_bytes,
        },
        work_claim,
        depth_claim,
        memory_contract,
        unit_cost_required,
        super_linearithmic_reason,
    })
}

fn write_opt_u64(w: &mut Writer, v: Option<u64>) {
    match v {
        None => w.tag(0),
        Some(x) => {
            w.tag(1);
            w.uvarint(x);
        }
    }
}

fn read_opt_u64(r: &mut Reader<'_>) -> Result<Option<u64>, CertError> {
    let off = r.offset();
    match r.byte()? {
        0 => Ok(None),
        1 => Ok(Some(r.uvarint()?)),
        tag => Err(CertError::InvalidTag { offset: off, tag }),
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

fn read_opt_reason(r: &mut Reader<'_>) -> Result<Option<String>, CertError> {
    let off = r.offset();
    match r.byte()? {
        0 => Ok(None),
        1 => {
            let len_off = r.offset();
            let len = r.count()?;
            if len > MAX_REASON_BYTES {
                return Err(CertError::VarintOutOfRange { offset: len_off });
            }
            let raw = r.take(len)?;
            let s = std::str::from_utf8(raw)
                .map_err(|_| CertError::NonCanonicalInt { offset: len_off })?;
            Ok(Some(s.to_owned()))
        }
        tag => Err(CertError::InvalidTag { offset: off, tag }),
    }
}

fn write_opt_claim(w: &mut Writer, c: Option<&CostClaim>) {
    match c {
        None => w.tag(0),
        Some(cl) => {
            w.tag(1);
            w.tag(match cl.kind {
                CostClaimKind::BigO => 0,
                CostClaimKind::LittleO => 1,
                CostClaimKind::AtMost => 2,
            });
            write_cost_expr(w, &cl.bound);
        }
    }
}

fn read_opt_claim(r: &mut Reader<'_>) -> Result<Option<CostClaim>, CertError> {
    let off = r.offset();
    match r.byte()? {
        0 => Ok(None),
        1 => {
            let koff = r.offset();
            let kind = match r.byte()? {
                0 => CostClaimKind::BigO,
                1 => CostClaimKind::LittleO,
                2 => CostClaimKind::AtMost,
                tag => return Err(CertError::InvalidTag { offset: koff, tag }),
            };
            let bound = read_cost_expr(r)?;
            Ok(Some(CostClaim { kind, bound }))
        }
        tag => Err(CertError::InvalidTag { offset: off, tag }),
    }
}

fn write_cost_expr(w: &mut Writer, expr: &CostExpr) {
    match expr {
        CostExpr::Unbounded => w.tag(1),
        CostExpr::Sum(terms) => {
            w.tag(0);
            w.count(terms.len());
            for t in terms {
                write_rat(w, &t.coeff);
                write_monomial(w, &t.monomial);
            }
        }
    }
}

fn read_cost_expr(r: &mut Reader<'_>) -> Result<CostExpr, CertError> {
    let off = r.offset();
    match r.byte()? {
        1 => Ok(CostExpr::Unbounded),
        0 => {
            let cnt_off = r.offset();
            let n = r.count_min(5)?;
            if n > MAX_COST_TERMS {
                return Err(CertError::VarintOutOfRange { offset: cnt_off });
            }
            let mut terms = Vec::with_capacity(n);
            for _ in 0..n {
                let coeff = read_rat(r)?;
                let monomial = read_monomial(r)?;
                terms.push(CostTerm { coeff, monomial });
            }
            let expr = CostExpr::Sum(terms);
            if expr.validate_canonical().is_err() {
                return Err(CertError::NonCanonicalInt { offset: off });
            }
            Ok(expr)
        }
        tag => Err(CertError::InvalidTag { offset: off, tag }),
    }
}

fn write_monomial(w: &mut Writer, m: &CostMonomial) {
    write_factor_list(w, &m.poly);
    write_factor_list(w, &m.logs);
    w.count(m.exps.len());
    for ef in &m.exps {
        write_size_var(w, ef.var);
        w.uvarint(u64::from(ef.var_power));
        w.int(&ef.base);
    }
}

fn read_monomial(r: &mut Reader<'_>) -> Result<CostMonomial, CertError> {
    let off = r.offset();
    let poly = read_factor_list(r)?;
    let logs = read_factor_list(r)?;
    let ec_off = r.offset();
    let en = r.count_min(4)?;
    if en > MAX_MONO_FACTORS {
        return Err(CertError::VarintOutOfRange { offset: ec_off });
    }
    let mut exps = Vec::with_capacity(en);
    for _ in 0..en {
        let var = read_size_var(r)?;
        let var_power = read_u16(r)?;
        let base = r.int()?;
        exps.push(ExpFactor {
            var,
            var_power,
            base,
        });
    }
    let m = CostMonomial { poly, logs, exps };
    if m.validate().is_err() {
        return Err(CertError::NonCanonicalInt { offset: off });
    }
    Ok(m)
}

fn write_factor_list(w: &mut Writer, list: &[(SizeVar, u16)]) {
    w.count(list.len());
    for &(v, e) in list {
        write_size_var(w, v);
        w.uvarint(u64::from(e));
    }
}

fn read_factor_list(r: &mut Reader<'_>) -> Result<Vec<(SizeVar, u16)>, CertError> {
    let off = r.offset();
    let n = r.count_min(3)?;
    if n > MAX_MONO_FACTORS {
        return Err(CertError::VarintOutOfRange { offset: off });
    }
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let v = read_size_var(r)?;
        let e = read_u16(r)?;
        out.push((v, e));
    }
    Ok(out)
}

fn write_size_var(w: &mut Writer, v: SizeVar) {
    match v {
        SizeVar::Param(i) => {
            w.tag(0);
            w.uvarint(u64::from(i));
        }
        SizeVar::Len(i) => {
            w.tag(1);
            w.uvarint(u64::from(i));
        }
        SizeVar::Card(i) => {
            w.tag(2);
            w.uvarint(u64::from(i));
        }
        SizeVar::ShapeDim(i, ax) => {
            w.tag(3);
            w.uvarint(u64::from(i));
            w.tag(ax);
        }
        SizeVar::FieldSize(i, slot) => {
            w.tag(4);
            w.uvarint(u64::from(i));
            w.uvarint(u64::from(slot));
        }
    }
}

fn read_size_var(r: &mut Reader<'_>) -> Result<SizeVar, CertError> {
    let off = r.offset();
    match r.byte()? {
        0 => Ok(SizeVar::Param(read_u16(r)?)),
        1 => Ok(SizeVar::Len(read_u16(r)?)),
        2 => Ok(SizeVar::Card(read_u16(r)?)),
        3 => Ok(SizeVar::ShapeDim(read_u16(r)?, r.byte()?)),
        4 => Ok(SizeVar::FieldSize(read_u16(r)?, read_u16(r)?)),
        tag => Err(CertError::InvalidTag { offset: off, tag }),
    }
}

fn read_u16(r: &mut Reader<'_>) -> Result<u16, CertError> {
    let off = r.offset();
    let Ok(v) = u16::try_from(r.uvarint()?) else {
        return Err(CertError::VarintOutOfRange { offset: off });
    };
    Ok(v)
}

fn write_rat(w: &mut Writer, r: &Rat) {
    w.int(r.num_ref());
    w.int(r.den_ref());
}

fn read_rat(r: &mut Reader<'_>) -> Result<Rat, CertError> {
    let off = r.offset();
    let num = r.int()?;
    let den = r.int()?;
    if !den.is_positive() {
        return Err(CertError::NonCanonicalInt { offset: off });
    }
    let Ok(canon) = Rat::new(num.clone(), den.clone()) else {
        return Err(CertError::NonCanonicalInt { offset: off });
    };
    if *canon.num_ref() != num || *canon.den_ref() != den {
        return Err(CertError::NonCanonicalInt { offset: off });
    }
    Ok(canon)
}
