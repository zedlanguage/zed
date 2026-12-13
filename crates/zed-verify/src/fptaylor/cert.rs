//! Canonical BLAKE3-addressed [`FpTaylorCert`], deterministic binary codec
//! (`KIND_FPTAYLOR_CERT = 9`), and fail-closed independent replay verification.

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_num::Rat;

use crate::Grade;
use crate::cert::CERT_FORMAT_VERSION;
use crate::cert_codec::CERT_MAGIC;
use crate::cert_error::CertError;
use crate::codec::{Reader, Writer};

use super::interval::RatInterval;
use super::taylor::verify_fptaylor_dag;
use super::{ErrorBudget, FixedFormat, FpFormat, FpOp, FpTaylorDag, FpTaylorError};

/// Kind tag of an encoded [`FpTaylorCert`] inside `b"ZEDVCERT"`.
pub const KIND_FPTAYLOR_CERT: u8 = 9;
/// Framed `Domain::Cert` BLAKE3 domain-separation tag for [`FpTaylorCert`].
pub const FPTAYLOR_CERT_HASH_TAG: &str = "zed.verify.fptaylor.cert.v1";
/// Framed `Domain::Cert` BLAKE3 domain-separation tag for [`FpTaylorDag`].
const FPTAYLOR_DAG_HASH_TAG: &str = "zed.verify.fptaylor.dag.v1";

/// Content-addressed symbolic Taylor error-bound certificate.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FpTaylorCert {
    /// Canonical BLAKE3 digest of the verified [`FpTaylorDag`].
    pub dag_digest: Digest,
    /// Input domain box `(input_index, [lo, hi])` in sorted canonical order.
    pub input_domains: Vec<(u32, RatInterval)>,
    /// Output node rounding format.
    pub output_format: FpFormat,
    /// Verified error budget (`Abs`, `Rel`, or `Both`).
    pub budget: ErrorBudget,
    /// Proved exact real output enclosure `f(X)`.
    pub value_interval: RatInterval,
    /// Proved first-order symbolic Taylor error bound `E1`.
    pub first_order_error: Rat,
    /// Proved sound second-order remainder bound `R2` (never zeroed/dropped).
    pub remainder_error: Rat,
    /// Proved total absolute error bound (`E1 + R2`).
    pub total_abs_error: Rat,
    /// Proved total relative error bound (present iff `0 ∉ f(X)`).
    pub total_rel_error: Option<Rat>,
}

/// Computes the canonical framed `Domain::Cert` BLAKE3-256 digest of `dag`.
#[must_use]
pub fn dag_digest(dag: &FpTaylorDag) -> Digest {
    let mut w = Writer::default();
    w.count(dag.nodes.len());
    for node in &dag.nodes {
        write_op(&mut w, &node.op);
        write_format(&mut w, node.format);
        write_opt_rat(&mut w, node.extra_rel_err.as_ref());
        write_opt_rat(&mut w, node.extra_abs_err.as_ref());
    }
    let payload = w.into_bytes();
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(FPTAYLOR_DAG_HASH_TAG);
    h.write_bytes(&payload);
    h.finish()
}

/// Computes the canonical framed `Domain::Cert` BLAKE3-256 digest of `cert`.
#[must_use]
pub fn fptaylor_cert_digest(cert: &FpTaylorCert) -> Digest {
    let mut w = Writer::default();
    write_cert_payload(&mut w, cert);
    let payload = w.into_bytes();
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(FPTAYLOR_CERT_HASH_TAG);
    h.write_bytes(&payload);
    h.finish()
}

/// Runs symbolic Taylor verification on `dag` and seals a canonical [`FpTaylorCert`].
pub fn certify_fptaylor(
    dag: &FpTaylorDag,
    budget: ErrorBudget,
) -> Result<FpTaylorCert, FpTaylorError> {
    let rep = verify_fptaylor_dag(dag, &budget)?;
    let output_format = dag.nodes.last().map_or(FpFormat::Exact, |n| n.format);
    Ok(FpTaylorCert {
        dag_digest: dag_digest(dag),
        input_domains: canonical_input_domains(dag),
        output_format,
        budget,
        value_interval: rep.value_interval,
        first_order_error: rep.first_order_error,
        remainder_error: rep.remainder_error,
        total_abs_error: rep.total_abs_error,
        total_rel_error: rep.total_rel_error,
    })
}

/// Independently replays `dag` and verifies every field of `cert` fail-closed.
///
/// Rejects ANY tampered DAG digest, widened/altered input box, altered output
/// format, shrunk budget, dropped remainder, or understated sensitivity/total bound.
pub fn verify_fptaylor_cert(
    dag: &FpTaylorDag,
    cert: &FpTaylorCert,
) -> Result<Grade, FpTaylorError> {
    if dag_digest(dag) != cert.dag_digest {
        return Err(FpTaylorError::CertMismatch {
            reason: "DAG digest does not match certificate",
        });
    }
    if canonical_input_domains(dag) != cert.input_domains {
        return Err(FpTaylorError::CertMismatch {
            reason: "input domain box does not match certificate",
        });
    }
    let actual_fmt = dag.nodes.last().map_or(FpFormat::Exact, |n| n.format);
    if actual_fmt != cert.output_format {
        return Err(FpTaylorError::CertMismatch {
            reason: "output rounding format does not match certificate",
        });
    }
    let rep = verify_fptaylor_dag(dag, &cert.budget)?;
    if cert.value_interval.lo > rep.value_interval.lo
        || cert.value_interval.hi < rep.value_interval.hi
    {
        return Err(FpTaylorError::CertMismatch {
            reason: "claimed value interval does not enclose replayed interval",
        });
    }
    if cert.first_order_error < rep.first_order_error {
        return Err(FpTaylorError::CertMismatch {
            reason: "claimed first-order error understates replayed bound",
        });
    }
    if cert.remainder_error < rep.remainder_error {
        return Err(FpTaylorError::CertMismatch {
            reason: "claimed second-order remainder R2 understates replayed bound",
        });
    }
    let min_sum = cert.first_order_error.add(&cert.remainder_error);
    if cert.total_abs_error < rep.total_abs_error || cert.total_abs_error < min_sum {
        return Err(FpTaylorError::CertMismatch {
            reason: "claimed total absolute error understates E1 + R2",
        });
    }
    match (&cert.total_rel_error, &rep.total_rel_error) {
        (Some(claimed), Some(actual)) if claimed < actual => {
            return Err(FpTaylorError::CertMismatch {
                reason: "claimed total relative error understates replayed bound",
            });
        }
        (Some(_), None) => {
            return Err(FpTaylorError::CertMismatch {
                reason: "claimed relative error when replayed output crosses zero",
            });
        }
        _ => {}
    }
    verify_claimed_within_budget(cert)?;
    Ok(Grade::Proved)
}

fn verify_claimed_within_budget(cert: &FpTaylorCert) -> Result<(), FpTaylorError> {
    match &cert.budget {
        ErrorBudget::Abs(b) if cert.total_abs_error > *b => Err(FpTaylorError::CertMismatch {
            reason: "claimed total_abs_error exceeds certificate abs budget",
        }),
        ErrorBudget::Rel(b) => match &cert.total_rel_error {
            Some(r) if *r <= *b => Ok(()),
            _ => Err(FpTaylorError::CertMismatch {
                reason: "claimed total_rel_error missing or exceeds certificate rel budget",
            }),
        },
        ErrorBudget::Both { abs, rel } => {
            if cert.total_abs_error > *abs {
                return Err(FpTaylorError::CertMismatch {
                    reason: "claimed total_abs_error exceeds certificate abs budget",
                });
            }
            match &cert.total_rel_error {
                Some(r) if *r <= *rel => Ok(()),
                _ => Err(FpTaylorError::CertMismatch {
                    reason: "claimed total_rel_error missing or exceeds certificate rel budget",
                }),
            }
        }
        ErrorBudget::Abs(_) => Ok(()),
    }
}

/// Encodes `cert` into its unique canonical binary representation.
#[must_use]
pub fn encode_fptaylor_cert(cert: &FpTaylorCert) -> Vec<u8> {
    let mut w = Writer::default();
    w.raw(&CERT_MAGIC);
    w.raw(&CERT_FORMAT_VERSION.to_le_bytes());
    w.tag(KIND_FPTAYLOR_CERT);
    write_cert_payload(&mut w, cert);
    w.into_bytes()
}

/// Decodes a canonical [`FpTaylorCert`] with anti-OOM bounds checking.
pub fn decode_fptaylor_cert(bytes: &[u8]) -> Result<FpTaylorCert, CertError> {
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
    if kind != KIND_FPTAYLOR_CERT {
        return Err(CertError::WrongKind {
            expected: KIND_FPTAYLOR_CERT,
            found: kind,
        });
    }
    let dag_digest = r.digest()?;
    let n_in = r.count_min(5)?;
    let mut input_domains = Vec::with_capacity(n_in);
    for _ in 0..n_in {
        let idx = r.u32v()?;
        let iv = read_interval(&mut r)?;
        input_domains.push((idx, iv));
    }
    let output_format = read_format(&mut r)?;
    let budget = read_budget(&mut r)?;
    let value_interval = read_interval(&mut r)?;
    let first_order_error = read_rat(&mut r)?;
    let remainder_error = read_rat(&mut r)?;
    let total_abs_error = read_rat(&mut r)?;
    let total_rel_error = read_opt_rat(&mut r)?;
    r.finish()?;
    Ok(FpTaylorCert {
        dag_digest,
        input_domains,
        output_format,
        budget,
        value_interval,
        first_order_error,
        remainder_error,
        total_abs_error,
        total_rel_error,
    })
}

fn canonical_input_domains(dag: &FpTaylorDag) -> Vec<(u32, RatInterval)> {
    let mut out = Vec::new();
    for node in &dag.nodes {
        if let FpOp::Input { index, domain } = &node.op {
            out.push((*index, domain.clone()));
        }
    }
    out.sort_by_key(|(i, _)| *i);
    out
}

fn write_cert_payload(w: &mut Writer, cert: &FpTaylorCert) {
    w.digest(&cert.dag_digest);
    w.count(cert.input_domains.len());
    for (idx, iv) in &cert.input_domains {
        w.u32v(*idx);
        write_interval(w, iv);
    }
    write_format(w, cert.output_format);
    write_budget(w, &cert.budget);
    write_interval(w, &cert.value_interval);
    write_rat(w, &cert.first_order_error);
    write_rat(w, &cert.remainder_error);
    write_rat(w, &cert.total_abs_error);
    write_opt_rat(w, cert.total_rel_error.as_ref());
}

fn write_rat(w: &mut Writer, r: &Rat) {
    w.int(r.num_ref());
    w.int(r.den_ref());
}

fn read_rat(r: &mut Reader<'_>) -> Result<Rat, CertError> {
    let offset = r.offset();
    let num = r.int()?;
    let den = r.int()?;
    if !den.is_positive() {
        return Err(CertError::NonCanonicalInt { offset });
    }
    let canon = Rat::new(num.clone(), den.clone()).unwrap_or_default();
    if *canon.num_ref() != num || *canon.den_ref() != den {
        return Err(CertError::NonCanonicalInt { offset });
    }
    Ok(canon)
}

fn write_opt_rat(w: &mut Writer, opt: Option<&Rat>) {
    match opt {
        None => w.tag(0),
        Some(v) => {
            w.tag(1);
            write_rat(w, v);
        }
    }
}

fn read_opt_rat(r: &mut Reader<'_>) -> Result<Option<Rat>, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => Ok(None),
        1 => Ok(Some(read_rat(r)?)),
        tag => Err(CertError::InvalidTag { tag, offset }),
    }
}

fn write_interval(w: &mut Writer, iv: &RatInterval) {
    write_rat(w, &iv.lo);
    write_rat(w, &iv.hi);
}

fn read_interval(r: &mut Reader<'_>) -> Result<RatInterval, CertError> {
    let offset = r.offset();
    let lo = read_rat(r)?;
    let hi = read_rat(r)?;
    RatInterval::new(lo, hi).ok_or(CertError::NonCanonicalInt { offset })
}

fn write_format(w: &mut Writer, fmt: FpFormat) {
    match fmt {
        FpFormat::Exact => w.tag(0),
        FpFormat::F16 => w.tag(1),
        FpFormat::Bf16 => w.tag(2),
        FpFormat::F32 => w.tag(3),
        FpFormat::F64 => w.tag(4),
        FpFormat::Fixed(f) => {
            w.tag(5);
            w.u32v(u32::from(f.int_bits));
            w.u32v(u32::from(f.frac_bits));
            w.tag(u8::from(f.signed));
        }
        FpFormat::ExtFloat(ext) => {
            w.tag(6);
            w.tag(ext.tag());
        }
    }
}

fn read_format(r: &mut Reader<'_>) -> Result<FpFormat, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => Ok(FpFormat::Exact),
        1 => Ok(FpFormat::F16),
        2 => Ok(FpFormat::Bf16),
        3 => Ok(FpFormat::F32),
        4 => Ok(FpFormat::F64),
        6 => {
            let tag = r.byte()?;
            zed_num::FloatFormat::from_tag(tag)
                .map(FpFormat::ExtFloat)
                .ok_or(CertError::InvalidTag { tag, offset })
        }
        5 => {
            let Ok(m) = u16::try_from(r.u32v()?) else {
                return Err(CertError::VarintOutOfRange { offset });
            };
            let Ok(n) = u16::try_from(r.u32v()?) else {
                return Err(CertError::VarintOutOfRange { offset });
            };
            let s = match r.byte()? {
                0 => false,
                1 => true,
                tag => {
                    return Err(CertError::InvalidTag { tag, offset });
                }
            };
            let fixed = FixedFormat {
                int_bits: m,
                frac_bits: n,
                signed: s,
            };
            if !fixed.is_valid() {
                return Err(CertError::VarintOutOfRange { offset });
            }
            Ok(FpFormat::Fixed(fixed))
        }
        tag => Err(CertError::InvalidTag { tag, offset }),
    }
}

fn write_budget(w: &mut Writer, b: &ErrorBudget) {
    match b {
        ErrorBudget::Abs(a) => {
            w.tag(0);
            write_rat(w, a);
        }
        ErrorBudget::Rel(r) => {
            w.tag(1);
            write_rat(w, r);
        }
        ErrorBudget::Both { abs, rel } => {
            w.tag(2);
            write_rat(w, abs);
            write_rat(w, rel);
        }
    }
}

fn read_budget(r: &mut Reader<'_>) -> Result<ErrorBudget, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => Ok(ErrorBudget::Abs(read_rat(r)?)),
        1 => Ok(ErrorBudget::Rel(read_rat(r)?)),
        2 => Ok(ErrorBudget::Both {
            abs: read_rat(r)?,
            rel: read_rat(r)?,
        }),
        tag => Err(CertError::InvalidTag { tag, offset }),
    }
}

fn write_op(w: &mut Writer, op: &FpOp) {
    match op {
        FpOp::Input { index, domain } => {
            w.tag(0);
            w.u32v(*index);
            write_interval(w, domain);
        }
        FpOp::Const(c) => {
            w.tag(1);
            write_rat(w, c);
        }
        FpOp::Neg(a) => write_u1(w, 2, *a),
        FpOp::Abs(a) => write_u1(w, 3, *a),
        FpOp::Add(a, b) => write_u2(w, 4, *a, *b),
        FpOp::Sub(a, b) => write_u2(w, 5, *a, *b),
        FpOp::Mul(a, b) => write_u2(w, 6, *a, *b),
        FpOp::Div(a, b) => write_u2(w, 7, *a, *b),
        FpOp::Fma(a, b, c) => {
            w.tag(8);
            w.u32v(*a);
            w.u32v(*b);
            w.u32v(*c);
        }
        FpOp::Sqrt(a) => write_u1(w, 9, *a),
        FpOp::Exp(a) => write_u1(w, 10, *a),
        FpOp::Log(a) => write_u1(w, 11, *a),
        FpOp::Sin(a) => write_u1(w, 12, *a),
        FpOp::Cos(a) => write_u1(w, 13, *a),
    }
}

fn write_u1(w: &mut Writer, tag: u8, a: u32) {
    w.tag(tag);
    w.u32v(a);
}

fn write_u2(w: &mut Writer, tag: u8, a: u32, b: u32) {
    w.tag(tag);
    w.u32v(a);
    w.u32v(b);
}
