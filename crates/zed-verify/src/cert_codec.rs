//! Lossless deterministic binary codec and canonical BLAKE3 digests for
//! [`VerifyCert`] and standalone [`LinearWitness`] certificates.
//!
//! Layout: `b"ZEDVCERT"`, little-endian `u16` format version, `u8` kind tag,
//! then the tagged payload. Every count is bounded by the remaining input, and
//! the schema is non-recursive, so decoding needs no nesting caps.

use zed_hash::{Digest, Domain, Hasher};

use crate::cert::{
    BuilderKind, CERT_FORMAT_VERSION, DomainFactKind, FusionCert, LinearWitness, RewriteStep,
    StepJustification, VerifyCert,
};
use crate::cert_decode::{read_linear_witness, read_verify_cert};
use crate::cert_error::CertError;
use crate::codec::{Reader, Writer};
use crate::linear::{FarkasCert, FarkasStep, LinearIneq, LinearProblem, VarDomain};

/// Leading magic bytes of every encoded certificate.
pub const CERT_MAGIC: [u8; 8] = *b"ZEDVCERT";
/// Kind tag of an encoded [`VerifyCert`].
pub const KIND_VERIFY_CERT: u8 = 1;
/// Kind tag of an encoded [`LinearWitness`].
pub const KIND_LINEAR_WITNESS: u8 = 2;

/// Encodes `cert` into its unique canonical byte string.
#[must_use]
pub fn encode_verify_cert(cert: &VerifyCert) -> Vec<u8> {
    let mut w = header(KIND_VERIFY_CERT);
    w.digest(&cert.initial);
    w.digest(&cert.final_addr);
    w.count(cert.steps.len());
    for step in &cert.steps {
        write_step(&mut w, step);
    }
    w.into_bytes()
}

/// Decodes a canonical [`VerifyCert`] byte string.
///
/// # Errors
/// Returns a [`CertError`] on malformed, truncated, non-canonical, or
/// trailing input.
pub fn decode_verify_cert(bytes: &[u8]) -> Result<VerifyCert, CertError> {
    let mut r = Reader::new(bytes);
    read_header(&mut r, KIND_VERIFY_CERT)?;
    let cert = read_verify_cert(&mut r)?;
    r.finish()?;
    Ok(cert)
}

/// Canonical `Domain::Cert` BLAKE3 digest of `cert`'s canonical encoding.
#[must_use]
pub fn verify_cert_digest(cert: &VerifyCert) -> Digest {
    Hasher::hash_bytes(Domain::Cert, &encode_verify_cert(cert))
}

/// Encodes a standalone linear witness into its unique canonical byte string.
#[must_use]
pub fn encode_linear_witness(witness: &LinearWitness) -> Vec<u8> {
    let mut w = header(KIND_LINEAR_WITNESS);
    write_linear(&mut w, witness);
    w.into_bytes()
}

/// Decodes a canonical standalone [`LinearWitness`] byte string.
///
/// # Errors
/// Returns a [`CertError`] on malformed, truncated, non-canonical, or
/// trailing input.
pub fn decode_linear_witness(bytes: &[u8]) -> Result<LinearWitness, CertError> {
    let mut r = Reader::new(bytes);
    read_header(&mut r, KIND_LINEAR_WITNESS)?;
    let witness = read_linear_witness(&mut r)?;
    r.finish()?;
    Ok(witness)
}

/// Canonical `Domain::Cert` BLAKE3 digest of `witness`'s canonical encoding.
#[must_use]
pub fn linear_witness_digest(witness: &LinearWitness) -> Digest {
    Hasher::hash_bytes(Domain::Cert, &encode_linear_witness(witness))
}

fn header(kind: u8) -> Writer {
    let mut w = Writer::default();
    w.raw(&CERT_MAGIC);
    w.raw(&CERT_FORMAT_VERSION.to_le_bytes());
    w.tag(kind);
    w
}

fn read_header(r: &mut Reader<'_>, expected: u8) -> Result<(), CertError> {
    if r.take(CERT_MAGIC.len())? != CERT_MAGIC {
        return Err(CertError::BadMagic);
    }
    let version_bytes = r.take(2)?;
    let found = u16::from_le_bytes([version_bytes[0], version_bytes[1]]);
    if found != CERT_FORMAT_VERSION {
        return Err(CertError::UnsupportedVersion { found });
    }
    let kind = r.byte()?;
    if kind != expected {
        return Err(CertError::WrongKind {
            expected,
            found: kind,
        });
    }
    Ok(())
}

pub(crate) const fn domain_tag(domain: VarDomain) -> u8 {
    match domain {
        VarDomain::Int => 0,
        VarDomain::Rat => 1,
    }
}

pub(crate) const fn fact_tag(kind: DomainFactKind) -> u8 {
    match kind {
        DomainFactKind::BoundsCheck => 0,
        DomainFactKind::OverflowCheck => 1,
        DomainFactKind::DivByZeroCheck => 2,
        DomainFactKind::CongruenceElision => 3,
    }
}

pub(crate) const fn builder_tag(kind: BuilderKind) -> u8 {
    match kind {
        BuilderKind::Appender => 0,
        BuilderKind::Merger => 1,
        BuilderKind::DictMerger => 2,
        BuilderKind::GroupMerger => 3,
        BuilderKind::VecMerger => 4,
    }
}

fn write_ids(w: &mut Writer, ids: &[u32]) {
    w.count(ids.len());
    for &id in ids {
        w.u32v(id);
    }
}

fn write_ineq(w: &mut Writer, row: &LinearIneq) {
    w.count(row.terms.len());
    for term in &row.terms {
        w.u32v(term.var);
        w.int(&term.coeff);
    }
    w.int(&row.bound);
}

fn write_problem(w: &mut Writer, problem: &LinearProblem) {
    w.count(problem.domains.len());
    for &domain in &problem.domains {
        w.tag(domain_tag(domain));
    }
    w.count(problem.premises.len());
    for row in &problem.premises {
        write_ineq(w, row);
    }
    match &problem.goal {
        None => w.tag(0),
        Some(goal) => {
            w.tag(1);
            write_ineq(w, goal);
        }
    }
}

fn write_farkas(w: &mut Writer, cert: &FarkasCert) {
    w.count(cert.steps.len());
    for step in &cert.steps {
        match step {
            FarkasStep::Premise(id) => {
                w.tag(0);
                w.u32v(*id);
            }
            FarkasStep::NegatedGoal => w.tag(1),
            FarkasStep::Combine(c) => {
                w.tag(2);
                w.int(&c.w1);
                w.u32v(c.r1);
                w.int(&c.w2);
                w.u32v(c.r2);
                match &c.divisor {
                    None => w.tag(0),
                    Some(d) => {
                        w.tag(1);
                        w.int(d);
                    }
                }
            }
        }
    }
}

fn write_linear(w: &mut Writer, witness: &LinearWitness) {
    write_problem(w, &witness.problem);
    write_farkas(w, &witness.cert);
}

fn write_fusion(w: &mut Writer, fusion: &FusionCert) {
    w.tag(builder_tag(fusion.builder));
    write_ids(w, &fusion.producers);
    write_ids(w, &fusion.consumers);
    w.u32v(fusion.fused);
}

fn write_step(w: &mut Writer, step: &RewriteStep) {
    w.digest(&step.before);
    w.digest(&step.after);
    write_ids(w, &step.matched);
    match &step.justification {
        StepJustification::Law { law, side } => {
            w.tag(0);
            w.tag(law.number());
            match side {
                None => w.tag(0),
                Some(linear) => {
                    w.tag(1);
                    write_linear(w, linear);
                }
            }
        }
        StepJustification::DomainFact { kind, witness } => {
            w.tag(1);
            w.tag(fact_tag(*kind));
            write_linear(w, witness);
        }
        StepJustification::Fusion(fusion) => {
            w.tag(2);
            write_fusion(w, fusion);
        }
        StepJustification::LawMulti { law, sides } => {
            w.tag(3);
            w.tag(law.number());
            w.count(sides.len());
            for linear in sides {
                write_linear(w, linear);
            }
        }
    }
}
