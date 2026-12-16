//! Canonical deterministic binary codec for [`SroaCert`].
//!
//! Enforces a unique canonical encoding (`encode(decode(bytes)) == bytes`)
//! with anti-OOM bounded element counts and explicit header version checking.

use zed_intern::SymId;
use zed_zir::{NodeId, RegionId, ValueId};

use crate::cert::CERT_FORMAT_VERSION;
use crate::cert_codec::CERT_MAGIC;
use crate::cert_error::CertError;
use crate::codec::{Reader, Writer};
use crate::sroa_check::{SroaCert, SroaFoldedGet, SroaSiteCert, SroaSiteKind, SroaSlotMap};

/// Binary wire kind tag for [`SroaCert`] (`ZEDVCERT`, version 1, kind 14).
pub const KIND_SROA_CERT: u8 = 14;

/// Encodes `cert` into its unique canonical binary representation.
#[must_use]
pub fn encode_sroa_cert(cert: &SroaCert) -> Vec<u8> {
    let mut w = Writer::default();
    w.raw(&CERT_MAGIC);
    w.raw(&CERT_FORMAT_VERSION.to_le_bytes());
    w.tag(KIND_SROA_CERT);
    w.digest(&cert.before_hash);
    w.digest(&cert.after_hash);
    w.count(cert.sites.len());
    for site in &cert.sites {
        encode_sroa_site(&mut w, site);
    }
    w.digest(&cert.cert_digest);
    w.into_bytes()
}

fn encode_sroa_site(w: &mut Writer, s: &SroaSiteCert) {
    let kind_tag = match s.kind {
        SroaSiteKind::DirectRecordMake => 0,
        SroaSiteKind::GammaRecordSplit => 1,
        SroaSiteKind::ThetaRecordState => 2,
    };
    w.tag(kind_tag);
    w.u32v(s.region.0);
    w.u32v(s.source_node.0);
    w.u32v(s.record_value.0);
    w.count(s.slots.len());
    for slot in &s.slots {
        w.u32v(slot.field_sym.0);
        w.u32v(slot.field_index);
        w.u32v(slot.orig_value.0);
        w.u32v(slot.scalar_value.0);
    }
    w.count(s.folded_gets.len());
    for fg in &s.folded_gets {
        w.u32v(fg.get_node.0);
        w.u32v(fg.folded_value.0);
        w.u32v(fg.slot_index);
    }
    w.count(s.preserved_failure_atoms.len());
    for &atom in &s.preserved_failure_atoms {
        w.u32v(atom.0);
    }
}

/// Decodes an [`SroaCert`] from its canonical binary representation.
///
/// # Errors
/// Fails closed with [`CertError`] on bad magic, unsupported version, wrong
/// kind tag, truncated payload, non-canonical varint/tag, or trailing bytes.
pub fn decode_sroa_cert(bytes: &[u8]) -> Result<SroaCert, CertError> {
    let mut r = Reader::new(bytes);
    let magic = r.take(CERT_MAGIC.len())?;
    if magic != CERT_MAGIC {
        return Err(CertError::BadMagic);
    }
    let ver_bytes = r.take(2)?;
    let version = u16::from_le_bytes([ver_bytes[0], ver_bytes[1]]);
    if version != CERT_FORMAT_VERSION {
        return Err(CertError::UnsupportedVersion { found: version });
    }
    let kind = r.byte()?;
    if kind != KIND_SROA_CERT {
        return Err(CertError::WrongKind {
            expected: KIND_SROA_CERT,
            found: kind,
        });
    }
    let before_hash = r.digest()?;
    let after_hash = r.digest()?;
    let site_count = r.count_min(7)?;
    let mut sites = Vec::with_capacity(site_count);
    for _ in 0..site_count {
        sites.push(decode_sroa_site(&mut r)?);
    }
    let cert_digest = r.digest()?;
    r.finish()?;
    Ok(SroaCert {
        before_hash,
        after_hash,
        sites,
        cert_digest,
    })
}

fn decode_sroa_site(r: &mut Reader<'_>) -> Result<SroaSiteCert, CertError> {
    let offset = r.offset();
    let kind = match r.byte()? {
        0 => SroaSiteKind::DirectRecordMake,
        1 => SroaSiteKind::GammaRecordSplit,
        2 => SroaSiteKind::ThetaRecordState,
        tag => {
            return Err(CertError::InvalidTag { offset, tag });
        }
    };
    let region = RegionId(r.u32v()?);
    let source_node = NodeId(r.u32v()?);
    let record_value = ValueId(r.u32v()?);
    let slot_count = r.count_min(4)?;
    let mut slots = Vec::with_capacity(slot_count);
    for _ in 0..slot_count {
        slots.push(SroaSlotMap {
            field_sym: SymId(r.u32v()?),
            field_index: r.u32v()?,
            orig_value: ValueId(r.u32v()?),
            scalar_value: ValueId(r.u32v()?),
        });
    }
    let get_count = r.count_min(3)?;
    let mut folded_gets = Vec::with_capacity(get_count);
    for _ in 0..get_count {
        folded_gets.push(SroaFoldedGet {
            get_node: NodeId(r.u32v()?),
            folded_value: ValueId(r.u32v()?),
            slot_index: r.u32v()?,
        });
    }
    let atom_count = r.count()?;
    let mut preserved_failure_atoms = Vec::with_capacity(atom_count);
    for _ in 0..atom_count {
        preserved_failure_atoms.push(SymId(r.u32v()?));
    }
    Ok(SroaSiteCert {
        kind,
        region,
        source_node,
        record_value,
        slots,
        folded_gets,
        preserved_failure_atoms,
    })
}
