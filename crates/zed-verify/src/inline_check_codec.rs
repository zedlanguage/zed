//! Canonical deterministic binary codec for [`InlineCert`].
//!
//! Enforces a unique canonical encoding (`encode(decode(bytes)) == bytes`)
//! with anti-OOM bounded element counts and explicit header version checking.

use zed_ds::Id;
use zed_intern::SymId;
use zed_zir::{FuncId, NodeId, RegionId, ValueId};

use crate::cert::CERT_FORMAT_VERSION;
use crate::cert_codec::CERT_MAGIC;
use crate::cert_error::CertError;
use crate::codec::{Reader, Writer};
use crate::inline_check::{InlineCert, InlineSiteCert};

/// Binary wire kind tag for [`InlineCert`] (`ZEDVCERT`, version 1, kind 13).
pub const KIND_INLINE_CERT: u8 = 13;

/// Encodes `cert` into its unique canonical binary representation.
#[must_use]
pub fn encode_inline_cert(cert: &InlineCert) -> Vec<u8> {
    let mut w = Writer::default();
    w.raw(&CERT_MAGIC);
    w.raw(&CERT_FORMAT_VERSION.to_le_bytes());
    w.tag(KIND_INLINE_CERT);
    w.digest(&cert.before_hash);
    w.digest(&cert.after_hash);
    w.uvarint(cert.max_growth_num);
    w.uvarint(cert.max_growth_den);
    w.count(cert.sites.len());
    for site in &cert.sites {
        encode_inline_site(&mut w, site);
    }
    w.digest(&cert.cert_digest);
    w.into_bytes()
}

fn encode_inline_site(w: &mut Writer, s: &InlineSiteCert) {
    w.u32v(s.caller_func.0);
    w.u32v(s.callee_func.0);
    w.u32v(s.call_node.0);
    w.u32v(s.caller_region.0);
    w.tag(u8::from(s.caller_cryptosafe));
    w.tag(u8::from(s.callee_cryptosafe));
    encode_opt_u64(w, s.caller_fuel);
    encode_opt_u64(w, s.callee_fuel);
    w.tag(u8::from(s.callee_noinline));
    encode_id_list(w, &s.arg_values);
    encode_id_list(w, &s.return_values);
    encode_id_list(w, &s.spliced_nodes);
    w.count(s.value_map.len());
    for &(k, v) in &s.value_map {
        w.u32v(k.0);
        w.u32v(v.0);
    }
    w.count(s.region_map.len());
    for &(k, v) in &s.region_map {
        w.u32v(k.0);
        w.u32v(v.0);
    }
    w.count(s.preserved_failure_atoms.len());
    for &atom in &s.preserved_failure_atoms {
        w.u32v(atom.0);
    }
}

fn encode_opt_u64(w: &mut Writer, val: Option<u64>) {
    match val {
        None => w.tag(0),
        Some(v) => {
            w.tag(1);
            w.uvarint(v);
        }
    }
}

fn encode_id_list<I: Id>(w: &mut Writer, items: &[I]) {
    w.count(items.len());
    for &item in items {
        w.u32v(item.to_u32());
    }
}

/// Decodes an [`InlineCert`] from its canonical binary representation.
///
/// # Errors
/// Fails closed with [`CertError`] on bad magic, unsupported version, wrong
/// kind tag, truncated payload, non-canonical varint/bool, or trailing bytes.
pub fn decode_inline_cert(bytes: &[u8]) -> Result<InlineCert, CertError> {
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
    if kind != KIND_INLINE_CERT {
        return Err(CertError::WrongKind {
            expected: KIND_INLINE_CERT,
            found: kind,
        });
    }
    let before_hash = r.digest()?;
    let after_hash = r.digest()?;
    let max_growth_num = r.uvarint()?;
    let max_growth_den = r.uvarint()?;
    let site_count = r.count_min(15)?;
    let mut sites = Vec::with_capacity(site_count);
    for _ in 0..site_count {
        sites.push(decode_inline_site(&mut r)?);
    }
    let cert_digest = r.digest()?;
    r.finish()?;
    Ok(InlineCert {
        before_hash,
        after_hash,
        max_growth_num,
        max_growth_den,
        sites,
        cert_digest,
    })
}

fn decode_inline_site(r: &mut Reader<'_>) -> Result<InlineSiteCert, CertError> {
    let caller_func = FuncId(r.u32v()?);
    let callee_func = FuncId(r.u32v()?);
    let call_node = NodeId(r.u32v()?);
    let caller_region = RegionId(r.u32v()?);
    let caller_cryptosafe = decode_bool(r)?;
    let callee_cryptosafe = decode_bool(r)?;
    let caller_fuel = decode_opt_u64(r)?;
    let callee_fuel = decode_opt_u64(r)?;
    let callee_noinline = decode_bool(r)?;
    let arg_values = decode_id_list(r, ValueId)?;
    let return_values = decode_id_list(r, ValueId)?;
    let spliced_nodes = decode_id_list(r, NodeId)?;
    let vmap_len = r.count_min(2)?;
    let mut value_map = Vec::with_capacity(vmap_len);
    for _ in 0..vmap_len {
        value_map.push((ValueId(r.u32v()?), ValueId(r.u32v()?)));
    }
    let rmap_len = r.count_min(2)?;
    let mut region_map = Vec::with_capacity(rmap_len);
    for _ in 0..rmap_len {
        region_map.push((RegionId(r.u32v()?), RegionId(r.u32v()?)));
    }
    let atom_len = r.count()?;
    let mut preserved_failure_atoms = Vec::with_capacity(atom_len);
    for _ in 0..atom_len {
        preserved_failure_atoms.push(SymId(r.u32v()?));
    }
    Ok(InlineSiteCert {
        caller_func,
        callee_func,
        call_node,
        caller_region,
        caller_cryptosafe,
        callee_cryptosafe,
        caller_fuel,
        callee_fuel,
        callee_noinline,
        arg_values,
        return_values,
        spliced_nodes,
        value_map,
        region_map,
        preserved_failure_atoms,
    })
}

fn decode_bool(r: &mut Reader<'_>) -> Result<bool, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => Ok(false),
        1 => Ok(true),
        tag => Err(CertError::InvalidTag { offset, tag }),
    }
}

fn decode_opt_u64(r: &mut Reader<'_>) -> Result<Option<u64>, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => Ok(None),
        1 => Ok(Some(r.uvarint()?)),
        tag => Err(CertError::InvalidTag { offset, tag }),
    }
}

fn decode_id_list<T>(r: &mut Reader<'_>, ctor: fn(u32) -> T) -> Result<Vec<T>, CertError> {
    let len = r.count()?;
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        out.push(ctor(r.u32v()?));
    }
    Ok(out)
}
